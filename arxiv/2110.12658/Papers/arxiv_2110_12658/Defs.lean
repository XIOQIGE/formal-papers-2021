module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xun Tang, Lexing Ying, Yuhua Zhu, "Operator
   Shifting for Model-based Policy Evaluation", arXiv:2110.12658 (v3),
   https://arxiv.org/abs/2110.12658. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Control.BellmanDuality
import PaperLib.LinearAlgebra.Matrix.DobrushinSpan
public import PaperLib.Optimization.Conic.SymmFrobenius
public import TauCeti.Probability.Distributions.Multinomial.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Probability.Moments.Variance

/-!
# Shared Definitions and Basic Operator API (`arXiv:2110.12658v3`)

Shared definitions, algebraic identities, and basic operator bounds for Xun Tang, Lexing Ying, and
Yuhua Zhu, *"Operator Shifting for Model-based Policy Evaluation"* (`arXiv:2110.12658v3`, Sections
1–3 and Appendix A), built on `PaperLib.Probability.Control.BellmanDuality`,
`PaperLib.LinearAlgebra.Matrix.DobrushinSpan`,
`TauCeti.Probability.Distributions.Multinomial.Basic`, and `Mathlib` matrix/probability carriers.

## Main declarations

* Policy evaluation Bellman equation (`mdpPolicyValue_eq_inv_mulVec`, `bellmanEq_mdpPolicyValue`).
* Bellman operator `bellmanOp`, its resolvent properties (`isUnit_bellmanOp`,
  `bellmanOp_inv_nonneg`, `bellmanOp_inv_mulVec_one`, `bellmanOp_inv_le_inv`), matrix
  $\ell_\infty$ norm `matrixLinftyNorm`, and spectral radius bound
  `matrixSpectralRadius_le_matrixLinftyNorm`.
* Weighted residual norm `weightedResidualSq` (`weightedResidualSq_one`, `weightedResidualSq_l2`),
  perturbation matrices `Zhat`, `Yhat`, and uniform resolvent bounds.
* Mean squared error `empMSE`, optimal shifting factor `epsOpt`, quadratic minimization
  (`isMinOn_empMSE_epsOpt`), covariance matrices `multinomialRowCov`, `GMat`, `HMat`, closed-form
  second-order approximation `epsApprox`, Algorithm 1 (`algoPlugInRaw`, `algoPlugIn`), row support
  `rowSupport` and bound `maxRowSupportSize`, and probabilistic estimator predicates
  `IsUnbiasedRowIndepModel`, `IsMultinomialModel`.

## Source correspondence

* `doc_cms.tex` (`arXiv:2110.12658v3`):
  * Eq. `(def bpi)` and `(eq: origin)`: `mdpPolicyValue_eq_inv_mulVec`, `bellmanEq_mdpPolicyValue`.
  * Eq. `(def of A hatA)`–`(eqn: eqn1 for operator shifting)`: `bellmanOp`,
    `weightedResidualSq`, `empMSE`, `epsOpt`, `isMinOn_empMSE_epsOpt`.
  * Eq. `(def of Z Y)`, `(eq: vstar in G H)`, `(eq: def of G and H)`: `Zhat`, `Yhat`,
    `multinomialRowCov`, `GMat`, `HMat`, `epsApprox`.
  * Algorithm 1 (`alg:operator shifting with multinomial estimation MDP`): `algoPlugInRaw`,
    `algoPlugIn`.
  * Eq. `(def of kappa)`: `maxRowSupportSize`.

## Formalization notes

See `Papers/arxiv_2110_12658/README.md` (`## Formalization Notes`) and
`Papers.arxiv_2110_12658.ErrataCounterexamples`.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Matrix
open Convexity MeasureTheory ProbabilityTheory TauCeti.Probability

namespace Papers.arxiv_2110_12658

/-! ### 1. MDP Policy Evaluation and Bellman Linear System -/

section MDPPolicyBellman

variable {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A]

/-- For any MDP transition kernel `P`, row-stochastic policy `π`, and `0 ≤ γ < 1`, the
infinite-horizon discounted value vector `mdpPolicyValue P r γ π` equals
`(1 - γ • mdpPolicyTransitionMatrix P π)⁻¹ *ᵥ mdpPolicyCost r π`. -/
theorem mdpPolicyValue_eq_inv_mulVec {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P)
    (r : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {π : Matrix S A ℝ}
    (hπ : IsStochasticMatrix π) :
    mdpPolicyValue P r γ π =
      (1 - γ • mdpPolicyTransitionMatrix P π)⁻¹ *ᵥ mdpPolicyCost r π := by
  set M := mdpPolicyTransitionMatrix P π
  set V := (1 - γ • M)⁻¹ *ᵥ mdpPolicyCost r π
  have hM : M ∈ Matrix.rowStochastic ℝ S := mdpPolicyTransitionMatrix_mem_rowStochastic hP hπ
  have hdet : IsUnit (1 - γ • M).det := by
    by_cases hS : Nonempty S
    · exact (Matrix.isUnit_iff_isUnit_det _).mp
        (Matrix.isUnit_one_sub_smul_of_mem_rowStochastic hM (by rwa [abs_of_nonneg hγ₀]))
    · have h1 : (1 - γ • M) = 1 := Matrix.ext fun s _ ↦ False.elim (hS ⟨s⟩)
      rw [h1, Matrix.det_one]
      exact isUnit_one
  have hmul : (1 - γ • M) *ᵥ V = mdpPolicyCost r π := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  have hfp : mdpPolicyBellmanOp P r γ π V = V := by
    ext s
    have hs := congr_fun hmul s
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul] at hs
    rw [mdpPolicyBellmanOp_apply]
    simp only [Matrix.mulVec, dotProduct] at hs
    linarith
  exact (eq_mdpPolicyValue_of_fixedPt hP r hγ₀ hγ₁ hπ hfp).symm

/-- Policy evaluation Bellman equation `(I - γ P^π) v^π = b^π` for any randomized stationary
policy `π`. -/
theorem bellmanEq_mdpPolicyValue {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P)
    (r : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {π : Matrix S A ℝ}
    (hπ : IsStochasticMatrix π) :
    (1 - γ • mdpPolicyTransitionMatrix P π) *ᵥ mdpPolicyValue P r γ π = mdpPolicyCost r π := by
  have hM : mdpPolicyTransitionMatrix P π ∈ Matrix.rowStochastic ℝ S :=
    mdpPolicyTransitionMatrix_mem_rowStochastic hP hπ
  have hdet : IsUnit (1 - γ • mdpPolicyTransitionMatrix P π).det := by
    by_cases hS : Nonempty S
    · exact (Matrix.isUnit_iff_isUnit_det _).mp
        (Matrix.isUnit_one_sub_smul_of_mem_rowStochastic hM (by rwa [abs_of_nonneg hγ₀]))
    · have h1 : (1 - γ • mdpPolicyTransitionMatrix P π) = 1 :=
        Matrix.ext fun s _ ↦ False.elim (hS ⟨s⟩)
      rw [h1, Matrix.det_one]
      exact isUnit_one
  rw [mdpPolicyValue_eq_inv_mulVec hP r hγ₀ hγ₁ hπ, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]

end MDPPolicyBellman

/-! ### 2. Bellman Operator, Resolvent Bounds, Matrix Norm, and Spectral Radius -/

section BellmanOperatorDefs

variable {S : Type*} [DecidableEq S]

/-- The discounted Bellman system matrix `A = I - γ • P`. -/
def bellmanOp (P : Matrix S S ℝ) (γ : ℝ) : Matrix S S ℝ :=
  (1 : Matrix S S ℝ) - γ • P

/-- Definitional formula for `bellmanOp`. -/
lemma bellmanOp_def (P : Matrix S S ℝ) (γ : ℝ) :
    bellmanOp P γ = (1 : Matrix S S ℝ) - γ • P := (rfl)

/-- Entrywise evaluation of `bellmanOp`. -/
@[simp, grind =]
lemma bellmanOp_apply (P : Matrix S S ℝ) (γ : ℝ) (i j : S) :
    bellmanOp P γ i j = (if i = j then 1 else 0) - γ * P i j := by
  simp [bellmanOp, Matrix.one_apply]

end BellmanOperatorDefs

section BellmanOperator

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- For a row-stochastic matrix `P` and `0 ≤ γ < 1`, `bellmanOp P γ` is a matrix unit. -/
theorem isUnit_bellmanOp {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) : IsUnit (bellmanOp P γ) := by
  by_cases hS : Nonempty S
  · exact Matrix.isUnit_one_sub_smul_of_mem_rowStochastic
      ((isStochasticMatrix_iff_mem_rowStochastic P).mp hP) (by rwa [abs_of_nonneg hγ₀])
  · have h1 : bellmanOp P γ = 1 := Matrix.ext fun i _ ↦ False.elim (hS ⟨i⟩)
    rw [h1]
    exact isUnit_one

/-- Entrywise nonnegativity of `(bellmanOp P γ)⁻¹`. -/
theorem bellmanOp_inv_nonneg {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (i j : S) : 0 ≤ (bellmanOp P γ)⁻¹ i j := by
  by_cases hS : Nonempty S
  · exact Matrix.inv_one_sub_smul_nonneg_of_mem_rowStochastic
      ((isStochasticMatrix_iff_mem_rowStochastic P).mp hP) ⟨hγ₀, hγ₁⟩ i j
  · exact False.elim (hS ⟨i⟩)

/-- Left inverse identity `bellmanOp P γ * (bellmanOp P γ)⁻¹ = 1`. -/
theorem bellmanOp_mul_inv {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) : bellmanOp P γ * (bellmanOp P γ)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_bellmanOp hP hγ₀ hγ₁))

/-- Right inverse identity `(bellmanOp P γ)⁻¹ * bellmanOp P γ = 1`. -/
theorem bellmanOp_inv_mul {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) : (bellmanOp P γ)⁻¹ * bellmanOp P γ = 1 :=
  Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_bellmanOp hP hγ₀ hγ₁))

/-- Applying `bellmanOp P γ` to the all-ones vector scales it by `1 - γ`. -/
theorem bellmanOp_mulVec_one {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) (γ : ℝ) :
    bellmanOp P γ *ᵥ (1 : S → ℝ) = (1 - γ) • (1 : S → ℝ) := by
  ext i
  simp only [Matrix.mulVec, dotProduct, bellmanOp_apply, Pi.one_apply, mul_one,
    Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
    ← Finset.mul_sum, hP.row_sum i, Pi.smul_apply, smul_eq_mul, mul_one]

/-- Applying `(bellmanOp P γ)⁻¹` to the all-ones vector gives `(1 - γ)⁻¹ • 1`. -/
theorem bellmanOp_inv_mulVec_one {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    (bellmanOp P γ)⁻¹ *ᵥ (1 : S → ℝ) = (1 - γ)⁻¹ • (1 : S → ℝ) := by
  have h1 : (bellmanOp P γ)⁻¹ *ᵥ (bellmanOp P γ *ᵥ (1 : S → ℝ)) = (1 : S → ℝ) := by
    rw [Matrix.mulVec_mulVec, bellmanOp_inv_mul hP hγ₀ hγ₁, Matrix.one_mulVec]
  rw [bellmanOp_mulVec_one hP γ, Matrix.mulVec_smul] at h1
  have hne : (1 - γ : ℝ) ≠ 0 := sub_ne_zero.mpr hγ₁.ne'
  calc
    (bellmanOp P γ)⁻¹ *ᵥ (1 : S → ℝ)
        = (1 - γ)⁻¹ • ((1 - γ) • ((bellmanOp P γ)⁻¹ *ᵥ (1 : S → ℝ))) := by
          rw [smul_smul, inv_mul_cancel₀ hne, one_smul]
    _ = (1 - γ)⁻¹ • (1 : S → ℝ) := by rw [h1]

/-- Every row sum of `(bellmanOp P γ)⁻¹` equals `(1 - γ)⁻¹`. -/
theorem sum_bellmanOp_inv_row {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (i : S) :
    ∑ j : S, (bellmanOp P γ)⁻¹ i j = (1 - γ)⁻¹ := by
  have h := congr_fun (bellmanOp_inv_mulVec_one hP hγ₀ hγ₁) i
  simpa [Matrix.mulVec, dotProduct] using h

/-- Every entry of `(bellmanOp P γ)⁻¹` is bounded above by `(1 - γ)⁻¹`. -/
theorem bellmanOp_inv_le_inv {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (i j : S) :
    (bellmanOp P γ)⁻¹ i j ≤ (1 - γ)⁻¹ := by
  rw [← sum_bellmanOp_inv_row hP hγ₀ hγ₁ i]
  exact Finset.single_le_sum (fun k _ ↦ bellmanOp_inv_nonneg hP hγ₀ hγ₁ i k) (Finset.mem_univ j)

/-- Monotonicity of `(bellmanOp P γ)⁻¹ *ᵥ ·`: if `x ≤ y` pointwise then
`(bellmanOp P γ)⁻¹ *ᵥ x ≤ (bellmanOp P γ)⁻¹ *ᵥ y`. -/
theorem bellmanOp_inv_mulVec_mono {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {x y : S → ℝ} (hxy : x ≤ y) :
    (bellmanOp P γ)⁻¹ *ᵥ x ≤ (bellmanOp P γ)⁻¹ *ᵥ y := fun i ↦
  Finset.sum_le_sum fun j _ ↦
    mul_le_mul_of_nonneg_left (hxy j) (bellmanOp_inv_nonneg hP hγ₀ hγ₁ i j)

end BellmanOperator

section MatrixLinftyNorm

variable {S : Type*} [Fintype S] [Nonempty S]

/-- Matrix $\ell_\infty$ operator norm `max_i ∑_j |A i j|` on nonempty finite state spaces. -/
def matrixLinftyNorm (A : Matrix S S ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ∑ j : S, |A i j|)

/-- Definitional formula for `matrixLinftyNorm`. -/
lemma matrixLinftyNorm_def (A : Matrix S S ℝ) :
    matrixLinftyNorm A = Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ∑ j : S, |A i j|) := (rfl)

/-- `matrixLinftyNorm` is nonnegative. -/
theorem matrixLinftyNorm_nonneg (A : Matrix S S ℝ) : 0 ≤ matrixLinftyNorm A := by
  obtain ⟨i₀⟩ := ‹Nonempty S›
  exact le_trans (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    (Finset.le_sup' (fun i ↦ ∑ j : S, |A i j|) (Finset.mem_univ i₀))

/-- Row-sum upper bound for `matrixLinftyNorm`. -/
theorem sum_abs_le_matrixLinftyNorm (A : Matrix S S ℝ) (i : S) :
    ∑ j : S, |A i j| ≤ matrixLinftyNorm A :=
  Finset.le_sup' (fun k ↦ ∑ j : S, |A k j|) (Finset.mem_univ i)

/-- Entrywise bound `|A i j| ≤ matrixLinftyNorm A`. -/
theorem abs_entry_le_matrixLinftyNorm (A : Matrix S S ℝ) (i j : S) :
    |A i j| ≤ matrixLinftyNorm A :=
  (Finset.single_le_sum (fun k _ ↦ abs_nonneg (A i k)) (Finset.mem_univ j)).trans
    (sum_abs_le_matrixLinftyNorm A i)

/-- Characterization of `matrixLinftyNorm A ≤ c`. -/
theorem matrixLinftyNorm_le_iff {A : Matrix S S ℝ} {c : ℝ} :
    matrixLinftyNorm A ≤ c ↔ ∀ i : S, ∑ j : S, |A i j| ≤ c := by
  simp [matrixLinftyNorm_def, Finset.sup'_le_iff]

/-- Triangle inequality for `matrixLinftyNorm`. -/
theorem matrixLinftyNorm_add_le (A B : Matrix S S ℝ) :
    matrixLinftyNorm (A + B) ≤ matrixLinftyNorm A + matrixLinftyNorm B := by
  rw [matrixLinftyNorm_le_iff]
  intro i
  calc
    ∑ j : S, |A i j + B i j| ≤ ∑ j : S, (|A i j| + |B i j|) :=
      Finset.sum_le_sum fun j _ ↦ abs_add_le (A i j) (B i j)
    _ = (∑ j : S, |A i j|) + ∑ j : S, |B i j| := Finset.sum_add_distrib
    _ ≤ matrixLinftyNorm A + matrixLinftyNorm B :=
      add_le_add (sum_abs_le_matrixLinftyNorm A i) (sum_abs_le_matrixLinftyNorm B i)

/-- Submultiplicativity of `matrixLinftyNorm`. -/
theorem matrixLinftyNorm_mul_le (A B : Matrix S S ℝ) :
    matrixLinftyNorm (A * B) ≤ matrixLinftyNorm A * matrixLinftyNorm B := by
  rw [matrixLinftyNorm_le_iff]
  intro i
  calc
    ∑ k : S, |(A * B) i k|
        = ∑ k : S, |∑ j : S, A i j * B j k| := by simp [Matrix.mul_apply]
    _ ≤ ∑ k : S, ∑ j : S, |A i j| * |B j k| :=
      Finset.sum_le_sum fun k _ ↦ by
        simpa [abs_mul] using Finset.abs_sum_le_sum_abs (fun j ↦ A i j * B j k) Finset.univ
    _ = ∑ j : S, |A i j| * ∑ k : S, |B j k| := by
      rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum]
    _ ≤ ∑ j : S, |A i j| * matrixLinftyNorm B :=
      Finset.sum_le_sum fun j _ ↦
        mul_le_mul_of_nonneg_left (sum_abs_le_matrixLinftyNorm B j) (abs_nonneg _)
    _ = (∑ j : S, |A i j|) * matrixLinftyNorm B := by rw [← Finset.sum_mul]
    _ ≤ matrixLinftyNorm A * matrixLinftyNorm B :=
      mul_le_mul_of_nonneg_right (sum_abs_le_matrixLinftyNorm A i) (matrixLinftyNorm_nonneg B)

/-- Scaling identity for `matrixLinftyNorm`. -/
@[simp]
theorem matrixLinftyNorm_smul (c : ℝ) (A : Matrix S S ℝ) :
    matrixLinftyNorm (c • A) = |c| * matrixLinftyNorm A := by
  have hle1 : matrixLinftyNorm (c • A) ≤ |c| * matrixLinftyNorm A := by
    rw [matrixLinftyNorm_le_iff]
    intro i
    calc
      ∑ j : S, |c * A i j| = |c| * ∑ j : S, |A i j| := by
        simp_rw [abs_mul, ← Finset.mul_sum]
      _ ≤ |c| * matrixLinftyNorm A :=
        mul_le_mul_of_nonneg_left (sum_abs_le_matrixLinftyNorm A i) (abs_nonneg c)
  rcases eq_or_ne c 0 with rfl | hc
  · simp [matrixLinftyNorm_def]
  · have hcabs : 0 < |c| := abs_pos.mpr hc
    have hle2 : |c| * matrixLinftyNorm A ≤ matrixLinftyNorm (c • A) := by
      have hsub : matrixLinftyNorm (c⁻¹ • (c • A)) ≤ |c|⁻¹ * matrixLinftyNorm (c • A) := by
        rw [matrixLinftyNorm_le_iff]
        intro i
        calc
          ∑ j : S, |c⁻¹ * (c • A) i j| = |c|⁻¹ * ∑ j : S, |(c • A) i j| := by
            simp_rw [abs_mul, abs_inv, ← Finset.mul_sum]
          _ ≤ |c|⁻¹ * matrixLinftyNorm (c • A) :=
            mul_le_mul_of_nonneg_left (sum_abs_le_matrixLinftyNorm (c • A) i) (by positivity)
      rw [smul_smul, inv_mul_cancel₀ hc, one_smul] at hsub
      calc
        |c| * matrixLinftyNorm A ≤ |c| * (|c|⁻¹ * matrixLinftyNorm (c • A)) :=
          mul_le_mul_of_nonneg_left hsub hcabs.le
        _ = matrixLinftyNorm (c • A) := by field_simp [hcabs.ne']
    exact le_antisymm hle1 hle2

/-- Negation invariance `matrixLinftyNorm (-A) = matrixLinftyNorm A`. -/
@[simp]
theorem matrixLinftyNorm_neg (A : Matrix S S ℝ) :
    matrixLinftyNorm (-A) = matrixLinftyNorm A := by
  have hsm : -A = (-1 : ℝ) • A := by ext i j; simp
  rw [hsm, matrixLinftyNorm_smul, abs_neg, abs_one, one_mul]

/-- Symmetry of difference `matrixLinftyNorm (A - B) = matrixLinftyNorm (B - A)`. -/
theorem matrixLinftyNorm_sub_comm (A B : Matrix S S ℝ) :
    matrixLinftyNorm (A - B) = matrixLinftyNorm (B - A) := by
  rw [← matrixLinftyNorm_neg (A - B), neg_sub]

/-- Vector bound `|(A *ᵥ x) i| ≤ matrixLinftyNorm A * max_j |x j|`. -/
theorem abs_mulVec_le_matrixLinftyNorm (A : Matrix S S ℝ) (x : S → ℝ) (i : S) :
    |(A *ᵥ x) i| ≤
      matrixLinftyNorm A * Finset.univ.sup' Finset.univ_nonempty (fun j ↦ |x j|) := by
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun j ↦ |x j|)
  calc
    |(A *ᵥ x) i| = |∑ j : S, A i j * x j| := rfl
    _ ≤ ∑ j : S, |A i j * x j| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : S, |A i j| * |x j| := by simp_rw [abs_mul]
    _ ≤ ∑ j : S, |A i j| * M :=
      Finset.sum_le_sum fun j _ ↦
        mul_le_mul_of_nonneg_left (Finset.le_sup' (fun k ↦ |x k|) (Finset.mem_univ j))
          (abs_nonneg _)
    _ = (∑ j : S, |A i j|) * M := by rw [← Finset.sum_mul]
    _ ≤ matrixLinftyNorm A * M :=
      mul_le_mul_of_nonneg_right (sum_abs_le_matrixLinftyNorm A i)
        (le_trans (abs_nonneg _)
          (Finset.le_sup' (fun k ↦ |x k|) (Finset.mem_univ (Classical.arbitrary S))))

/-- For any row-stochastic matrix `P`, `matrixLinftyNorm P = 1`. -/
theorem matrixLinftyNorm_stochastic {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) :
    matrixLinftyNorm P = 1 := by
  have heq : ∀ i : S, ∑ j : S, |P i j| = 1 := fun i ↦ by
    calc
      ∑ j : S, |P i j| = ∑ j : S, P i j :=
        Finset.sum_congr rfl fun j _ ↦ abs_of_nonneg (hP.nonneg i j)
      _ = 1 := hP.row_sum i
  obtain ⟨i₀⟩ := ‹Nonempty S›
  exact le_antisymm (matrixLinftyNorm_le_iff.mpr fun i ↦ (heq i).le)
    ((heq i₀).ge.trans (sum_abs_le_matrixLinftyNorm P i₀))

/-- For row-stochastic `P` and `0 ≤ γ`, `matrixLinftyNorm (bellmanOp P γ) ≤ 1 + γ`. -/
theorem matrixLinftyNorm_bellmanOp_le [DecidableEq S] {P : Matrix S S ℝ}
    (hP : IsStochasticMatrix P) {γ : ℝ} (hγ₀ : 0 ≤ γ) :
    matrixLinftyNorm (bellmanOp P γ) ≤ 1 + γ := by
  rw [matrixLinftyNorm_le_iff]
  intro i
  calc
    ∑ j : S, |bellmanOp P γ i j|
        = ∑ j : S, |(if i = j then (1 : ℝ) else 0) + (-γ) * P i j| := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [bellmanOp_apply]; ring_nf
    _ ≤ ∑ j : S, (|(if i = j then (1 : ℝ) else 0)| + |(-γ) * P i j|) :=
      Finset.sum_le_sum fun j _ ↦ abs_add_le _ _
    _ = (∑ j : S, if i = j then (1 : ℝ) else 0) + ∑ j : S, γ * P i j := by
      rw [Finset.sum_add_distrib]
      congr 1
      · refine Finset.sum_congr rfl fun j _ ↦ ?_; split_ifs <;> simp
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [abs_mul, abs_neg, abs_of_nonneg hγ₀, abs_of_nonneg (hP.nonneg i j)]
    _ = 1 + γ := by simp [← Finset.mul_sum, hP.row_sum i]

/-- For row-stochastic `P` and `0 ≤ γ < 1`, `matrixLinftyNorm (bellmanOp P γ)⁻¹ = (1 - γ)⁻¹`. -/
theorem matrixLinftyNorm_bellmanOp_inv [DecidableEq S] {P : Matrix S S ℝ}
    (hP : IsStochasticMatrix P) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    matrixLinftyNorm (bellmanOp P γ)⁻¹ = (1 - γ)⁻¹ := by
  have heq : ∀ i : S, ∑ j : S, |(bellmanOp P γ)⁻¹ i j| = (1 - γ)⁻¹ := fun i ↦ by
    calc
      ∑ j : S, |(bellmanOp P γ)⁻¹ i j| = ∑ j : S, (bellmanOp P γ)⁻¹ i j :=
        Finset.sum_congr rfl fun j _ ↦ abs_of_nonneg (bellmanOp_inv_nonneg hP hγ₀ hγ₁ i j)
      _ = (1 - γ)⁻¹ := sum_bellmanOp_inv_row hP hγ₀ hγ₁ i
  obtain ⟨i₀⟩ := ‹Nonempty S›
  exact le_antisymm (matrixLinftyNorm_le_iff.mpr fun i ↦ (heq i).le)
    ((heq i₀).ge.trans (sum_abs_le_matrixLinftyNorm (bellmanOp P γ)⁻¹ i₀))

end MatrixLinftyNorm

section SpectralRadiusBound

variable {S : Type*} [Fintype S]

/-- Real-valued spectral radius `ρ(Y)` as `(spectralRadius ℂ (Y.map Complex.ofReal)).toReal`. -/
noncomputable def matrixSpectralRadius (Y : Matrix S S ℝ) : ℝ :=
  (spectralRadius ℂ (Y.map Complex.ofReal)).toReal

/-- Definitional formula for `matrixSpectralRadius`. -/
lemma matrixSpectralRadius_def (Y : Matrix S S ℝ) :
    matrixSpectralRadius Y = (spectralRadius ℂ (Y.map Complex.ofReal)).toReal := (rfl)

/-- `matrixSpectralRadius` is nonnegative. -/
theorem matrixSpectralRadius_nonneg (Y : Matrix S S ℝ) : 0 ≤ matrixSpectralRadius Y :=
  ENNReal.toReal_nonneg

/-- Every complex eigenvalue of `Y.map Complex.ofReal` has modulus at most `matrixLinftyNorm Y`. -/
theorem norm_mem_spectrum_le_matrixLinftyNorm [DecidableEq S] [Nonempty S] (Y : Matrix S S ℝ)
    {z : ℂ} (hz : z ∈ spectrum ℂ (Y.map Complex.ofReal)) :
    ‖z‖ ≤ matrixLinftyNorm Y := by
  have hnot : ¬ IsUnit (z • (1 : Matrix S S ℂ) - Y.map Complex.ofReal) := by
    rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one] at hz
    exact hz
  have hdet0 : (z • (1 : Matrix S S ℂ) - Y.map Complex.ofReal).det = 0 := by
    by_contra hne
    exact hnot ((Matrix.isUnit_iff_isUnit_det _).mpr (Ne.isUnit hne))
  obtain ⟨x, hx_ne, hxeq⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
  have hmul : (Y.map Complex.ofReal) *ᵥ x = z • x := by
    ext i
    have hi := congr_fun hxeq i
    simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
    exact (sub_eq_zero.mp hi).symm
  have hx_ex : ∃ i : S, x i ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hx_ne (funext hall)
  obtain ⟨i₀, _, hi₀⟩ :=
    Finset.exists_max_image Finset.univ (fun j ↦ ‖x j‖) Finset.univ_nonempty
  have hpos : 0 < ‖x i₀‖ := by
    obtain ⟨i₁, hi₁⟩ := hx_ex
    exact lt_of_lt_of_le (norm_pos_iff.mpr hi₁) (hi₀ i₁ (Finset.mem_univ i₁))
  have hrow := congr_fun hmul i₀
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul] at hrow
  have hbound : ‖z‖ * ‖x i₀‖ ≤ matrixLinftyNorm Y * ‖x i₀‖ := by
    calc
      ‖z‖ * ‖x i₀‖ = ‖z * x i₀‖ := (norm_mul z (x i₀)).symm
      _ = ‖∑ j : S, (Y i₀ j : ℂ) * x j‖ := by rw [← hrow]
      _ ≤ ∑ j : S, ‖(Y i₀ j : ℂ) * x j‖ := norm_sum_le _ _
      _ = ∑ j : S, |Y i₀ j| * ‖x j‖ := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ ∑ j : S, |Y i₀ j| * ‖x i₀‖ :=
        Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_left (hi₀ j (Finset.mem_univ j)) (abs_nonneg _)
      _ = (∑ j : S, |Y i₀ j|) * ‖x i₀‖ := by rw [← Finset.sum_mul]
      _ ≤ matrixLinftyNorm Y * ‖x i₀‖ :=
        mul_le_mul_of_nonneg_right (sum_abs_le_matrixLinftyNorm Y i₀) hpos.le
  exact le_of_mul_le_mul_right hbound hpos

/-- Spectral radius bound `ρ(Y) ≤ ‖Y‖_∞` for any real square matrix on a nonempty finite type. -/
theorem matrixSpectralRadius_le_matrixLinftyNorm [Nonempty S] (Y : Matrix S S ℝ) :
    matrixSpectralRadius Y ≤ matrixLinftyNorm Y := by
  classical
  rw [matrixSpectralRadius_def, spectralRadius_eq_of_unital]
  set r : ℝ≥0 := ⟨matrixLinftyNorm Y, matrixLinftyNorm_nonneg Y⟩
  have hle : (⨆ k ∈ spectrum ℂ (Y.map Complex.ofReal), (‖k‖₊ : ℝ≥0∞)) ≤ (r : ℝ≥0∞) := by
    refine iSup₂_le fun k hk ↦ ?_
    exact_mod_cast norm_mem_spectrum_le_matrixLinftyNorm Y hk
  calc
    (⨆ k ∈ spectrum ℂ (Y.map Complex.ofReal), (‖k‖₊ : ℝ≥0∞)).toReal
        ≤ (r : ℝ≥0∞).toReal := ENNReal.toReal_mono ENNReal.coe_ne_top hle
    _ = matrixLinftyNorm Y := rfl

end SpectralRadiusBound

/-! ### 3. Weighted Residual Norm, Perturbation Matrices, and Estimators -/

section WeightedResiduals

variable {S : Type*} [Fintype S]

/-- Weighted residual squared norm `‖x‖_M^2 = (A *ᵥ x) ⬝ᵥ (M *ᵥ (A *ᵥ x))`. -/
def weightedResidualSq (A M : Matrix S S ℝ) (x : S → ℝ) : ℝ :=
  (A *ᵥ x) ⬝ᵥ (M *ᵥ (A *ᵥ x))

/-- Definitional formula for `weightedResidualSq`. -/
lemma weightedResidualSq_def (A M : Matrix S S ℝ) (x : S → ℝ) :
    weightedResidualSq A M x = (A *ᵥ x) ⬝ᵥ (M *ᵥ (A *ᵥ x)) := (rfl)

/-- Nonnegativity of `weightedResidualSq` when `M` is positive semidefinite. -/
theorem weightedResidualSq_nonneg (A : Matrix S S ℝ) {M : Matrix S S ℝ} (hM : M.PosSemidef)
    (x : S → ℝ) : 0 ≤ weightedResidualSq A M x := by
  simpa [weightedResidualSq_def] using hM.dotProduct_mulVec_nonneg (A *ᵥ x)

/-- Positivity of `weightedResidualSq` when `M` is positive definite, `A` is a unit, and `x ≠ 0`. -/
theorem weightedResidualSq_pos [DecidableEq S] {A M : Matrix S S ℝ} (hA : IsUnit A)
    (hM : M.PosDef) {x : S → ℝ} (hx : x ≠ 0) : 0 < weightedResidualSq A M x := by
  have hAx : A *ᵥ x ≠ 0 := by
    intro h0
    apply hx
    have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
    calc
      x = A⁻¹ *ᵥ (A *ᵥ x) := by rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet,
        Matrix.one_mulVec]
      _ = 0 := by rw [h0, Matrix.mulVec_zero]
  simpa [weightedResidualSq_def] using hM.dotProduct_mulVec_pos hAx

/-- Special case `M = I`: `weightedResidualSq A 1 x = ∑ i, (A *ᵥ x) i ^ 2`. -/
@[simp]
theorem weightedResidualSq_one [DecidableEq S] (A : Matrix S S ℝ) (x : S → ℝ) :
    weightedResidualSq A 1 x = ∑ i : S, (A *ᵥ x) i ^ 2 := by
  simp [weightedResidualSq_def, dotProduct, sq]

/-- Special case `M = A⁻ᵀ * A⁻¹`: `weightedResidualSq A ((A⁻¹)ᵀ * A⁻¹) x = ∑ i, x i ^ 2`. -/
theorem weightedResidualSq_l2 [DecidableEq S] {A : Matrix S S ℝ} (hA : IsUnit A) (x : S → ℝ) :
    weightedResidualSq A ((A⁻¹)ᵀ * A⁻¹) x = ∑ i : S, x i ^ 2 := by
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
  have h1 : A⁻¹ *ᵥ (A *ᵥ x) = x := by
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
  rw [weightedResidualSq_def, ← Matrix.mulVec_mulVec, h1, Matrix.dotProduct_mulVec,
    Matrix.vecMul_transpose, h1]
  simp [dotProduct, sq]

/-- `((A⁻¹)ᵀ * A⁻¹)` is positive definite whenever `A` is a unit. -/
theorem posDef_inv_transpose_mul_inv [DecidableEq S] {A : Matrix S S ℝ} (hA : IsUnit A) :
    ((A⁻¹)ᵀ * A⁻¹).PosDef := by
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
  have hsymm : ((A⁻¹)ᵀ * A⁻¹).IsSymm := by
    ext i j; simp [Matrix.mul_apply, mul_comm]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr hsymm) fun x hx ↦ ?_
  have hAx : A⁻¹ *ᵥ x ≠ 0 := by
    intro h0
    apply hx
    calc
      x = A *ᵥ (A⁻¹ *ᵥ x) := by rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet,
        Matrix.one_mulVec]
      _ = 0 := by rw [h0, Matrix.mulVec_zero]
  have hdp : star x ⬝ᵥ (((A⁻¹)ᵀ * A⁻¹) *ᵥ x) = ∑ i : S, (A⁻¹ *ᵥ x) i ^ 2 := by
    rw [star_trivial, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    simp [dotProduct, sq]
  rw [hdp]
  have hne : ∃ i : S, (A⁻¹ *ᵥ x) i ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hAx (funext hall)
  obtain ⟨i₀, hi₀⟩ := hne
  exact lt_of_lt_of_le (sq_pos_iff.mpr hi₀)
    (Finset.single_le_sum (fun j _ ↦ sq_nonneg ((A⁻¹ *ᵥ x) j)) (Finset.mem_univ i₀))

/-- Symmetry identity `u ⬝ᵥ (M *ᵥ b) = b ⬝ᵥ (M *ᵥ u)` for symmetric `M`. -/
private lemma dotProduct_mulVec_comm {M : Matrix S S ℝ} (hM : M.IsSymm) (u b : S → ℝ) :
    u ⬝ᵥ (M *ᵥ b) = b ⬝ᵥ (M *ᵥ u) := by
  rw [dotProduct_comm u (M *ᵥ b), Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hM.eq]

end WeightedResiduals

section Perturbations

variable {S : Type*}

/-- Transition perturbation matrix `Zhat = γ • (Phat - P) = A - Ahat` (fixing the sign typo
`γ(P - Phat)` in eq. `(def of Z Y)` of the source so `(I - Yhat) = Ahat A⁻¹` holds). -/
def Zhat (P Phat : Matrix S S ℝ) (γ : ℝ) : Matrix S S ℝ :=
  γ • (Phat - P)

/-- Definitional formula for `Zhat`. -/
lemma Zhat_def (P Phat : Matrix S S ℝ) (γ : ℝ) :
    Zhat P Phat γ = γ • (Phat - P) := (rfl)

/-- Entrywise evaluation of `Zhat`. -/
@[simp, grind =]
lemma Zhat_apply (P Phat : Matrix S S ℝ) (γ : ℝ) (i j : S) :
    Zhat P Phat γ i j = γ * (Phat i j - P i j) := (rfl)

/-- `Zhat` equals `bellmanOp P γ - bellmanOp Phat γ`. -/
theorem Zhat_eq_bellmanOp_sub [DecidableEq S] (P Phat : Matrix S S ℝ) (γ : ℝ) :
    Zhat P Phat γ = bellmanOp P γ - bellmanOp Phat γ := by
  ext i j
  simp only [Zhat_apply, Matrix.sub_apply, bellmanOp_apply]
  split_ifs <;> ring

/-- Relative error matrix `Yhat = Zhat * (bellmanOp P γ)⁻¹`. -/
def Yhat [Fintype S] [DecidableEq S] (P Phat : Matrix S S ℝ) (γ : ℝ) : Matrix S S ℝ :=
  Zhat P Phat γ * (bellmanOp P γ)⁻¹

/-- Definitional formula for `Yhat`. -/
lemma Yhat_def [Fintype S] [DecidableEq S] (P Phat : Matrix S S ℝ) (γ : ℝ) :
    Yhat P Phat γ = Zhat P Phat γ * (bellmanOp P γ)⁻¹ := (rfl)

/-- Entrywise evaluation of `Yhat`. -/
@[simp, grind =]
lemma Yhat_apply [Fintype S] [DecidableEq S] (P Phat : Matrix S S ℝ) (γ : ℝ) (i j : S) :
    Yhat P Phat γ i j = ∑ k : S, Zhat P Phat γ i k * (bellmanOp P γ)⁻¹ k j := (rfl)

end Perturbations

section PerturbationIdentities

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Identity `1 - Yhat = bellmanOp Phat γ * (bellmanOp P γ)⁻¹`. -/
theorem one_sub_Yhat_eq {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) (Phat : Matrix S S ℝ)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    (1 : Matrix S S ℝ) - Yhat P Phat γ = bellmanOp Phat γ * (bellmanOp P γ)⁻¹ := by
  rw [Yhat_def, Zhat_eq_bellmanOp_sub, Matrix.sub_mul,
    bellmanOp_mul_inv hP hγ₀ hγ₁, sub_sub_cancel]

/-- For stochastic `P` and `Phat` and `0 ≤ γ < 1`, `1 - Yhat P Phat γ` is a unit. -/
theorem isUnit_one_sub_Yhat {P Phat : Matrix S S ℝ} (hP : IsStochasticMatrix P)
    (hPhat : IsStochasticMatrix Phat) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    IsUnit ((1 : Matrix S S ℝ) - Yhat P Phat γ) := by
  rw [one_sub_Yhat_eq hP Phat hγ₀ hγ₁]
  have hinv : IsUnit (bellmanOp P γ)⁻¹ := by
    rw [Matrix.isUnit_iff_isUnit_det]
    have hdet := (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_bellmanOp hP hγ₀ hγ₁)
    rw [Matrix.det_nonsing_inv]
    exact hdet.ringInverse
  exact (isUnit_bellmanOp hPhat hγ₀ hγ₁).mul hinv

/-- Exact inverse formula `(1 - Yhat)⁻¹ = bellmanOp P γ * (bellmanOp Phat γ)⁻¹`. -/
theorem one_sub_Yhat_inv_eq {P Phat : Matrix S S ℝ} (hP : IsStochasticMatrix P)
    (hPhat : IsStochasticMatrix Phat) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    ((1 : Matrix S S ℝ) - Yhat P Phat γ)⁻¹ = bellmanOp P γ * (bellmanOp Phat γ)⁻¹ := by
  apply Matrix.inv_eq_right_inv
  rw [one_sub_Yhat_eq hP Phat hγ₀ hγ₁, Matrix.mul_assoc,
    ← Matrix.mul_assoc (bellmanOp P γ)⁻¹ (bellmanOp P γ), bellmanOp_inv_mul hP hγ₀ hγ₁,
    Matrix.one_mul, bellmanOp_mul_inv hPhat hγ₀ hγ₁]

/-- Exact algebraic relation `A *ᵥ vhat = (1 - Yhat)⁻¹ *ᵥ bhat`. -/
theorem bellmanOp_mulVec_naiveSol_eq {P Phat : Matrix S S ℝ} (hP : IsStochasticMatrix P)
    (hPhat : IsStochasticMatrix Phat) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (bhat : S → ℝ) :
    bellmanOp P γ *ᵥ ((bellmanOp Phat γ)⁻¹ *ᵥ bhat) =
      ((1 : Matrix S S ℝ) - Yhat P Phat γ)⁻¹ *ᵥ bhat := by
  rw [one_sub_Yhat_inv_eq hP hPhat hγ₀ hγ₁, Matrix.mulVec_mulVec]

/-- Operator-norm bound `‖Yhat‖_∞ ≤ (γ / (1 - γ)) * ‖P - Phat‖_∞`. -/
theorem matrixLinftyNorm_Yhat_le [Nonempty S] {P : Matrix S S ℝ} (hP : IsStochasticMatrix P)
    (Phat : Matrix S S ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    matrixLinftyNorm (Yhat P Phat γ) ≤ (γ / (1 - γ)) * matrixLinftyNorm (P - Phat) := by
  calc
    matrixLinftyNorm (Yhat P Phat γ)
        ≤ matrixLinftyNorm (Zhat P Phat γ) * matrixLinftyNorm (bellmanOp P γ)⁻¹ :=
          matrixLinftyNorm_mul_le _ _
    _ = (γ * matrixLinftyNorm (Phat - P)) * (1 - γ)⁻¹ := by
          rw [Zhat_def, matrixLinftyNorm_smul, abs_of_nonneg hγ₀,
            matrixLinftyNorm_bellmanOp_inv hP hγ₀ hγ₁]
    _ = (γ / (1 - γ)) * matrixLinftyNorm (P - Phat) := by
          rw [matrixLinftyNorm_sub_comm Phat P]; ring

/-- Uniform bound `‖Yhat‖_∞ ≤ 2 * γ / (1 - γ)` for stochastic `P`, `Phat`. -/
theorem matrixLinftyNorm_Yhat_le_two [Nonempty S] {P Phat : Matrix S S ℝ}
    (hP : IsStochasticMatrix P) (hPhat : IsStochasticMatrix Phat) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    matrixLinftyNorm (Yhat P Phat γ) ≤ 2 * γ / (1 - γ) := by
  have hsub : matrixLinftyNorm (P - Phat) ≤ 2 := by
    calc
      matrixLinftyNorm (P - Phat) = matrixLinftyNorm (P + (-Phat)) := by rw [sub_eq_add_neg]
      _ ≤ matrixLinftyNorm P + matrixLinftyNorm (-Phat) := matrixLinftyNorm_add_le _ _
      _ = 1 + 1 := by
          rw [matrixLinftyNorm_neg, matrixLinftyNorm_stochastic hP,
            matrixLinftyNorm_stochastic hPhat]
      _ = 2 := by norm_num
  calc
    matrixLinftyNorm (Yhat P Phat γ)
        ≤ (γ / (1 - γ)) * matrixLinftyNorm (P - Phat) :=
          matrixLinftyNorm_Yhat_le hP Phat hγ₀ hγ₁
    _ ≤ (γ / (1 - γ)) * 2 :=
          mul_le_mul_of_nonneg_left hsub (div_nonneg hγ₀ (sub_nonneg.mpr hγ₁.le))
    _ = 2 * γ / (1 - γ) := by ring

/-- Uniform bound `‖(1 - Yhat)⁻¹‖_∞ ≤ (1 + γ) / (1 - γ)` for stochastic `P`, `Phat`. -/
theorem matrixLinftyNorm_one_sub_Yhat_inv_le [Nonempty S] {P Phat : Matrix S S ℝ}
    (hP : IsStochasticMatrix P) (hPhat : IsStochasticMatrix Phat) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    matrixLinftyNorm ((1 : Matrix S S ℝ) - Yhat P Phat γ)⁻¹ ≤ (1 + γ) / (1 - γ) := by
  rw [one_sub_Yhat_inv_eq hP hPhat hγ₀ hγ₁]
  calc
    matrixLinftyNorm (bellmanOp P γ * (bellmanOp Phat γ)⁻¹)
        ≤ matrixLinftyNorm (bellmanOp P γ) * matrixLinftyNorm (bellmanOp Phat γ)⁻¹ :=
          matrixLinftyNorm_mul_le _ _
    _ ≤ (1 + γ) * (1 - γ)⁻¹ := by
          rw [matrixLinftyNorm_bellmanOp_inv hPhat hγ₀ hγ₁]
          exact mul_le_mul_of_nonneg_right (matrixLinftyNorm_bellmanOp_le hP hγ₀)
            (inv_nonneg.mpr (sub_nonneg.mpr hγ₁.le))
    _ = (1 + γ) / (1 - γ) := by ring

end PerturbationIdentities

section ObjectivesAndOptimality

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Mean squared error `MSE(ε) = E[‖v - ε * vhat‖_M^2]`. -/
noncomputable def empMSE {Ω : Type*} [MeasurableSpace Ω] (P : Matrix S S ℝ) (b : S → ℝ) (γ : ℝ)
    (M : Matrix S S ℝ) (Phat : Ω → Matrix S S ℝ) (bhat : Ω → S → ℝ) (μ : Measure Ω)
    (ε : ℝ) : ℝ :=
  ∫ ω, weightedResidualSq (bellmanOp P γ) M
    ((bellmanOp P γ)⁻¹ *ᵥ b - ε • ((bellmanOp (Phat ω) γ)⁻¹ *ᵥ bhat ω)) ∂μ

/-- Definitional formula for `empMSE`. -/
lemma empMSE_def {Ω : Type*} [MeasurableSpace Ω] (P : Matrix S S ℝ) (b : S → ℝ) (γ : ℝ)
    (M : Matrix S S ℝ) (Phat : Ω → Matrix S S ℝ) (bhat : Ω → S → ℝ) (μ : Measure Ω)
    (ε : ℝ) :
    empMSE P b γ M Phat bhat μ ε = ∫ ω, weightedResidualSq (bellmanOp P γ) M
      ((bellmanOp P γ)⁻¹ *ᵥ b - ε • ((bellmanOp (Phat ω) γ)⁻¹ *ᵥ bhat ω)) ∂μ := (rfl)

/-- Optimal shifting factor `ε^* = E[bᵀ M A vhat] / E[vhatᵀ Aᵀ M A vhat]`. -/
noncomputable def epsOpt {Ω : Type*} [MeasurableSpace Ω] (P : Matrix S S ℝ) (b : S → ℝ) (γ : ℝ)
    (M : Matrix S S ℝ) (Phat : Ω → Matrix S S ℝ) (bhat : Ω → S → ℝ) (μ : Measure Ω) : ℝ :=
  (∫ ω, b ⬝ᵥ (M *ᵥ (bellmanOp P γ *ᵥ ((bellmanOp (Phat ω) γ)⁻¹ *ᵥ bhat ω))) ∂μ) /
    (∫ ω, weightedResidualSq (bellmanOp P γ) M ((bellmanOp (Phat ω) γ)⁻¹ *ᵥ bhat ω) ∂μ)

/-- Definitional formula for `epsOpt`. -/
lemma epsOpt_def {Ω : Type*} [MeasurableSpace Ω] (P : Matrix S S ℝ) (b : S → ℝ) (γ : ℝ)
    (M : Matrix S S ℝ) (Phat : Ω → Matrix S S ℝ) (bhat : Ω → S → ℝ) (μ : Measure Ω) :
    epsOpt P b γ M Phat bhat μ =
      (∫ ω, b ⬝ᵥ (M *ᵥ (bellmanOp P γ *ᵥ ((bellmanOp (Phat ω) γ)⁻¹ *ᵥ bhat ω))) ∂μ) /
        (∫ ω, weightedResidualSq (bellmanOp P γ) M ((bellmanOp (Phat ω) γ)⁻¹ *ᵥ bhat ω) ∂μ) :=
  (rfl)

/-- Quadratic expansion of `empMSE` in `ε`. -/
theorem empMSE_eq_quadratic {Ω : Type*} [MeasurableSpace Ω] {P : Matrix S S ℝ}
    (hP : IsStochasticMatrix P) (b : S → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {M : Matrix S S ℝ} (hM : M.IsSymm) {Phat : Ω → Matrix S S ℝ} {bhat : Ω → S → ℝ}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (h1 : Integrable (fun ω ↦
      b ⬝ᵥ (M *ᵥ (bellmanOp P γ *ᵥ ((bellmanOp (Phat ω) γ)⁻¹ *ᵥ bhat ω)))) μ)
    (h2 : Integrable (fun ω ↦
      weightedResidualSq (bellmanOp P γ) M ((bellmanOp (Phat ω) γ)⁻¹ *ᵥ bhat ω)) μ)
    (ε : ℝ) :
    empMSE P b γ M Phat bhat μ ε =
      ε ^ 2 * (∫ ω, weightedResidualSq (bellmanOp P γ) M
        ((bellmanOp (Phat ω) γ)⁻¹ *ᵥ bhat ω) ∂μ) -
      2 * ε * (∫ ω, b ⬝ᵥ (M *ᵥ (bellmanOp P γ *ᵥ ((bellmanOp (Phat ω) γ)⁻¹ *ᵥ bhat ω))) ∂μ) +
      b ⬝ᵥ (M *ᵥ b) := by
  have hdet : IsUnit (bellmanOp P γ).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_bellmanOp hP hγ₀ hγ₁)
  have hAb : bellmanOp P γ *ᵥ ((bellmanOp P γ)⁻¹ *ᵥ b) = b := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  have hpt : ∀ ω, weightedResidualSq (bellmanOp P γ) M
      ((bellmanOp P γ)⁻¹ *ᵥ b - ε • ((bellmanOp (Phat ω) γ)⁻¹ *ᵥ bhat ω)) =
      ε ^ 2 * weightedResidualSq (bellmanOp P γ) M ((bellmanOp (Phat ω) γ)⁻¹ *ᵥ bhat ω) -
      2 * ε * (b ⬝ᵥ (M *ᵥ (bellmanOp P γ *ᵥ ((bellmanOp (Phat ω) γ)⁻¹ *ᵥ bhat ω)))) +
      b ⬝ᵥ (M *ᵥ b) := fun ω ↦ by
    set u := bellmanOp P γ *ᵥ ((bellmanOp (Phat ω) γ)⁻¹ *ᵥ bhat ω)
    have hlin : bellmanOp P γ *ᵥ ((bellmanOp P γ)⁻¹ *ᵥ b -
        ε • ((bellmanOp (Phat ω) γ)⁻¹ *ᵥ bhat ω)) = b - ε • u := by
      rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hAb]
    have hsym : u ⬝ᵥ (M *ᵥ b) = b ⬝ᵥ (M *ᵥ u) := dotProduct_mulVec_comm hM u b
    simp only [weightedResidualSq_def, hlin, sub_dotProduct, smul_dotProduct, Matrix.mulVec_sub,
      Matrix.mulVec_smul, dotProduct_sub, dotProduct_smul, smul_eq_mul]
    rw [hsym]
    ring
  simp_rw [empMSE_def, hpt]
  let f2 : Ω → ℝ := fun ω ↦ ε ^ 2 *
    weightedResidualSq (bellmanOp P γ) M ((bellmanOp (Phat ω) γ)⁻¹ *ᵥ bhat ω)
  let f1 : Ω → ℝ := fun ω ↦ 2 * ε *
    (b ⬝ᵥ (M *ᵥ (bellmanOp P γ *ᵥ ((bellmanOp (Phat ω) γ)⁻¹ *ᵥ bhat ω))))
  have hf2 : Integrable f2 μ := h2.const_mul (ε ^ 2)
  have hf1 : Integrable f1 μ := h1.const_mul (2 * ε)
  have hadd := integral_add (hf2.sub hf1) (integrable_const (b ⬝ᵥ (M *ᵥ b)))
  simp only [Pi.sub_apply] at hadd
  rw [hadd, integral_sub hf2 hf1, integral_const]
  simp only [f2, f1, integral_const_mul, smul_eq_mul, probReal_univ, one_mul]

/-- `epsOpt` is the global minimizer of `empMSE` when the quadratic denominator is positive. -/
theorem isMinOn_empMSE_epsOpt {Ω : Type*} [MeasurableSpace Ω] {P : Matrix S S ℝ}
    (hP : IsStochasticMatrix P) (b : S → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {M : Matrix S S ℝ} (hM : M.IsSymm) {Phat : Ω → Matrix S S ℝ} {bhat : Ω → S → ℝ}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (h1 : Integrable (fun ω ↦
      b ⬝ᵥ (M *ᵥ (bellmanOp P γ *ᵥ ((bellmanOp (Phat ω) γ)⁻¹ *ᵥ bhat ω)))) μ)
    (h2 : Integrable (fun ω ↦
      weightedResidualSq (bellmanOp P γ) M ((bellmanOp (Phat ω) γ)⁻¹ *ᵥ bhat ω)) μ)
    (hpos : 0 < ∫ ω, weightedResidualSq (bellmanOp P γ) M
      ((bellmanOp (Phat ω) γ)⁻¹ *ᵥ bhat ω) ∂μ) :
    IsMinOn (empMSE P b γ M Phat bhat μ) Set.univ (epsOpt P b γ M Phat bhat μ) := by
  intro ε _
  change empMSE P b γ M Phat bhat μ (epsOpt P b γ M Phat bhat μ) ≤ empMSE P b γ M Phat bhat μ ε
  rw [empMSE_eq_quadratic hP b hγ₀ hγ₁ hM h1 h2 (epsOpt P b γ M Phat bhat μ),
    empMSE_eq_quadratic hP b hγ₀ hγ₁ hM h1 h2 ε]
  set c2 := ∫ ω, weightedResidualSq (bellmanOp P γ) M
    ((bellmanOp (Phat ω) γ)⁻¹ *ᵥ bhat ω) ∂μ
  set c1 := ∫ ω, b ⬝ᵥ (M *ᵥ (bellmanOp P γ *ᵥ ((bellmanOp (Phat ω) γ)⁻¹ *ᵥ bhat ω))) ∂μ
  have hdiff : (ε ^ 2 * c2 - 2 * ε * c1 + b ⬝ᵥ (M *ᵥ b)) -
      ((c1 / c2) ^ 2 * c2 - 2 * (c1 / c2) * c1 + b ⬝ᵥ (M *ᵥ b)) =
      c2 * (ε - c1 / c2) ^ 2 := by
    field_simp [hpos.ne']; ring
  have hnn : 0 ≤ c2 * (ε - c1 / c2) ^ 2 := mul_nonneg hpos.le (sq_nonneg _)
  rw [epsOpt_def]
  linarith

end ObjectivesAndOptimality

section CovarianceAndClosedForm

variable {S : Type*}

/-- Maps the `i`-th row of a row-stochastic matrix `P` into `Convexity.StdSimplex NNReal S`. -/
def rowSimplex [Fintype S] (P : Matrix S S ℝ) (hP : IsStochasticMatrix P) (i : S) :
    Convexity.StdSimplex NNReal S where
  weights := Finsupp.equivFunOnFinite.symm fun j ↦ ⟨P i j, hP.nonneg i j⟩
  nonneg := fun j ↦ by simp
  total := by
    classical
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
    apply NNReal.coe_injective
    push_cast
    exact hP.row_sum i

@[simp]
theorem coe_rowSimplex_weights [Fintype S] (P : Matrix S S ℝ) (hP : IsStochasticMatrix P)
    (i j : S) :
    ((rowSimplex P hP i).weights j : ℝ) = P i j := by
  unfold rowSimplex
  rfl

/-- Multinomial row covariance matrix `B_i = n⁻¹ • (diag(p) - p pᵀ)`. -/
def multinomialRowCov [DecidableEq S] (p : S → ℝ) (n : ℕ) : Matrix S S ℝ :=
  (n : ℝ)⁻¹ • (Matrix.diagonal p - Matrix.vecMulVec p p)

/-- Definitional formula for `multinomialRowCov`. -/
lemma multinomialRowCov_def [DecidableEq S] (p : S → ℝ) (n : ℕ) :
    multinomialRowCov p n = (n : ℝ)⁻¹ • (Matrix.diagonal p - Matrix.vecMulVec p p) := (rfl)

/-- Entrywise evaluation of `multinomialRowCov`. -/
@[simp, grind =]
lemma multinomialRowCov_apply [DecidableEq S] (p : S → ℝ) (n : ℕ) (j k : S) :
    multinomialRowCov p n j k = (n : ℝ)⁻¹ * ((if j = k then p j else 0) - p j * p k) := by
  simp [multinomialRowCov, Matrix.diagonal_apply, Matrix.vecMulVec_apply]

/-- `multinomialRowCov p n` is symmetric. -/
theorem isSymm_multinomialRowCov [DecidableEq S] (p : S → ℝ) (n : ℕ) :
    (multinomialRowCov p n).IsSymm := by
  ext j k
  simp only [Matrix.transpose_apply, multinomialRowCov_apply]
  by_cases hjk : k = j
  · simp [hjk]
  · simp [hjk, Ne.symm hjk, mul_comm]

/-- Quadratic form of `multinomialRowCov p n` equals
`n⁻¹ * (∑ j, p j * x j ^ 2 - (∑ j, p j * x j) ^ 2)`. -/
theorem dotProduct_multinomialRowCov_mulVec [Fintype S] [DecidableEq S] (p : S → ℝ) (n : ℕ)
    (x : S → ℝ) :
    x ⬝ᵥ (multinomialRowCov p n *ᵥ x) =
      (n : ℝ)⁻¹ * (∑ j : S, p j * x j ^ 2 - (∑ j : S, p j * x j) ^ 2) := by
  have h1 : x ⬝ᵥ (Matrix.diagonal p *ᵥ x) = ∑ j : S, p j * x j ^ 2 := by
    simp only [dotProduct, Matrix.mulVec_diagonal]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have h2 : x ⬝ᵥ (Matrix.vecMulVec p p *ᵥ x) = (∑ j : S, p j * x j) ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply]
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [multinomialRowCov_def, Matrix.smul_mulVec, Matrix.sub_mulVec, dotProduct_smul,
    dotProduct_sub, smul_eq_mul, h1, h2]

/-- `multinomialRowCov p n` is positive semidefinite whenever `p ≥ 0` and `∑ j, p j = 1`. -/
theorem posSemidef_multinomialRowCov [Fintype S] [DecidableEq S] {p : S → ℝ}
    (hp0 : ∀ j, 0 ≤ p j) (hp1 : ∑ j : S, p j = 1) (n : ℕ) :
    (multinomialRowCov p n).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_multinomialRowCov p n)) fun x ↦ ?_
  rw [star_trivial, dotProduct_multinomialRowCov_mulVec]
  refine mul_nonneg (by positivity) ?_
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun j ↦ Real.sqrt (p j)) (fun j ↦ Real.sqrt (p j) * x j)
  have hlhs : ∑ j : S, Real.sqrt (p j) * (Real.sqrt (p j) * x j) = ∑ j : S, p j * x j :=
    Finset.sum_congr rfl fun j _ ↦ by rw [← mul_assoc, Real.mul_self_sqrt (hp0 j)]
  have hrhs1 : ∑ j : S, Real.sqrt (p j) ^ 2 = 1 := by
    rw [← hp1]; exact Finset.sum_congr rfl fun j _ ↦ Real.sq_sqrt (hp0 j)
  have hrhs2 : ∑ j : S, (Real.sqrt (p j) * x j) ^ 2 = ∑ j : S, p j * x j ^ 2 :=
    Finset.sum_congr rfl fun j _ ↦ by rw [mul_pow, Real.sq_sqrt (hp0 j)]
  rw [hlhs, hrhs1, hrhs2, one_mul] at hcs
  linarith

/-- State indicator diagonal matrix `diag(e_i)`. -/
def stateDiag [DecidableEq S] (i : S) : Matrix S S ℝ :=
  Matrix.diagonal (Pi.single i (1 : ℝ))

/-- Definitional formula for `stateDiag`. -/
lemma stateDiag_def [DecidableEq S] (i : S) :
    stateDiag i = Matrix.diagonal (Pi.single i (1 : ℝ)) := (rfl)

/-- Entrywise evaluation of `stateDiag`. -/
@[simp, grind =]
lemma stateDiag_apply [DecidableEq S] (i j k : S) :
    stateDiag i j k = if j = k ∧ j = i then 1 else 0 := by
  by_cases hjk : j = k <;> by_cases hji : j = i <;>
    simp [stateDiag, Matrix.diagonal_apply, hjk, hji, Pi.single_apply]

variable [Fintype S] [DecidableEq S]

/-- General matrix `G = γ² A⁻ᵀ (∑ i, M_{ii} C_i) A⁻¹` given row covariance matrices `C`. -/
def GMatOfCov (P : Matrix S S ℝ) (γ : ℝ) (M : Matrix S S ℝ) (C : S → Matrix S S ℝ) :
    Matrix S S ℝ :=
  γ ^ 2 • (((bellmanOp P γ)⁻¹)ᵀ * (∑ i : S, M i i • C i) * (bellmanOp P γ)⁻¹)

/-- Definitional formula for `GMatOfCov`. -/
lemma GMatOfCov_def (P : Matrix S S ℝ) (γ : ℝ) (M : Matrix S S ℝ) (C : S → Matrix S S ℝ) :
    GMatOfCov P γ M C =
      γ ^ 2 • (((bellmanOp P γ)⁻¹)ᵀ * (∑ i : S, M i i • C i) * (bellmanOp P γ)⁻¹) := (rfl)

/-- General matrix `H = γ² (∑ i, A⁻ᵀ C_i A⁻¹ diag(e_i)) M + γ² M (∑ i, diag(e_i) A⁻ᵀ C_i A⁻¹)`. -/
def HMatOfCov (P : Matrix S S ℝ) (γ : ℝ) (M : Matrix S S ℝ) (C : S → Matrix S S ℝ) :
    Matrix S S ℝ :=
  γ ^ 2 • ((∑ i : S, ((bellmanOp P γ)⁻¹)ᵀ * C i * (bellmanOp P γ)⁻¹ * stateDiag i) * M +
    M * (∑ i : S, stateDiag i * ((bellmanOp P γ)⁻¹)ᵀ * C i * (bellmanOp P γ)⁻¹))

/-- Definitional formula for `HMatOfCov`. -/
lemma HMatOfCov_def (P : Matrix S S ℝ) (γ : ℝ) (M : Matrix S S ℝ) (C : S → Matrix S S ℝ) :
    HMatOfCov P γ M C =
      γ ^ 2 • ((∑ i : S, ((bellmanOp P γ)⁻¹)ᵀ * C i * (bellmanOp P γ)⁻¹ * stateDiag i) * M +
        M * (∑ i : S, stateDiag i * ((bellmanOp P γ)⁻¹)ᵀ * C i * (bellmanOp P γ)⁻¹)) := (rfl)

/-- Multinomial `G` matrix with uniform row sample size `n`. -/
def GMat (P : Matrix S S ℝ) (γ : ℝ) (M : Matrix S S ℝ) (n : ℕ) : Matrix S S ℝ :=
  GMatOfCov P γ M (fun i ↦ multinomialRowCov (P i) n)

/-- Definitional formula for `GMat`. -/
lemma GMat_def (P : Matrix S S ℝ) (γ : ℝ) (M : Matrix S S ℝ) (n : ℕ) :
    GMat P γ M n = GMatOfCov P γ M (fun i ↦ multinomialRowCov (P i) n) := (rfl)

/-- Multinomial `H` matrix with uniform row sample size `n`. -/
def HMat (P : Matrix S S ℝ) (γ : ℝ) (M : Matrix S S ℝ) (n : ℕ) : Matrix S S ℝ :=
  HMatOfCov P γ M (fun i ↦ multinomialRowCov (P i) n)

/-- Definitional formula for `HMat`. -/
lemma HMat_def (P : Matrix S S ℝ) (γ : ℝ) (M : Matrix S S ℝ) (n : ℕ) :
    HMat P γ M n = HMatOfCov P γ M (fun i ↦ multinomialRowCov (P i) n) := (rfl)

/-- General second-order approximation `θ_cov(b, P)` for arbitrary row covariance matrices `C`. -/
def epsApproxWithCov (P : Matrix S S ℝ) (b : S → ℝ) (γ : ℝ) (M covB : Matrix S S ℝ)
    (C : S → Matrix S S ℝ) : ℝ :=
  (b ⬝ᵥ ((M + (1 / 2 : ℝ) • HMatOfCov P γ M C) *ᵥ b)) /
    (b ⬝ᵥ ((M + GMatOfCov P γ M C + HMatOfCov P γ M C) *ᵥ b) +
      (covB * (M + GMatOfCov P γ M C + HMatOfCov P γ M C)).trace)

/-- Definitional formula for `epsApproxWithCov`. -/
lemma epsApproxWithCov_def (P : Matrix S S ℝ) (b : S → ℝ) (γ : ℝ) (M covB : Matrix S S ℝ)
    (C : S → Matrix S S ℝ) :
    epsApproxWithCov P b γ M covB C =
      (b ⬝ᵥ ((M + (1 / 2 : ℝ) • HMatOfCov P γ M C) *ᵥ b)) /
        (b ⬝ᵥ ((M + GMatOfCov P γ M C + HMatOfCov P γ M C) *ᵥ b) +
          (covB * (M + GMatOfCov P γ M C + HMatOfCov P γ M C)).trace) := (rfl)

/-- Closed-form second-order approximation `ε^⋆ = θ(b, P)` for uniform sample size `n`. -/
def epsApprox (P : Matrix S S ℝ) (b : S → ℝ) (γ : ℝ) (M covB : Matrix S S ℝ) (n : ℕ) : ℝ :=
  epsApproxWithCov P b γ M covB (fun i ↦ multinomialRowCov (P i) n)

/-- Definitional formula for `epsApprox`. -/
lemma epsApprox_def (P : Matrix S S ℝ) (b : S → ℝ) (γ : ℝ) (M covB : Matrix S S ℝ) (n : ℕ) :
    epsApprox P b γ M covB n =
      (b ⬝ᵥ ((M + (1 / 2 : ℝ) • HMat P γ M n) *ᵥ b)) /
        (b ⬝ᵥ ((M + GMat P γ M n + HMat P γ M n) *ᵥ b) +
          (covB * (M + GMat P γ M n + HMat P γ M n)).trace) := (rfl)

/-- Algorithm 1 exactly as written in the paper (`doc_cms.tex` line 878, `arXiv:2110.12658v3`),
using `Bhat_i = n⁻¹ • (p_i p_iᵀ - diag(p_i))` (reversed sign relative to `multinomialRowCov`). -/
def algoPlugInRaw (Phat : Matrix S S ℝ) (bhat : S → ℝ) (γ : ℝ) (M covBEst : Matrix S S ℝ)
    (n : ℕ) : ℝ :=
  let Bhat : S → Matrix S S ℝ := fun i ↦ (n : ℝ)⁻¹ • (Matrix.vecMulVec (Phat i) (Phat i) -
    Matrix.diagonal (Phat i))
  let Chat : Matrix S S ℝ := γ ^ 2 • (((bellmanOp Phat γ)⁻¹)ᵀ *
    (∑ i : S, Bhat i * (bellmanOp Phat γ)⁻¹ * stateDiag i))
  let Dhat : Matrix S S ℝ := ∑ i : S, M i i • Bhat i
  let Ghat : Matrix S S ℝ := γ ^ 2 • (((bellmanOp Phat γ)⁻¹)ᵀ * Dhat * (bellmanOp Phat γ)⁻¹)
  let Hhat : Matrix S S ℝ := Chat * M + M * Chatᵀ
  (bhat ⬝ᵥ ((M + (1 / 2 : ℝ) • Hhat) *ᵥ bhat)) /
    (bhat ⬝ᵥ ((M + Ghat + Hhat) *ᵥ bhat) + (covBEst * (M + Ghat + Hhat)).trace)

/-- Definitional formula for `algoPlugInRaw`. -/
lemma algoPlugInRaw_def (Phat : Matrix S S ℝ) (bhat : S → ℝ) (γ : ℝ) (M covBEst : Matrix S S ℝ)
    (n : ℕ) :
    algoPlugInRaw Phat bhat γ M covBEst n =
      let Bhat : S → Matrix S S ℝ := fun i ↦ (n : ℝ)⁻¹ • (Matrix.vecMulVec (Phat i) (Phat i) -
        Matrix.diagonal (Phat i))
      let Chat : Matrix S S ℝ := γ ^ 2 • (((bellmanOp Phat γ)⁻¹)ᵀ *
        (∑ i : S, Bhat i * (bellmanOp Phat γ)⁻¹ * stateDiag i))
      let Dhat : Matrix S S ℝ := ∑ i : S, M i i • Bhat i
      let Ghat : Matrix S S ℝ := γ ^ 2 • (((bellmanOp Phat γ)⁻¹)ᵀ * Dhat * (bellmanOp Phat γ)⁻¹)
      let Hhat : Matrix S S ℝ := Chat * M + M * Chatᵀ
      (bhat ⬝ᵥ ((M + (1 / 2 : ℝ) • Hhat) *ᵥ bhat)) /
        (bhat ⬝ᵥ ((M + Ghat + Hhat) *ᵥ bhat) + (covBEst * (M + Ghat + Hhat)).trace) := (rfl)

/-- Corrected Algorithm 1 using `Bhat_i = n⁻¹ • (diag(p_i) - p_i p_iᵀ)`. -/
def algoPlugIn (Phat : Matrix S S ℝ) (bhat : S → ℝ) (γ : ℝ) (M covBEst : Matrix S S ℝ)
    (n : ℕ) : ℝ :=
  let Bhat : S → Matrix S S ℝ := fun i ↦ multinomialRowCov (Phat i) n
  let Chat : Matrix S S ℝ := γ ^ 2 • (((bellmanOp Phat γ)⁻¹)ᵀ *
    (∑ i : S, Bhat i * (bellmanOp Phat γ)⁻¹ * stateDiag i))
  let Dhat : Matrix S S ℝ := ∑ i : S, M i i • Bhat i
  let Ghat : Matrix S S ℝ := γ ^ 2 • (((bellmanOp Phat γ)⁻¹)ᵀ * Dhat * (bellmanOp Phat γ)⁻¹)
  let Hhat : Matrix S S ℝ := Chat * M + M * Chatᵀ
  (bhat ⬝ᵥ ((M + (1 / 2 : ℝ) • Hhat) *ᵥ bhat)) /
    (bhat ⬝ᵥ ((M + Ghat + Hhat) *ᵥ bhat) + (covBEst * (M + Ghat + Hhat)).trace)

/-- Definitional formula for `algoPlugIn`. -/
lemma algoPlugIn_def (Phat : Matrix S S ℝ) (bhat : S → ℝ) (γ : ℝ) (M covBEst : Matrix S S ℝ)
    (n : ℕ) :
    algoPlugIn Phat bhat γ M covBEst n =
      let Bhat : S → Matrix S S ℝ := fun i ↦ multinomialRowCov (Phat i) n
      let Chat : Matrix S S ℝ := γ ^ 2 • (((bellmanOp Phat γ)⁻¹)ᵀ *
        (∑ i : S, Bhat i * (bellmanOp Phat γ)⁻¹ * stateDiag i))
      let Dhat : Matrix S S ℝ := ∑ i : S, M i i • Bhat i
      let Ghat : Matrix S S ℝ := γ ^ 2 • (((bellmanOp Phat γ)⁻¹)ᵀ * Dhat * (bellmanOp Phat γ)⁻¹)
      let Hhat : Matrix S S ℝ := Chat * M + M * Chatᵀ
      (bhat ⬝ᵥ ((M + (1 / 2 : ℝ) • Hhat) *ᵥ bhat)) /
        (bhat ⬝ᵥ ((M + Ghat + Hhat) *ᵥ bhat) + (covBEst * (M + Ghat + Hhat)).trace) := (rfl)

end CovarianceAndClosedForm

section SupportAndCovMatrix

variable {S : Type*}

/-- Coordinatewise covariance matrix `cov[X]` of a random vector `X : Ω → S → ℝ`. -/
def covMatrixRV {Ω : Type*} [MeasurableSpace Ω] (X : Ω → S → ℝ) (μ : Measure Ω) :
    Matrix S S ℝ :=
  Matrix.of fun i j ↦ cov[fun ω ↦ X ω i, fun ω ↦ X ω j; μ]

/-- Definitional formula for `covMatrixRV`. -/
lemma covMatrixRV_def {Ω : Type*} [MeasurableSpace Ω] (X : Ω → S → ℝ) (μ : Measure Ω) :
    covMatrixRV X μ = Matrix.of fun i j ↦ cov[fun ω ↦ X ω i, fun ω ↦ X ω j; μ] := (rfl)

/-- Entrywise evaluation of `covMatrixRV`. -/
@[simp, grind =]
lemma covMatrixRV_apply {Ω : Type*} [MeasurableSpace Ω] (X : Ω → S → ℝ) (μ : Measure Ω)
    (i j : S) :
    covMatrixRV X μ i j = cov[fun ω ↦ X ω i, fun ω ↦ X ω j; μ] := (rfl)

/-- `covMatrixRV` is symmetric. -/
theorem isSymm_covMatrixRV {Ω : Type*} [MeasurableSpace Ω] (X : Ω → S → ℝ) (μ : Measure Ω) :
    (covMatrixRV X μ).IsSymm := by
  ext i j; simp [covariance_comm]

/-- `covMatrixRV` is positive semidefinite when every coordinate lies in `L²(μ)`. -/
theorem posSemidef_covMatrixRV [Finite S] {Ω : Type*} [MeasurableSpace Ω] {X : Ω → S → ℝ}
    {μ : Measure Ω} [IsFiniteMeasure μ] (hX : ∀ i : S, MemLp (fun ω ↦ X ω i) 2 μ) :
    (covMatrixRV X μ).PosSemidef := by
  have := Fintype.ofFinite S
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_covMatrixRV X μ)) fun v ↦ ?_
  rw [star_trivial]
  have hmem : ∀ i : S, MemLp (fun ω ↦ v i * X ω i) 2 μ := fun i ↦ (hX i).const_mul (v i)
  have hsum_mem : MemLp (fun ω ↦ ∑ i : S, v i * X ω i) 2 μ :=
    MeasureTheory.memLp_finsetSum Finset.univ fun i _ ↦ hmem i
  have hlin : v ⬝ᵥ (covMatrixRV X μ *ᵥ v) =
      Var[fun ω ↦ ∑ i : S, v i * X ω i; μ] := by
    have hvar : Var[fun ω ↦ ∑ i : S, v i * X ω i; μ] =
        cov[fun ω ↦ ∑ i : S, v i * X ω i, fun ω ↦ ∑ j : S, v j * X ω j; μ] :=
      (covariance_self hsum_mem.aemeasurable).symm
    rw [hvar, covariance_fun_sum_left (fun i ↦ hmem i) hsum_mem]
    simp only [dotProduct, Matrix.mulVec, covMatrixRV_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [covariance_fun_sum_right (fun j ↦ hmem j) (hmem i)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [covariance_const_mul_left, covariance_const_mul_right]
    ring
  rw [hlin]
  exact variance_nonneg _ μ

variable [Fintype S]

/-- Support finset `{j : S | P i j ≠ 0}` of the `i`-th row of `P`. -/
def rowSupport (P : Matrix S S ℝ) (i : S) : Finset S := by
  classical
  exact Finset.univ.filter (fun j : S ↦ P i j ≠ 0)

/-- Membership characterization of `rowSupport`. -/
@[simp, grind =]
lemma mem_rowSupport (P : Matrix S S ℝ) (i j : S) :
    j ∈ rowSupport P i ↔ P i j ≠ 0 := by
  classical
  unfold rowSupport
  simp

/-- Maximum row support size `κ = max_{s ∈ S} ‖P_s‖₀`. -/
def maxRowSupportSize (P : Matrix S S ℝ) : ℕ :=
  Finset.univ.sup (fun i : S ↦ (rowSupport P i).card)

/-- Definitional formula for `maxRowSupportSize`. -/
lemma maxRowSupportSize_def (P : Matrix S S ℝ) :
    maxRowSupportSize P = Finset.univ.sup (fun i : S ↦ (rowSupport P i).card) := (rfl)

/-- Every row support has cardinality at most `maxRowSupportSize P`. -/
theorem card_rowSupport_le_maxRowSupportSize (P : Matrix S S ℝ) (i : S) :
    (rowSupport P i).card ≤ maxRowSupportSize P :=
  Finset.le_sup (f := fun k : S ↦ (rowSupport P k).card) (Finset.mem_univ i)

/-- For a row-stochastic matrix `P`, `1 ≤ maxRowSupportSize P` when `S` is nonempty. -/
theorem one_le_maxRowSupportSize [Nonempty S] {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) :
    1 ≤ maxRowSupportSize P := by
  obtain ⟨i₀⟩ := ‹Nonempty S›
  have hne : (rowSupport P i₀).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hall : ∀ j : S, P i₀ j = 0 := fun j ↦ by
      by_contra hj
      have hmem : j ∈ rowSupport P i₀ := (mem_rowSupport P i₀ j).mpr hj
      rw [hemp] at hmem
      exact Finset.notMem_empty j hmem
    have hsum := hP.row_sum i₀
    simp [hall] at hsum
  exact (Nat.succ_le_of_lt (Finset.card_pos.mpr hne)).trans
    (card_rowSupport_le_maxRowSupportSize P i₀)

end SupportAndCovMatrix

section SupportAndProbModels

variable {S : Type*} [Fintype S]

/-- General unbiased row-independent estimator predicate matching Conditions (a)-(b) of
Lemma 4.1 (`lemma: auxiliary lemma for YMY and Y^2`) and Remark 2.1 (`rmk: diff_ns`). -/
def IsUnbiasedRowIndepModel {Ω : Type*} [MeasurableSpace Ω] (P : Matrix S S ℝ) (b : S → ℝ)
    (Phat : Ω → Matrix S S ℝ) (bhat : Ω → S → ℝ) (μ : Measure Ω) : Prop :=
  IsProbabilityMeasure μ ∧
  (∀ ω, IsStochasticMatrix (Phat ω)) ∧
  (∀ i : S, Measurable (fun ω ↦ Phat ω i)) ∧
  (∀ s : S, MemLp (fun ω ↦ bhat ω s) 2 μ) ∧
  (∀ i j : S, ∫ ω, Phat ω i j ∂μ = P i j) ∧
  (∀ s : S, ∫ ω, bhat ω s ∂μ = b s) ∧
  iIndepFun (fun i ω ↦ Phat ω i) μ ∧
  IndepFun (fun ω (ij : S × S) ↦ Phat ω ij.1 ij.2) bhat μ

/-- Definitional unfolding of `IsUnbiasedRowIndepModel`. -/
lemma isUnbiasedRowIndepModel_iff {Ω : Type*} [MeasurableSpace Ω] (P : Matrix S S ℝ) (b : S → ℝ)
    (Phat : Ω → Matrix S S ℝ) (bhat : Ω → S → ℝ) (μ : Measure Ω) :
    IsUnbiasedRowIndepModel P b Phat bhat μ ↔
      IsProbabilityMeasure μ ∧
      (∀ ω, IsStochasticMatrix (Phat ω)) ∧
      (∀ i : S, Measurable (fun ω ↦ Phat ω i)) ∧
      (∀ s : S, MemLp (fun ω ↦ bhat ω s) 2 μ) ∧
      (∀ i j : S, ∫ ω, Phat ω i j ∂μ = P i j) ∧
      (∀ s : S, ∫ ω, bhat ω s ∂μ = b s) ∧
      iIndepFun (fun i ω ↦ Phat ω i) μ ∧
      IndepFun (fun ω (ij : S × S) ↦ Phat ω ij.1 ij.2) bhat μ := Iff.rfl

/-- Multinomial MDP estimation model (Assumption 1, with per-state sample sizes `n : S → ℕ`).
Each row `Phat ω i` equals `(n i : ℝ)⁻¹ • (X i ω : ℝ)` where `X i` has multinomial law
`multinomialMeasure (n i) (rowSimplex P hP i)`, rows are mutually independent, and `bhat` is
an unbiased square-integrable reward estimator independent of `Phat`. -/
def IsMultinomialModel {Ω : Type*} [MeasurableSpace Ω] {P : Matrix S S ℝ}
    (hP : IsStochasticMatrix P) (b : S → ℝ) (n : S → ℕ)
    (Phat : Ω → Matrix S S ℝ) (bhat : Ω → S → ℝ) (μ : Measure Ω) : Prop :=
  IsProbabilityMeasure μ ∧
  (∀ i : S, 0 < n i) ∧
  (∀ ω, IsStochasticMatrix (Phat ω)) ∧
  (∀ i : S, Measurable (fun ω ↦ Phat ω i)) ∧
  (∀ s : S, MemLp (fun ω ↦ bhat ω s) 2 μ) ∧
  (∀ s : S, ∫ ω, bhat ω s ∂μ = b s) ∧
  iIndepFun (fun i ω ↦ Phat ω i) μ ∧
  IndepFun (fun ω (ij : S × S) ↦ Phat ω ij.1 ij.2) bhat μ ∧
  ∀ i : S, ∃ X : Ω → S → ℕ,
    HasLaw X (multinomialMeasure (n i) (rowSimplex P hP i)) μ ∧
    ∀ ω j, Phat ω i j = (X ω j : ℝ) / (n i : ℝ)

/-- Definitional unfolding of `IsMultinomialModel`. -/
lemma isMultinomialModel_iff {Ω : Type*} [MeasurableSpace Ω] {P : Matrix S S ℝ}
    (hP : IsStochasticMatrix P) (b : S → ℝ) (n : S → ℕ)
    (Phat : Ω → Matrix S S ℝ) (bhat : Ω → S → ℝ) (μ : Measure Ω) :
    IsMultinomialModel hP b n Phat bhat μ ↔
      IsProbabilityMeasure μ ∧
      (∀ i : S, 0 < n i) ∧
      (∀ ω, IsStochasticMatrix (Phat ω)) ∧
      (∀ i : S, Measurable (fun ω ↦ Phat ω i)) ∧
      (∀ s : S, MemLp (fun ω ↦ bhat ω s) 2 μ) ∧
      (∀ s : S, ∫ ω, bhat ω s ∂μ = b s) ∧
      iIndepFun (fun i ω ↦ Phat ω i) μ ∧
      IndepFun (fun ω (ij : S × S) ↦ Phat ω ij.1 ij.2) bhat μ ∧
      ∀ i : S, ∃ X : Ω → S → ℕ,
        HasLaw X (multinomialMeasure (n i) (rowSimplex P hP i)) μ ∧
        ∀ ω j, Phat ω i j = (X ω j : ℝ) / (n i : ℝ) := Iff.rfl

end SupportAndProbModels

end Papers.arxiv_2110_12658
