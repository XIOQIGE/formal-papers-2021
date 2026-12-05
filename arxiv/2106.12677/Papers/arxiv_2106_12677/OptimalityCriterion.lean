module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Judith J. Lok, Department of Mathematics,
   Statistics, Boston University, "Optimal estimation of coarse structural nested mean models
   with application to initiating ART in HIV infected patients", arXiv:2106.12677,
   https://arxiv.org/abs/2106.12677. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Topology.Algebra.Module.ClosedSubmodule
public import PaperLib.Probability.Moments.ConditionalCovariance
public import Papers.arxiv_2106_12677.NuisanceEstimation

import Mathlib.Data.Matrix.Basis
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Indicator
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-!
# Sufficient Optimality Criterion, Homoscedasticity, and Cross-Product Reduction

Formalization of §6.3 (``, Theorem `\ref{optprop}`, Eq. `(\ref{opteqn})`), §6.4
(Assumption `\ref{HH}`, Eq. `(\ref{HHeq})`, rank-preservation remark), and Web-Appendix A
(`Lemma A\ref{gstarg}` and proof of Theorem `\ref{qoptHH}` preliminaries) of Judith J. Lok,
*Optimal estimation of coarse structural nested mean models with application to initiating ART in
HIV infected patients* (`arXiv:2106.12677`), under standard Lean axioms.

## Main declarations

* §1 (`SufficientOptimalityCriterion`, Theorem `\ref{optprop}`, Eq. `(\ref{opteqn})`):
  `secondMomentMatrix_sandwich_diff`, `theorem_optprop_matrix`, sign/scale invariance
  (`estFnG_smul`, `estFnGStar_smul`, `sampleAvg_smul_eq_zero_iff`, `sandwichVar_smul_smul`,
  `theorem_optprop_matrix_neg`), $L^2(P)$ uniqueness (`ae_eq_zero_of_secondMomentMatrix_eq_zero`,
  `theorem_optprop_ae_unique`), closed-subspace Riesz (`existsUnique_riesz_closedSubmodule`,
  `existsUnique_riesz_matrix_closedSubmodule`, `estFnGClosedSubmodule`,
  `estFnGStarClosedSubmodule`, `existsUnique_riesz_estFnG`, `existsUnique_riesz_estFnGStar`), and
  concrete optimality (`theorem_optprop_estFnG`, `theorem_optprop_estFnGStar`,
  `theorem_optprop_asymptotic_normal`).
* §2 (`CrossProductReduction`, Lemma `A\ref{gstarg}`): `lemma_gstarg`, `lemma_gstarg_self`.
* §3 (`Homoscedasticity`, Assumption `\ref{HH}`, Eq. `(\ref{HHeq})`): `condCovH`, `condCovHFn`,
  `IsHomoscedastic`, `condCovH_ae_eq_condCov_sigmaG`, `isHomoscedastic_iff_condCovHFn`,
  `isHomoscedastic_iff_condExp_mul_eq`, `rankPreservation_condExp_mul_eq`,
  `isHomoscedastic_of_rankPreservation`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set WithLp
open scoped ENNReal NNReal ProbabilityTheory InnerProductSpace Topology Matrix

namespace Papers.arxiv_2106_12677

/-! ### 1. Sufficient Optimality Criterion, Invariance, $L^2$ Uniqueness, and Riesz Theorem -/

section SufficientOptimalityCriterion

/-- Parametric blip/SNMM function family `γ(ψ, m, k, \overline{l}_m)`. -/
public abbrev SNMMParamFn (p : ℕ) (Cov : Type*) :=
  EuclideanSpace ℝ (Fin p) → ∀ m : ℕ, ℕ → (Fin (m + 1) → Cov) → ℝ

/-- Estimating-equation weight function `q_m^k(\overline{l}_m) ∈ ℝ^p`. -/
public abbrev WeightFn (p : ℕ) (Cov : Type*) :=
  ∀ m : ℕ, ℕ → (Fin (m + 1) → Cov) → EuclideanSpace ℝ (Fin p)

/-- Propensity score model `p_m(\overline{l}_m) ∈ ℝ`. -/
public abbrev PropensityFn (Cov : Type*) := ∀ m : ℕ, (Fin (m + 1) → Cov) → ℝ

/-- Outcome conditional expectation model `e_m^k(\overline{l}_m) ∈ ℝ`. -/
public abbrev OutcomeModelFn (Cov : Type*) := ∀ m : ℕ, ℕ → (Fin (m + 1) → Cov) → ℝ

/-- Three-block nuisance index type `Fin p₂ ⊕ (Fin dΞ ⊕ Fin qDim)` for preliminary estimation. -/
public abbrev NuisIdx3 (p₂ dΞ qDim : ℕ) := Fin p₂ ⊕ (Fin dΞ ⊕ Fin qDim)

/-- Four-block stacked index type `Fin p₁ ⊕ (Fin p₂ ⊕ (Fin dΞ ⊕ Fin qDim))`. -/
public abbrev Stack4Idx (p₁ p₂ dΞ qDim : ℕ) := Fin p₁ ⊕ NuisIdx3 p₂ dΞ qDim

section MatrixOptimality

variable {Ω I₁ I₂ I₃ : Type*} [MeasurableSpace Ω]

private lemma matrix_inv_smul [Fintype I₁] [DecidableEq I₁] (D : Matrix I₁ I₁ ℝ) {c : ℝ}
    (hc : c ≠ 0) : (c • D)⁻¹ = c⁻¹ • D⁻¹ := by
  by_cases hD : IsUnit D.det
  · simpa [Units.smul_def] using Matrix.inv_smul' (A := D) (Units.mk0 c hc) hD
  · have hD0 : D.det = 0 := by simpa [isUnit_iff_ne_zero] using hD
    rw [Matrix.nonsing_inv_apply_not_isUnit _ hD,
      Matrix.nonsing_inv_apply_not_isUnit _ (by simp [hD0]), smul_zero]

lemma crossSecondMomentMatrix_transpose (P : Measure Ω) (X : Ω → EuclideanSpace ℝ I₁)
    (Y : Ω → EuclideanSpace ℝ I₂) :
    (crossSecondMomentMatrix P X Y).transpose = crossSecondMomentMatrix P Y X := by
  ext i j; simp only [Matrix.transpose_apply, crossSecondMomentMatrix_apply, mul_comm]

lemma crossSecondMomentMatrix_toEuclideanLin_both [Fintype I₂] [DecidableEq I₂] [Fintype I₃]
    [DecidableEq I₃] {P : Measure Ω} (A : Matrix I₁ I₂ ℝ) (B : Matrix I₁ I₃ ℝ)
    (X : Ω → EuclideanSpace ℝ I₂) (Y : Ω → EuclideanSpace ℝ I₃)
    (hX : MemLp X 2 P) (hY : MemLp Y 2 P) :
    crossSecondMomentMatrix P (fun ω ↦ A.toEuclideanLin (X ω)) (fun ω ↦ B.toEuclideanLin (Y ω)) =
      A * crossSecondMomentMatrix P X Y * B.transpose := by
  ext i j; simp only [crossSecondMomentMatrix_apply, Matrix.toLpLin_apply, Matrix.mulVec,
    dotProduct, Matrix.mul_apply, Matrix.transpose_apply]
  have hintl : ∀ k : I₂, ∀ l ∈ Finset.univ, Integrable (fun ω ↦ A i k * B j l * (X ω k * Y ω l))
      P := fun k l _ ↦ ((memLp_coord hX k).integrable_mul (memLp_coord hY l)).const_mul _
  have hsum_int : ∀ k ∈ Finset.univ,
      Integrable (fun ω ↦ ∑ l : I₃, A i k * B j l * (X ω k * Y ω l)) P :=
    fun k _ ↦ integrable_finsetSum _ (hintl k)
  have hprod : (fun ω ↦ (∑ k : I₂, A i k * X ω k) * ∑ l : I₃, B j l * Y ω l) =
      fun ω ↦ ∑ k : I₂, ∑ l : I₃, A i k * B j l * (X ω k * Y ω l) := funext fun ω ↦ by
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ ↦ by ring
  change ∫ ω, (∑ k : I₂, A i k * X ω k) * ∑ l : I₃, B j l * Y ω l ∂P =
    ∑ l : I₃, (∑ k : I₂, A i k * ∫ ω, X ω k * Y ω l ∂P) * B j l
  rw [hprod, integral_finsetSum Finset.univ hsum_int]
  simp_rw [fun k ↦ integral_finsetSum Finset.univ (hintl k)]
  have hterm : ∀ (k : I₂) (l : I₃),
      (∫ ω, A i k * B j l * (X ω k * Y ω l) ∂P) = A i k * B j l * ∫ ω, X ω k * Y ω l ∂P :=
    fun k l ↦ integral_const_mul (A i k * B j l) (fun ω ↦ X ω k * Y ω l)
  simp_rw [hterm, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring

lemma secondMomentMatrix_toEuclideanLin [Fintype I₁] [DecidableEq I₁] {P : Measure Ω}
    (A : Matrix I₁ I₁ ℝ) (X : Ω → EuclideanSpace ℝ I₁) (hX : MemLp X 2 P) :
    secondMomentMatrix P (fun ω ↦ A.toEuclideanLin (X ω)) =
      A * secondMomentMatrix P X * A.transpose :=
  crossSecondMomentMatrix_toEuclideanLin_both A A X X hX hX
lemma sandwichVar_eq_secondMomentMatrix [Fintype I₁] [DecidableEq I₁] {P : Measure Ω}
    (D : Matrix I₁ I₁ ℝ) (X : Ω → EuclideanSpace ℝ I₁) (hX : MemLp X 2 P) :
    sandwichVar D (secondMomentMatrix P X) =
      secondMomentMatrix P (fun ω ↦ D⁻¹.toEuclideanLin (X ω)) := by
  rw [sandwichVar_def, secondMomentMatrix_toEuclideanLin D⁻¹ X hX]
lemma sandwichVar_smul_self_eq_inv [Fintype I₁] [DecidableEq I₁] {S : Matrix I₁ I₁ ℝ}
    (hS_sym : S.transpose = S) (hS : IsUnit S.det) {c : ℝ} (hc : c ≠ 0) :
    sandwichVar (c • S) S = (c * c)⁻¹ • S⁻¹ := by
  rw [sandwichVar_def, matrix_inv_smul S hc, Matrix.transpose_smul, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.nonsing_inv_mul _ hS, Matrix.one_mul,
    Matrix.transpose_nonsing_inv, hS_sym, mul_inv_rev]
lemma sandwichVar_self_eq_inv [Fintype I₁] [DecidableEq I₁] {S : Matrix I₁ I₁ ℝ}
    (hS_sym : S.transpose = S) (hS : IsUnit S.det) : sandwichVar S S = S⁻¹ := by
  simpa using sandwichVar_smul_self_eq_inv hS_sym hS one_ne_zero

/-- Core quadratic-form identity underlying the sufficient optimality criterion: when
`D₁ = c • E[U₁ U₂^T]` and `D₂ = c • E[U₂ U₂^T]` (`c ≠ 0`), the sandwich variance difference
`D₁⁻¹ E[U₁ U₁^T] D₁⁻¹ᵀ - D₂⁻¹ E[U₂ U₂^T] D₂⁻¹ᵀ` equals `E[(D₁⁻¹ U₁ - D₂⁻¹ U₂)(...)^T]`. -/
theorem secondMomentMatrix_sandwich_diff [Fintype I₁] [DecidableEq I₁] {P : Measure Ω}
    {U₁ U₂ : Ω → EuclideanSpace ℝ I₁} {D₁ D₂ : Matrix I₁ I₁ ℝ} {c : ℝ} (hU₁ : MemLp U₁ 2 P)
    (hU₂ : MemLp U₂ 2 P) (hc : c ≠ 0) (hD₁ : D₁ = c • crossSecondMomentMatrix P U₁ U₂)
    (hD₂ : D₂ = c • secondMomentMatrix P U₂) (hD₁_unit : IsUnit D₁.det)
    (hD₂_unit : IsUnit D₂.det) :
    sandwichVar D₁ (secondMomentMatrix P U₁) - sandwichVar D₂ (secondMomentMatrix P U₂) =
      secondMomentMatrix P (fun ω ↦ D₁⁻¹.toEuclideanLin (U₁ ω) - D₂⁻¹.toEuclideanLin (U₂ ω)) := by
  let W₁ := fun ω ↦ D₁⁻¹.toEuclideanLin (U₁ ω); let W₂ := fun ω ↦ D₂⁻¹.toEuclideanLin (U₂ ω)
  have hW₁ := D₁⁻¹.toEuclideanLin.toContinuousLinearMap.comp_memLp' hU₁
  have hW₂ := D₂⁻¹.toEuclideanLin.toContinuousLinearMap.comp_memLp' hU₂
  have hc_inv : c⁻¹ • D₁ = crossSecondMomentMatrix P U₁ U₂ := by
    rw [hD₁, smul_smul, inv_mul_cancel₀ hc, one_smul]
  have hM₂_eq : c⁻¹ • D₂ = secondMomentMatrix P U₂ := by
    rw [hD₂, smul_smul, inv_mul_cancel₀ hc, one_smul]
  have hD₂_sym : D₂.transpose = D₂ := by ext i j; simp [hD₂, secondMomentMatrix_apply, mul_comm]
  have hcross_W : crossSecondMomentMatrix P W₂ W₁ = secondMomentMatrix P W₂ := by
    rw [crossSecondMomentMatrix_toEuclideanLin_both D₂⁻¹ D₁⁻¹ U₂ U₁ hU₂ hU₁,
      ← crossSecondMomentMatrix_transpose P U₁ U₂, ← hc_inv, Matrix.transpose_smul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, ← Matrix.transpose_mul,
      Matrix.nonsing_inv_mul _ hD₁_unit, Matrix.transpose_one, Matrix.mul_one,
      secondMomentMatrix_toEuclideanLin D₂⁻¹ U₂ hU₂, ← hM₂_eq, Matrix.mul_smul,
      Matrix.nonsing_inv_mul _ hD₂_unit, smul_mul_assoc, Matrix.one_mul,
      Matrix.transpose_nonsing_inv, hD₂_sym]
  have horth : ∀ i j : I₁, ∫ ω, W₂ ω i * (W₁ ω j - W₂ ω j) ∂P = 0 := fun i j ↦ by
    have h1 : Integrable (fun ω ↦ W₂ ω i * W₁ ω j) P := ((memLp_coord hW₂ i).integrable_mul
      (memLp_coord hW₁ j)).congr (Eventually.of_forall fun _ ↦ rfl)
    have h2 : Integrable (fun ω ↦ W₂ ω i * W₂ ω j) P := ((memLp_coord hW₂ i).integrable_mul
      (memLp_coord hW₂ j)).congr (Eventually.of_forall fun _ ↦ rfl)
    simp_rw [mul_sub]; rw [integral_sub h1 h2, sub_eq_zero]; exact congrFun (congrFun hcross_W i) j
  rw [sandwichVar_eq_secondMomentMatrix D₁ U₁ hU₁, sandwichVar_eq_secondMomentMatrix D₂ U₂ hU₂]
  exact secondMomentMatrix_sub_eq_of_orthogonal hW₁ hW₂ horth

/-- General sufficient optimality criterion in matrix form: if `D₁ = c • E[U₁ U₂^T]` and
`D₂ = c • E[U₂ U₂^T]` (`c ≠ 0`) are invertible, then `sandwichVar D₂ (E[U₂ U₂^T])` equals
`(c * c)⁻¹ • (E[U₂ U₂^T])⁻¹` and is Loewner-dominated by `sandwichVar D₁ (E[U₁ U₁^T])`. -/
theorem theorem_optprop_matrix [Fintype I₁] [DecidableEq I₁] {P : Measure Ω}
    {U₁ U₂ : Ω → EuclideanSpace ℝ I₁} {D₁ D₂ : Matrix I₁ I₁ ℝ} {c : ℝ} (hU₁ : MemLp U₁ 2 P)
    (hU₂ : MemLp U₂ 2 P) (hc : c ≠ 0) (hD₁ : D₁ = c • crossSecondMomentMatrix P U₁ U₂)
    (hD₂ : D₂ = c • secondMomentMatrix P U₂) (hD₁_unit : IsUnit D₁.det)
    (hD₂_unit : IsUnit D₂.det) :
    sandwichVar D₂ (secondMomentMatrix P U₂) = (c * c)⁻¹ • (secondMomentMatrix P U₂)⁻¹ ∧
    (sandwichVar D₁ (secondMomentMatrix P U₁) -
      sandwichVar D₂ (secondMomentMatrix P U₂)).PosSemidef := by
  have hM₂_sym : (secondMomentMatrix P U₂).transpose = secondMomentMatrix P U₂ := by
    ext i j; simp [secondMomentMatrix_apply, mul_comm]
  have hM₂_unit : IsUnit (secondMomentMatrix P U₂).det := by
    have hdet : D₂.det = c ^ Fintype.card I₁ * (secondMomentMatrix P U₂).det := by
      rw [hD₂, Matrix.det_smul]
    rw [hdet, IsUnit.mul_iff] at hD₂_unit; exact hD₂_unit.2
  refine ⟨hD₂ ▸ sandwichVar_smul_self_eq_inv hM₂_sym hM₂_unit hc, ?_⟩
  rw [secondMomentMatrix_sandwich_diff hU₁ hU₂ hc hD₁ hD₂ hD₁_unit hD₂_unit]
  exact posSemidef_secondMomentMatrix ((D₁⁻¹.toEuclideanLin.toContinuousLinearMap.comp_memLp'
    hU₁).sub (D₂⁻¹.toEuclideanLin.toContinuousLinearMap.comp_memLp' hU₂))

end MatrixOptimality

section SignScaleInvariance

section EstFnScale

variable {K p : ℕ} {Ω Cov : Type*} [MeasurableSpace Ω] [MeasurableSpace Cov]
  (sys : CoarseSNMMProcess K Ω Cov)

lemma estFnG_smul (γ : SNMMParamFn p Cov) (pMod : PropensityFn Cov) (q : WeightFn p Cov) (c : ℝ)
    (ψ : EuclideanSpace ℝ (Fin p)) (ω : Ω) :
    estFnG sys γ pMod (fun m k hl ↦ c • q m k hl) ψ ω = c • estFnG sys γ pMod q ψ ω := by
  simp only [estFnG_def, Finset.smul_sum]
  exact Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun k _ ↦ smul_comm _ c _

lemma estFnGStarModel_smul (γ : SNMMParamFn p Cov) (pMod : PropensityFn Cov)
    (eMod : OutcomeModelFn Cov) (q : WeightFn p Cov) (c : ℝ) (ψ : EuclideanSpace ℝ (Fin p))
    (ω : Ω) :
    estFnGStarModel sys γ pMod eMod (fun m k hl ↦ c • q m k hl) ψ ω =
      c • estFnGStarModel sys γ pMod eMod q ψ ω := by
  simp only [estFnGStarModel_def, Finset.smul_sum]
  exact Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun k _ ↦ smul_comm _ c _

lemma estFnGStar_smul (P : Measure Ω) (γ : SNMMParamFn p Cov)
    (pMod : PropensityFn Cov) (q : WeightFn p Cov) (c : ℝ) (ψ : EuclideanSpace ℝ (Fin p))
    (ω : Ω) :
    estFnGStar sys P γ pMod (fun m k hl ↦ c • q m k hl) ψ ω =
      c • estFnGStar sys P γ pMod q ψ ω := estFnGStarModel_smul sys γ pMod _ q c ψ ω

lemma sampleAvg_estFnG_smul_eq_zero_iff (γ : SNMMParamFn p Cov) (pMod : PropensityFn Cov)
    (q : WeightFn p Cov) {c : ℝ} (hc : c ≠ 0) (ψ : EuclideanSpace ℝ (Fin p)) {n : ℕ}
    (X : Fin n → Ω) :
    ((n : ℝ)⁻¹ • ∑ i : Fin n, estFnG sys γ pMod (fun m k hl ↦ c • q m k hl) ψ (X i)) = 0 ↔
      ((n : ℝ)⁻¹ • ∑ i : Fin n, estFnG sys γ pMod q ψ (X i)) = 0 := by
  simp_rw [estFnG_smul, ← Finset.smul_sum, smul_comm (n : ℝ)⁻¹, smul_eq_zero, or_iff_right hc]

lemma sampleAvg_estFnGStar_smul_eq_zero_iff (P : Measure Ω)
    (γ : SNMMParamFn p Cov) (pMod : PropensityFn Cov) (q : WeightFn p Cov) {c : ℝ} (hc : c ≠ 0)
    (ψ : EuclideanSpace ℝ (Fin p)) {n : ℕ} (X : Fin n → Ω) :
    ((n : ℝ)⁻¹ • ∑ i : Fin n,
        estFnGStar sys P γ pMod (fun m k hl ↦ c • q m k hl) ψ (X i)) = 0 ↔
      ((n : ℝ)⁻¹ • ∑ i : Fin n, estFnGStar sys P γ pMod q ψ (X i)) = 0 := by
  simp_rw [estFnGStar_smul, ← Finset.smul_sum, smul_comm (n : ℝ)⁻¹, smul_eq_zero, or_iff_right hc]

end EstFnScale

lemma sandwichVar_smul {I₁ : Type*} [Fintype I₁] [DecidableEq I₁] (D S : Matrix I₁ I₁ ℝ)
    {c : ℝ} (hc : c ≠ 0) : sandwichVar (c • D) S = (c * c)⁻¹ • sandwichVar D S := by
  simp only [sandwichVar_def, matrix_inv_smul D hc, Matrix.transpose_smul, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, mul_inv_rev]
lemma sandwichVar_neg {I₁ : Type*} [Fintype I₁] [DecidableEq I₁] (D S : Matrix I₁ I₁ ℝ) :
    sandwichVar (-D) S = sandwichVar D S := by
  rw [show -D = (-1 : ℝ) • D from (neg_one_smul ℝ D).symm,
    sandwichVar_smul D S (neg_ne_zero.mpr one_ne_zero)]; norm_num
lemma sandwichVar_smul_smul {I₁ : Type*} [Fintype I₁] [DecidableEq I₁] (D S : Matrix I₁ I₁ ℝ)
    {c : ℝ} (hc : c ≠ 0) : sandwichVar (c • D) ((c * c) • S) = sandwichVar D S := by
  rw [sandwichVar_def, matrix_inv_smul D hc, Matrix.transpose_smul, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, smul_smul, smul_smul,
    show c⁻¹ * c⁻¹ * (c * c) = 1 from by field_simp [hc], one_smul, sandwichVar_def]

section MomentScale

variable {Ω : Type*} [MeasurableSpace Ω]

lemma crossSecondMomentMatrix_smul_left {I₁ I₂ : Type*} (P : Measure Ω) (c : ℝ)
    (X : Ω → EuclideanSpace ℝ I₁) (Y : Ω → EuclideanSpace ℝ I₂) :
    crossSecondMomentMatrix P (fun ω ↦ c • X ω) Y = c • crossSecondMomentMatrix P X Y := by
  ext i j; simp only [crossSecondMomentMatrix_apply, PiLp.smul_apply, smul_eq_mul,
    Matrix.smul_apply, mul_assoc, integral_const_mul]
lemma crossSecondMomentMatrix_smul_right {I₁ I₂ : Type*} (P : Measure Ω) (c : ℝ)
    (X : Ω → EuclideanSpace ℝ I₁) (Y : Ω → EuclideanSpace ℝ I₂) :
    crossSecondMomentMatrix P X (fun ω ↦ c • Y ω) = c • crossSecondMomentMatrix P X Y := by
  ext i j; simp only [crossSecondMomentMatrix_apply, PiLp.smul_apply, smul_eq_mul,
    Matrix.smul_apply]
  rw [show (fun ω ↦ X ω i * (c * Y ω j)) = fun ω ↦ c * (X ω i * Y ω j) from
    funext fun _ ↦ by ring, integral_const_mul]
lemma secondMomentMatrix_smul {I₁ : Type*} (P : Measure Ω) (c : ℝ) (X : Ω → EuclideanSpace ℝ I₁) :
    secondMomentMatrix P (fun ω ↦ c • X ω) = (c * c) • secondMomentMatrix P X := by
  rw [secondMomentMatrix_def, crossSecondMomentMatrix_smul_left,
    crossSecondMomentMatrix_smul_right, smul_smul]; rfl
lemma estFnCovMatrix_smul {I₁ : Type*} [Fintype I₁] {P : Measure Ω} [IsProbabilityMeasure P]
    (c : ℝ) {X : Ω → EuclideanSpace ℝ I₁} (hX : MemLp X 2 P) (hX0 : ∫ ω, X ω ∂P = 0) :
    estFnCovMatrix P (fun ω ↦ c • X ω) = (c * c) • estFnCovMatrix P X := by
  have hXc : MemLp (fun ω ↦ c • X ω) 2 P := hX.const_smul c
  rw [estFnCovMatrix_eq_secondMomentMatrix hXc (by rw [integral_smul, hX0, smul_zero]),
    estFnCovMatrix_eq_secondMomentMatrix hX hX0, secondMomentMatrix_smul]

/-- Sign-flipped (`c = -1`) specialization of the optimality criterion, arising directly from
`∂_ψ H_ψ = -∂_ψ γ_ψ` where `E[∂_ψ U] = -E[U U_opt^T]`: `+U₂` achieves exact inverse
sandwich variance `(E[U₂ U₂^T])⁻¹` and Loewner-dominates `U₁`. -/
theorem theorem_optprop_matrix_neg {I₁ : Type*} [Fintype I₁] [DecidableEq I₁] {P : Measure Ω}
    {U₁ U₂ : Ω → EuclideanSpace ℝ I₁} {D₁ D₂ : Matrix I₁ I₁ ℝ} (hU₁ : MemLp U₁ 2 P)
    (hU₂ : MemLp U₂ 2 P) (hD₁ : D₁ = -crossSecondMomentMatrix P U₁ U₂)
    (hD₂ : D₂ = -secondMomentMatrix P U₂) (hD₁_unit : IsUnit D₁.det)
    (hD₂_unit : IsUnit D₂.det) :
    sandwichVar D₂ (secondMomentMatrix P U₂) = (secondMomentMatrix P U₂)⁻¹ ∧
    (sandwichVar D₁ (secondMomentMatrix P U₁) -
      sandwichVar D₂ (secondMomentMatrix P U₂)).PosSemidef := by
  simpa using theorem_optprop_matrix hU₁ hU₂ (c := -1) (neg_ne_zero.mpr one_ne_zero)
    (by simpa [neg_one_smul] using hD₁) (by simpa [neg_one_smul] using hD₂) hD₁_unit hD₂_unit

end MomentScale

end SignScaleInvariance

section L2UniquenessAndRiesz

variable {Ω I₁ : Type*} [MeasurableSpace Ω]

/-- An `L^2(P)` random vector with zero second-moment matrix vanishes `P`-a.e. -/
theorem ae_eq_zero_of_secondMomentMatrix_eq_zero [Fintype I₁] {P : Measure Ω}
    {X : Ω → EuclideanSpace ℝ I₁} (hX : MemLp X 2 P) (hM : secondMomentMatrix P X = 0) :
    X =ᵐ[P] 0 := by
  have hcoord : ∀ i : I₁, (fun ω ↦ X ω i) =ᵐ[P] 0 := fun i ↦
    ((integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _)
      (memLp_coord hX i).integrable_sq).mp (by
        simpa only [secondMomentMatrix_apply, Matrix.zero_apply, sq] using
          congrFun (congrFun hM i) i)).mono fun _ hω ↦ sq_eq_zero_iff.mp hω
  filter_upwards [ae_all_finset Finset.univ fun i _ ↦ hcoord i] with ω hω
  exact PiLp.ext fun i ↦ hω i (Finset.mem_univ i)

/-- `L^2(P)` uniqueness for the optimality criterion: if `U₁, U₂ ∈ L^2(P)` both satisfy the
criterion against their difference `U₁ - U₂` for a common nonzero scale `c ≠ 0`, then
`U₁ =ᵐ[P] U₂`. -/
theorem theorem_optprop_ae_unique {P : Measure Ω} [Fintype I₁] {U₁ U₂ : Ω → EuclideanSpace ℝ I₁}
    {D_diff : Matrix I₁ I₁ ℝ} {c : ℝ} (hU₁ : MemLp U₁ 2 P) (hU₂ : MemLp U₂ 2 P) (hc : c ≠ 0)
    (h1 : D_diff = c • crossSecondMomentMatrix P (fun ω ↦ U₁ ω - U₂ ω) U₁)
    (h2 : D_diff = c • crossSecondMomentMatrix P (fun ω ↦ U₁ ω - U₂ ω) U₂) :
    U₁ =ᵐ[P] U₂ := by
  have hcross_eq : crossSecondMomentMatrix P (fun ω ↦ U₁ ω - U₂ ω) U₁ =
      crossSecondMomentMatrix P (fun ω ↦ U₁ ω - U₂ ω) U₂ := by
    simpa [smul_smul, inv_mul_cancel₀ hc] using congrArg (fun M ↦ c⁻¹ • M) (h1.symm.trans h2)
  have hM0 : secondMomentMatrix P (fun ω ↦ U₁ ω - U₂ ω) = 0 := by
    ext i j; have hij := congrFun (congrFun hcross_eq i) j
    have hi1 : Integrable (fun ω ↦ (U₁ ω i - U₂ ω i) * U₁ ω j) P := ((memLp_coord (hU₁.sub hU₂)
      i).integrable_mul (memLp_coord hU₁ j)).congr (Eventually.of_forall fun _ ↦ rfl)
    have hi2 : Integrable (fun ω ↦ (U₁ ω i - U₂ ω i) * U₂ ω j) P := ((memLp_coord (hU₁.sub hU₂)
      i).integrable_mul (memLp_coord hU₂ j)).congr (Eventually.of_forall fun _ ↦ rfl)
    simp only [secondMomentMatrix_apply, crossSecondMomentMatrix_apply, PiLp.sub_apply,
      Matrix.zero_apply] at hij ⊢
    rw [show (fun ω ↦ (U₁ ω i - U₂ ω i) * (U₁ ω j - U₂ ω j)) = fun ω ↦
        (U₁ ω i - U₂ ω i) * U₁ ω j - (U₁ ω i - U₂ ω i) * U₂ ω j from funext fun _ ↦ mul_sub _ _ _,
      integral_sub hi1 hi2, hij, sub_self]
  exact (ae_eq_zero_of_secondMomentMatrix_eq_zero (hU₁.sub hU₂) hM0).mono
    fun _ hω ↦ sub_eq_zero.mp hω

/-- Riesz representation existence and uniqueness on any closed linear subspace `K` of
`Ω →₂[P] EuclideanSpace ℝ (Fin p)`. -/
theorem existsUnique_riesz_closedSubmodule {p : ℕ} {P : Measure Ω}
    (K : ClosedSubmodule ℝ (Ω →₂[P] EuclideanSpace ℝ (Fin p))) (ℓ : StrongDual ℝ K) :
    ∃! uOpt : K, ∀ u : K, ⟪(u : Ω →₂[P] EuclideanSpace ℝ (Fin p)),
      (uOpt : Ω →₂[P] EuclideanSpace ℝ (Fin p))⟫_ℝ = ℓ u := by
  let u₀ := (InnerProductSpace.toDual ℝ K).symm ℓ
  refine ⟨u₀, fun u ↦ (real_inner_comm _ _).trans (InnerProductSpace.toDual_symm_apply :
    ⟪u₀, u⟫_ℝ = ℓ u), fun uOpt' huOpt' ↦ ?_⟩
  have hzero : ⟪uOpt' - u₀, uOpt' - u₀⟫_ℝ = 0 := by
    have h1 : ⟪uOpt', uOpt' - u₀⟫_ℝ = ℓ (uOpt' - u₀) :=
      (real_inner_comm _ _).trans (huOpt' (uOpt' - u₀))
    have h2 : ⟪u₀, uOpt' - u₀⟫_ℝ = ℓ (uOpt' - u₀) := InnerProductSpace.toDual_symm_apply
    rw [inner_sub_left, h1, h2, sub_self]
  rwa [real_inner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at hzero

/-- Matrix-equivariant Riesz representation existence and uniqueness on any closed subspace `K` of
`Ω →₂[P] EuclideanSpace ℝ (Fin p)` closed under left multiplication by constant matrices. -/
theorem existsUnique_riesz_matrix_closedSubmodule {p : ℕ} {P : Measure Ω}
    (K : ClosedSubmodule ℝ (Ω →₂[P] EuclideanSpace ℝ (Fin p)))
    (hK_mul : ∀ (M : Matrix (Fin p) (Fin p) ℝ) (u : K),
      M.toEuclideanLin.toContinuousLinearMap.compLp (u : Ω →₂[P] EuclideanSpace ℝ (Fin p)) ∈ K)
    (T : K →ₗ[ℝ] Matrix (Fin p) (Fin p) ℝ) (hT_cont : Continuous fun u : K ↦ (T u).trace)
    (hT_mul : ∀ (M : Matrix (Fin p) (Fin p) ℝ) (u : K),
      T ⟨M.toEuclideanLin.toContinuousLinearMap.compLp
        (u : Ω →₂[P] EuclideanSpace ℝ (Fin p)), hK_mul M u⟩ = M * T u) {c : ℝ} (hc : c ≠ 0) :
    ∃! uOpt : K, ∀ u : K, T u = c • crossSecondMomentMatrix P
      (u : Ω →₂[P] EuclideanSpace ℝ (Fin p)) (uOpt : Ω →₂[P] EuclideanSpace ℝ (Fin p)) := by
  let ℓ : StrongDual ℝ K :=
    { toFun := fun u ↦ c⁻¹ * (T u).trace
      map_add' := fun u v ↦ by simp only [map_add, Matrix.trace_add, mul_add]
      map_smul' := fun r u ↦ by
        simp only [LinearMap.map_smul, Matrix.trace_smul, smul_eq_mul, RingHom.id_apply]; ring
      cont := continuous_const.mul hT_cont }
  obtain ⟨uOpt, huOpt, huniq⟩ := existsUnique_riesz_closedSubmodule K ℓ
  refine ⟨uOpt, fun u ↦ ?_, fun uOpt' huOpt' ↦ huniq uOpt' fun u ↦ ?_⟩
  · ext i j; let Eji : Matrix (Fin p) (Fin p) ℝ := Matrix.single j i 1
    let v : K := ⟨Eji.toEuclideanLin.toContinuousLinearMap.compLp
      (u : Ω →₂[P] EuclideanSpace ℝ (Fin p)), hK_mul Eji u⟩
    have hv_inner : ⟪(v : Ω →₂[P] EuclideanSpace ℝ (Fin p)),
        (uOpt : Ω →₂[P] EuclideanSpace ℝ (Fin p))⟫_ℝ = crossSecondMomentMatrix P
        (u : Ω →₂[P] EuclideanSpace ℝ (Fin p)) (uOpt : Ω →₂[P] EuclideanSpace ℝ (Fin p)) i j := by
      rw [MeasureTheory.L2.inner_def, crossSecondMomentMatrix_apply]; refine integral_congr_ae ?_
      filter_upwards [ContinuousLinearMap.coeFn_compLp Eji.toEuclideanLin.toContinuousLinearMap
        (u : Ω →₂[P] EuclideanSpace ℝ (Fin p))] with ω hω
      rw [hω, PiLp.inner_apply, Finset.sum_eq_single j]
      · simp only [RCLike.inner_apply, conj_trivial, LinearMap.coe_toContinuousLinearMap',
          Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
        rw [Finset.sum_eq_single i (fun l _ hli ↦ by
          simp [Eji, Matrix.single_apply_of_col_ne j j hli.symm (1 : ℝ)])
          (fun hi ↦ absurd (Finset.mem_univ i) hi)]; simp [Eji, mul_comm]
      · intro k _ hkj; simp only [RCLike.inner_apply, conj_trivial,
          LinearMap.coe_toContinuousLinearMap', Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
        rw [Finset.sum_eq_zero fun l _ ↦ by
          simp [Eji, Matrix.single_apply_of_row_ne hkj.symm i l (1 : ℝ)], mul_zero]
      · exact fun hj ↦ absurd (Finset.mem_univ j) hj
    have hv_trace : (T v).trace = T u i j := by
      rw [hT_mul Eji u, Matrix.trace]; simp only [Matrix.diag_apply, Eji]
      rw [Finset.sum_eq_single j (fun k _ hkj ↦ Matrix.single_mul_apply_of_ne (1 : ℝ) j i k k hkj
        (T u)) (fun hj ↦ absurd (Finset.mem_univ j) hj),
        Matrix.single_mul_apply_same (1 : ℝ) j i j (T u), one_mul]
    have hEq : crossSecondMomentMatrix P (u : Ω →₂[P] EuclideanSpace ℝ (Fin p))
        (uOpt : Ω →₂[P] EuclideanSpace ℝ (Fin p)) i j = c⁻¹ * T u i j := by
      simpa [hv_inner, hv_trace, ℓ] using huOpt v
    simp only [Matrix.smul_apply, smul_eq_mul]
    rw [hEq, ← mul_assoc, mul_inv_cancel₀ hc, one_mul]
  · have htr := congrArg Matrix.trace (huOpt' u)
    have hint : ∀ i ∈ Finset.univ, Integrable (fun ω ↦ (u : Ω →₂[P] EuclideanSpace ℝ (Fin p))
        ω i * (uOpt' : Ω →₂[P] EuclideanSpace ℝ (Fin p)) ω i) P := fun i _ ↦
      ((memLp_coord (Lp.memLp (u : Ω →₂[P] EuclideanSpace ℝ (Fin p))) i).integrable_mul
        (memLp_coord (Lp.memLp (uOpt' : Ω →₂[P] EuclideanSpace ℝ (Fin p))) i)).congr
        (Eventually.of_forall fun _ ↦ rfl)
    have hdiag : (crossSecondMomentMatrix P (u : Ω →₂[P] EuclideanSpace ℝ (Fin p))
        (uOpt' : Ω →₂[P] EuclideanSpace ℝ (Fin p))).trace = ⟪(u : Ω →₂[P] EuclideanSpace ℝ
          (Fin p)), (uOpt' : Ω →₂[P] EuclideanSpace ℝ (Fin p))⟫_ℝ := by
      simp only [Matrix.trace, Matrix.diag_apply, crossSecondMomentMatrix_apply]
      rw [MeasureTheory.L2.inner_def, ← integral_finsetSum Finset.univ hint]
      exact integral_congr_ae (Eventually.of_forall fun ω ↦ by
        simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
        exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _)
    rw [Matrix.trace_smul, smul_eq_mul, hdiag] at htr
    exact (eq_inv_mul_iff_mul_eq₀ hc).mpr htr.symm

end L2UniquenessAndRiesz

section QClassSubspaces

variable {K p : ℕ} {Ω Cov : Type*} [MeasurableSpace Ω] [MeasurableSpace Cov]
  (sys : CoarseSNMMProcess K Ω Cov) (γ : SNMMParamFn p Cov) (pMod : PropensityFn Cov)

lemma estFnG_add (q₁ q₂ : WeightFn p Cov) (ψ : EuclideanSpace ℝ (Fin p)) (ω : Ω) :
    estFnG sys γ pMod (fun m k hl ↦ q₁ m k hl + q₂ m k hl) ψ ω =
      estFnG sys γ pMod q₁ ψ ω + estFnG sys γ pMod q₂ ψ ω := by
  simp only [estFnG_def, smul_add, Finset.sum_add_distrib]

lemma estFnGStar_add (P : Measure Ω) (q₁ q₂ : WeightFn p Cov) (ψ : EuclideanSpace ℝ (Fin p))
    (ω : Ω) :
    estFnGStar sys P γ pMod (fun m k hl ↦ q₁ m k hl + q₂ m k hl) ψ ω =
      estFnGStar sys P γ pMod q₁ ψ ω + estFnGStar sys P γ pMod q₂ ψ ω := by
  simp only [estFnGStar_def, estFnGStarModel_def, smul_add, Finset.sum_add_distrib]

lemma estFnG_comp_matrix (q : WeightFn p Cov) (M : Matrix (Fin p) (Fin p) ℝ)
    (ψ : EuclideanSpace ℝ (Fin p)) (ω : Ω) :
    estFnG sys γ pMod (fun m k hl ↦ M.toEuclideanLin (q m k hl)) ψ ω =
      M.toEuclideanLin (estFnG sys γ pMod q ψ ω) := by
  simp only [estFnG_def, map_sum, map_smul]

lemma estFnGStar_comp_matrix (P : Measure Ω) (q : WeightFn p Cov) (M : Matrix (Fin p) (Fin p) ℝ)
    (ψ : EuclideanSpace ℝ (Fin p)) (ω : Ω) :
    estFnGStar sys P γ pMod (fun m k hl ↦ M.toEuclideanLin (q m k hl)) ψ ω =
      M.toEuclideanLin (estFnGStar sys P γ pMod q ψ ω) := by
  simp only [estFnGStar_def, estFnGStarModel_def, map_sum, map_smul]

omit sys γ pMod in
/-- Linear subspace of `L^2(P)` generated by a linear estimating-equation family `F q`. -/
def qClassSubmodule {P : Measure Ω}
    (F : WeightFn p Cov → Ω → EuclideanSpace ℝ (Fin p)) (h0 : ∀ ω, F (fun _ _ _ ↦ 0) ω = 0)
    (hadd : ∀ q₁ q₂ ω, F (fun m k hl ↦ q₁ m k hl + q₂ m k hl) ω = F q₁ ω + F q₂ ω)
    (hsmul : ∀ (c : ℝ) q ω, F (fun m k hl ↦ c • q m k hl) ω = c • F q ω) :
    Submodule ℝ (Ω →₂[P] EuclideanSpace ℝ (Fin p)) where
  carrier := {u | ∃ q : WeightFn p Cov,
    (∀ m ≤ K, ∀ k, m < k → k ≤ K + 1 → Measurable (q m k)) ∧
    (∀ m ≤ K, ∀ k, m < k → k ≤ K + 1 → ∃ C : ℝ, ∀ x, ‖q m k x‖ ≤ C) ∧
    (u : Ω → EuclideanSpace ℝ (Fin p)) =ᵐ[P] F q}
  zero_mem' := ⟨fun _ _ _ ↦ 0, fun _ _ _ _ _ ↦ measurable_const, fun _ _ _ _ _ ↦ ⟨0, by simp⟩,
    (Lp.coeFn_zero _ 2 P).trans (Eventually.of_forall fun ω ↦ by simp [h0])⟩
  add_mem' := by
    rintro u v ⟨q₁, hm₁, hb₁, hu⟩ ⟨q₂, hm₂, hb₂, hv⟩
    refine ⟨fun m k hl ↦ q₁ m k hl + q₂ m k hl, fun m hm k hmk hk ↦
      (hm₁ m hm k hmk hk).add (hm₂ m hm k hmk hk), fun m hm k hmk hk ↦ ?_, ?_⟩
    · obtain ⟨C₁, hC₁⟩ := hb₁ m hm k hmk hk; obtain ⟨C₂, hC₂⟩ := hb₂ m hm k hmk hk
      exact ⟨C₁ + C₂, fun x ↦ (norm_add_le _ _).trans (add_le_add (hC₁ x) (hC₂ x))⟩
    · filter_upwards [Lp.coeFn_add u v, hu, hv] with ω ha huω hvω
      simp only [Pi.add_apply] at ha; rw [ha, huω, hvω, hadd]
  smul_mem' := by
    rintro c u ⟨q, hqm, hb, hu⟩
    refine ⟨fun m k hl ↦ c • q m k hl, fun m hm k hmk hk ↦ (hqm m hm k hmk hk).const_smul c,
      fun m hm k hmk hk ↦ ?_, ?_⟩
    · obtain ⟨C, hC⟩ := hb m hm k hmk hk
      exact ⟨|c| * C, fun x ↦ by
        simpa [norm_smul] using mul_le_mul_of_nonneg_left (hC x) (abs_nonneg c)⟩
    · filter_upwards [Lp.coeFn_smul c u, hu] with ω hs huω
      simp only [Pi.smul_apply] at hs; rw [hs, huω, hsmul]

omit sys γ pMod in
private lemma qClass_mem_closure_mul {P : Measure Ω}
    (F : WeightFn p Cov → Ω → EuclideanSpace ℝ (Fin p)) (h0 : ∀ ω, F (fun _ _ _ ↦ 0) ω = 0)
    (hadd : ∀ q₁ q₂ ω, F (fun m k hl ↦ q₁ m k hl + q₂ m k hl) ω = F q₁ ω + F q₂ ω)
    (hsmul : ∀ (c : ℝ) q ω, F (fun m k hl ↦ c • q m k hl) ω = c • F q ω)
    (hmat : ∀ (M : Matrix (Fin p) (Fin p) ℝ) q ω,
      F (fun m k hl ↦ M.toEuclideanLin (q m k hl)) ω = M.toEuclideanLin (F q ω))
    (M : Matrix (Fin p) (Fin p) ℝ)
    (u : (qClassSubmodule (K := K) (P := P) F h0 hadd hsmul).closure) :
    M.toEuclideanLin.toContinuousLinearMap.compLp (u : Ω →₂[P] EuclideanSpace ℝ (Fin p)) ∈
      (qClassSubmodule (K := K) (P := P) F h0 hadd hsmul).closure := by
  let S := qClassSubmodule (K := K) (P := P) F h0 hadd hsmul
  have hle : S ≤ S.closure.comap (M.toEuclideanLin.toContinuousLinearMap.compLpL 2 P) := by
    rintro v ⟨q, hqm, hb, hv_ae⟩
    refine Submodule.le_topologicalClosure S ⟨fun m k hl ↦ M.toEuclideanLin (q m k hl),
      fun m hm k hmk hk ↦ M.toEuclideanLin.toContinuousLinearMap.continuous.measurable.comp
        (hqm m hm k hmk hk), fun m hm k hmk hk ↦ ?_, ?_⟩
    · obtain ⟨C, hC⟩ := hb m hm k hmk hk
      exact ⟨‖M.toEuclideanLin.toContinuousLinearMap‖ * C, fun x ↦
        (M.toEuclideanLin.toContinuousLinearMap.le_opNorm _).trans
          (mul_le_mul_of_nonneg_left (hC x) (norm_nonneg _))⟩
    · filter_upwards [M.toEuclideanLin.toContinuousLinearMap.coeFn_compLpL v, hv_ae] with
        ω hc hvω; exact hc.trans (by rw [hvω, hmat]; rfl)
  exact (Submodule.closure_le.mpr hle) u.2

/-- `L^2(P)` linear subspace generated by the `estFnG` estimating-equation class. -/
def estFnGSubmodule (P : Measure Ω) (ψ : EuclideanSpace ℝ (Fin p)) :
    Submodule ℝ (Ω →₂[P] EuclideanSpace ℝ (Fin p)) :=
  qClassSubmodule (K := K) (estFnG sys γ pMod · ψ) (fun _ ↦ by simp [estFnG_def])
    (fun q₁ q₂ ω ↦ estFnG_add sys γ pMod q₁ q₂ ψ ω) (fun c q ω ↦ estFnG_smul sys γ pMod q c ψ ω)

/-- Closed `L^2(P)` Hilbert subspace generated by the `estFnG` estimating-equation class. -/
def estFnGClosedSubmodule (P : Measure Ω) (ψ : EuclideanSpace ℝ (Fin p)) :
    ClosedSubmodule ℝ (Ω →₂[P] EuclideanSpace ℝ (Fin p)) :=
  (estFnGSubmodule sys γ pMod P ψ).closure
lemma estFnGClosedSubmodule_mul (P : Measure Ω)
    (ψ : EuclideanSpace ℝ (Fin p)) (M : Matrix (Fin p) (Fin p) ℝ)
    (u : estFnGClosedSubmodule sys γ pMod P ψ) :
    M.toEuclideanLin.toContinuousLinearMap.compLp
      (u : Ω →₂[P] EuclideanSpace ℝ (Fin p)) ∈ estFnGClosedSubmodule sys γ pMod P ψ :=
  qClass_mem_closure_mul (K := K) (estFnG sys γ pMod · ψ) _ _ _
    (fun M' q ω ↦ estFnG_comp_matrix sys γ pMod q M' ψ ω) M u

/-- Closed-subspace Riesz existence and uniqueness on `estFnGClosedSubmodule`. -/
theorem existsUnique_riesz_estFnG (P : Measure Ω)
    (ψ : EuclideanSpace ℝ (Fin p))
    (T : estFnGClosedSubmodule sys γ pMod P ψ →ₗ[ℝ] Matrix (Fin p) (Fin p) ℝ)
    (hT_cont : Continuous fun u ↦ (T u).trace)
    (hT_mul : ∀ (M : Matrix (Fin p) (Fin p) ℝ) (u : estFnGClosedSubmodule sys γ pMod P ψ),
      T ⟨M.toEuclideanLin.toContinuousLinearMap.compLp (u : Ω →₂[P] EuclideanSpace ℝ (Fin p)),
        estFnGClosedSubmodule_mul sys γ pMod P ψ M u⟩ = M * T u) {c : ℝ} (hc : c ≠ 0) :
    ∃! uOpt : estFnGClosedSubmodule sys γ pMod P ψ, ∀ u : estFnGClosedSubmodule sys γ pMod P ψ,
      T u = c • crossSecondMomentMatrix P
        (u : Ω →₂[P] EuclideanSpace ℝ (Fin p)) (uOpt : Ω →₂[P] EuclideanSpace ℝ (Fin p)) :=
  existsUnique_riesz_matrix_closedSubmodule (estFnGClosedSubmodule sys γ pMod P ψ)
    (estFnGClosedSubmodule_mul sys γ pMod P ψ) T hT_cont hT_mul hc

/-- `L^2(P)` linear subspace generated by the `estFnGStar` estimating-equation class. -/
def estFnGStarSubmodule (P : Measure Ω) (ψ : EuclideanSpace ℝ (Fin p)) :
    Submodule ℝ (Ω →₂[P] EuclideanSpace ℝ (Fin p)) :=
  qClassSubmodule (K := K) (estFnGStar sys P γ pMod · ψ)
    (fun _ ↦ by simp [estFnGStar_def, estFnGStarModel_def])
    (fun q₁ q₂ ω ↦ estFnGStar_add sys γ pMod P q₁ q₂ ψ ω)
    (fun c q ω ↦ estFnGStar_smul sys P γ pMod q c ψ ω)

/-- Closed `L^2(P)` Hilbert subspace generated by the `estFnGStar` estimating-equation class. -/
def estFnGStarClosedSubmodule (P : Measure Ω)
    (ψ : EuclideanSpace ℝ (Fin p)) :
    ClosedSubmodule ℝ (Ω →₂[P] EuclideanSpace ℝ (Fin p)) :=
  (estFnGStarSubmodule sys γ pMod P ψ).closure
lemma estFnGStarClosedSubmodule_mul (P : Measure Ω)
    (ψ : EuclideanSpace ℝ (Fin p)) (M : Matrix (Fin p) (Fin p) ℝ)
    (u : estFnGStarClosedSubmodule sys γ pMod P ψ) :
    M.toEuclideanLin.toContinuousLinearMap.compLp
      (u : Ω →₂[P] EuclideanSpace ℝ (Fin p)) ∈ estFnGStarClosedSubmodule sys γ pMod P ψ :=
  qClass_mem_closure_mul (K := K) (estFnGStar sys P γ pMod · ψ) _ _ _
    (fun M' q ω ↦ estFnGStar_comp_matrix sys γ pMod P q M' ψ ω) M u

/-- Closed-subspace Riesz existence and uniqueness on `estFnGStarClosedSubmodule`. -/
theorem existsUnique_riesz_estFnGStar (P : Measure Ω)
    (ψ : EuclideanSpace ℝ (Fin p))
    (T : estFnGStarClosedSubmodule sys γ pMod P ψ →ₗ[ℝ] Matrix (Fin p) (Fin p) ℝ)
    (hT_cont : Continuous fun u ↦ (T u).trace)
    (hT_mul : ∀ (M : Matrix (Fin p) (Fin p) ℝ) (u : estFnGStarClosedSubmodule sys γ pMod P ψ),
      T ⟨M.toEuclideanLin.toContinuousLinearMap.compLp (u : Ω →₂[P] EuclideanSpace ℝ (Fin p)),
        estFnGStarClosedSubmodule_mul sys γ pMod P ψ M u⟩ = M * T u) {c : ℝ} (hc : c ≠ 0) :
    ∃! uOpt : estFnGStarClosedSubmodule sys γ pMod P ψ,
      ∀ u : estFnGStarClosedSubmodule sys γ pMod P ψ, T u = c • crossSecondMomentMatrix P
        (u : Ω →₂[P] EuclideanSpace ℝ (Fin p)) (uOpt : Ω →₂[P] EuclideanSpace ℝ (Fin p)) :=
  existsUnique_riesz_matrix_closedSubmodule (estFnGStarClosedSubmodule sys γ pMod P ψ)
    (estFnGStarClosedSubmodule_mul sys γ pMod P ψ) T hT_cont hT_mul hc

end QClassSubspaces

section ConcreteOptimality

variable {K p : ℕ} {Ω Cov : Type*} [MeasurableSpace Ω] [MeasurableSpace Cov]
  (sys : CoarseSNMMProcess K Ω Cov)

/-- Sufficient optimality criterion applied to the `estFnG` class of estimating equations. -/
theorem theorem_optprop_estFnG [StandardBorelSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {γ : SNMMParamFn p Cov} {pMod : PropensityFn Cov} {q qOpt : WeightFn p Cov}
    {ψStar : EuclideanSpace ℝ (Fin p)} (Dq Dopt : Matrix (Fin p) (Fin p) ℝ) {c : ℝ} (hc : c ≠ 0)
    (hDq_unit : IsUnit Dq.det) (hDopt_unit : IsUnit Dopt.det) (hcons : IsConsistent sys)
    (hnuc : IsNoUnmeasuredConfounding sys P) (hmod : IsCorrectSNMMModel sys P γ ψStar)
    (hpMod : IsCorrectPropensityModel sys P pMod) (hγ_meas : ∀ m ≤ K, ∀ k, Measurable (γ ψStar m k))
    (hq_meas : ∀ m ≤ K, ∀ k, m < k → k ≤ K + 1 → Measurable (q m k))
    (hq_bdd : ∀ m ≤ K, ∀ k, m < k → k ≤ K + 1 → ∃ C : ℝ, ∀ x, ‖q m k x‖ ≤ C)
    (hqOpt_meas : ∀ m ≤ K, ∀ k, m < k → k ≤ K + 1 → Measurable (qOpt m k))
    (hqOpt_bdd : ∀ m ≤ K, ∀ k, m < k → k ≤ K + 1 → ∃ C : ℝ, ∀ x, ‖qOpt m k x‖ ≤ C)
    (hY0_lp : ∀ k ≤ K + 1, MemLp (sys.Y0 k) 2 P)
    (hYm_int : ∀ m k, m < k → k ≤ K + 1 → Integrable (sys.Ym m k) P)
    (hH_lp : ∀ k ≤ K + 1, MemLp (mimickingHParam sys γ ψStar k) 2 P)
    (hDq : Dq = c • crossSecondMomentMatrix P (estFnG sys γ pMod q ψStar)
      (estFnG sys γ pMod qOpt ψStar))
    (hDopt : Dopt = c • secondMomentMatrix P (estFnG sys γ pMod qOpt ψStar)) :
    sandwichVar Dopt (estFnCovMatrix P (estFnG sys γ pMod qOpt ψStar)) =
      (c * c)⁻¹ • (estFnCovMatrix P (estFnG sys γ pMod qOpt ψStar))⁻¹ ∧
    (sandwichVar Dq (estFnCovMatrix P (estFnG sys γ pMod q ψStar)) -
      sandwichVar Dopt (estFnCovMatrix P (estFnG sys γ pMod qOpt ψStar))).PosSemidef := by
  have hY0_int := fun k hk ↦ (hY0_lp k hk).integrable one_le_two
  have hH_int := fun k hk ↦ (hH_lp k hk).integrable one_le_two
  have hq_lp := memLp_estFnG sys hpMod hγ_meas hq_meas hq_bdd hH_lp
  have hqOpt_lp := memLp_estFnG sys hpMod hγ_meas hqOpt_meas hqOpt_bdd hH_lp
  rw [estFnCovMatrix_eq_secondMomentMatrix hq_lp (integral_estFnG_eq_zero sys hcons hnuc hmod
      hpMod hγ_meas hq_meas hq_bdd hY0_int hYm_int hH_int),
    estFnCovMatrix_eq_secondMomentMatrix hqOpt_lp (integral_estFnG_eq_zero sys hcons hnuc hmod
      hpMod hγ_meas hqOpt_meas hqOpt_bdd hY0_int hYm_int hH_int)]
  exact theorem_optprop_matrix hq_lp hqOpt_lp hc hDq hDopt hDq_unit hDopt_unit

/-- Sufficient optimality criterion applied to the `estFnGStar` class of doubly-robust estimating
equations. -/
theorem theorem_optprop_estFnGStar [StandardBorelSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {γ : SNMMParamFn p Cov} {pMod : PropensityFn Cov} {q qOpt : WeightFn p Cov}
    {ψStar : EuclideanSpace ℝ (Fin p)} (Dq Dopt : Matrix (Fin p) (Fin p) ℝ) {c : ℝ} (hc : c ≠ 0)
    (hDq_unit : IsUnit Dq.det) (hDopt_unit : IsUnit Dopt.det) (hcons : IsConsistent sys)
    (hnuc : IsNoUnmeasuredConfounding sys P) (hmod : IsCorrectSNMMModel sys P γ ψStar)
    (hpMod : IsCorrectPropensityModel sys P pMod) (hγ_meas : ∀ m ≤ K, ∀ k, Measurable (γ ψStar m k))
    (hq_meas : ∀ m ≤ K, ∀ k, m < k → k ≤ K + 1 → Measurable (q m k))
    (hq_bdd : ∀ m ≤ K, ∀ k, m < k → k ≤ K + 1 → ∃ C : ℝ, ∀ x, ‖q m k x‖ ≤ C)
    (hqOpt_meas : ∀ m ≤ K, ∀ k, m < k → k ≤ K + 1 → Measurable (qOpt m k))
    (hqOpt_bdd : ∀ m ≤ K, ∀ k, m < k → k ≤ K + 1 → ∃ C : ℝ, ∀ x, ‖qOpt m k x‖ ≤ C)
    (hY0_lp : ∀ k ≤ K + 1, MemLp (sys.Y0 k) 2 P)
    (hYm_int : ∀ m k, m < k → k ≤ K + 1 → Integrable (sys.Ym m k) P)
    (hH_lp : ∀ k ≤ K + 1, MemLp (mimickingHParam sys γ ψStar k) 2 P)
    (hDq : Dq = c • crossSecondMomentMatrix P (estFnGStar sys P γ pMod q ψStar)
      (estFnGStar sys P γ pMod qOpt ψStar))
    (hDopt : Dopt = c • secondMomentMatrix P (estFnGStar sys P γ pMod qOpt ψStar)) :
    sandwichVar Dopt (estFnCovMatrix P (estFnGStar sys P γ pMod qOpt ψStar)) =
      (c * c)⁻¹ • (estFnCovMatrix P (estFnGStar sys P γ pMod qOpt ψStar))⁻¹ ∧
    (sandwichVar Dq (estFnCovMatrix P (estFnGStar sys P γ pMod q ψStar)) -
      sandwichVar Dopt (estFnCovMatrix P (estFnGStar sys P γ pMod qOpt ψStar))).PosSemidef := by
  have hY0_int := fun k hk ↦ (hY0_lp k hk).integrable one_le_two
  have hH_int := fun k hk ↦ (hH_lp k hk).integrable one_le_two
  have hq_lp := memLp_estFnGStar sys hpMod hγ_meas hq_meas hq_bdd hH_lp
  have hqOpt_lp := memLp_estFnGStar sys hpMod hγ_meas hqOpt_meas hqOpt_bdd hH_lp
  rw [estFnCovMatrix_eq_secondMomentMatrix hq_lp (integral_estFnGStar_eq_zero sys hcons hnuc hmod
      hpMod hγ_meas hq_meas hq_bdd hY0_int hYm_int hH_int),
    estFnCovMatrix_eq_secondMomentMatrix hqOpt_lp (integral_estFnGStar_eq_zero sys hcons hnuc hmod
      hpMod hγ_meas hqOpt_meas hqOpt_bdd hY0_int hYm_int hH_int)]
  exact theorem_optprop_matrix hq_lp hqOpt_lp hc hDq hDopt hDq_unit hDopt_unit

/-- `L^2(P)` uniqueness within the `estFnG` class for solutions to the optimality criterion. -/
theorem theorem_optprop_estFnG_ae_unique {P : Measure Ω} [IsFiniteMeasure P]
    {γ : SNMMParamFn p Cov} {pMod : PropensityFn Cov} {q₁ q₂ : WeightFn p Cov}
    {ψStar : EuclideanSpace ℝ (Fin p)} (D_diff : Matrix (Fin p) (Fin p) ℝ) {c : ℝ}
    (hc : c ≠ 0) (hpMod : IsCorrectPropensityModel sys P pMod)
    (hγ_meas : ∀ m ≤ K, ∀ k, Measurable (γ ψStar m k))
    (hq₁_meas : ∀ m ≤ K, ∀ k, m < k → k ≤ K + 1 → Measurable (q₁ m k))
    (hq₁_bdd : ∀ m ≤ K, ∀ k, m < k → k ≤ K + 1 → ∃ C : ℝ, ∀ x, ‖q₁ m k x‖ ≤ C)
    (hq₂_meas : ∀ m ≤ K, ∀ k, m < k → k ≤ K + 1 → Measurable (q₂ m k))
    (hq₂_bdd : ∀ m ≤ K, ∀ k, m < k → k ≤ K + 1 → ∃ C : ℝ, ∀ x, ‖q₂ m k x‖ ≤ C)
    (hH_lp : ∀ k ≤ K + 1, MemLp (mimickingHParam sys γ ψStar k) 2 P)
    (h1 : D_diff = c • crossSecondMomentMatrix P (fun ω ↦ estFnG sys γ pMod q₁ ψStar ω -
      estFnG sys γ pMod q₂ ψStar ω) (estFnG sys γ pMod q₁ ψStar))
    (h2 : D_diff = c • crossSecondMomentMatrix P (fun ω ↦ estFnG sys γ pMod q₁ ψStar ω -
      estFnG sys γ pMod q₂ ψStar ω) (estFnG sys γ pMod q₂ ψStar)) :
    estFnG sys γ pMod q₁ ψStar =ᵐ[P] estFnG sys γ pMod q₂ ψStar :=
  theorem_optprop_ae_unique (memLp_estFnG sys hpMod hγ_meas hq₁_meas hq₁_bdd hH_lp)
    (memLp_estFnG sys hpMod hγ_meas hq₂_meas hq₂_bdd hH_lp) hc h1 h2

/-- `L^2(P)` uniqueness within `estFnGStar` for solutions to the optimality criterion. -/
theorem theorem_optprop_estFnGStar_ae_unique {P : Measure Ω} [IsFiniteMeasure P]
    {γ : SNMMParamFn p Cov} {pMod : PropensityFn Cov} {q₁ q₂ : WeightFn p Cov}
    {ψStar : EuclideanSpace ℝ (Fin p)} (D_diff : Matrix (Fin p) (Fin p) ℝ) {c : ℝ}
    (hc : c ≠ 0) (hpMod : IsCorrectPropensityModel sys P pMod)
    (hγ_meas : ∀ m ≤ K, ∀ k, Measurable (γ ψStar m k))
    (hq₁_meas : ∀ m ≤ K, ∀ k, m < k → k ≤ K + 1 → Measurable (q₁ m k))
    (hq₁_bdd : ∀ m ≤ K, ∀ k, m < k → k ≤ K + 1 → ∃ C : ℝ, ∀ x, ‖q₁ m k x‖ ≤ C)
    (hq₂_meas : ∀ m ≤ K, ∀ k, m < k → k ≤ K + 1 → Measurable (q₂ m k))
    (hq₂_bdd : ∀ m ≤ K, ∀ k, m < k → k ≤ K + 1 → ∃ C : ℝ, ∀ x, ‖q₂ m k x‖ ≤ C)
    (hH_lp : ∀ k ≤ K + 1, MemLp (mimickingHParam sys γ ψStar k) 2 P)
    (h1 : D_diff = c • crossSecondMomentMatrix P (fun ω ↦ estFnGStar sys P γ pMod q₁ ψStar ω -
      estFnGStar sys P γ pMod q₂ ψStar ω) (estFnGStar sys P γ pMod q₁ ψStar))
    (h2 : D_diff = c • crossSecondMomentMatrix P (fun ω ↦ estFnGStar sys P γ pMod q₁ ψStar ω -
      estFnGStar sys P γ pMod q₂ ψStar ω) (estFnGStar sys P γ pMod q₂ ψStar)) :
    estFnGStar sys P γ pMod q₁ ψStar =ᵐ[P] estFnGStar sys P γ pMod q₂ ψStar :=
  theorem_optprop_ae_unique (memLp_estFnGStar sys hpMod hγ_meas hq₁_meas hq₁_bdd hH_lp)
    (memLp_estFnGStar sys hpMod hγ_meas hq₂_meas hq₂_bdd hH_lp) hc h1 h2

omit [MeasurableSpace Cov] sys in
/-- Asymptotic Gaussian convergence and variance dominance for any pair of mean-zero `L^2(P)`
estimating functions `(U₁, U₂)` where `U₂` satisfies the optimality criterion. -/
theorem theorem_optprop_asymptotic_normal {P : Measure Ω} [IsProbabilityMeasure P]
    {U₁ U₂ : Ω → EuclideanSpace ℝ (Fin p)} {ψStar : EuclideanSpace ℝ (Fin p)}
    (D₁ D₂ : Matrix (Fin p) (Fin p) ℝ) {c : ℝ} (hc : c ≠ 0) (hD₁_unit : IsUnit D₁.det)
    (hD₂_unit : IsUnit D₂.det) (hU₁_lp : MemLp U₁ 2 P) (hU₂_lp : MemLp U₂ 2 P)
    (hU₁0 : ∫ ω, U₁ ω ∂P = 0) (hU₂0 : ∫ ω, U₂ ω ∂P = 0)
    (hD₁ : D₁ = c • crossSecondMomentMatrix P U₁ U₂) (hD₂ : D₂ = c • secondMomentMatrix P U₂)
    {ι Ω' ΩG : Type*} {Ωn : ι → Type*} [∀ i, MeasurableSpace (Ωn i)]
    {Pn : (i : ι) → Measure (Ωn i)} [∀ i, IsProbabilityMeasure (Pn i)] [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P'] [MeasurableSpace ΩG] {PG : Measure ΩG}
    [IsProbabilityMeasure PG] {l : Filter ι} [l.IsCountablyGenerated] {r : ι → ℝ}
    {Ψ₁ Ψ₂ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    {Ψ_est₁ Ψ_est₂ : (i : ι) → Ωn i → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    {ψ_hat₁ ψ_hat₂ : (i : ι) → Ωn i → EuclideanSpace ℝ (Fin p)}
    {Z₁ Z₂ : Ω' → EuclideanSpace ℝ (Fin p)} {W₁ W₂ : ΩG → EuclideanSpace ℝ (Fin p)}
    (hr : Tendsto r l atTop) (hΨ₁0 : Ψ₁ ψStar = 0) (hΨ₂0 : Ψ₂ ψStar = 0)
    (hΨ₁_deriv : HasFDerivAt Ψ₁ (Matrix.toEuclideanCLM (𝕜 := ℝ) D₁) ψStar)
    (hΨ₂_deriv : HasFDerivAt Ψ₂ (Matrix.toEuclideanCLM (𝕜 := ℝ) D₂) ψStar)
    (hψ₁_meas : ∀ i, AEMeasurable (ψ_hat₁ i) (Pn i))
    (hψ₂_meas : ∀ i, AEMeasurable (ψ_hat₂ i) (Pn i))
    (hψ₁_cons : ∀ ε > 0, Tendsto (fun i ↦ (Pn i).real {ω | ε ≤ ‖ψ_hat₁ i ω - ψStar‖}) l (𝓝 0))
    (hψ₂_cons : ∀ ε > 0, Tendsto (fun i ↦ (Pn i).real {ω | ε ≤ ‖ψ_hat₂ i ω - ψStar‖}) l (𝓝 0))
    (hZ₁_approx : ∀ ε > 0,
      Tendsto (fun i ↦ (Pn i).real {ω | ε ≤ ‖r i • Ψ_est₁ i ω (ψ_hat₁ i ω)‖}) l (𝓝 0))
    (hZ₂_approx : ∀ ε > 0,
      Tendsto (fun i ↦ (Pn i).real {ω | ε ≤ ‖r i • Ψ_est₂ i ω (ψ_hat₂ i ω)‖}) l (𝓝 0))
    (heq₁ : ∀ ε > 0, Tendsto (fun i ↦ (Pn i).real {ω | ε * ((r i)⁻¹ + ‖ψ_hat₁ i ω - ψStar‖) ≤
      ‖(Ψ_est₁ i ω (ψ_hat₁ i ω) - Ψ₁ (ψ_hat₁ i ω)) - (Ψ_est₁ i ω ψStar - Ψ₁ ψStar)‖}) l (𝓝 0))
    (heq₂ : ∀ ε > 0, Tendsto (fun i ↦ (Pn i).real {ω | ε * ((r i)⁻¹ + ‖ψ_hat₂ i ω - ψStar‖) ≤
      ‖(Ψ_est₂ i ω (ψ_hat₂ i ω) - Ψ₂ (ψ_hat₂ i ω)) - (Ψ_est₂ i ω ψStar - Ψ₂ ψStar)‖}) l (𝓝 0))
    (hCLT₁ : TendstoInDistribution (fun i ω ↦ r i • Ψ_est₁ i ω ψStar) l Z₁ Pn P')
    (hCLT₂ : TendstoInDistribution (fun i ω ↦ r i • Ψ_est₂ i ω ψStar) l Z₂ Pn P')
    (hZ₁ : HasLaw Z₁ (multivariateGaussian 0 (estFnCovMatrix P U₁)) P')
    (hZ₂ : HasLaw Z₂ (multivariateGaussian 0 (estFnCovMatrix P U₂)) P')
    (hW₁ : HasLaw W₁ (multivariateGaussian 0 (sandwichVar D₁ (estFnCovMatrix P U₁))) PG)
    (hW₂ : HasLaw W₂ (multivariateGaussian 0 ((c * c)⁻¹ • (estFnCovMatrix P U₂)⁻¹)) PG) :
    TendstoInDistribution (fun i ω ↦ r i • (ψ_hat₁ i ω - ψStar)) l W₁ Pn PG ∧
    TendstoInDistribution (fun i ω ↦ r i • (ψ_hat₂ i ω - ψStar)) l W₂ Pn PG ∧
    (sandwichVar D₁ (estFnCovMatrix P U₁) -
      sandwichVar D₂ (estFnCovMatrix P U₂)).PosSemidef := by
  have hS₁_eq := estFnCovMatrix_eq_secondMomentMatrix hU₁_lp hU₁0
  have hS₂_eq := estFnCovMatrix_eq_secondMomentMatrix hU₂_lp hU₂0
  obtain ⟨hinv, hdom⟩ := theorem_optprop_matrix hU₁_lp hU₂_lp hc hD₁ hD₂ hD₁_unit hD₂_unit
  rw [← hS₂_eq, sandwichVar_def] at hinv; rw [← hS₁_eq, ← hS₂_eq] at hdom
  exact ⟨tendstoInDistribution_huber_sandwich_multivariateGaussian hD₁_unit
      (hS₁_eq ▸ posSemidef_secondMomentMatrix hU₁_lp) hr hΨ₁0 hΨ₁_deriv hψ₁_meas hψ₁_cons
      hZ₁_approx heq₁ hCLT₁ hZ₁ hW₁,
    tendstoInDistribution_huber_sandwich_multivariateGaussian hD₂_unit
      (hS₂_eq ▸ posSemidef_secondMomentMatrix hU₂_lp) hr hΨ₂0 hΨ₂_deriv hψ₂_meas hψ₂_cons
      hZ₂_approx heq₂ hCLT₂ hZ₂ (hinv ▸ hW₂), hdom⟩

end ConcreteOptimality

end SufficientOptimalityCriterion

/-! ### 2. Cross-Product Reduction (`Lemma A\ref{gstarg}`) -/

section CrossProductReduction

variable {K p : ℕ} {Ω Cov : Type*} [MeasurableSpace Ω] [MeasurableSpace Cov]
  (sys : CoarseSNMMProcess K Ω Cov)

/-- Cross-product reduction: `E[G^*(q) G^*(\tilde{q})^T] = E[G^*(q) G(\tilde{q})^T]`
by orthogonality of `G^*(q)` to `G(\tilde{q}) - G^*(\tilde{q}) ∈ nuisanceScoreSpace`. -/
theorem lemma_gstarg [StandardBorelSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {γ : SNMMParamFn p Cov} {pMod : PropensityFn Cov} {q qTilde : WeightFn p Cov}
    {ψStar : EuclideanSpace ℝ (Fin p)} (hcons : IsConsistent sys)
    (hnuc : IsNoUnmeasuredConfounding sys P) (hmod : IsCorrectSNMMModel sys P γ ψStar)
    (hpMod : IsCorrectPropensityModel sys P pMod) (hγ_meas : ∀ m ≤ K, ∀ k, Measurable (γ ψStar m k))
    (hq_meas : ∀ m ≤ K, ∀ k, m < k → k ≤ K + 1 → Measurable (q m k))
    (hq_bdd : ∀ m ≤ K, ∀ k, m < k → k ≤ K + 1 → ∃ C : ℝ, ∀ x, ‖q m k x‖ ≤ C)
    (hqT_meas : ∀ m ≤ K, ∀ k, m < k → k ≤ K + 1 → Measurable (qTilde m k))
    (hqT_bdd : ∀ m ≤ K, ∀ k, m < k → k ≤ K + 1 → ∃ C : ℝ, ∀ x, ‖qTilde m k x‖ ≤ C)
    (hY0_lp : ∀ k ≤ K + 1, MemLp (sys.Y0 k) 2 P)
    (hYm_int : ∀ m k, m < k → k ≤ K + 1 → Integrable (sys.Ym m k) P)
    (hH_lp : ∀ k ≤ K + 1, MemLp (mimickingHParam sys γ ψStar k) 2 P) :
    crossSecondMomentMatrix P (estFnGStar sys P γ pMod q ψStar)
        (estFnGStar sys P γ pMod qTilde ψStar) =
      crossSecondMomentMatrix P (estFnGStar sys P γ pMod q ψStar)
        (estFnG sys γ pMod qTilde ψStar) := by
  have hStar_q := memLp_estFnGStar sys hpMod hγ_meas hq_meas hq_bdd hH_lp
  have hStar_qT := memLp_estFnGStar sys hpMod hγ_meas hqT_meas hqT_bdd hH_lp
  have hG_qT := memLp_estFnG sys hpMod hγ_meas hqT_meas hqT_bdd hH_lp
  have hmem := estFnG_sub_estFnGStar_mem_nuisanceScoreSpace sys (pMod := pMod) ψStar
    hqT_meas hqT_bdd hH_lp
  ext i j; simp only [crossSecondMomentMatrix_apply]
  have horth := integral_estFnGStar_mul_nuisance_eq_zero sys hcons hnuc hmod hpMod hγ_meas
    hq_meas hq_bdd hY0_lp hYm_int hH_lp hmem i j
  have h1 : Integrable (fun ω ↦ estFnGStar sys P γ pMod q ψStar ω i *
      estFnG sys γ pMod qTilde ψStar ω j) P :=
    ((memLp_coord hStar_q i).integrable_mul (memLp_coord hG_qT j)).congr
      (Eventually.of_forall fun _ ↦ rfl)
  have h2 : Integrable (fun ω ↦ estFnGStar sys P γ pMod q ψStar ω i *
      estFnGStar sys P γ pMod qTilde ψStar ω j) P :=
    ((memLp_coord hStar_q i).integrable_mul (memLp_coord hStar_qT j)).congr
      (Eventually.of_forall fun _ ↦ rfl)
  simp only [PiLp.sub_apply, mul_sub] at horth
  rw [integral_sub h1 h2, sub_eq_zero] at horth; exact horth.symm

lemma lemma_gstarg_self [StandardBorelSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {γ : SNMMParamFn p Cov} {pMod : PropensityFn Cov} {q : WeightFn p Cov}
    {ψStar : EuclideanSpace ℝ (Fin p)} (hcons : IsConsistent sys)
    (hnuc : IsNoUnmeasuredConfounding sys P) (hmod : IsCorrectSNMMModel sys P γ ψStar)
    (hpMod : IsCorrectPropensityModel sys P pMod) (hγ_meas : ∀ m ≤ K, ∀ k, Measurable (γ ψStar m k))
    (hq_meas : ∀ m ≤ K, ∀ k, m < k → k ≤ K + 1 → Measurable (q m k))
    (hq_bdd : ∀ m ≤ K, ∀ k, m < k → k ≤ K + 1 → ∃ C : ℝ, ∀ x, ‖q m k x‖ ≤ C)
    (hY0_lp : ∀ k ≤ K + 1, MemLp (sys.Y0 k) 2 P)
    (hYm_int : ∀ m k, m < k → k ≤ K + 1 → Integrable (sys.Ym m k) P)
    (hH_lp : ∀ k ≤ K + 1, MemLp (mimickingHParam sys γ ψStar k) 2 P) :
    secondMomentMatrix P (estFnGStar sys P γ pMod q ψStar) = crossSecondMomentMatrix P
      (estFnGStar sys P γ pMod q ψStar) (estFnG sys γ pMod q ψStar) :=
  lemma_gstarg sys hcons hnuc hmod hpMod hγ_meas hq_meas hq_bdd hq_meas hq_bdd hY0_lp hYm_int
    hH_lp

end CrossProductReduction

/-! ### 3. Homoscedasticity, Product-Moment Equivalence, and Rank Preservation -/

section Homoscedasticity

variable {K : ℕ} {Ω Cov : Type*} [MeasurableSpace Ω] [MeasurableSpace Cov]
  (sys : CoarseSNMMProcess K Ω Cov)

/-- Event-restricted conditional covariance `cov[H(k), H(s) | \overline{L}_m,
\overline{A}_{m-1} = 0]` (`Γ^m_{k,s}`) as a `sigmaL m`-measurable random variable. -/
def condCovH (P : Measure Ω) (H : ℕ → Ω → ℝ) (m k s : ℕ) : Ω → ℝ :=
  cov[H k, H s; P.restrict (sys.overlineAZero m) | sys.sigmaL m]
lemma condCovH_def (P : Measure Ω) (H : ℕ → Ω → ℝ) (m k s : ℕ) :
    condCovH sys P H m k s =
      cov[H k, H s; P.restrict (sys.overlineAZero m) | sys.sigmaL m] := rfl
lemma measurable_condCovH (P : Measure Ω) (H : ℕ → Ω → ℝ) (m k s : ℕ) :
    Measurable[MeasurableSpace.comap (sys.histL m) inferInstance] (condCovH sys P H m k s) :=
  stronglyMeasurable_condCov.measurable

/-- Doob–Dynkin measurable function `Γ^m_{k,s}(\overline{l}_m)` factoring `condCovH` through
observed covariate history `sys.histL m`. -/
def condCovHFn (P : Measure Ω) (H : ℕ → Ω → ℝ) (m k s : ℕ) : (Fin (m + 1) → Cov) → ℝ :=
  (Measurable.exists_eq_measurable_comp (measurable_condCovH sys P H m k s)).choose
lemma measurable_condCovHFn (P : Measure Ω) (H : ℕ → Ω → ℝ) (m k s : ℕ) :
    Measurable (condCovHFn sys P H m k s) :=
  (Measurable.exists_eq_measurable_comp (measurable_condCovH sys P H m k s)).choose_spec.1
lemma condCovH_eq_comp (P : Measure Ω) (H : ℕ → Ω → ℝ) (m k s : ℕ) :
    condCovH sys P H m k s = condCovHFn sys P H m k s ∘ sys.histL m :=
  (Measurable.exists_eq_measurable_comp (measurable_condCovH sys P H m k s)).choose_spec.2

/-- Homoscedasticity condition: for all `m ≤ K` and `k, s > m`,
`cov[H(k), H(s) | \overline{L}_m, \overline{A}_{m-1}=0, A_m]` does not depend on `A_m`. -/
def IsHomoscedastic (P : Measure Ω) (H : ℕ → Ω → ℝ) : Prop :=
  ∀ m ≤ K, ∀ k, m < k → k ≤ K + 1 → ∀ s, m < s → s ≤ K + 1 →
    cov[H k, H s; P.restrict (sys.overlineAZero m) | sys.sigmaH m]
      =ᵐ[P.restrict (sys.overlineAZero m)]
    cov[H k, H s; P.restrict (sys.overlineAZero m) | sys.sigmaG m]
lemma isHomoscedastic_def (P : Measure Ω) (H : ℕ → Ω → ℝ) :
    IsHomoscedastic sys P H = (∀ m ≤ K, ∀ k, m < k → k ≤ K + 1 → ∀ s, m < s → s ≤ K + 1 →
      cov[H k, H s; P.restrict (sys.overlineAZero m) | sys.sigmaH m]
        =ᵐ[P.restrict (sys.overlineAZero m)]
      cov[H k, H s; P.restrict (sys.overlineAZero m) | sys.sigmaG m]) := rfl
@[simp] lemma isHomoscedastic_iff {P : Measure Ω} {H : ℕ → Ω → ℝ} :
    IsHomoscedastic sys P H ↔ ∀ m ≤ K, ∀ k, m < k → k ≤ K + 1 → ∀ s, m < s → s ≤ K + 1 →
      cov[H k, H s; P.restrict (sys.overlineAZero m) | sys.sigmaH m]
        =ᵐ[P.restrict (sys.overlineAZero m)]
      cov[H k, H s; P.restrict (sys.overlineAZero m) | sys.sigmaG m] := Iff.rfl

private lemma condExp_restrict_sigmaL_ae_eq_sigmaG {P : Measure Ω} [IsFiniteMeasure P]
    (m : ℕ) {f : Ω → ℝ} (hf : Integrable f (P.restrict (sys.overlineAZero m))) :
    (P.restrict (sys.overlineAZero m))[f | sys.sigmaL m] =ᵐ[P.restrict (sys.overlineAZero m)]
      (P.restrict (sys.overlineAZero m))[f | sys.sigmaG m] := by
  have hm_set := measurableSet_overlineAZero sys m
  have hfi : Integrable ((sys.overlineAZero m).indicator f) P :=
    (integrable_indicator_iff hm_set).mpr hf
  have hind : ((sys.overlineAZero m).indicator f) =ᵐ[P.restrict (sys.overlineAZero m)] f := by
    filter_upwards [ae_restrict_mem hm_set] with ω hω; simp [Set.indicator_of_mem hω]
  exact ((condExpOn_def _ _ _ _).symm ▸ (condExp_congr_ae hind).symm).trans
    (((ae_eq_restrict_iff_indicator_ae_eq hm_set).mpr
        (condExpOn_overlineAZero_sigmaL_indicator_ae_eq sys m hfi)).trans
      ((condExp_restrict_ae_eq_restrict (sys.sigmaG_le m)
          (sys.measurableSet_overlineAZero_sigmaG m) hfi).symm.trans (condExp_congr_ae hind)))

lemma condCovH_ae_eq_condCov_sigmaG {P : Measure Ω} [IsFiniteMeasure P] {H : ℕ → Ω → ℝ}
    {m k s : ℕ} (hHk : MemLp (H k) 2 (P.restrict (sys.overlineAZero m)))
    (hHs : MemLp (H s) 2 (P.restrict (sys.overlineAZero m))) :
    condCovH sys P H m k s =ᵐ[P.restrict (sys.overlineAZero m)]
      cov[H k, H s; P.restrict (sys.overlineAZero m) | sys.sigmaG m] := by
  let μ := P.restrict (sys.overlineAZero m)
  filter_upwards [condCov_ae_eq_condExp_mul_sub_mul_condExp (sys.sigmaL_le m) hHk hHs,
    condCov_ae_eq_condExp_mul_sub_mul_condExp (sys.sigmaG_le m) hHk hHs,
    condExp_restrict_sigmaL_ae_eq_sigmaG sys m (hHk.integrable_mul hHs),
    condExp_restrict_sigmaL_ae_eq_sigmaG sys m (hHk.integrable one_le_two),
    condExp_restrict_sigmaL_ae_eq_sigmaG sys m (hHs.integrable one_le_two)] with
    ω hL hG hmul hk hs
  change cov[H k, H s; μ | sys.sigmaL m] ω = cov[H k, H s; μ | sys.sigmaG m] ω
  simp only [Pi.sub_apply, Pi.mul_apply] at hL hG hmul hk hs; rw [hL, hG, hmul, hk, hs]

theorem isHomoscedastic_iff_condCovHFn {P : Measure Ω} [IsFiniteMeasure P]
    {H : ℕ → Ω → ℝ} (hH : ∀ k ≤ K + 1, MemLp (H k) 2 P) :
    IsHomoscedastic sys P H ↔ ∀ m ≤ K, ∀ k, m < k → k ≤ K + 1 → ∀ s, m < s → s ≤ K + 1 →
      cov[H k, H s; P.restrict (sys.overlineAZero m) | sys.sigmaH m]
        =ᵐ[P.restrict (sys.overlineAZero m)]
      fun ω ↦ condCovHFn sys P H m k s (sys.histL m ω) := by
  refine ⟨fun hhom m hm k hmk hk s hms hs ↦ ?_, fun hfn m hm k hmk hk s hms hs ↦ ?_⟩
  · have hcomp : condCovH sys P H m k s = fun ω ↦ condCovHFn sys P H m k s (sys.histL m ω) :=
      condCovH_eq_comp sys P H m k s
    exact (hhom m hm k hmk hk s hms hs).trans (hcomp ▸ (condCovH_ae_eq_condCov_sigmaG sys (m := m)
      ((hH k hk).restrict (sys.overlineAZero m)) ((hH s hs).restrict (sys.overlineAZero m))).symm)
  · have hcomp : condCovH sys P H m k s = fun ω ↦ condCovHFn sys P H m k s (sys.histL m ω) :=
      condCovH_eq_comp sys P H m k s
    exact (hfn m hm k hmk hk s hms hs).trans (hcomp ▸ condCovH_ae_eq_condCov_sigmaG sys (m := m)
      ((hH k hk).restrict (sys.overlineAZero m)) ((hH s hs).restrict (sys.overlineAZero m)))

private lemma condCov_sigmaH_eq_sigmaG_iff_mul {P : Measure Ω} [IsFiniteMeasure P] {m : ℕ}
    {f g : Ω → ℝ} (hf : MemLp f 2 (P.restrict (sys.overlineAZero m)))
    (hg : MemLp g 2 (P.restrict (sys.overlineAZero m)))
    (hf1 : (P.restrict (sys.overlineAZero m))[f | sys.sigmaH m] =ᵐ[P.restrict
      (sys.overlineAZero m)] (P.restrict (sys.overlineAZero m))[f | sys.sigmaG m])
    (hg1 : (P.restrict (sys.overlineAZero m))[g | sys.sigmaH m] =ᵐ[P.restrict
      (sys.overlineAZero m)] (P.restrict (sys.overlineAZero m))[g | sys.sigmaG m]) :
    (cov[f, g; P.restrict (sys.overlineAZero m) | sys.sigmaH m]
      =ᵐ[P.restrict (sys.overlineAZero m)]
      cov[f, g; P.restrict (sys.overlineAZero m) | sys.sigmaG m]) ↔
    ((P.restrict (sys.overlineAZero m))[fun ω ↦ f ω * g ω | sys.sigmaH m]
      =ᵐ[P.restrict (sys.overlineAZero m)]
      (P.restrict (sys.overlineAZero m))[fun ω ↦ f ω * g ω | sys.sigmaG m]) := by
  let μ := P.restrict (sys.overlineAZero m)
  have hcovH := condCov_ae_eq_condExp_mul_sub_mul_condExp (sys.sigmaH_le m) hf hg
  have hcovG := condCov_ae_eq_condExp_mul_sub_mul_condExp (sys.sigmaG_le m) hf hg
  refine ⟨fun hcov ↦ ?_, fun hmul ↦ ?_⟩
  · filter_upwards [hcov, hcovH, hcovG, hf1, hg1] with ω h1 h2 h3 h4 h5
    simp only [Pi.sub_apply, Pi.mul_apply] at h2 h3
    have hsub := h2.symm.trans (h1.trans h3); rw [h4, h5] at hsub; exact sub_left_inj.mp hsub
  · filter_upwards [hmul, hcovH, hcovG, hf1, hg1] with ω h1 h2 h3 h4 h5
    have h1' : μ[f * g | sys.sigmaH m] ω = μ[f * g | sys.sigmaG m] ω := h1
    change cov[f, g; μ | sys.sigmaH m] ω = cov[f, g; μ | sys.sigmaG m] ω
    simp only [Pi.sub_apply, Pi.mul_apply] at h2 h3; rw [h2, h3, h1', h4, h5]

/-- Under consistency, no unmeasured confounding, correct SNMM specification, and `L^2(P)`
regularity, homoscedasticity holds iff `E[H(k) H(s) | \overline{L}_m, \overline{A}_{m-1}=0,
A_m] = E[H(k) H(s) | \overline{L}_m, \overline{A}_{m-1}=0]` a.e. on
`\overline{A}_{m-1} = \overline{0}`. -/
theorem isHomoscedastic_iff_condExp_mul_eq [StandardBorelSpace Ω] {p : ℕ} {P : Measure Ω}
    [IsFiniteMeasure P] {γ : SNMMParamFn p Cov} {ψStar : EuclideanSpace ℝ (Fin p)}
    (hcons : IsConsistent sys) (hnuc : IsNoUnmeasuredConfounding sys P)
    (hmod : IsCorrectSNMMModel sys P γ ψStar) (hγ_meas : ∀ m ≤ K, ∀ k, Measurable (γ ψStar m k))
    (hY0_int : ∀ k ≤ K + 1, Integrable (sys.Y0 k) P)
    (hYm_int : ∀ m k, m < k → k ≤ K + 1 → Integrable (sys.Ym m k) P)
    (hH_lp : ∀ k ≤ K + 1, MemLp (mimickingHParam sys γ ψStar k) 2 P) :
    IsHomoscedastic sys P (mimickingHParam sys γ ψStar) ↔
      ∀ m ≤ K, ∀ k, m < k → k ≤ K + 1 → ∀ s, m < s → s ≤ K + 1 →
        (P.restrict (sys.overlineAZero m))[fun ω ↦ mimickingHParam sys γ ψStar k ω *
            mimickingHParam sys γ ψStar s ω | sys.sigmaH m]
          =ᵐ[P.restrict (sys.overlineAZero m)]
        (P.restrict (sys.overlineAZero m))[fun ω ↦ mimickingHParam sys γ ψStar k ω *
            mimickingHParam sys γ ψStar s ω | sys.sigmaG m] := by
  have h1st : ∀ m ≤ K, ∀ k, m < k → k ≤ K + 1 →
      (P.restrict (sys.overlineAZero m))[mimickingHParam sys γ ψStar k | sys.sigmaH m]
        =ᵐ[P.restrict (sys.overlineAZero m)]
      (P.restrict (sys.overlineAZero m))[mimickingHParam sys γ ψStar k | sys.sigmaG m] := by
    intro m hm k hmk hk
    have hm_set := measurableSet_overlineAZero sys m
    have hHk_int := (hH_lp k hk).integrable one_le_two
    exact (condExp_restrict_ae_eq_restrict (sys.sigmaH_le m)
        (sys.measurableSet_overlineAZero_sigmaH m) hHk_int).trans
      (((ae_eq_restrict_iff_indicator_ae_eq hm_set).mpr
          (mimickingH_condExp_sigmaH_eq_Y0_sigmaG_ae sys hcons hnuc hmod hγ_meas hm hmk hk
            (hY0_int k hk) (fun j _ hjk ↦ hYm_int j k hjk hk) hHk_int)).trans
        (((ae_eq_restrict_iff_indicator_ae_eq hm_set).mpr
            (mimickingH_condExp_sigmaG_ae_eq sys hcons hmod hγ_meas hmk.le hk (hY0_int k hk)
              (fun j _ hjk ↦ hYm_int j k hjk hk) hHk_int)).symm.trans
          (condExp_restrict_ae_eq_restrict (sys.sigmaG_le m)
            (sys.measurableSet_overlineAZero_sigmaG m) hHk_int).symm))
  have hpair := fun m hm k hmk hk s hms hs ↦ condCov_sigmaH_eq_sigmaG_iff_mul sys
    ((hH_lp k hk).restrict (sys.overlineAZero m)) ((hH_lp s hs).restrict (sys.overlineAZero m))
    (h1st m hm k hmk hk) (h1st m hm s hms hs)
  exact ⟨fun h m hm k hmk hk s hms hs ↦ (hpair m hm k hmk hk s hms hs).mp (h m hm k hmk hk s
    hms hs), fun h m hm k hmk hk s hms hs ↦ (hpair m hm k hmk hk s hms hs).mpr (h m hm k hmk hk
    s hms hs)⟩

private lemma condExp_pair_sigmaH_ae_eq_sigmaG [StandardBorelSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {m k s : ℕ} (hCI : CondIndep (sys.sigmaG m)
      (MeasurableSpace.comap (sys.A m) inferInstance) (MeasurableSpace.comap
      (fun ω ↦ (sys.Y0 k ω, sys.Y0 s ω)) inferInstance) (sys.sigmaG_le m) P)
    {g : ℝ × ℝ → ℝ} (hg_m : Measurable g)
    (hg_int : Integrable (fun ω ↦ g (sys.Y0 k ω, sys.Y0 s ω)) P) :
    P[fun ω ↦ g (sys.Y0 k ω, sys.Y0 s ω) | sys.sigmaH m] =ᵐ[P]
      P[fun ω ↦ g (sys.Y0 k ω, sys.Y0 s ω) | sys.sigmaG m] := by
  have hm : Measurable[MeasurableSpace.comap (fun ω ↦ (sys.Y0 k ω, sys.Y0 s ω)) inferInstance]
      (fun ω ↦ g (sys.Y0 k ω, sys.Y0 s ω)) := by
    rw [measurable_iff_comap_le]
    change MeasurableSpace.comap (g ∘ fun ω ↦ (sys.Y0 k ω, sys.Y0 s ω)) inferInstance ≤ _
    rw [← MeasurableSpace.comap_comp]; exact MeasurableSpace.comap_mono hg_m.comap_le
  rw [sys.sigmaH_eq_comap_A_sup_sigmaG m]
  exact condExp_sup_eq_of_condIndep (sys.measurable_A m).comap_le (sys.sigmaG_le m)
    ((sys.measurable_Y0 k).prodMk (sys.measurable_Y0 s)).comap_le hCI hm hg_int

private lemma condExp_restrict_sigmaH_eq_sigmaG_of_ae {P : Measure Ω} [IsFiniteMeasure P]
    {m : ℕ} {f Y : Ω → ℝ} (hf : f =ᵐ[P] Y) (hYi : Integrable Y P)
    (hce : P[Y | sys.sigmaH m] =ᵐ[P] P[Y | sys.sigmaG m]) :
    (P.restrict (sys.overlineAZero m))[f | sys.sigmaH m] =ᵐ[P.restrict (sys.overlineAZero m)]
      (P.restrict (sys.overlineAZero m))[f | sys.sigmaG m] := by
  have h1 := condExp_restrict_ae_eq_restrict (sys.sigmaH_le m)
    (sys.measurableSet_overlineAZero_sigmaH m) (hYi.congr hf.symm)
  have h2 : P[f | sys.sigmaH m] =ᵐ[P.restrict (sys.overlineAZero m)] P[f | sys.sigmaG m] :=
    ae_restrict_of_ae ((condExp_congr_ae hf).trans (hce.trans (condExp_congr_ae hf.symm)))
  have h3 := (condExp_restrict_ae_eq_restrict (sys.sigmaG_le m)
    (sys.measurableSet_overlineAZero_sigmaG m) (hYi.congr hf.symm)).symm
  exact h1.trans (h2.trans h3)

/-- Rank-preservation remark (product conditional expectation): if `H(k) = Y_k^{(∅)}` `P`-a.e.
and `(Y_k^{(∅)}, Y_s^{(∅)})` is conditionally independent of `A_m` given
`(\overline{L}_m, \overline{A}_{m-1})`, then the conditional product expectation does not depend
on `A_m`. -/
theorem rankPreservation_condExp_mul_eq [StandardBorelSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {H : ℕ → Ω → ℝ}
    (hH_rp : ∀ k ≤ K + 1, H k =ᵐ[P] sys.Y0 k) (hY0_lp : ∀ k ≤ K + 1, MemLp (sys.Y0 k) 2 P)
    (hnuc_pair : ∀ m ≤ K, ∀ k, m < k → k ≤ K + 1 → ∀ s, m < s → s ≤ K + 1 →
      CondIndep (sys.sigmaG m) (MeasurableSpace.comap (sys.A m) inferInstance)
        (MeasurableSpace.comap (fun ω ↦ (sys.Y0 k ω, sys.Y0 s ω)) inferInstance)
        (sys.sigmaG_le m) P) :
    ∀ m ≤ K, ∀ k, m < k → k ≤ K + 1 → ∀ s, m < s → s ≤ K + 1 →
      (P.restrict (sys.overlineAZero m))[fun ω ↦ H k ω * H s ω | sys.sigmaH m]
        =ᵐ[P.restrict (sys.overlineAZero m)]
      (P.restrict (sys.overlineAZero m))[fun ω ↦ H k ω * H s ω | sys.sigmaG m] :=
  fun m hm k hmk hk s hms hs ↦
    let hY_int : Integrable (fun ω ↦ sys.Y0 k ω * sys.Y0 s ω) P :=
      ((hY0_lp k hk).integrable_mul (hY0_lp s hs)).congr (Eventually.of_forall fun _ ↦ rfl)
    condExp_restrict_sigmaH_eq_sigmaG_of_ae sys
      (by filter_upwards [hH_rp k hk, hH_rp s hs] with ω hkω hsω; rw [hkω, hsω]) hY_int
      (condExp_pair_sigmaH_ae_eq_sigmaG sys (hnuc_pair m hm k hmk hk s hms hs)
        (continuous_fst.mul continuous_snd).measurable hY_int)

/-- Rank-preservation remark (homoscedasticity): if `H(k) = Y_k^{(∅)}` `P`-a.e. and
`(Y_k^{(∅)}, Y_s^{(∅)})` is conditionally independent of `A_m` given
`(\overline{L}_m, \overline{A}_{m-1})`, then `IsHomoscedastic sys P H` holds. -/
theorem isHomoscedastic_of_rankPreservation [StandardBorelSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {H : ℕ → Ω → ℝ}
    (hH_rp : ∀ k ≤ K + 1, H k =ᵐ[P] sys.Y0 k) (hY0_lp : ∀ k ≤ K + 1, MemLp (sys.Y0 k) 2 P)
    (hnuc_pair : ∀ m ≤ K, ∀ k, m < k → k ≤ K + 1 → ∀ s, m < s → s ≤ K + 1 →
      CondIndep (sys.sigmaG m) (MeasurableSpace.comap (sys.A m) inferInstance)
        (MeasurableSpace.comap (fun ω ↦ (sys.Y0 k ω, sys.Y0 s ω)) inferInstance)
        (sys.sigmaG_le m) P) : IsHomoscedastic sys P H := fun m hm k hmk hk s hms hs ↦
  (condCov_sigmaH_eq_sigmaG_iff_mul sys (((hY0_lp k hk).ae_eq (hH_rp k hk).symm).restrict _)
    (((hY0_lp s hs).ae_eq (hH_rp s hs).symm).restrict _)
    (condExp_restrict_sigmaH_eq_sigmaG_of_ae sys (hH_rp k hk)
      ((hY0_lp k hk).integrable one_le_two)
      (condExp_pair_sigmaH_ae_eq_sigmaG sys (hnuc_pair m hm k hmk hk s hms hs)
        continuous_fst.measurable ((hY0_lp k hk).integrable one_le_two)))
    (condExp_restrict_sigmaH_eq_sigmaG_of_ae sys (hH_rp s hs)
      ((hY0_lp s hs).integrable one_le_two)
      (condExp_pair_sigmaH_ae_eq_sigmaG sys (hnuc_pair m hm k hmk hk s hms hs)
        continuous_snd.measurable ((hY0_lp s hs).integrable one_le_two)))).mpr
    (rankPreservation_condExp_mul_eq sys hH_rp hY0_lp hnuc_pair m hm k hmk hk s hms hs)

end Homoscedasticity

end Papers.arxiv_2106_12677

end
