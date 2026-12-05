module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tareq Y. Al-Naffouri, Muhammad Moinuddin,
   Anum Ali, "Mean-square Analysis of the NLMS Algorithm", arXiv:2108.03721 (v1),
   https://arxiv.org/abs/2108.03721. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
public import TauCeti.Probability.Distributions.Exponential.Basic
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Independence
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Modulus

/-!
# Core Definitions and Foundational Identities for NLMS Mean-Square Analysis

This module defines the quadratic forms, Lagrange partial-fraction weights, Euler Beta and Gauss
hypergeometric integrals, proper circular complex Gaussian laws, isotropic unit-norm random
vectors, whitened quadratic-ratio random variables, and multidimensional input moment matrices used
in the mean-square analysis of the Normalized Least-Mean-Square (NLMS) adaptive filtering algorithm
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2108_03721.vecNormSq`, `Papers.arxiv_2108_03721.quadForm`,
  `Papers.arxiv_2108_03721.diagQuadForm`, `Papers.arxiv_2108_03721.complexDiag`,
  `Papers.arxiv_2108_03721.unitStep`.
* `Papers.arxiv_2108_03721.eigRatio`, `Papers.arxiv_2108_03721.lagrangeWeight`,
  `Papers.arxiv_2108_03721.sum_pow_div_prod_sub`,
  `Papers.arxiv_2108_03721.sum_lagrangeWeight_eq_one`,
  `Papers.arxiv_2108_03721.sum_lagrangeWeight_div_eq_zero`,
  `Papers.arxiv_2108_03721.sum_lagrangeWeight_div_sq_eq_zero`,
  `Papers.arxiv_2108_03721.lagrangeWeight_eq_det_form`.
* `Papers.arxiv_2108_03721.paperBeta`, `Papers.arxiv_2108_03721.paperBeta_eq_gamma_div`,
  `Papers.arxiv_2108_03721.eulerHypergeom`,
  `Papers.arxiv_2108_03721.eulerHypergeom_eq_ordinaryHypergeometric`.
* `Papers.arxiv_2108_03721.stdComplexGaussian`,
  `Papers.arxiv_2108_03721.diagComplexGaussian`, `Papers.arxiv_2108_03721.whitenMap`,
  `Papers.arxiv_2108_03721.map_normSq_stdComplexGaussian`,
  `Papers.arxiv_2108_03721.map_normSq_diagComplexGaussian`,
  `Papers.arxiv_2108_03721.isotropicVec`, `Papers.arxiv_2108_03721.map_unitary_isotropicVec`.
* `Papers.arxiv_2108_03721.rvSk`, `Papers.arxiv_2108_03721.sigmaPair`,
  `Papers.arxiv_2108_03721.rvSkkbar`, `Papers.arxiv_2108_03721.rvZk`,
  `Papers.arxiv_2108_03721.rvR`, `Papers.arxiv_2108_03721.rvAk`.
* `Papers.arxiv_2108_03721.momentAComplex`, `Papers.arxiv_2108_03721.momentA`,
  `Papers.arxiv_2108_03721.momentB`, `Papers.arxiv_2108_03721.momentCComplex`,
  `Papers.arxiv_2108_03721.momentC`, `Papers.arxiv_2108_03721.momentF`,
  `Papers.arxiv_2108_03721.whitenedAComplex`, `Papers.arxiv_2108_03721.whitenedA`,
  `Papers.arxiv_2108_03721.whitenedB`, `Papers.arxiv_2108_03721.whitenedCComplex`,
  `Papers.arxiv_2108_03721.whitenedC`.

## Source correspondence

* `Report_v2.tex` (`arXiv:2108.03721v1`, Sections II–IV):
  - Section II, Eq. (6)–(7), (9):
    `vecNormSq`, `quadForm`, `diagQuadForm`, `complexDiag`, `momentAComplex`, `momentA`,
    `momentB`, `momentCComplex`, `momentC`, `momentF`.
  - Section III, Eq. (10)–(11), (13), (15)–(17), Tables 2–3:
    `stdComplexGaussian`, `diagComplexGaussian`, `whitenMap`, `whitenedAComplex`, `whitenedA`,
    `whitenedB`, `whitenedCComplex`, `whitenedC`, `rvSk`, `rvSkkbar`, `rvZk`, `rvR`,
    `normSq_mul_div_sq_eq_rvSkkbar`, `normSq_div_sq_eq_rvZk`, `whitenedA_diag_eq`,
    `whitenedB_diag_eq`, `whitenedB_offDiag_eq`, `whitenedC_diag_eq_of_integrable`.
  - Section IV, Eq. (18), (23), (26), (36), (40), (46)–(47):
    `unitStep`, `isotropicVec`, `sigmaPair`, `rvSkkbar_eq_isotropic_ratio`, `eigRatio`,
    `lagrangeWeight`, `sum_lagrangeWeight_eq_one`, `sum_lagrangeWeight_div_eq_zero`,
    `sum_lagrangeWeight_div_sq_eq_zero`, `lagrangeWeight_eq_det_form`, `rvAk`,
    `rvZk_whiten_eq_ak`, `paperBeta`, `eulerHypergeom`.

## Formalization notes

None.
-/

public section

noncomputable section

open Finset Filter MeasureTheory ProbabilityTheory Polynomial
open scoped ComplexOrder Interval Matrix Topology

namespace Papers.arxiv_2108_03721

/-! ### 1. Quadratic forms, step function, Lagrange weights, and special functions -/

/-- Squared Euclidean norm $\sum_{k} |u_k|^2$ of a complex vector $u \in \mathbb{C}^M$. -/
def vecNormSq {M : ℕ} (u : Fin M → ℂ) : ℝ := ∑ k, ‖u k‖ ^ 2

theorem vecNormSq_def {M : ℕ} (u : Fin M → ℂ) : vecNormSq u = ∑ k, ‖u k‖ ^ 2 := by rfl

@[simp] theorem vecNormSq_zero {M : ℕ} : vecNormSq (0 : Fin M → ℂ) = 0 := by simp [vecNormSq]

theorem vecNormSq_nonneg {M : ℕ} (u : Fin M → ℂ) : 0 ≤ vecNormSq u :=
  sum_nonneg fun _ _ ↦ sq_nonneg _

@[simp] theorem vecNormSq_eq_zero_iff {M : ℕ} {u : Fin M → ℂ} : vecNormSq u = 0 ↔ u = 0 := by
  rw [vecNormSq, sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  simp [funext_iff]

theorem vecNormSq_pos_of_ne_zero {M : ℕ} {u : Fin M → ℂ} (hu : u ≠ 0) : 0 < vecNormSq u :=
  lt_of_le_of_ne (vecNormSq_nonneg u) (Ne.symm (vecNormSq_eq_zero_iff.not.mpr hu))

@[simp] theorem vecNormSq_smul {M : ℕ} (c : ℂ) (u : Fin M → ℂ) :
    vecNormSq (c • u) = ‖c‖ ^ 2 * vecNormSq u := by
  simp only [vecNormSq, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, ← mul_sum]

@[simp] theorem vecNormSq_real_smul {M : ℕ} (c : ℝ) (u : Fin M → ℂ) :
    vecNormSq (c • u) = c ^ 2 * vecNormSq u := by
  change vecNormSq ((c : ℂ) • u) = c ^ 2 * vecNormSq u
  rw [vecNormSq_smul, Complex.norm_real, Real.norm_eq_abs, sq_abs]

theorem star_dotProduct_self_eq_vecNormSq {M : ℕ} (u : Fin M → ℂ) :
    star u ⬝ᵥ u = (vecNormSq u : ℂ) := by
  simp only [dotProduct, Pi.star_apply, Complex.star_def, vecNormSq, Complex.ofReal_sum]
  exact sum_congr rfl fun k _ ↦ by rw [Complex.conj_mul', Complex.ofReal_pow]

/-- Unitary invariance of `vecNormSq`: $\|U u\|^2 = \|u\|^2$ for $U \in \mathrm{U}(M)$. -/
@[simp] theorem vecNormSq_mulVec_of_unitary {M : ℕ} {U : Matrix (Fin M) (Fin M) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin M) ℂ) (u : Fin M → ℂ) :
    vecNormSq (U *ᵥ u) = vecNormSq u := by
  apply Complex.ofReal_injective
  rw [← star_dotProduct_self_eq_vecNormSq, ← star_dotProduct_self_eq_vecNormSq,
    Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
    ← Matrix.star_eq_conjTranspose, Matrix.mem_unitaryGroup_iff'.mp hU, Matrix.vecMul_one]

/-- Real part of the Hermitian quadratic form $x^* D x$ associated with $D \in M_M(\mathbb{C})$. -/
def quadForm {M : ℕ} (D : Matrix (Fin M) (Fin M) ℂ) (x : Fin M → ℂ) : ℝ :=
  (star x ⬝ᵥ D *ᵥ x).re

theorem quadForm_def {M : ℕ} (D : Matrix (Fin M) (Fin M) ℂ) (x : Fin M → ℂ) :
    quadForm D x = (star x ⬝ᵥ D *ᵥ x).re := by rfl

@[simp] theorem quadForm_zero_right {M : ℕ} (D : Matrix (Fin M) (Fin M) ℂ) : quadForm D 0 = 0 := by
  simp [quadForm]

@[simp] theorem quadForm_zero_left {M : ℕ} (x : Fin M → ℂ) :
    quadForm (0 : Matrix (Fin M) (Fin M) ℂ) x = 0 := by simp [quadForm]

@[simp] theorem quadForm_one {M : ℕ} (x : Fin M → ℂ) :
    quadForm (1 : Matrix (Fin M) (Fin M) ℂ) x = vecNormSq x := by
  rw [quadForm, Matrix.one_mulVec, star_dotProduct_self_eq_vecNormSq, Complex.ofReal_re]

/-- Diagonal real-weighted quadratic form $\|x\|_\sigma^2 = \sum_k \sigma_k |x_k|^2$. -/
def diagQuadForm {M : ℕ} (σ : Fin M → ℝ) (x : Fin M → ℂ) : ℝ := ∑ k, σ k * ‖x k‖ ^ 2

theorem diagQuadForm_def {M : ℕ} (σ : Fin M → ℝ) (x : Fin M → ℂ) :
    diagQuadForm σ x = ∑ k, σ k * ‖x k‖ ^ 2 := by rfl

@[simp] theorem diagQuadForm_zero_right {M : ℕ} (σ : Fin M → ℝ) : diagQuadForm σ 0 = 0 := by
  simp [diagQuadForm]

@[simp] theorem diagQuadForm_zero_left {M : ℕ} (x : Fin M → ℂ) : diagQuadForm 0 x = 0 := by
  simp [diagQuadForm]

@[simp] theorem diagQuadForm_one_eq_vecNormSq {M : ℕ} (x : Fin M → ℂ) :
    diagQuadForm 1 x = vecNormSq x := by simp [diagQuadForm, vecNormSq]

theorem diagQuadForm_add {M : ℕ} (σ τ : Fin M → ℝ) (x : Fin M → ℂ) :
    diagQuadForm (σ + τ) x = diagQuadForm σ x + diagQuadForm τ x := by
  simp [diagQuadForm, add_mul, sum_add_distrib]

theorem diagQuadForm_sub {M : ℕ} (σ τ : Fin M → ℝ) (x : Fin M → ℂ) :
    diagQuadForm (σ - τ) x = diagQuadForm σ x - diagQuadForm τ x := by
  simp [diagQuadForm, sub_mul, sum_sub_distrib]

theorem diagQuadForm_smul_left {M : ℕ} (c : ℝ) (σ : Fin M → ℝ) (x : Fin M → ℂ) :
    diagQuadForm (c • σ) x = c * diagQuadForm σ x := by simp [diagQuadForm, mul_assoc, mul_sum]

@[simp] theorem diagQuadForm_smul_right {M : ℕ} (σ : Fin M → ℝ) (c : ℂ) (x : Fin M → ℂ) :
    diagQuadForm σ (c • x) = ‖c‖ ^ 2 * diagQuadForm σ x := by
  simp only [diagQuadForm, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, mul_sum]
  exact sum_congr rfl fun k _ ↦ by ring

@[simp] theorem diagQuadForm_real_smul_right {M : ℕ} (σ : Fin M → ℝ) (c : ℝ) (x : Fin M → ℂ) :
    diagQuadForm σ (c • x) = c ^ 2 * diagQuadForm σ x := by
  change diagQuadForm σ ((c : ℂ) • x) = c ^ 2 * diagQuadForm σ x
  rw [diagQuadForm_smul_right, Complex.norm_real, Real.norm_eq_abs, sq_abs]

theorem diagQuadForm_nonneg {M : ℕ} {σ : Fin M → ℝ} (hσ : ∀ k, 0 ≤ σ k) (x : Fin M → ℂ) :
    0 ≤ diagQuadForm σ x :=
  sum_nonneg fun k _ ↦ mul_nonneg (hσ k) (sq_nonneg _)

theorem diagQuadForm_eq_zero_iff_of_pos {M : ℕ} {σ : Fin M → ℝ} (hσ : ∀ k, 0 < σ k)
    {x : Fin M → ℂ} : diagQuadForm σ x = 0 ↔ x = 0 := by
  rw [diagQuadForm, sum_eq_zero_iff_of_nonneg (fun k _ ↦ mul_nonneg (hσ k).le (sq_nonneg _))]
  refine ⟨fun h ↦ funext fun k ↦ ?_, fun h ↦ by subst h; simp⟩
  rcases mul_eq_zero.mp (h k (mem_univ k)) with h0 | hx
  · exact absurd h0 (hσ k).ne'
  · exact norm_eq_zero.mp (sq_eq_zero_iff.mp hx)

/-- Strict positivity of $\|x\|_\sigma^2$ when all weights $\sigma_k > 0$ and $x \neq 0$. -/
theorem diagQuadForm_pos_of_ne_zero {M : ℕ} {σ : Fin M → ℝ} (hσ : ∀ k, 0 < σ k)
    {x : Fin M → ℂ} (hx : x ≠ 0) : 0 < diagQuadForm σ x :=
  lt_of_le_of_ne (diagQuadForm_nonneg (fun k ↦ (hσ k).le) x)
    (Ne.symm ((diagQuadForm_eq_zero_iff_of_pos hσ).not.mpr hx))

@[fun_prop] theorem measurable_vecNormSq {M : ℕ} : Measurable (vecNormSq (M := M)) := by
  unfold vecNormSq; fun_prop

@[fun_prop] theorem measurable_diagQuadForm {M : ℕ} (lam : Fin M → ℝ) :
    Measurable (diagQuadForm lam) := by unfold diagQuadForm; fun_prop

/-- Complex diagonal matrix $\mathrm{diag}(\lambda_1, \dots, \lambda_M) \in M_M(\mathbb{C})$
associated with real diagonal entries $\lambda : \mathrm{Fin}\,M \to \mathbb{R}$. -/
def complexDiag {M : ℕ} (lam : Fin M → ℝ) : Matrix (Fin M) (Fin M) ℂ :=
  Matrix.diagonal (fun k ↦ (lam k : ℂ))

theorem complexDiag_def {M : ℕ} (lam : Fin M → ℝ) :
    complexDiag lam = Matrix.diagonal (fun k ↦ (lam k : ℂ)) := by rfl

@[simp] theorem complexDiag_apply_same {M : ℕ} (lam : Fin M → ℝ) (k : Fin M) :
    complexDiag lam k k = (lam k : ℂ) := by simp [complexDiag]

theorem complexDiag_apply_ne {M : ℕ} (lam : Fin M → ℝ) {k j : Fin M} (h : k ≠ j) :
    complexDiag lam k j = 0 := by simp [complexDiag, h]

@[simp] theorem complexDiag_one {M : ℕ} : complexDiag (1 : Fin M → ℝ) = 1 := by simp [complexDiag]

@[simp] theorem complexDiag_conjTranspose {M : ℕ} (lam : Fin M → ℝ) :
    (complexDiag lam)ᴴ = complexDiag lam := by
  ext i j; by_cases h : i = j <;> simp [complexDiag, h, Ne.symm]

theorem isHermitian_complexDiag {M : ℕ} (lam : Fin M → ℝ) : (complexDiag lam).IsHermitian :=
  complexDiag_conjTranspose lam

@[simp] theorem quadForm_complexDiag {M : ℕ} (lam : Fin M → ℝ) (x : Fin M → ℂ) :
    quadForm (complexDiag lam) x = diagQuadForm lam x := by
  simp only [quadForm, complexDiag, Matrix.mulVec_diagonal, dotProduct, Pi.star_apply,
    Complex.star_def, diagQuadForm, Complex.re_sum]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [show (starRingEnd ℂ) (x k) * (↑(lam k) * x k) = ↑(lam k) * ((starRingEnd ℂ) (x k) * x k)
    by ring, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]

@[simp] theorem posSemidef_complexDiag_iff {M : ℕ} {lam : Fin M → ℝ} :
    (complexDiag lam).PosSemidef ↔ ∀ k, 0 ≤ lam k := by
  simp [complexDiag, Matrix.posSemidef_diagonal_iff, Complex.nonneg_iff]

@[simp] theorem posDef_complexDiag_iff {M : ℕ} {lam : Fin M → ℝ} :
    (complexDiag lam).PosDef ↔ ∀ k, 0 < lam k := by
  simp [complexDiag, Matrix.posDef_diagonal_iff, Complex.pos_iff]

@[simp] theorem det_complexDiag {M : ℕ} (lam : Fin M → ℝ) :
    (complexDiag lam).det = ↑(∏ k, lam k) := by simp [complexDiag, Matrix.det_diagonal]

/-- Strict Heaviside unit-step function $\tilde{u}(t) = \mathbf{1}_{(0, \infty)}(t)$. -/
def unitStep (t : ℝ) : ℝ := if 0 < t then 1 else 0

theorem unitStep_def (t : ℝ) : unitStep t = if 0 < t then 1 else 0 := by rfl

@[simp] theorem unitStep_of_pos {t : ℝ} (ht : 0 < t) : unitStep t = 1 := ite_eq_left ht

@[simp] theorem unitStep_of_nonpos {t : ℝ} (ht : t ≤ 0) : unitStep t = 0 :=
  ite_eq_right (not_lt.mpr ht)

theorem unitStep_nonneg (t : ℝ) : 0 ≤ unitStep t := by rw [unitStep]; split_ifs <;> norm_num

theorem unitStep_le_one (t : ℝ) : unitStep t ≤ 1 := by rw [unitStep]; split_ifs <;> norm_num

/-- Ratio $\lambda_{ij} = \lambda_i / \lambda_j$ of two eigenvalue entries. -/
def eigRatio {M : ℕ} (lam : Fin M → ℝ) (i j : Fin M) : ℝ := lam i / lam j

theorem eigRatio_def {M : ℕ} (lam : Fin M → ℝ) (i j : Fin M) :
    eigRatio lam i j = lam i / lam j := by rfl

@[simp] theorem eigRatio_self {M : ℕ} {lam : Fin M → ℝ} (i : Fin M) (hi : lam i ≠ 0) :
    eigRatio lam i i = 1 := div_self hi

/-- Lagrange partial-fraction weight
$p_i = \lambda_i^{M - 1} / \prod_{j \neq i} (\lambda_i - \lambda_j)$. -/
def lagrangeWeight {M : ℕ} (lam : Fin M → ℝ) (i : Fin M) : ℝ :=
  lam i ^ (M - 1) / ∏ j ∈ Finset.univ.erase i, (lam i - lam j)

theorem lagrangeWeight_def {M : ℕ} (lam : Fin M → ℝ) (i : Fin M) :
    lagrangeWeight lam i = lam i ^ (M - 1) / ∏ j ∈ Finset.univ.erase i, (lam i - lam j) := by rfl

/-- Exact Euler–Lagrange partial-fraction sum identity: for distinct nodes $c_i$ on
$\mathrm{Fin}\,M$ and $d < M$, $\sum_i c_i^d / \prod_{j \neq i} (c_i - c_j)$ equals $1$ when
$d = M - 1$ and $0$ otherwise. -/
theorem sum_pow_div_prod_sub {M d : ℕ} {c : Fin M → ℝ} (hc : Function.Injective c) (hd : d < M) :
    (∑ i : Fin M, c i ^ d / ∏ j ∈ Finset.univ.erase i, (c i - c j)) =
      if d = M - 1 then 1 else 0 := by
  have hdeg : ((X : ℝ[X]) ^ d).degree < #(Finset.univ : Finset (Fin M)) := by
    rw [degree_X_pow, card_fin]; exact_mod_cast hd
  have hcoeff := Lagrange.coeff_eq_sum (s := (Finset.univ : Finset (Fin M))) hc.injOn hdeg
  rw [card_fin, coeff_X_pow] at hcoeff
  have hsymm : (if M - 1 = d then (1 : ℝ) else 0) = if d = M - 1 then 1 else 0 := by
    by_cases h1 : d = M - 1 <;> simp [h1, eq_comm]
  rw [← hsymm, hcoeff]
  exact sum_congr rfl fun i _ ↦ by rw [eval_pow, eval_X]

/-- The Lagrange weights sum to $1$: $\sum_{i=1}^M p_i = 1$ for $M \ge 1$ and distinct
$\lambda_i$. -/
theorem sum_lagrangeWeight_eq_one {M : ℕ} (hM : 1 ≤ M) {lam : Fin M → ℝ}
    (hlam : Function.Injective lam) : ∑ i, lagrangeWeight lam i = 1 := by
  simp only [lagrangeWeight]
  rw [sum_pow_div_prod_sub hlam (by omega), ite_eq_left rfl]

/-- First inverse-eigenvalue cancellation identity $\sum_{i=1}^M p_i / \lambda_i = 0$ for $M \ge 2$
and nonzero distinct $\lambda_i$. -/
theorem sum_lagrangeWeight_div_eq_zero {M : ℕ} (hM : 2 ≤ M) {lam : Fin M → ℝ}
    (hlam : Function.Injective lam) (hnez : ∀ i, lam i ≠ 0) :
    ∑ i, lagrangeWeight lam i / lam i = 0 := by
  have hrew : ∀ i : Fin M, lagrangeWeight lam i / lam i =
      lam i ^ (M - 2) / ∏ j ∈ Finset.univ.erase i, (lam i - lam j) := fun i ↦ by
    rw [lagrangeWeight, div_div, mul_comm _ (lam i),
      show lam i ^ (M - 1) = lam i * lam i ^ (M - 2) by
        rw [← pow_succ', show M - 2 + 1 = M - 1 by omega],
      mul_div_mul_left _ _ (hnez i)]
  simp_rw [hrew]
  rw [sum_pow_div_prod_sub hlam (by omega), ite_eq_right (by omega)]

/-- Second inverse-eigenvalue cancellation identity $\sum_{i=1}^M p_i / \lambda_i^2 = 0$ for
$M \ge 3$ and nonzero distinct $\lambda_i$. -/
theorem sum_lagrangeWeight_div_sq_eq_zero {M : ℕ} (hM : 3 ≤ M) {lam : Fin M → ℝ}
    (hlam : Function.Injective lam) (hnez : ∀ i, lam i ≠ 0) :
    ∑ i, lagrangeWeight lam i / lam i ^ 2 = 0 := by
  have hrew : ∀ i : Fin M, lagrangeWeight lam i / lam i ^ 2 =
      lam i ^ (M - 3) / ∏ j ∈ Finset.univ.erase i, (lam i - lam j) := fun i ↦ by
    rw [lagrangeWeight, div_div, mul_comm _ (lam i ^ 2),
      show lam i ^ (M - 1) = lam i ^ 2 * lam i ^ (M - 3) by
        rw [← pow_add, show 2 + (M - 3) = M - 1 by omega],
      mul_div_mul_left _ _ (pow_ne_zero 2 (hnez i))]
  simp_rw [hrew]
  rw [sum_pow_div_prod_sub hlam (by omega), ite_eq_right (by omega)]

/-- Determinant-ratio representation of the Lagrange weight:
$p_m = \lambda_m^M / (|\Lambda| \prod_{i \neq m} (\lambda_{mi} - 1))$ when all
$\lambda_j \neq 0$. -/
theorem lagrangeWeight_eq_det_form {M : ℕ} {lam : Fin M → ℝ} (hnez : ∀ j, lam j ≠ 0) (m : Fin M) :
    lagrangeWeight lam m =
      lam m ^ M / ((∏ j, lam j) * ∏ i ∈ Finset.univ.erase m, (eigRatio lam m i - 1)) := by
  rcases eq_or_ne M 0 with rfl | hM0
  · exact Fin.elim0 m
  have hM : 1 ≤ M := Nat.pos_of_ne_zero hM0
  have hprod_split : (∏ j, lam j) = lam m * ∏ i ∈ Finset.univ.erase m, lam i :=
    (mul_prod_erase univ lam (mem_univ m)).symm
  have herase : (∏ i ∈ Finset.univ.erase m, lam i) *
      (∏ i ∈ Finset.univ.erase m, (eigRatio lam m i - 1)) =
      ∏ i ∈ Finset.univ.erase m, (lam m - lam i) := by
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun i _ ↦ ?_
    rw [eigRatio]; have hi := hnez i; field_simp [hi]
  rw [hprod_split, mul_assoc, herase,
    show lam m ^ M = lam m * lam m ^ (M - 1) by rw [← pow_succ', Nat.sub_add_cancel hM],
    lagrangeWeight, mul_div_mul_left _ _ (hnez m)]

/-- Euler's Beta integral $B(x, y) = \int_0^1 t^{x - 1} (1 - t)^{y - 1}\,dt$. -/
def paperBeta (x y : ℝ) : ℝ := ∫ t in (0 : ℝ)..1, t ^ (x - 1) * (1 - t) ^ (y - 1)

theorem paperBeta_def (x y : ℝ) :
    paperBeta x y = ∫ t in (0 : ℝ)..1, t ^ (x - 1) * (1 - t) ^ (y - 1) := by rfl

/-- Gamma-quotient formula $B(x, y) = \Gamma(x)\Gamma(y) / \Gamma(x + y)$ for $x, y > 0$. -/
theorem paperBeta_eq_gamma_div {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    paperBeta x y = Real.Gamma x * Real.Gamma y / Real.Gamma (x + y) := by
  rw [paperBeta, TauCeti.integral_rpow_mul_one_sub_rpow hx hy]; rfl

@[simp] theorem paperBeta_one_one : paperBeta 1 1 = 1 := by
  rw [paperBeta_eq_gamma_div one_pos one_pos, Real.Gamma_one, show (1 : ℝ) + 1 = 2 by norm_num,
    Real.Gamma_two]; norm_num

@[simp] theorem paperBeta_one_two : paperBeta 1 2 = 1 / 2 := by
  rw [paperBeta_eq_gamma_div one_pos two_pos, Real.Gamma_one, Real.Gamma_two,
    show (1 : ℝ) + 2 = 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num), Real.Gamma_two]
  norm_num

@[simp] theorem paperBeta_two_one : paperBeta 2 1 = 1 / 2 := by
  rw [paperBeta_eq_gamma_div two_pos one_pos, Real.Gamma_one, Real.Gamma_two,
    Real.Gamma_add_one (by norm_num), Real.Gamma_two]; norm_num

@[simp] theorem paperBeta_two_two : paperBeta 2 2 = 1 / 6 := by
  have hG3 : Real.Gamma 3 = 2 := by
    rw [show (3 : ℝ) = 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num), Real.Gamma_two]
    norm_num
  have hG4 : Real.Gamma 4 = 6 := by
    rw [show (4 : ℝ) = 3 + 1 by norm_num, Real.Gamma_add_one (by norm_num), hG3]; norm_num
  rw [paperBeta_eq_gamma_div two_pos two_pos, Real.Gamma_two, show (2 : ℝ) + 2 = 4 by norm_num, hG4]
  norm_num

/-- Euler's integral representation of the Gauss hypergeometric function
${}_2F_1(\alpha, \beta; \gamma; z) = \frac{1}{B(\beta, \gamma - \beta)}
\int_0^1 t^{\beta - 1} (1 - t)^{\gamma - \beta - 1} (1 - t z)^{-\alpha}\,dt$. -/
def eulerHypergeom (α β γ z : ℝ) : ℝ :=
  (1 / paperBeta β (γ - β)) *
    ∫ t in (0 : ℝ)..1, t ^ (β - 1) * (1 - t) ^ (γ - β - 1) * (1 - t * z) ^ (-α)

theorem eulerHypergeom_def (α β γ z : ℝ) :
    eulerHypergeom α β γ z =
      (1 / paperBeta β (γ - β)) *
        ∫ t in (0 : ℝ)..1, t ^ (β - 1) * (1 - t) ^ (γ - β - 1) * (1 - t * z) ^ (-α) := by rfl

/-- Agreement between `eulerHypergeom` and Mathlib's `ordinaryHypergeometric` on
$0 < \beta < \gamma$ and $|z| < 1$. -/
theorem eulerHypergeom_eq_ordinaryHypergeometric (α : ℝ) {β γ z : ℝ}
    (hβ : 0 < β) (hβγ : β < γ) (hz : |z| < 1) :
    eulerHypergeom α β γ z = ordinaryHypergeometric α β γ z := by
  rw [ordinaryHypergeometric_symm α β γ z,
    Real.ordinaryHypergeometric_eq_euler_integral α hβ hβγ hz, eulerHypergeom,
    paperBeta_eq_gamma_div hβ (sub_pos.mpr hβγ), show β + (γ - β) = γ by ring, one_div_div]
  exact congrArg _ (intervalIntegral.integral_congr fun t _ ↦ by rw [mul_comm t z])

/-! ### 2. Circular complex Gaussian and isotropic random vector carriers -/

/-- Standard circular complex Gaussian measure $\mathcal{CN}(0, I_M)$ on $\mathbb{C}^M$. -/
def stdComplexGaussian (M : ℕ) : Measure (Fin M → ℂ) :=
  TauCeti.Probability.properComplexGaussianMeasure 0 (1 : Matrix (Fin M) (Fin M) ℂ)

theorem stdComplexGaussian_def (M : ℕ) :
    stdComplexGaussian M =
      TauCeti.Probability.properComplexGaussianMeasure 0 (1 : Matrix (Fin M) (Fin M) ℂ) := by rfl

instance instIsProbabilityMeasureStdComplexGaussian (M : ℕ) :
    IsProbabilityMeasure (stdComplexGaussian M) := by
  rw [stdComplexGaussian_def]; infer_instance

/-- Centered circular complex Gaussian measure $\mathcal{CN}(0, \Lambda)$ with diagonal covariance
$\Lambda = \mathrm{diag}(\lambda_1, \dots, \lambda_M)$ on $\mathbb{C}^M$. -/
def diagComplexGaussian {M : ℕ} (lam : Fin M → ℝ) : Measure (Fin M → ℂ) :=
  TauCeti.Probability.properComplexGaussianMeasure 0 (complexDiag lam)

theorem diagComplexGaussian_def {M : ℕ} (lam : Fin M → ℝ) :
    diagComplexGaussian lam =
      TauCeti.Probability.properComplexGaussianMeasure 0 (complexDiag lam) := by rfl

instance instIsProbabilityMeasureDiagComplexGaussian {M : ℕ} (lam : Fin M → ℝ) :
    IsProbabilityMeasure (diagComplexGaussian lam) := by
  rw [diagComplexGaussian_def]; infer_instance

@[simp] theorem diagComplexGaussian_one (M : ℕ) :
    diagComplexGaussian (1 : Fin M → ℝ) = stdComplexGaussian M := by
  simp [diagComplexGaussian, stdComplexGaussian]

/-- Diagonal coloring map $\bar{u} \mapsto (\sqrt{\lambda_k}\,\bar{u}_k)_k$ relating standard and
diagonal-covariance circular complex Gaussians. -/
def whitenMap {M : ℕ} (lam : Fin M → ℝ) (ubar : Fin M → ℂ) : Fin M → ℂ :=
  fun k ↦ (Real.sqrt (lam k) : ℂ) * ubar k

theorem whitenMap_def {M : ℕ} (lam : Fin M → ℝ) (ubar : Fin M → ℂ) :
    whitenMap lam ubar = fun k ↦ (Real.sqrt (lam k) : ℂ) * ubar k := by rfl

@[simp] theorem whitenMap_apply {M : ℕ} (lam : Fin M → ℝ) (ubar : Fin M → ℂ) (k : Fin M) :
    whitenMap lam ubar k = (Real.sqrt (lam k) : ℂ) * ubar k := by rfl

@[fun_prop] theorem measurable_whitenMap {M : ℕ} (lam : Fin M → ℝ) : Measurable (whitenMap lam) :=
  by unfold whitenMap; fun_prop

theorem whitenMap_eq_mulVec {M : ℕ} (lam : Fin M → ℝ) (ubar : Fin M → ℂ) :
    whitenMap lam ubar = complexDiag (fun k ↦ Real.sqrt (lam k)) *ᵥ ubar := by
  ext k; simp [whitenMap, complexDiag, Matrix.mulVec_diagonal]

theorem norm_sq_whitenMap_apply {M : ℕ} {lam : Fin M → ℝ} (hlam : ∀ k, 0 ≤ lam k)
    (ubar : Fin M → ℂ) (k : Fin M) :
    ‖whitenMap lam ubar k‖ ^ 2 = lam k * ‖ubar k‖ ^ 2 := by
  rw [whitenMap_apply, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    mul_pow, Real.sq_sqrt (hlam k)]

/-- Squared norm after `whitenMap` equals the $\Lambda$-weighted quadratic form:
$\|\mathrm{whitenMap}(\lambda, \bar{u})\|^2 = \|\bar{u}\|_\Lambda^2$ when $\lambda_k \ge 0$. -/
@[simp] theorem vecNormSq_whitenMap {M : ℕ} {lam : Fin M → ℝ} (hlam : ∀ k, 0 ≤ lam k)
    (ubar : Fin M → ℂ) :
    vecNormSq (whitenMap lam ubar) = diagQuadForm lam ubar := by
  simp only [vecNormSq, diagQuadForm, norm_sq_whitenMap_apply hlam]

/-- Pushing $\mathcal{CN}(0, I_M)$ forward along `whitenMap` produces $\mathcal{CN}(0, \Lambda)$
for $\lambda_k \ge 0$. -/
@[simp] theorem map_whitenMap_stdComplexGaussian {M : ℕ} {lam : Fin M → ℝ}
    (hlam : ∀ k, 0 ≤ lam k) :
    (stdComplexGaussian M).map (whitenMap lam) = diagComplexGaussian lam := by
  let L : Matrix (Fin M) (Fin M) ℂ := complexDiag (fun k ↦ Real.sqrt (lam k))
  have hfun : whitenMap lam = fun z ↦ L *ᵥ z + 0 := by
    ext z k; rw [whitenMap_eq_mulVec]; simp [L]
  have hcov : L * (1 : Matrix (Fin M) (Fin M) ℂ) * Lᴴ = complexDiag lam := by
    rw [Matrix.mul_one, show Lᴴ = L from complexDiag_conjTranspose _]
    dsimp only [L, complexDiag]
    rw [Matrix.diagonal_mul_diagonal]
    congr 1; ext i
    rw [← Complex.ofReal_mul, ← sq, Real.sq_sqrt (hlam i)]
  rw [stdComplexGaussian, diagComplexGaussian, hfun,
    TauCeti.Probability.map_affine_properComplexGaussianMeasure 0 Matrix.PosSemidef.one L 0,
    Matrix.mulVec_zero, add_zero, hcov]

/-- Coordinatewise phase multiplication $z \mapsto (\varepsilon_k z_k)_k$. -/
def phaseFlip {M : ℕ} (ε : Fin M → ℂ) (z : Fin M → ℂ) : Fin M → ℂ := fun k ↦ ε k * z k

theorem phaseFlip_def {M : ℕ} (ε : Fin M → ℂ) (z : Fin M → ℂ) :
    phaseFlip ε z = fun k ↦ ε k * z k := by rfl

@[simp] theorem phaseFlip_apply {M : ℕ} (ε : Fin M → ℂ) (z : Fin M → ℂ) (k : Fin M) :
    phaseFlip ε z k = ε k * z k := by rfl

@[fun_prop] theorem measurable_phaseFlip {M : ℕ} (ε : Fin M → ℂ) : Measurable (phaseFlip ε) := by
  unfold phaseFlip; fun_prop

@[simp] theorem vecNormSq_phaseFlip {M : ℕ} {ε : Fin M → ℂ} (hε : ∀ k, ‖ε k‖ = 1)
    (z : Fin M → ℂ) : vecNormSq (phaseFlip ε z) = vecNormSq z := by
  simp [vecNormSq, phaseFlip, hε]

@[simp] theorem diagQuadForm_phaseFlip {M : ℕ} (σ : Fin M → ℝ) {ε : Fin M → ℂ}
    (hε : ∀ k, ‖ε k‖ = 1) (z : Fin M → ℂ) :
    diagQuadForm σ (phaseFlip ε z) = diagQuadForm σ z := by
  simp [diagQuadForm, phaseFlip, hε]

/-- Coordinatewise unit-modulus phase multiplication preserves $\mathcal{CN}(0, \Lambda)$. -/
theorem map_phaseFlip_diagComplexGaussian {M : ℕ} (lam : Fin M → ℝ) {ε : Fin M → ℂ}
    (hε : ∀ k, ‖ε k‖ = 1) :
    (diagComplexGaussian lam).map (phaseFlip ε) = diagComplexGaussian lam := by
  rw [diagComplexGaussian]
  by_cases hC : (complexDiag lam).PosSemidef
  · let L : Matrix (Fin M) (Fin M) ℂ := Matrix.diagonal ε
    have hfun : phaseFlip ε = fun z ↦ L *ᵥ z + 0 := by
      ext z k; simp [L, phaseFlip, Matrix.mulVec_diagonal]
    have hcov : L * complexDiag lam * Lᴴ = complexDiag lam := by
      simp only [L, complexDiag, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
      congr 1; ext k
      have hk : ε k * star (ε k) = 1 := by
        rw [mul_comm, Complex.star_def]
        simpa only [hε k, one_pow, Complex.ofReal_one] using Complex.conj_mul' (ε k)
      calc ε k * (lam k : ℂ) * star (ε k) = (lam k : ℂ) * (ε k * star (ε k)) := by ring
        _ = (lam k : ℂ) := by rw [hk, mul_one]
    rw [hfun, TauCeti.Probability.map_affine_properComplexGaussianMeasure 0 hC L 0,
      Matrix.mulVec_zero, add_zero, hcov]
  · rw [TauCeti.Probability.properComplexGaussianMeasure_of_not_posSemidef 0 hC,
      Measure.map_dirac' (measurable_phaseFlip ε)]
    congr 1; ext k; simp [phaseFlip]

/-- Coordinatewise unit-modulus phase multiplication preserves $\mathcal{CN}(0, I_M)$. -/
theorem map_phaseFlip_stdComplexGaussian {M : ℕ} {ε : Fin M → ℂ} (hε : ∀ k, ‖ε k‖ = 1) :
    (stdComplexGaussian M).map (phaseFlip ε) = stdComplexGaussian M := by
  rw [← diagComplexGaussian_one M]
  exact map_phaseFlip_diagComplexGaussian 1 hε

/-- Unitary invariance of the standard circular complex Gaussian measure $\mathcal{CN}(0, I_M)$. -/
theorem map_unitary_stdComplexGaussian {M : ℕ} {U : Matrix (Fin M) (Fin M) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin M) ℂ) :
    (stdComplexGaussian M).map (fun z ↦ U *ᵥ z) = stdComplexGaussian M := by
  have hfun : (fun z : Fin M → ℂ ↦ U *ᵥ z) = fun z ↦ U *ᵥ z + 0 := by ext; simp
  have hcov : U * (1 : Matrix (Fin M) (Fin M) ℂ) * Uᴴ = 1 := by
    rw [Matrix.mul_one, ← Matrix.star_eq_conjTranspose, Matrix.mem_unitaryGroup_iff.mp hU]
  rw [stdComplexGaussian, hfun,
    TauCeti.Probability.map_affine_properComplexGaussianMeasure 0 Matrix.PosSemidef.one U 0,
    Matrix.mulVec_zero, add_zero, hcov]

private lemma realCov_stdComplexGaussian (M : ℕ) :
    TauCeti.Probability.complexGaussianRealCovariance (1 : Matrix (Fin M) (Fin M) ℂ) =
      (2⁻¹ : ℝ) • (1 : Matrix (Fin M ⊕ Fin M) (Fin M ⊕ Fin M) ℝ) := by
  ext i j
  cases i with
  | inl a =>
    cases j with
    | inl b => by_cases h : a = b <;> simp [h, div_eq_mul_inv]
    | inr b => by_cases h : a = b <;> simp [h]
  | inr a =>
    cases j with
    | inl b => by_cases h : a = b <;> simp [h]
    | inr b => by_cases h : a = b <;> simp [h, div_eq_mul_inv]

private lemma iIndepFun_coords_stdComplexGaussian (M : ℕ) :
    iIndepFun (fun (k : Fin M) (z : Fin M → ℂ) ↦ z k) (stdComplexGaussian M) := by
  let C1 := TauCeti.Probability.complexGaussianRealCovariance (1 : Matrix (Fin M) (Fin M) ℂ)
  let μ := multivariateGaussian (0 : EuclideanSpace ℝ (Fin M ⊕ Fin M)) C1
  have hS : C1.PosSemidef :=
    (TauCeti.Probability.posSemidef_complexGaussianRealCovariance_iff _).2 Matrix.PosSemidef.one
  let X : Fin M → Fin 2 → EuclideanSpace ℝ (Fin M ⊕ Fin M) → ℝ :=
    fun k a x ↦ ![x (Sum.inl k), x (Sum.inr k)] a
  let L : EuclideanSpace ℝ (Fin M ⊕ Fin M) →L[ℝ] (Fin M → Fin 2 → ℝ) :=
    ContinuousLinearMap.pi fun k ↦ ContinuousLinearMap.pi fun a ↦
      Fin.cases (EuclideanSpace.proj (Sum.inl k))
        (fun _ ↦ EuclideanSpace.proj (Sum.inr k)) a
  have hX_eq : (fun x k a ↦ X k a x) = ⇑L := by ext x k a; fin_cases a <;> rfl
  have hgauss : HasGaussianLaw (fun x k a ↦ X k a x) μ := by
    rw [hX_eq]; exact (IsGaussian.hasGaussianLaw_id (μ := μ)).map L
  have hcov0 : ∀ i j : Fin M, i ≠ j → ∀ a b : Fin 2, cov[X i a, X j b; μ] = 0 := by
    intro i j hij a b
    fin_cases a <;> fin_cases b
    · simpa [X, μ, C1, realCov_stdComplexGaussian, Matrix.one_apply, hij] using
        covariance_eval_multivariateGaussian (μ := (0 : EuclideanSpace ℝ (Fin M ⊕ Fin M)))
          hS (Sum.inl i) (Sum.inl j)
    · simpa [X, μ, C1, realCov_stdComplexGaussian, Matrix.one_apply] using
        covariance_eval_multivariateGaussian (μ := (0 : EuclideanSpace ℝ (Fin M ⊕ Fin M)))
          hS (Sum.inl i) (Sum.inr j)
    · simpa [X, μ, C1, realCov_stdComplexGaussian, Matrix.one_apply] using
        covariance_eval_multivariateGaussian (μ := (0 : EuclideanSpace ℝ (Fin M ⊕ Fin M)))
          hS (Sum.inr i) (Sum.inl j)
    · simpa [X, μ, C1, realCov_stdComplexGaussian, Matrix.one_apply, hij] using
        covariance_eval_multivariateGaussian (μ := (0 : EuclideanSpace ℝ (Fin M ⊕ Fin M)))
          hS (Sum.inr i) (Sum.inr j)
  have hind_real : iIndepFun (fun k x a ↦ X k a x) μ :=
    hgauss.iIndepFun_of_covariance_eval hcov0
  let mkC : (Fin 2 → ℝ) → ℂ := fun p ↦ (p 0 : ℂ) + (p 1 : ℂ) * Complex.I
  have hmkC : Measurable mkC := by fun_prop
  have hind_c : iIndepFun (fun k x ↦ mkC (fun a ↦ X k a x)) μ :=
    hind_real.comp (fun _ ↦ mkC) (fun _ ↦ hmkC)
  have hY_meas : ∀ k : Fin M, Measurable (fun x ↦ mkC (fun a ↦ X k a x)) := fun k ↦ by
    refine hmkC.comp (measurable_pi_iff.mpr fun a ↦ ?_)
    fin_cases a <;>
      exact (EuclideanSpace.proj _).continuous.measurable
  let e := (TauCeti.complexToRealEuclidean (Fin M)).symm
  have hμ_eq : μ.map e = stdComplexGaussian M := by
    rw [stdComplexGaussian_def, TauCeti.Probability.properComplexGaussianMeasure_def, map_zero]
  rw [iIndepFun_iff_map_fun_eq_pi_map (fun k ↦ (measurable_pi_apply k).aemeasurable)]
  have hmap1 : (stdComplexGaussian M).map (fun z (k : Fin M) ↦ z k) =
      μ.map (fun x (k : Fin M) ↦ mkC (fun a ↦ X k a x)) := by
    rw [← hμ_eq]
    change (μ.map e).map id = μ.map (fun x (k : Fin M) ↦ mkC (fun a ↦ X k a x))
    rw [Measure.map_id]
    congr 1; ext x k
    simp [e, mkC, X, TauCeti.complexToRealEuclidean_symm_apply]
  have hmap2 : ∀ k : Fin M, (stdComplexGaussian M).map (fun z ↦ z k) =
      μ.map (fun x ↦ mkC (fun a ↦ X k a x)) := fun k ↦ by
    rw [← hμ_eq, Measure.map_map (measurable_pi_apply k) e.continuous.measurable]
    congr 1; ext x
    simp [e, mkC, X, TauCeti.complexToRealEuclidean_symm_apply]
  simp_rw [hmap1, hmap2]
  exact hind_c.map_fun_eq_pi_map fun k ↦ (hY_meas k).aemeasurable

private lemma hasLaw_normSq_stdComplexGaussian {M : ℕ} (k : Fin M) :
    HasLaw (fun z : Fin M → ℂ ↦ ‖z k‖ ^ 2) (expMeasure 1) (stdComplexGaussian M) := by
  have hm : Measurable (fun z : Fin M → ℂ ↦ ‖z k‖ ^ 2) :=
    ((measurable_pi_apply k).norm).pow_const 2
  refine ⟨hm.aemeasurable, ?_⟩
  simpa [stdComplexGaussian] using
    TauCeti.Probability.map_norm_sq_sub_eval_properComplexGaussianMeasure
      (0 : Fin M → ℂ) (C := (1 : Matrix (Fin M) (Fin M) ℂ)) Matrix.PosSemidef.one k

/-- Under $\mathcal{CN}(0, I_M)$, the squared coordinate moduli $(|z_k|^2)_{k=1}^M$ are i.i.d.
exponential random variables of rate $1$. -/
theorem map_normSq_stdComplexGaussian (M : ℕ) :
    (stdComplexGaussian M).map (fun z (k : Fin M) ↦ ‖z k‖ ^ 2) =
      Measure.pi (fun _ : Fin M ↦ expMeasure 1) := by
  have hind : iIndepFun (fun (k : Fin M) (z : Fin M → ℂ) ↦ ‖z k‖ ^ 2) (stdComplexGaussian M) :=
    (iIndepFun_coords_stdComplexGaussian M).comp (fun _ w ↦ ‖w‖ ^ 2) (fun _ ↦ by fun_prop)
  exact (hind.hasLaw_pi fun k ↦ hasLaw_normSq_stdComplexGaussian k).map_eq

/-- Under $\mathcal{CN}(0, \Lambda)$ with $\lambda_k > 0$, the squared coordinate moduli
$(|u_k|^2)_{k=1}^M$ are independent exponential random variables with rates $\lambda_k^{-1}$. -/
theorem map_normSq_diagComplexGaussian {M : ℕ} {lam : Fin M → ℝ} (hlam : ∀ k, 0 < lam k) :
    (diagComplexGaussian lam).map (fun u (k : Fin M) ↦ ‖u k‖ ^ 2) =
      Measure.pi (fun k : Fin M ↦ expMeasure (lam k)⁻¹) := by
  have hnn : ∀ k, 0 ≤ lam k := fun k ↦ (hlam k).le
  have _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have _ : ∀ k : Fin M, IsProbabilityMeasure (expMeasure (lam k)⁻¹) := fun k ↦
    isProbabilityMeasure_expMeasure (inv_pos.mpr (hlam k))
  have hmap_k : ∀ k : Fin M, (expMeasure 1).map (fun x ↦ lam k * x) = expMeasure (lam k)⁻¹ :=
    fun k ↦ by rw [TauCeti.Probability.expMeasure_map_const_mul (hlam k), one_div]
  have _ : ∀ k : Fin M, SigmaFinite ((expMeasure 1).map (fun x ↦ lam k * x)) := fun k ↦ by
    rw [hmap_k k]; infer_instance
  rw [← map_whitenMap_stdComplexGaussian hnn,
    Measure.map_map (by fun_prop) (measurable_whitenMap lam)]
  have hcomp : ((fun u (k : Fin M) ↦ ‖u k‖ ^ 2) ∘ whitenMap lam) =
      (fun (x : Fin M → ℝ) (k : Fin M) ↦ lam k * x k) ∘ (fun z (k : Fin M) ↦ ‖z k‖ ^ 2) := by
    ext z k; exact norm_sq_whitenMap_apply hnn z k
  rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop), map_normSq_stdComplexGaussian,
    Measure.pi_map_pi (fun _ ↦ by fun_prop)]
  simp_rw [hmap_k]

/-- Each squared modulus $|\bar{u}_k|^2$ is almost surely strictly positive under
$\mathcal{CN}(0, I_M)$. -/
theorem ae_normSq_pos_stdComplexGaussian {M : ℕ} (k : Fin M) :
    ∀ᵐ ubar ∂stdComplexGaussian M, 0 < ‖ubar k‖ ^ 2 :=
  TauCeti.Probability.ae_pos_of_hasLaw_expMeasure (hasLaw_normSq_stdComplexGaussian k)

/-- When $M \ge 1$, the squared norm $\|\bar{u}\|^2$ is almost surely strictly positive under
$\mathcal{CN}(0, I_M)$, and in particular $\bar{u} \neq 0$ almost surely. -/
theorem ae_vecNormSq_pos_stdComplexGaussian {M : ℕ} (hM : 1 ≤ M) :
    ∀ᵐ ubar ∂stdComplexGaussian M, 0 < vecNormSq ubar := by
  let k₀ : Fin M := ⟨0, by omega⟩
  filter_upwards [ae_normSq_pos_stdComplexGaussian k₀] with ubar hk₀
  exact lt_of_lt_of_le hk₀ (single_le_sum (fun k _ ↦ sq_nonneg ‖ubar k‖) (mem_univ k₀))

theorem ae_ne_zero_stdComplexGaussian {M : ℕ} (hM : 1 ≤ M) :
    ∀ᵐ ubar ∂stdComplexGaussian M, ubar ≠ 0 := by
  filter_upwards [ae_vecNormSq_pos_stdComplexGaussian hM] with ubar hpos h0
  exact hpos.ne' (by simp [h0])

/-- When $M \ge 1$ and all $\lambda_k > 0$, the weighted norm $\|\bar{u}\|_\Lambda^2$ is almost
surely strictly positive under $\mathcal{CN}(0, I_M)$. -/
theorem ae_diagQuadForm_pos_stdComplexGaussian {M : ℕ} (hM : 1 ≤ M) {lam : Fin M → ℝ}
    (hlam : ∀ k, 0 < lam k) :
    ∀ᵐ ubar ∂stdComplexGaussian M, 0 < diagQuadForm lam ubar := by
  filter_upwards [ae_ne_zero_stdComplexGaussian hM] with ubar hubar
  exact diagQuadForm_pos_of_ne_zero hlam hubar

/-- When $M \ge 1$ and all $\lambda_k > 0$, $\|u\|^2 > 0$ almost surely under
$\mathcal{CN}(0, \Lambda)$. -/
theorem ae_vecNormSq_pos_diagComplexGaussian {M : ℕ} (hM : 1 ≤ M) {lam : Fin M → ℝ}
    (hlam : ∀ k, 0 < lam k) :
    ∀ᵐ u ∂diagComplexGaussian lam, 0 < vecNormSq u := by
  have hnn : ∀ k, 0 ≤ lam k := fun k ↦ (hlam k).le
  rw [← map_whitenMap_stdComplexGaussian hnn]
  refine (ae_map_iff (measurable_whitenMap lam).aemeasurable
    (measurableSet_lt measurable_const measurable_vecNormSq)).2 ?_
  filter_upwards [ae_diagQuadForm_pos_stdComplexGaussian hM hlam] with ubar hpos
  simpa [vecNormSq_whitenMap hnn] using hpos

/-- Radial projection $\phi(\bar{u}) = \|\bar{u}\|^{-1} \bar{u}$ onto the complex unit sphere,
defining the isotropic random vector when $\bar{u} \sim \mathcal{CN}(0, I_M)$. -/
def isotropicVec {M : ℕ} (ubar : Fin M → ℂ) : Fin M → ℂ :=
  (Real.sqrt (vecNormSq ubar))⁻¹ • ubar

theorem isotropicVec_def {M : ℕ} (ubar : Fin M → ℂ) :
    isotropicVec ubar = (Real.sqrt (vecNormSq ubar))⁻¹ • ubar := by rfl

@[fun_prop] theorem measurable_isotropicVec {M : ℕ} : Measurable (isotropicVec (M := M)) := by
  unfold isotropicVec vecNormSq; fun_prop

@[simp] theorem isotropicVec_zero {M : ℕ} : isotropicVec (0 : Fin M → ℂ) = 0 := by
  simp [isotropicVec]

/-- For every nonzero vector $\bar{u}$, `isotropicVec ubar` has unit squared norm. -/
theorem vecNormSq_isotropicVec {M : ℕ} {ubar : Fin M → ℂ} (hubar : ubar ≠ 0) :
    vecNormSq (isotropicVec ubar) = 1 := by
  have hpos : 0 < vecNormSq ubar := vecNormSq_pos_of_ne_zero hubar
  rw [isotropicVec, vecNormSq_real_smul, inv_pow, Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']

/-- When $M \ge 1$, `isotropicVec ubar` has unit squared norm almost surely under
$\mathcal{CN}(0, I_M)$. -/
theorem ae_vecNormSq_isotropicVec {M : ℕ} (hM : 1 ≤ M) :
    ∀ᵐ ubar ∂stdComplexGaussian M, vecNormSq (isotropicVec ubar) = 1 := by
  filter_upwards [ae_ne_zero_stdComplexGaussian hM] with ubar hubar
  exact vecNormSq_isotropicVec hubar

/-- Unitary invariance of the isotropic unit-sphere law induced by $\mathcal{CN}(0, I_M)$. -/
theorem map_unitary_isotropicVec {M : ℕ} {U : Matrix (Fin M) (Fin M) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin M) ℂ) :
    ((stdComplexGaussian M).map isotropicVec).map (fun u ↦ U *ᵥ u) =
      (stdComplexGaussian M).map isotropicVec := by
  rw [Measure.map_map (by fun_prop) measurable_isotropicVec]
  have hcomm : ((fun u : Fin M → ℂ ↦ U *ᵥ u) ∘ isotropicVec) =
      isotropicVec ∘ (fun z : Fin M → ℂ ↦ U *ᵥ z) := by
    ext z k
    simp only [Function.comp_apply, isotropicVec, vecNormSq_mulVec_of_unitary hU]
    have hsmul : (Real.sqrt (vecNormSq z))⁻¹ • z =
        (((Real.sqrt (vecNormSq z))⁻¹ : ℝ) : ℂ) • z := rfl
    have hsmul2 : (Real.sqrt (vecNormSq z))⁻¹ • (U *ᵥ z) =
        (((Real.sqrt (vecNormSq z))⁻¹ : ℝ) : ℂ) • (U *ᵥ z) := rfl
    rw [hsmul, hsmul2, Matrix.mulVec_smul]
  rw [hcomm, ← Measure.map_map measurable_isotropicVec (by fun_prop),
    map_unitary_stdComplexGaussian hU]

/-! ### 3. Whitened quadratic-ratio random variables and input moment matrices -/

/-- Ratio random variable $s_k = |\bar{u}_k|^2 / \|\bar{u}\|_\Lambda^2$. -/
def rvSk {M : ℕ} (lam : Fin M → ℝ) (k : Fin M) (ubar : Fin M → ℂ) : ℝ :=
  ‖ubar k‖ ^ 2 / diagQuadForm lam ubar

theorem rvSk_def {M : ℕ} (lam : Fin M → ℝ) (k : Fin M) (ubar : Fin M → ℂ) :
    rvSk lam k ubar = ‖ubar k‖ ^ 2 / diagQuadForm lam ubar := by rfl

/-- Two-entry diagonal weight vector $\sigma^{k\bar{k}}$ placing
$\sqrt{\lambda_k / \lambda_{\bar{k}}}$ at $k$, $\sqrt{\lambda_{\bar{k}} / \lambda_k}$ at $\bar{k}$
(when $k \neq \bar{k}$), and $0$ elsewhere. -/
def sigmaPair {M : ℕ} (lam : Fin M → ℝ) (k kbar i : Fin M) : ℝ :=
  if i = k then Real.sqrt (lam k / lam kbar)
  else if i = kbar then Real.sqrt (lam kbar / lam k)
  else 0

theorem sigmaPair_def {M : ℕ} (lam : Fin M → ℝ) (k kbar i : Fin M) :
    sigmaPair lam k kbar i =
      if i = k then Real.sqrt (lam k / lam kbar)
      else if i = kbar then Real.sqrt (lam kbar / lam k)
      else 0 := by rfl

@[simp] theorem sigmaPair_apply_left {M : ℕ} (lam : Fin M → ℝ) (k kbar : Fin M) :
    sigmaPair lam k kbar k = Real.sqrt (lam k / lam kbar) := by simp [sigmaPair]

@[simp] theorem sigmaPair_apply_right_of_ne {M : ℕ} (lam : Fin M → ℝ) {k kbar : Fin M}
    (hne : k ≠ kbar) :
    sigmaPair lam k kbar kbar = Real.sqrt (lam kbar / lam k) := by simp [sigmaPair, hne.symm]

@[simp] theorem sigmaPair_apply_of_ne {M : ℕ} (lam : Fin M → ℝ) {k kbar i : Fin M}
    (hik : i ≠ k) (hikbar : i ≠ kbar) : sigmaPair lam k kbar i = 0 := by
  simp [sigmaPair, hik, hikbar]

/-- Paired quadratic-ratio random variable
$s_{k\bar{k}} = (\sqrt{\lambda_k / \lambda_{\bar{k}}} |\bar{u}_k|^2 +
\sqrt{\lambda_{\bar{k}} / \lambda_k} |\bar{u}_{\bar{k}}|^2) / \|\bar{u}\|_\Lambda^2$. -/
def rvSkkbar {M : ℕ} (lam : Fin M → ℝ) (k kbar : Fin M) (ubar : Fin M → ℂ) : ℝ :=
  (Real.sqrt (lam k / lam kbar) * ‖ubar k‖ ^ 2 +
    Real.sqrt (lam kbar / lam k) * ‖ubar kbar‖ ^ 2) / diagQuadForm lam ubar

theorem rvSkkbar_def {M : ℕ} (lam : Fin M → ℝ) (k kbar : Fin M) (ubar : Fin M → ℂ) :
    rvSkkbar lam k kbar ubar =
      (Real.sqrt (lam k / lam kbar) * ‖ubar k‖ ^ 2 +
        Real.sqrt (lam kbar / lam k) * ‖ubar kbar‖ ^ 2) / diagQuadForm lam ubar := by rfl

theorem rvSkkbar_symm {M : ℕ} (lam : Fin M → ℝ) (k kbar : Fin M) (ubar : Fin M → ℂ) :
    rvSkkbar lam k kbar ubar = rvSkkbar lam kbar k ubar := by simp only [rvSkkbar, add_comm]

/-- Auxiliary shifted ratio random variable $z_k = (|\bar{u}_k|^2 + 1) / \|\bar{u}\|_\Lambda^2$. -/
def rvZk {M : ℕ} (lam : Fin M → ℝ) (k : Fin M) (ubar : Fin M → ℂ) : ℝ :=
  (‖ubar k‖ ^ 2 + 1) / diagQuadForm lam ubar

theorem rvZk_def {M : ℕ} (lam : Fin M → ℝ) (k : Fin M) (ubar : Fin M → ℂ) :
    rvZk lam k ubar = (‖ubar k‖ ^ 2 + 1) / diagQuadForm lam ubar := by rfl

/-- Inverse quadratic-form random variable $r = 1 / \|\bar{u}\|_\Lambda^2$. -/
def rvR {M : ℕ} (lam : Fin M → ℝ) (ubar : Fin M → ℂ) : ℝ := 1 / diagQuadForm lam ubar

theorem rvR_def {M : ℕ} (lam : Fin M → ℝ) (ubar : Fin M → ℂ) :
    rvR lam ubar = 1 / diagQuadForm lam ubar := by rfl

/-- Complementary squared-norm sum $a_k(u) = \sum_{m \neq k} |u_m|^2$. -/
def rvAk {M : ℕ} (k : Fin M) (u : Fin M → ℂ) : ℝ := ∑ m ∈ Finset.univ.erase k, ‖u m‖ ^ 2

theorem rvAk_def {M : ℕ} (k : Fin M) (u : Fin M → ℂ) :
    rvAk k u = ∑ m ∈ Finset.univ.erase k, ‖u m‖ ^ 2 := by rfl

theorem normSq_add_rvAk {M : ℕ} (k : Fin M) (u : Fin M → ℂ) :
    ‖u k‖ ^ 2 + rvAk k u = vecNormSq u :=
  add_sum_erase univ (fun m ↦ ‖u m‖ ^ 2) (mem_univ k)

theorem diagQuadForm_sigmaPair_of_ne {M : ℕ} (lam : Fin M → ℝ) {k kbar : Fin M} (hne : k ≠ kbar)
    (x : Fin M → ℂ) :
    diagQuadForm (sigmaPair lam k kbar) x =
      Real.sqrt (lam k / lam kbar) * ‖x k‖ ^ 2 +
        Real.sqrt (lam kbar / lam k) * ‖x kbar‖ ^ 2 := by
  rw [diagQuadForm, ← add_sum_erase _ _ (mem_univ k),
    ← add_sum_erase _ _ (mem_erase.mpr ⟨hne.symm, mem_univ kbar⟩),
    sigmaPair_apply_left, sigmaPair_apply_right_of_ne lam hne]
  have hrest : ∑ i ∈ (Finset.univ.erase k).erase kbar, sigmaPair lam k kbar i * ‖x i‖ ^ 2 = 0 := by
    refine sum_eq_zero fun i hi ↦ ?_
    rcases mem_erase.mp hi with ⟨hikbar, hi'⟩
    rw [sigmaPair_apply_of_ne lam (mem_erase.mp hi').1 hikbar, zero_mul]
  rw [hrest, add_zero]

/-- Isotropic-vector ratio representation
$s_{k\bar{k}} = \|\phi\|_{\Sigma_{k\bar{k}}}^2 / \|\phi\|_\Lambda^2$ for $k \neq \bar{k}$ and
$\bar{u} \neq 0$. -/
theorem rvSkkbar_eq_isotropic_ratio {M : ℕ} (lam : Fin M → ℝ) {k kbar : Fin M} (hne : k ≠ kbar)
    {ubar : Fin M → ℂ} (hubar : ubar ≠ 0) :
    rvSkkbar lam k kbar ubar =
      diagQuadForm (sigmaPair lam k kbar) (isotropicVec ubar) /
        diagQuadForm lam (isotropicVec ubar) := by
  have hpos : 0 < vecNormSq ubar := vecNormSq_pos_of_ne_zero hubar
  have hc : ((Real.sqrt (vecNormSq ubar))⁻¹) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (inv_ne_zero (Real.sqrt_pos.mpr hpos).ne')
  rw [isotropicVec, diagQuadForm_real_smul_right, diagQuadForm_real_smul_right,
    mul_div_mul_left _ _ hc, diagQuadForm_sigmaPair_of_ne lam hne, rvSkkbar]

/-- Binomial identity expressing $|\bar{u}_k|^2 |\bar{u}_{\bar{k}}|^2 / (\|\bar{u}\|_\Lambda^2)^2$
as $\frac{1}{2} s_{k\bar{k}}^2 - \frac{1}{2} (\lambda_k / \lambda_{\bar{k}}) s_k^2 -
\frac{1}{2} (\lambda_{\bar{k}} / \lambda_k) s_{\bar{k}}^2$ when $\lambda_k, \lambda_{\bar{k}} > 0$.
-/
theorem normSq_mul_div_sq_eq_rvSkkbar {M : ℕ} {lam : Fin M → ℝ} {k kbar : Fin M}
    (hk : 0 < lam k) (hkbar : 0 < lam kbar) (ubar : Fin M → ℂ) :
    ‖ubar k‖ ^ 2 * ‖ubar kbar‖ ^ 2 / (diagQuadForm lam ubar) ^ 2 =
      (1 / 2) * rvSkkbar lam k kbar ubar ^ 2 -
        (1 / 2) * (lam k / lam kbar) * rvSk lam k ubar ^ 2 -
        (1 / 2) * (lam kbar / lam k) * rvSk lam kbar ubar ^ 2 := by
  simp only [rvSkkbar, rvSk, div_pow]
  have hsq1 : Real.sqrt (lam k / lam kbar) ^ 2 = lam k / lam kbar :=
    Real.sq_sqrt (div_pos hk hkbar).le
  have hsq2 : Real.sqrt (lam kbar / lam k) ^ 2 = lam kbar / lam k :=
    Real.sq_sqrt (div_pos hkbar hk).le
  have hprod : Real.sqrt (lam k / lam kbar) * Real.sqrt (lam kbar / lam k) = 1 := by
    rw [← Real.sqrt_mul (div_pos hk hkbar).le, div_mul_div_cancel₀ hkbar.ne',
      div_self hk.ne', Real.sqrt_one]
  have hnum : (Real.sqrt (lam k / lam kbar) * ‖ubar k‖ ^ 2 +
      Real.sqrt (lam kbar / lam k) * ‖ubar kbar‖ ^ 2) ^ 2 =
      (lam k / lam kbar) * (‖ubar k‖ ^ 2) ^ 2 +
        (lam kbar / lam k) * (‖ubar kbar‖ ^ 2) ^ 2 +
        2 * (‖ubar k‖ ^ 2 * ‖ubar kbar‖ ^ 2) := by
    calc (Real.sqrt (lam k / lam kbar) * ‖ubar k‖ ^ 2 +
          Real.sqrt (lam kbar / lam k) * ‖ubar kbar‖ ^ 2) ^ 2
        = Real.sqrt (lam k / lam kbar) ^ 2 * (‖ubar k‖ ^ 2) ^ 2 +
          Real.sqrt (lam kbar / lam k) ^ 2 * (‖ubar kbar‖ ^ 2) ^ 2 +
          2 * (Real.sqrt (lam k / lam kbar) * Real.sqrt (lam kbar / lam k)) *
            (‖ubar k‖ ^ 2 * ‖ubar kbar‖ ^ 2) := by ring
      _ = _ := by rw [hsq1, hsq2, hprod]; ring
  rw [hnum]; ring

/-- Binomial identity expressing $|\bar{u}_k|^2 / (\|\bar{u}\|_\Lambda^2)^2$ as
$\frac{1}{2} z_k^2 - \frac{1}{2} s_k^2 - \frac{1}{2} r^2$. -/
theorem normSq_div_sq_eq_rvZk {M : ℕ} (lam : Fin M → ℝ) (k : Fin M) (ubar : Fin M → ℂ) :
    ‖ubar k‖ ^ 2 / (diagQuadForm lam ubar) ^ 2 =
      (1 / 2) * rvZk lam k ubar ^ 2 -
        (1 / 2) * rvSk lam k ubar ^ 2 -
        (1 / 2) * rvR lam ubar ^ 2 := by
  simp only [rvZk, rvSk, rvR, div_pow]; ring

/-- Conditioning representation of $z_k$ in terms of $u = \mathrm{whitenMap}(\lambda, \bar{u})$
and $a_k(u) = \sum_{m \neq k} |u_m|^2$. -/
theorem rvZk_whiten_eq_ak {M : ℕ} {lam : Fin M → ℝ} {k : Fin M} (hk : 0 < lam k)
    (hlam : ∀ j, 0 ≤ lam j) (ubar : Fin M → ℂ) :
    (‖ubar k‖ ^ 2 + 1) / diagQuadForm lam ubar =
      ((1 / lam k) * ‖whitenMap lam ubar k‖ ^ 2 + 1) /
        (‖whitenMap lam ubar k‖ ^ 2 + rvAk k (whitenMap lam ubar)) := by
  rw [normSq_add_rvAk, vecNormSq_whitenMap hlam, norm_sq_whitenMap_apply hlam]
  congr 1
  field_simp [hk.ne']

/-- Complex input moment matrix $A_{\mathbb{C}} = 2\,\mathbb{E}[u^* u / \|u\|^2]$ for
$u \sim \mathcal{CN}(0, \Lambda)$ (interpreting regressor $u$ as a row vector so $(u^* u)_{km} =
\overline{u_k} u_m$). -/
def momentAComplex {M : ℕ} (lam : Fin M → ℝ) : Matrix (Fin M) (Fin M) ℂ :=
  Matrix.of fun k m ↦
    2 * ∫ u, (star (u k) * u m) / (vecNormSq u : ℂ) ∂diagComplexGaussian lam

theorem momentAComplex_def {M : ℕ} (lam : Fin M → ℝ) :
    momentAComplex lam =
      Matrix.of fun k m ↦
        2 * ∫ u, (star (u k) * u m) / (vecNormSq u : ℂ) ∂diagComplexGaussian lam := by rfl

/-- Real input moment matrix $A = \mathrm{Re}(A_{\mathbb{C}})$. -/
def momentA {M : ℕ} (lam : Fin M → ℝ) : Matrix (Fin M) (Fin M) ℝ :=
  Matrix.of fun k m ↦ (momentAComplex lam k m).re

theorem momentA_def {M : ℕ} (lam : Fin M → ℝ) :
    momentA lam = Matrix.of fun k m ↦ (momentAComplex lam k m).re := by rfl

/-- Fourth-order normalized input moment matrix
$B_{km} = \mathbb{E}[|u_k|^2 |u_m|^2 / (\|u\|^2)^2]$ for $u \sim \mathcal{CN}(0, \Lambda)$,
matching $\mathbb{E}[((u^* u)^T \odot (u^* u)) / (\|u\|^2)^2]$. -/
def momentB {M : ℕ} (lam : Fin M → ℝ) : Matrix (Fin M) (Fin M) ℝ :=
  Matrix.of fun k m ↦
    ∫ u, (‖u k‖ ^ 2 * ‖u m‖ ^ 2) / (vecNormSq u) ^ 2 ∂diagComplexGaussian lam

theorem momentB_def {M : ℕ} (lam : Fin M → ℝ) :
    momentB lam =
      Matrix.of fun k m ↦
        ∫ u, (‖u k‖ ^ 2 * ‖u m‖ ^ 2) / (vecNormSq u) ^ 2 ∂diagComplexGaussian lam := by rfl

/-- Complex second-inverse-norm moment matrix
$C_{\mathbb{C}} = \mathbb{E}[u^* u / (\|u\|^2)^2]$ for $u \sim \mathcal{CN}(0, \Lambda)$. -/
def momentCComplex {M : ℕ} (lam : Fin M → ℝ) : Matrix (Fin M) (Fin M) ℂ :=
  Matrix.of fun k m ↦
    ∫ u, (star (u k) * u m) / ((vecNormSq u : ℂ) ^ 2) ∂diagComplexGaussian lam

theorem momentCComplex_def {M : ℕ} (lam : Fin M → ℝ) :
    momentCComplex lam =
      Matrix.of fun k m ↦
        ∫ u, (star (u k) * u m) / ((vecNormSq u : ℂ) ^ 2) ∂diagComplexGaussian lam := by rfl

/-- Real input moment matrix $C = \mathrm{Re}(C_{\mathbb{C}})$. -/
def momentC {M : ℕ} (lam : Fin M → ℝ) : Matrix (Fin M) (Fin M) ℝ :=
  Matrix.of fun k m ↦ (momentCComplex lam k m).re

theorem momentC_def {M : ℕ} (lam : Fin M → ℝ) :
    momentC lam = Matrix.of fun k m ↦ (momentCComplex lam k m).re := by rfl

/-- NLMS state-transition moment matrix $F = I - \mu A + \mu^2 B$. -/
def momentF {M : ℕ} (lam : Fin M → ℝ) (μ : ℝ) : Matrix (Fin M) (Fin M) ℝ :=
  1 - μ • momentA lam + (μ ^ 2) • momentB lam

theorem momentF_def {M : ℕ} (lam : Fin M → ℝ) (μ : ℝ) :
    momentF lam μ = 1 - μ • momentA lam + (μ ^ 2) • momentB lam := by rfl

/-- Complex whitened moment matrix
$\bar{A}_{\mathbb{C}} = 2\,\mathbb{E}[\bar{u}^* \bar{u} / \|\bar{u}\|_\Lambda^2]$
over $\bar{u} \sim \mathcal{CN}(0, I_M)$. -/
def whitenedAComplex {M : ℕ} (lam : Fin M → ℝ) : Matrix (Fin M) (Fin M) ℂ :=
  Matrix.of fun k m ↦
    2 * ∫ ubar, (star (ubar k) * ubar m) / (diagQuadForm lam ubar : ℂ) ∂stdComplexGaussian M

theorem whitenedAComplex_def {M : ℕ} (lam : Fin M → ℝ) :
    whitenedAComplex lam =
      Matrix.of fun k m ↦
        2 * ∫ ubar, (star (ubar k) * ubar m) / (diagQuadForm lam ubar : ℂ) ∂stdComplexGaussian M :=
  by rfl

/-- Real whitened moment matrix $\bar{A} = \mathrm{Re}(\bar{A}_{\mathbb{C}})$. -/
def whitenedA {M : ℕ} (lam : Fin M → ℝ) : Matrix (Fin M) (Fin M) ℝ :=
  Matrix.of fun k m ↦ (whitenedAComplex lam k m).re

theorem whitenedA_def {M : ℕ} (lam : Fin M → ℝ) :
    whitenedA lam = Matrix.of fun k m ↦ (whitenedAComplex lam k m).re := by rfl

/-- Real whitened fourth-order moment matrix
$\bar{B}_{km} = \mathbb{E}[|\bar{u}_k|^2 |\bar{u}_m|^2 / (\|\bar{u}\|_\Lambda^2)^2]$ over
$\bar{u} \sim \mathcal{CN}(0, I_M)$. -/
def whitenedB {M : ℕ} (lam : Fin M → ℝ) : Matrix (Fin M) (Fin M) ℝ :=
  Matrix.of fun k m ↦
    ∫ ubar, (‖ubar k‖ ^ 2 * ‖ubar m‖ ^ 2) / (diagQuadForm lam ubar) ^ 2 ∂stdComplexGaussian M

theorem whitenedB_def {M : ℕ} (lam : Fin M → ℝ) :
    whitenedB lam =
      Matrix.of fun k m ↦
        ∫ ubar, (‖ubar k‖ ^ 2 * ‖ubar m‖ ^ 2) / (diagQuadForm lam ubar) ^ 2 ∂stdComplexGaussian M :=
  by rfl

/-- Complex whitened moment matrix
$\bar{C}_{\mathbb{C}} = \mathbb{E}[\bar{u}^* \bar{u} / (\|\bar{u}\|_\Lambda^2)^2]$
over $\bar{u} \sim \mathcal{CN}(0, I_M)$. -/
def whitenedCComplex {M : ℕ} (lam : Fin M → ℝ) : Matrix (Fin M) (Fin M) ℂ :=
  Matrix.of fun k m ↦
    ∫ ubar, (star (ubar k) * ubar m) / ((diagQuadForm lam ubar : ℂ) ^ 2) ∂stdComplexGaussian M

theorem whitenedCComplex_def {M : ℕ} (lam : Fin M → ℝ) :
    whitenedCComplex lam =
      Matrix.of fun k m ↦
        ∫ ubar, (star (ubar k) * ubar m) / ((diagQuadForm lam ubar : ℂ) ^ 2)
          ∂stdComplexGaussian M := by rfl

/-- Real whitened moment matrix $\bar{C} = \mathrm{Re}(\bar{C}_{\mathbb{C}})$. -/
def whitenedC {M : ℕ} (lam : Fin M → ℝ) : Matrix (Fin M) (Fin M) ℝ :=
  Matrix.of fun k m ↦ (whitenedCComplex lam k m).re

theorem whitenedC_def {M : ℕ} (lam : Fin M → ℝ) :
    whitenedC lam = Matrix.of fun k m ↦ (whitenedCComplex lam k m).re := by rfl

/-- Entrywise Hadamard-product identity $((u^* u)^T \odot (u^* u))_{km} = |u_k|^2 |u_m|^2$. -/
theorem hadamard_outer_entry {M : ℕ} (u : Fin M → ℂ) (k m : Fin M) :
    (star (u m) * u k) * (star (u k) * u m) = (‖u k‖ ^ 2 * ‖u m‖ ^ 2 : ℂ) := by
  have hk : star (u k) * u k = (‖u k‖ : ℂ) ^ 2 := by rw [Complex.star_def, Complex.conj_mul']
  have hm : star (u m) * u m = (‖u m‖ : ℂ) ^ 2 := by rw [Complex.star_def, Complex.conj_mul']
  calc (star (u m) * u k) * (star (u k) * u m)
      = (star (u k) * u k) * (star (u m) * u m) := by ring
    _ = (‖u k‖ : ℂ) ^ 2 * (‖u m‖ : ℂ) ^ 2 := by rw [hk, hm]
    _ = (‖u k‖ ^ 2 * ‖u m‖ ^ 2 : ℂ) := by norm_cast

/-- Commuted Hadamard-product identity
$(\overline{u_k} u_m)(u_k \overline{u_m}) = |u_k|^2 |u_m|^2$. -/
theorem star_mul_mul_mul_star_eq_normSq {M : ℕ} (u : Fin M → ℂ) (k m : Fin M) :
    (star (u k) * u m) * (u k * star (u m)) = (‖u k‖ ^ 2 * ‖u m‖ ^ 2 : ℂ) := by
  rw [mul_comm (u k) (star (u m)), mul_comm (star (u k) * u m)]
  exact hadamard_outer_entry u k m

private lemma singleSignFlip_norm {M : ℕ} (k : Fin M) :
    ∀ j : Fin M, ‖(if j = k then (-1 : ℂ) else 1)‖ = 1 := fun j ↦ by split_ifs <;> simp

private lemma measurable_star_mul_div {M : ℕ} (k m : Fin M) {D : (Fin M → ℂ) → ℂ}
    (hD : Measurable D) : Measurable (fun z : Fin M → ℂ ↦ (star (z k) * z m) / D z) := by
  have h1 : Measurable (fun z : Fin M → ℂ ↦ star (z k)) :=
    Complex.conjCLE.continuous.measurable.comp (measurable_pi_apply k)
  exact (h1.mul (measurable_pi_apply m)).div hD

private lemma integral_star_mul_div_eq_zero_of_ne {M : ℕ} {μ : Measure (Fin M → ℂ)}
    {D : (Fin M → ℂ) → ℂ} {k m : Fin M} (hkm : k ≠ m)
    (hflip : μ.map (phaseFlip (fun j ↦ if j = k then (-1 : ℂ) else 1)) = μ)
    (hD : ∀ z, D (phaseFlip (fun j ↦ if j = k then (-1 : ℂ) else 1) z) = D z)
    (hDm : Measurable D) :
    ∫ z, (star (z k) * z m) / D z ∂μ = 0 := by
  let ε : Fin M → ℂ := fun j ↦ if j = k then -1 else 1
  have hf : AEStronglyMeasurable (fun z : Fin M → ℂ ↦ (star (z k) * z m) / D z) μ :=
    (measurable_star_mul_div k m hDm).aestronglyMeasurable
  set I := ∫ z, (star (z k) * z m) / D z ∂μ
  have hneg : I = -I := by
    calc I = ∫ z, (star (z k) * z m) / D z ∂(μ.map (phaseFlip ε)) := by rw [hflip]
      _ = ∫ z, (star (phaseFlip ε z k) * phaseFlip ε z m) / D (phaseFlip ε z) ∂μ := by
          rw [integral_map (measurable_phaseFlip ε).aemeasurable (by rwa [hflip])]
      _ = ∫ z, -((star (z k) * z m) / D z) ∂μ := by
          refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
          simp only [phaseFlip_apply, ε, ↓reduceIte, hkm.symm, hD z, one_mul]
          rw [show (-1 : ℂ) * z k = -z k by ring, star_neg, neg_mul, neg_div]
      _ = -I := integral_neg _
  exact CharZero.eq_neg_self_iff.mp hneg

private lemma star_self_div_ofReal_eq_ofReal (z : ℂ) (d : ℝ) :
    (star z * z) / (d : ℂ) = ((‖z‖ ^ 2 / d : ℝ) : ℂ) := by
  rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_div, Complex.ofReal_pow]

/-- Off-diagonal entries of `momentAComplex` vanish by phase-flip symmetry. -/
@[simp] theorem momentAComplex_apply_of_ne {M : ℕ} (lam : Fin M → ℝ) {k m : Fin M} (hkm : k ≠ m) :
    momentAComplex lam k m = 0 := by
  rw [momentAComplex, Matrix.of_apply]
  have h0 : ∫ u, (star (u k) * u m) / (vecNormSq u : ℂ) ∂diagComplexGaussian lam = 0 :=
    integral_star_mul_div_eq_zero_of_ne hkm
      (map_phaseFlip_diagComplexGaussian lam (singleSignFlip_norm k))
      (fun z ↦ by rw [vecNormSq_phaseFlip (singleSignFlip_norm k)])
      (Complex.continuous_ofReal.measurable.comp measurable_vecNormSq)
  rw [h0, mul_zero]

/-- Off-diagonal entries of `momentA` vanish. -/
@[simp] theorem momentA_apply_of_ne {M : ℕ} (lam : Fin M → ℝ) {k m : Fin M} (hkm : k ≠ m) :
    momentA lam k m = 0 := by simp [momentA, momentAComplex_apply_of_ne lam hkm]

/-- Off-diagonal entries of `momentCComplex` vanish by phase-flip symmetry. -/
@[simp] theorem momentCComplex_apply_of_ne {M : ℕ} (lam : Fin M → ℝ) {k m : Fin M} (hkm : k ≠ m) :
    momentCComplex lam k m = 0 := by
  rw [momentCComplex, Matrix.of_apply]
  exact integral_star_mul_div_eq_zero_of_ne hkm
    (map_phaseFlip_diagComplexGaussian lam (singleSignFlip_norm k))
    (fun z ↦ by rw [vecNormSq_phaseFlip (singleSignFlip_norm k)])
    ((Complex.continuous_ofReal.measurable.comp measurable_vecNormSq).pow_const 2)

/-- Off-diagonal entries of `momentC` vanish. -/
@[simp] theorem momentC_apply_of_ne {M : ℕ} (lam : Fin M → ℝ) {k m : Fin M} (hkm : k ≠ m) :
    momentC lam k m = 0 := by simp [momentC, momentCComplex_apply_of_ne lam hkm]

/-- Off-diagonal entries of `whitenedAComplex` vanish by phase-flip symmetry. -/
@[simp] theorem whitenedAComplex_apply_of_ne {M : ℕ} (lam : Fin M → ℝ) {k m : Fin M}
    (hkm : k ≠ m) : whitenedAComplex lam k m = 0 := by
  rw [whitenedAComplex, Matrix.of_apply]
  have h0 : ∫ ubar, (star (ubar k) * ubar m) / (diagQuadForm lam ubar : ℂ)
      ∂stdComplexGaussian M = 0 :=
    integral_star_mul_div_eq_zero_of_ne hkm
      (map_phaseFlip_stdComplexGaussian (singleSignFlip_norm k))
      (fun z ↦ by rw [diagQuadForm_phaseFlip lam (singleSignFlip_norm k)])
      (Complex.continuous_ofReal.measurable.comp (measurable_diagQuadForm lam))
  rw [h0, mul_zero]

/-- Off-diagonal entries of `whitenedA` vanish. -/
@[simp] theorem whitenedA_apply_of_ne {M : ℕ} (lam : Fin M → ℝ) {k m : Fin M} (hkm : k ≠ m) :
    whitenedA lam k m = 0 := by simp [whitenedA, whitenedAComplex_apply_of_ne lam hkm]

/-- Off-diagonal entries of `whitenedCComplex` vanish by phase-flip symmetry. -/
@[simp] theorem whitenedCComplex_apply_of_ne {M : ℕ} (lam : Fin M → ℝ) {k m : Fin M}
    (hkm : k ≠ m) : whitenedCComplex lam k m = 0 := by
  rw [whitenedCComplex, Matrix.of_apply]
  exact integral_star_mul_div_eq_zero_of_ne hkm
    (map_phaseFlip_stdComplexGaussian (singleSignFlip_norm k))
    (fun z ↦ by rw [diagQuadForm_phaseFlip lam (singleSignFlip_norm k)])
    ((Complex.continuous_ofReal.measurable.comp (measurable_diagQuadForm lam)).pow_const 2)

/-- Off-diagonal entries of `whitenedC` vanish. -/
@[simp] theorem whitenedC_apply_of_ne {M : ℕ} (lam : Fin M → ℝ) {k m : Fin M} (hkm : k ≠ m) :
    whitenedC lam k m = 0 := by simp [whitenedC, whitenedCComplex_apply_of_ne lam hkm]

/-- Diagonal entries of `momentAComplex` are real, so $A_{\mathbb{C}} = A$ as complex matrices. -/
theorem momentAComplex_eq_map_ofReal {M : ℕ} (lam : Fin M → ℝ) :
    momentAComplex lam = (momentA lam).map Complex.ofReal := by
  ext k m; by_cases hkm : k = m
  · subst hkm; simp only [momentA, momentAComplex, Matrix.map_apply, Matrix.of_apply]
    simp_rw [star_self_div_ofReal_eq_ofReal]
    rw [integral_complex_ofReal, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
      ← Complex.ofReal_mul, Complex.ofReal_re]
  · simp [momentAComplex_apply_of_ne lam hkm, momentA_apply_of_ne lam hkm]

/-- Diagonal entries of `momentCComplex` are real, so $C_{\mathbb{C}} = C$ as complex matrices. -/
theorem momentCComplex_eq_map_ofReal {M : ℕ} (lam : Fin M → ℝ) :
    momentCComplex lam = (momentC lam).map Complex.ofReal := by
  ext k m; by_cases hkm : k = m
  · subst hkm; simp only [momentC, momentCComplex, Matrix.map_apply, Matrix.of_apply]
    simp_rw [← Complex.ofReal_pow, star_self_div_ofReal_eq_ofReal]
    rw [integral_complex_ofReal, Complex.ofReal_re]
  · simp [momentCComplex_apply_of_ne lam hkm, momentC_apply_of_ne lam hkm]

/-- Diagonal entries of `whitenedAComplex` are real, so $\bar{A}_{\mathbb{C}} = \bar{A}$ as complex
matrices. -/
theorem whitenedAComplex_eq_map_ofReal {M : ℕ} (lam : Fin M → ℝ) :
    whitenedAComplex lam = (whitenedA lam).map Complex.ofReal := by
  ext k m; by_cases hkm : k = m
  · subst hkm; simp only [whitenedA, whitenedAComplex, Matrix.map_apply, Matrix.of_apply]
    simp_rw [star_self_div_ofReal_eq_ofReal]
    rw [integral_complex_ofReal, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
      ← Complex.ofReal_mul, Complex.ofReal_re]
  · simp [whitenedAComplex_apply_of_ne lam hkm, whitenedA_apply_of_ne lam hkm]

/-- Diagonal entries of `whitenedCComplex` are real, so $\bar{C}_{\mathbb{C}} = \bar{C}$ as complex
matrices. -/
theorem whitenedCComplex_eq_map_ofReal {M : ℕ} (lam : Fin M → ℝ) :
    whitenedCComplex lam = (whitenedC lam).map Complex.ofReal := by
  ext k m; by_cases hkm : k = m
  · subst hkm; simp only [whitenedC, whitenedCComplex, Matrix.map_apply, Matrix.of_apply]
    simp_rw [← Complex.ofReal_pow, star_self_div_ofReal_eq_ofReal]
    rw [integral_complex_ofReal, Complex.ofReal_re]
  · simp [whitenedCComplex_apply_of_ne lam hkm, whitenedC_apply_of_ne lam hkm]

/-- Diagonal entry formula $\bar{A}(k, k) = 2\,\mathbb{E}[s_k]$. -/
theorem whitenedA_diag_eq {M : ℕ} (lam : Fin M → ℝ) (k : Fin M) :
    whitenedA lam k k = 2 * ∫ ubar, rvSk lam k ubar ∂stdComplexGaussian M := by
  simp only [whitenedA, whitenedAComplex, Matrix.of_apply, rvSk]
  simp_rw [star_self_div_ofReal_eq_ofReal]
  rw [integral_complex_ofReal, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
    ← Complex.ofReal_mul, Complex.ofReal_re]

/-- Diagonal entry formula $\bar{B}(k, k) = \mathbb{E}[s_k^2]$. -/
theorem whitenedB_diag_eq {M : ℕ} (lam : Fin M → ℝ) (k : Fin M) :
    whitenedB lam k k = ∫ ubar, rvSk lam k ubar ^ 2 ∂stdComplexGaussian M := by
  simp only [whitenedB, Matrix.of_apply, rvSk, div_pow]
  exact congrArg _ (funext fun _ ↦ by ring)

/-- Whitening relation $A = \Lambda \bar{A}$ when all $\lambda_j \ge 0$. -/
theorem momentA_eq_diagonal_mul_whitenedA {M : ℕ} {lam : Fin M → ℝ} (hlam : ∀ j, 0 ≤ lam j) :
    momentA lam = Matrix.diagonal lam * whitenedA lam := by
  ext k m
  rw [Matrix.diagonal_mul]
  by_cases hkm : k = m
  · subst hkm
    rw [whitenedA_diag_eq]
    simp only [momentA, momentAComplex, Matrix.of_apply, ← map_whitenMap_stdComplexGaussian hlam]
    have hmeas : AEStronglyMeasurable (fun u : Fin M → ℂ ↦ (star (u k) * u k) / (vecNormSq u : ℂ))
        ((stdComplexGaussian M).map (whitenMap lam)) :=
      (measurable_star_mul_div k k
        (Complex.continuous_ofReal.measurable.comp measurable_vecNormSq)).aestronglyMeasurable
    have hint : (∫ u, (star (u k) * u k) / (vecNormSq u : ℂ)
        ∂(stdComplexGaussian M).map (whitenMap lam)) =
        ↑(lam k * ∫ ubar, rvSk lam k ubar ∂stdComplexGaussian M) := by
      rw [integral_map (measurable_whitenMap lam).aemeasurable hmeas]
      simp_rw [star_self_div_ofReal_eq_ofReal, vecNormSq_whitenMap hlam,
        norm_sq_whitenMap_apply hlam]
      rw [integral_complex_ofReal]
      congr 1
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun ubar ↦ ?_)
      simp only [rvSk]; ring
    rw [hint, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_mul, Complex.ofReal_re]
    ring
  · simp [momentA_apply_of_ne lam hkm, whitenedA_apply_of_ne lam hkm]

/-- Whitening relation $B = \Lambda \bar{B} \Lambda$ when all $\lambda_j \ge 0$. -/
theorem momentB_eq_diagonal_mul_whitenedB_mul_diagonal {M : ℕ} {lam : Fin M → ℝ}
    (hlam : ∀ j, 0 ≤ lam j) :
    momentB lam = Matrix.diagonal lam * whitenedB lam * Matrix.diagonal lam := by
  ext k m
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  simp only [momentB, whitenedB, Matrix.of_apply, ← map_whitenMap_stdComplexGaussian hlam]
  have hmeas : AEStronglyMeasurable
      (fun u : Fin M → ℂ ↦ (‖u k‖ ^ 2 * ‖u m‖ ^ 2) / (vecNormSq u) ^ 2)
      ((stdComplexGaussian M).map (whitenMap lam)) :=
    ((((measurable_pi_apply k).norm.pow_const 2).mul
      ((measurable_pi_apply m).norm.pow_const 2)).div
      (measurable_vecNormSq.pow_const 2)).aestronglyMeasurable
  rw [integral_map (measurable_whitenMap lam).aemeasurable hmeas]
  simp_rw [vecNormSq_whitenMap hlam, norm_sq_whitenMap_apply hlam]
  rw [← integral_const_mul, ← integral_mul_const]
  exact integral_congr_ae (ae_of_all _ fun _ ↦ by ring)

/-- Whitening relation $C = \Lambda \bar{C}$ when all $\lambda_j \ge 0$. -/
theorem momentC_eq_diagonal_mul_whitenedC {M : ℕ} {lam : Fin M → ℝ} (hlam : ∀ j, 0 ≤ lam j) :
    momentC lam = Matrix.diagonal lam * whitenedC lam := by
  ext k m
  rw [Matrix.diagonal_mul]
  by_cases hkm : k = m
  · subst hkm
    simp only [momentC, momentCComplex, whitenedC, whitenedCComplex, Matrix.of_apply,
      ← map_whitenMap_stdComplexGaussian hlam]
    have hmeas : AEStronglyMeasurable
        (fun u : Fin M → ℂ ↦ (star (u k) * u k) / ((vecNormSq u : ℂ) ^ 2))
        ((stdComplexGaussian M).map (whitenMap lam)) :=
      (measurable_star_mul_div k k
        ((Complex.continuous_ofReal.measurable.comp measurable_vecNormSq).pow_const
          2)).aestronglyMeasurable
    rw [integral_map (measurable_whitenMap lam).aemeasurable hmeas]
    simp_rw [← Complex.ofReal_pow, star_self_div_ofReal_eq_ofReal, vecNormSq_whitenMap hlam,
      norm_sq_whitenMap_apply hlam]
    rw [integral_complex_ofReal, integral_complex_ofReal, Complex.ofReal_re, Complex.ofReal_re,
      ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun _ ↦ by ring)
  · simp [momentC_apply_of_ne lam hkm, whitenedC_apply_of_ne lam hkm]

/-- Pointwise nonnegativity $0 \le s_k(\bar{u})$ when all $\lambda_j \ge 0$. -/
theorem rvSk_nonneg {M : ℕ} {lam : Fin M → ℝ} (hlam : ∀ j, 0 ≤ lam j) (k : Fin M)
    (ubar : Fin M → ℂ) : 0 ≤ rvSk lam k ubar :=
  div_nonneg (sq_nonneg _) (diagQuadForm_nonneg hlam ubar)

/-- Pointwise upper bound $s_k(\bar{u}) \le \lambda_k^{-1}$ when all $\lambda_j > 0$ (including the
totalized $0 / 0 = 0$ value at $\bar{u} = 0$). -/
theorem rvSk_le_inv {M : ℕ} {lam : Fin M → ℝ} (hlam : ∀ j, 0 < lam j) (k : Fin M)
    (ubar : Fin M → ℂ) : rvSk lam k ubar ≤ (lam k)⁻¹ := by
  rw [rvSk]
  by_cases hD : diagQuadForm lam ubar = 0
  · rw [hD, div_zero]; exact inv_nonneg.mpr (hlam k).le
  · have hpos : 0 < diagQuadForm lam ubar :=
      lt_of_le_of_ne (diagQuadForm_nonneg (fun j ↦ (hlam j).le) ubar) (Ne.symm hD)
    rw [div_le_iff₀ hpos]
    have hle : lam k * ‖ubar k‖ ^ 2 ≤ diagQuadForm lam ubar := by
      rw [diagQuadForm_def]
      exact single_le_sum (fun j _ ↦ mul_nonneg (hlam j).le (sq_nonneg ‖ubar j‖)) (mem_univ k)
    calc ‖ubar k‖ ^ 2 = (lam k)⁻¹ * (lam k * ‖ubar k‖ ^ 2) := by field_simp [(hlam k).ne']
      _ ≤ (lam k)⁻¹ * diagQuadForm lam ubar :=
          mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr (hlam k).le)

/-- Pointwise nonnegativity $0 \le s_{k\bar{k}}(\bar{u})$ when all $\lambda_j \ge 0$. -/
theorem rvSkkbar_nonneg {M : ℕ} {lam : Fin M → ℝ} (hlam : ∀ j, 0 ≤ lam j) (k kbar : Fin M)
    (ubar : Fin M → ℂ) : 0 ≤ rvSkkbar lam k kbar ubar := by
  rw [rvSkkbar]
  exact div_nonneg (add_nonneg (mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _))
    (mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _))) (diagQuadForm_nonneg hlam ubar)

/-- Pointwise upper bound $s_{k\bar{k}}(\bar{u}) \le (\sqrt{\lambda_k \lambda_{\bar{k}}})^{-1}$
for $k \neq \bar{k}$ and $\lambda_j > 0$. -/
theorem rvSkkbar_le_inv_sqrt {M : ℕ} {lam : Fin M → ℝ} (hlam : ∀ j, 0 < lam j) {k kbar : Fin M}
    (hne : k ≠ kbar) (ubar : Fin M → ℂ) :
    rvSkkbar lam k kbar ubar ≤ 1 / Real.sqrt (lam k * lam kbar) := by
  have hk := hlam k
  have hkbar := hlam kbar
  have hprod : 0 < lam k * lam kbar := mul_pos hk hkbar
  rw [rvSkkbar]
  by_cases hD : diagQuadForm lam ubar = 0
  · rw [hD, div_zero]; positivity
  · have hpos : 0 < diagQuadForm lam ubar :=
      lt_of_le_of_ne (diagQuadForm_nonneg (fun j ↦ (hlam j).le) ubar) (Ne.symm hD)
    rw [div_le_div_iff₀ hpos (Real.sqrt_pos.mpr hprod), one_mul]
    have hpair : lam k * ‖ubar k‖ ^ 2 + lam kbar * ‖ubar kbar‖ ^ 2 ≤ diagQuadForm lam ubar := by
      rw [diagQuadForm, ← add_sum_erase _ _ (mem_univ k),
        ← add_sum_erase _ _ (mem_erase.mpr ⟨hne.symm, mem_univ kbar⟩), ← add_assoc]
      exact le_add_of_nonneg_right
        (sum_nonneg fun j _ ↦ mul_nonneg (hlam j).le (sq_nonneg _))
    have hlhs : (Real.sqrt (lam k / lam kbar) * ‖ubar k‖ ^ 2 +
        Real.sqrt (lam kbar / lam k) * ‖ubar kbar‖ ^ 2) * Real.sqrt (lam k * lam kbar) =
        lam k * ‖ubar k‖ ^ 2 + lam kbar * ‖ubar kbar‖ ^ 2 := by
      have h1 : Real.sqrt (lam k / lam kbar) * Real.sqrt (lam k * lam kbar) = lam k := by
        rw [← Real.sqrt_mul (div_pos hk hkbar).le,
          show (lam k / lam kbar) * (lam k * lam kbar) = lam k ^ 2 by
            field_simp [hkbar.ne'],
          Real.sqrt_sq hk.le]
      have h2 : Real.sqrt (lam kbar / lam k) * Real.sqrt (lam k * lam kbar) = lam kbar := by
        rw [← Real.sqrt_mul (div_pos hkbar hk).le,
          show (lam kbar / lam k) * (lam k * lam kbar) = lam kbar ^ 2 by
            field_simp [hk.ne'],
          Real.sqrt_sq hkbar.le]
      calc (Real.sqrt (lam k / lam kbar) * ‖ubar k‖ ^ 2 +
            Real.sqrt (lam kbar / lam k) * ‖ubar kbar‖ ^ 2) * Real.sqrt (lam k * lam kbar)
          = (Real.sqrt (lam k / lam kbar) * Real.sqrt (lam k * lam kbar)) * ‖ubar k‖ ^ 2 +
            (Real.sqrt (lam kbar / lam k) * Real.sqrt (lam k * lam kbar)) * ‖ubar kbar‖ ^ 2 := by
              ring
        _ = lam k * ‖ubar k‖ ^ 2 + lam kbar * ‖ubar kbar‖ ^ 2 := by rw [h1, h2]
    rwa [hlhs]

/-- Pointwise bound $s_{k\bar{k}}(\bar{u}) \le 2 / \sqrt{\lambda_k \lambda_{\bar{k}}}$ valid for all
$k, \bar{k}$ when $\lambda_j > 0$. -/
theorem rvSkkbar_le_two_div_sqrt {M : ℕ} {lam : Fin M → ℝ} (hlam : ∀ j, 0 < lam j)
    (k kbar : Fin M) (ubar : Fin M → ℂ) :
    rvSkkbar lam k kbar ubar ≤ 2 / Real.sqrt (lam k * lam kbar) := by
  have heq : rvSkkbar lam k kbar ubar =
      Real.sqrt (lam k / lam kbar) * rvSk lam k ubar +
        Real.sqrt (lam kbar / lam k) * rvSk lam kbar ubar := by simp only [rvSkkbar, rvSk]; ring
  rw [heq]
  have h1 := mul_le_mul_of_nonneg_left (rvSk_le_inv hlam k ubar)
    (Real.sqrt_nonneg (lam k / lam kbar))
  have h2 := mul_le_mul_of_nonneg_left (rvSk_le_inv hlam kbar ubar)
    (Real.sqrt_nonneg (lam kbar / lam k))
  have hk := hlam k
  have hkbar := hlam kbar
  have hc1 : Real.sqrt (lam k / lam kbar) * (lam k)⁻¹ = 1 / Real.sqrt (lam k * lam kbar) := by
    rw [Real.sqrt_div hk.le, Real.sqrt_mul hk.le]
    have hsk : Real.sqrt (lam k) ^ 2 = lam k := Real.sq_sqrt hk.le
    have hsk_ne : Real.sqrt (lam k) ≠ 0 := (Real.sqrt_pos.mpr hk).ne'
    have hskbar_ne : Real.sqrt (lam kbar) ≠ 0 := (Real.sqrt_pos.mpr hkbar).ne'
    field_simp [hk.ne', hsk_ne, hskbar_ne]
    exact hsk
  have hc2 : Real.sqrt (lam kbar / lam k) * (lam kbar)⁻¹ = 1 / Real.sqrt (lam k * lam kbar) := by
    rw [Real.sqrt_div hkbar.le, Real.sqrt_mul hk.le]
    have hskbar : Real.sqrt (lam kbar) ^ 2 = lam kbar := Real.sq_sqrt hkbar.le
    have hsk_ne : Real.sqrt (lam k) ≠ 0 := (Real.sqrt_pos.mpr hk).ne'
    have hskbar_ne : Real.sqrt (lam kbar) ≠ 0 := (Real.sqrt_pos.mpr hkbar).ne'
    field_simp [hkbar.ne', hsk_ne, hskbar_ne]
    exact hskbar
  rw [hc1] at h1
  rw [hc2] at h2
  have htwo : 1 / Real.sqrt (lam k * lam kbar) + 1 / Real.sqrt (lam k * lam kbar) =
      2 / Real.sqrt (lam k * lam kbar) := by ring
  exact (add_le_add h1 h2).trans_eq htwo

/-- Integrability of $s_k$ under $\mathcal{CN}(0, I_M)$ when all $\lambda_j > 0$. -/
theorem integrable_rvSk {M : ℕ} {lam : Fin M → ℝ} (hlam : ∀ j, 0 < lam j) (k : Fin M) :
    Integrable (rvSk lam k) (stdComplexGaussian M) := by
  have hm : Measurable (rvSk lam k) :=
    ((measurable_pi_apply k).norm.pow_const 2).div (measurable_diagQuadForm lam)
  exact Integrable.of_mem_Icc 0 (lam k)⁻¹ hm.aemeasurable
    (ae_of_all _ fun ubar ↦ ⟨rvSk_nonneg (fun j ↦ (hlam j).le) k ubar, rvSk_le_inv hlam k ubar⟩)

/-- Integrability of $s_k^2$ under $\mathcal{CN}(0, I_M)$ when all $\lambda_j > 0$. -/
theorem integrable_rvSk_sq {M : ℕ} {lam : Fin M → ℝ} (hlam : ∀ j, 0 < lam j) (k : Fin M) :
    Integrable (fun ubar ↦ rvSk lam k ubar ^ 2) (stdComplexGaussian M) := by
  have hm : Measurable (fun ubar ↦ rvSk lam k ubar ^ 2) :=
    (((measurable_pi_apply k).norm.pow_const 2).div (measurable_diagQuadForm lam)).pow_const 2
  refine Integrable.of_mem_Icc 0 ((lam k)⁻¹ ^ 2) hm.aemeasurable
    (ae_of_all _ fun ubar ↦ ⟨sq_nonneg _, ?_⟩)
  exact pow_le_pow_left₀ (rvSk_nonneg (fun j ↦ (hlam j).le) k ubar) (rvSk_le_inv hlam k ubar) 2

/-- Integrability of $s_{k\bar{k}}^2$ under $\mathcal{CN}(0, I_M)$ when all $\lambda_j > 0$. -/
theorem integrable_rvSkkbar_sq {M : ℕ} {lam : Fin M → ℝ} (hlam : ∀ j, 0 < lam j)
    (k kbar : Fin M) :
    Integrable (fun ubar ↦ rvSkkbar lam k kbar ubar ^ 2) (stdComplexGaussian M) := by
  have hm : Measurable (fun ubar ↦ rvSkkbar lam k kbar ubar ^ 2) := by
    unfold rvSkkbar
    exact ((((measurable_const.mul ((measurable_pi_apply k).norm.pow_const 2)).add
      (measurable_const.mul ((measurable_pi_apply kbar).norm.pow_const 2)))).div
      (measurable_diagQuadForm lam)).pow_const 2
  refine Integrable.of_mem_Icc 0 ((2 / Real.sqrt (lam k * lam kbar)) ^ 2) hm.aemeasurable
    (ae_of_all _ fun ubar ↦ ⟨sq_nonneg _, ?_⟩)
  exact pow_le_pow_left₀ (rvSkkbar_nonneg (fun j ↦ (hlam j).le) k kbar ubar)
    (rvSkkbar_le_two_div_sqrt hlam k kbar ubar) 2

/-- Off-diagonal entry decomposition
$\bar{B}(k, \bar{k}) = \frac{1}{2}\mathbb{E}[s_{k\bar{k}}^2] -
\frac{1}{2}(\lambda_k / \lambda_{\bar{k}})\mathbb{E}[s_k^2] -
\frac{1}{2}(\lambda_{\bar{k}} / \lambda_k)\mathbb{E}[s_{\bar{k}}^2]$ when all $\lambda_j > 0$. -/
theorem whitenedB_offDiag_eq {M : ℕ} {lam : Fin M → ℝ} (hlam : ∀ j, 0 < lam j)
    (k kbar : Fin M) :
    whitenedB lam k kbar =
      (1 / 2) * (∫ ubar, rvSkkbar lam k kbar ubar ^ 2 ∂stdComplexGaussian M) -
        (1 / 2) * (lam k / lam kbar) * (∫ ubar, rvSk lam k ubar ^ 2 ∂stdComplexGaussian M) -
        (1 / 2) * (lam kbar / lam k) *
          (∫ ubar, rvSk lam kbar ubar ^ 2 ∂stdComplexGaussian M) := by
  rw [whitenedB, Matrix.of_apply]
  simp_rw [normSq_mul_div_sq_eq_rvSkkbar (hlam k) (hlam kbar)]
  have hi1 := (integrable_rvSkkbar_sq hlam k kbar).const_mul (1 / 2)
  have hi2 := (integrable_rvSk_sq hlam k).const_mul ((1 / 2) * (lam k / lam kbar))
  have hi3 := (integrable_rvSk_sq hlam kbar).const_mul ((1 / 2) * (lam kbar / lam k))
  have h12 : Integrable (fun ubar ↦ (1 / 2) * rvSkkbar lam k kbar ubar ^ 2 -
      (1 / 2) * (lam k / lam kbar) * rvSk lam k ubar ^ 2) (stdComplexGaussian M) := hi1.sub hi2
  rw [integral_sub h12 hi3, integral_sub hi1 hi2, integral_const_mul, integral_const_mul,
    integral_const_mul]

/-- Diagonal entry decomposition
$\bar{C}(k, k) = \frac{1}{2}\mathbb{E}[z_k^2] - \frac{1}{2}\mathbb{E}[s_k^2] -
\frac{1}{2}\mathbb{E}[r^2]$ when $\lambda_j > 0$ and $z_k^2, r^2$ are integrable under
$\mathcal{CN}(0, I_M)$. -/
theorem whitenedC_diag_eq_of_integrable {M : ℕ} {lam : Fin M → ℝ} (hlam : ∀ j, 0 < lam j)
    (k : Fin M)
    (hz : Integrable (fun ubar ↦ rvZk lam k ubar ^ 2) (stdComplexGaussian M))
    (hr : Integrable (fun ubar ↦ rvR lam ubar ^ 2) (stdComplexGaussian M)) :
    whitenedC lam k k =
      (1 / 2) * (∫ ubar, rvZk lam k ubar ^ 2 ∂stdComplexGaussian M) -
        (1 / 2) * (∫ ubar, rvSk lam k ubar ^ 2 ∂stdComplexGaussian M) -
        (1 / 2) * (∫ ubar, rvR lam ubar ^ 2 ∂stdComplexGaussian M) := by
  simp only [whitenedC, whitenedCComplex, Matrix.of_apply]
  simp_rw [← Complex.ofReal_pow, star_self_div_ofReal_eq_ofReal]
  rw [integral_complex_ofReal, Complex.ofReal_re]
  simp_rw [normSq_div_sq_eq_rvZk lam k]
  have hi1 := hz.const_mul (1 / 2)
  have hi2 := (integrable_rvSk_sq hlam k).const_mul (1 / 2)
  have hi3 := hr.const_mul (1 / 2)
  have h12 : Integrable (fun ubar ↦ (1 / 2) * rvZk lam k ubar ^ 2 -
      (1 / 2) * rvSk lam k ubar ^ 2) (stdComplexGaussian M) := hi1.sub hi2
  rw [integral_sub h12 hi3, integral_sub hi1 hi2, integral_const_mul, integral_const_mul,
    integral_const_mul]

end Papers.arxiv_2108_03721

end
