module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leigh A Roberts, "On the derivation of the
   Khmaladze transforms", arXiv:2101.07795, https://arxiv.org/abs/2101.07795. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_07795.PearsonReflection
public import Papers.arxiv_2101_07795.BridgeProjection

import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# Score Function Normalization and the General Khmaladze Rotation

Lean 4 formalization (under standard Lean axioms) of Sections 2.5, 2.6, and 2.7 of Leigh A
Roberts, *On the derivation of the Khmaladze transforms* (`arXiv:2101.07795`), over an arbitrary
finite cell index type `ι`.

Section 2.5 introduces the $P$-reflection operator $U_{\xi,\eta} = I - c(\xi - \eta)(\xi - \eta)^T
D_p$ on the dual function space, the likelihood-ratio diagonal rescaling $L = D_r^{1/2} D_p^{-1/2}$
satisfying $L D_p L = D_r$, and the known-parameter rotation $U_{q_0, L s_0} L$ preserving the
functional Brownian bridge covariance and Gaussian law. Section 2.6 constructs the raw and
normalized score matrices, the augmented $P$-orthonormal basis $q = (q_0, q_1, \dots, q_K)$, the
standardized and primal $q$-projection matrices $\widehat{\pi}_{\sqrt{p}}$ and $\Pi_P^q$, the
$q$-projected $P$-Brownian motion $v_P^q(\varphi)$, and the expected squared norm $N - (K + 1)$.
Section 2.7 inductively composes $P$-reflections into the general Khmaladze rotation $V_K$
satisfying $V_K L s_k = q_k$ and $V_K^T D_p V_K = D_p$, establishing the general distributional
rotation $v_R^s(\psi) \stackrel{d}{=} v_P^q(V_K L \psi)$.

## Main declarations

* **Section 2.5**: `Papers.arxiv_2101_07795.probReflectCoeff`,
  `Papers.arxiv_2101_07795.probReflectMatrix`,
  `Papers.arxiv_2101_07795.probReflectMatrix_mul_self`,
  `Papers.arxiv_2101_07795.probReflectMatrix_mulVec_left`,
  `Papers.arxiv_2101_07795.probReflectMatrix_mulVec_right`,
  `Papers.arxiv_2101_07795.transpose_probReflectMatrix_mul_diagProbMatrix_mul`,
  `Papers.arxiv_2101_07795.likelihoodRatioDiag`,
  `Papers.arxiv_2101_07795.likelihoodRatioDiag_mul_diagProbMatrix_mul`,
  `Papers.arxiv_2101_07795.knownParamRotation`,
  `Papers.arxiv_2101_07795.knownParamRotation_mulVec_onesVec`,
  `Papers.arxiv_2101_07795.covariance_bbFunc_knownParamRotation`,
  `Papers.arxiv_2101_07795.map_bbFunc_knownParamRotation_stdGaussian`.
* **Section 2.6**: `Papers.arxiv_2101_07795.rawScoreMatrix`,
  `Papers.arxiv_2101_07795.pearsonJacobianMatrix`, `Papers.arxiv_2101_07795.fisherInfoMatrix`,
  `Papers.arxiv_2101_07795.normScoreMatrix`, `Papers.arxiv_2101_07795.augScoreVec`,
  `Papers.arxiv_2101_07795.probInner_augScoreVec`,
  `Papers.arxiv_2101_07795.IsProbOrthonormal`, `Papers.arxiv_2101_07795.hatProjMatrix`,
  `Papers.arxiv_2101_07795.qPrimalProj`,
  `Papers.arxiv_2101_07795.pearsonJacobianMatrix_mul_inv_mul_transpose`,
  `Papers.arxiv_2101_07795.pearsonProjMatrix_sub_proj_eq_hatProjMatrix`,
  `Papers.arxiv_2101_07795.hatProjMatrix_mul_self`,
  `Papers.arxiv_2101_07795.qPrimalProj_mul_self`,
  `Papers.arxiv_2101_07795.qPrimalProj_mul_diagProbMatrix_mul_transpose`,
  `Papers.arxiv_2101_07795.trace_hatProjMatrix`,
  `Papers.arxiv_2101_07795.integral_norm_sq_qProjGaussianMap_stdGaussian`,
  `Papers.arxiv_2101_07795.qProjBbFunc`, `Papers.arxiv_2101_07795.qProjBbFunc_eq_bmFunc_sub`,
  `Papers.arxiv_2101_07795.qProjBbFunc_basis_eq_zero`,
  `Papers.arxiv_2101_07795.covariance_qProjBbFunc`.
* **Section 2.7**: `Papers.arxiv_2101_07795.reflectionChain`,
  `Papers.arxiv_2101_07795.khmaladzeRotationMatrix`,
  `Papers.arxiv_2101_07795.khmaladzeRotationMatrix_isometry`,
  `Papers.arxiv_2101_07795.khmaladzeRotationMatrix_mulVec`,
  `Papers.arxiv_2101_07795.covariance_qProjBbFunc_khmaladzeRotation`,
  `Papers.arxiv_2101_07795.map_qProjBbFunc_khmaladzeRotation_stdGaussian`,
  `Papers.arxiv_2101_07795.exists_fin_three_khmaladze_rotation_witness`.

## Source correspondence

From `main.tex` (`arXiv:2101.07795`):

* Section 2.5 (`\eqref{e 54}`, lines 480–532):
  `Papers.arxiv_2101_07795.probReflectCoeff`, `Papers.arxiv_2101_07795.probReflectCoeff_self`,
  `Papers.arxiv_2101_07795.probReflectCoeff_comm`,
  `Papers.arxiv_2101_07795.probReflectCoeff_eq_one_div`,
  `Papers.arxiv_2101_07795.probReflectMatrix`, `Papers.arxiv_2101_07795.probReflectMatrix_self`,
  `Papers.arxiv_2101_07795.probReflectMatrix_mulVec`,
  `Papers.arxiv_2101_07795.probReflectMatrix_mul_self`,
  `Papers.arxiv_2101_07795.probReflectMatrix_mulVec_left`,
  `Papers.arxiv_2101_07795.probReflectMatrix_mulVec_right`,
  `Papers.arxiv_2101_07795.probReflectMatrix_mulVec_of_probInner_eq_zero`,
  `Papers.arxiv_2101_07795.transpose_probReflectMatrix_mul_diagProbMatrix_mul`,
  `Papers.arxiv_2101_07795.probInner_probReflectMatrix_mulVec`,
  `Papers.arxiv_2101_07795.likelihoodRatioDiag`,
  `Papers.arxiv_2101_07795.likelihoodRatioDiag_mul_diagProbMatrix_mul`,
  `Papers.arxiv_2101_07795.probInner_likelihoodRatioDiag_mulVec`,
  `Papers.arxiv_2101_07795.knownParamRotation`,
  `Papers.arxiv_2101_07795.knownParamRotation_mulVec_onesVec`,
  `Papers.arxiv_2101_07795.probInner_knownParamRotation_mulVec`,
  `Papers.arxiv_2101_07795.covariance_bbFunc_knownParamRotation`,
  `Papers.arxiv_2101_07795.map_bbFunc_knownParamRotation_stdGaussian`.
* Section 2.6 (`\eqref{e 47}`, `\eqref{e 56}`, `\eqref{e 15}`, `\eqref{e 3}`, `\eqref{e 20}`,
  `\eqref{e 22}`, lines 533–731):
  `Papers.arxiv_2101_07795.rawScoreMatrix`, `Papers.arxiv_2101_07795.pearsonJacobianMatrix`,
  `Papers.arxiv_2101_07795.fisherInfoMatrix`, `Papers.arxiv_2101_07795.normScoreMatrix`,
  `Papers.arxiv_2101_07795.augScoreVec`,
  `Papers.arxiv_2101_07795.diagProbMatrix_mul_rawScoreMatrix`,
  `Papers.arxiv_2101_07795.fisherInfoMatrix_eq_transpose_mul_diagProbMatrix_mul`,
  `Papers.arxiv_2101_07795.transpose_pearsonJacobianMatrix_mulVec_sqrtProbVec`,
  `Papers.arxiv_2101_07795.probInner_augScoreVec`,
  `Papers.arxiv_2101_07795.IsProbOrthonormal`, `Papers.arxiv_2101_07795.hatProjMatrix`,
  `Papers.arxiv_2101_07795.qPrimalProj`,
  `Papers.arxiv_2101_07795.pearsonJacobianMatrix_mul_inv_mul_transpose`,
  `Papers.arxiv_2101_07795.pearsonProjMatrix_sub_proj_eq_hatProjMatrix`,
  `Papers.arxiv_2101_07795.transpose_hatProjMatrix`,
  `Papers.arxiv_2101_07795.hatProjMatrix_mul_self`,
  `Papers.arxiv_2101_07795.diagSqrtProbMatrix_mul_hatProjMatrix`,
  `Papers.arxiv_2101_07795.qPrimalProj_mul_self`,
  `Papers.arxiv_2101_07795.qPrimalProj_mul_diagProbMatrix_mul_transpose`,
  `Papers.arxiv_2101_07795.trace_hatProjMatrix`,
  `Papers.arxiv_2101_07795.qProjGaussianMap`,
  `Papers.arxiv_2101_07795.integral_norm_sq_qProjGaussianMap_stdGaussian`,
  `Papers.arxiv_2101_07795.qProjBbFunc`, `Papers.arxiv_2101_07795.qProjBbFunc_eq_bmFunc_sub`,
  `Papers.arxiv_2101_07795.qProjBbFunc_basis_eq_zero`,
  `Papers.arxiv_2101_07795.covariance_qProjBbFunc`.
* Section 2.7 (``, `\eqref{e 23}`, lines 732–777):
  `Papers.arxiv_2101_07795.reflectionChain`,
  `Papers.arxiv_2101_07795.khmaladzeRotationMatrix`,
  `Papers.arxiv_2101_07795.khmaladzeRotationMatrix_isometry`,
  `Papers.arxiv_2101_07795.khmaladzeRotationMatrix_mulVec`,
  `Papers.arxiv_2101_07795.covariance_qProjBbFunc_khmaladzeRotation`,
  `Papers.arxiv_2101_07795.map_qProjBbFunc_khmaladzeRotation_stdGaussian`,
  `Papers.arxiv_2101_07795.exists_fin_three_khmaladze_rotation_witness`.

## Formalization notes

* Sign before vanishing orthogonal term (Section 2.6.2, `\eqref{e 2}`, line 619): expanding
  `(I - B (Bᵀ B)⁻¹ Bᵀ) (I - √p √pᵀ) Z` gives `+ B (Bᵀ B)⁻¹ Bᵀ √p √pᵀ Z`, which vanishes since
  `Bᵀ √p = 0` (`Papers.arxiv_2101_07795.transpose_pearsonJacobianMatrix_mulVec_sqrtProbVec`).
* Typographical notes: line 703 prints `v_F^q(x)` for `v_P^q(x)`; lines 718, 729 print `n` for
  cell count `N` in `df = n - K - 1` (`Papers.arxiv_2101_07795.trace_hatProjMatrix`).
-/

@[expose] public section

noncomputable section

open Convexity Filter MeasureTheory Matrix ProbabilityTheory Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2101_07795

/-! ### Section 2.5: Dual-Space $P$-Reflection and Known-Parameter Khmaladze Rotation -/

section LikelihoodRatioDiagBasic

variable {ι : Type*} [DecidableEq ι]

/-- Likelihood-ratio diagonal matrix $L = D_r^{1/2} D_p^{-1/2} = \mathrm{diag}(\sqrt{r_j/p_j})$. -/
def likelihoodRatioDiag (p r : StdSimplex ℝ≥0 ι) : Matrix ι ι ℝ :=
  Matrix.diagonal fun j ↦ Real.sqrt (r.weights j : ℝ) / Real.sqrt (p.weights j : ℝ)

/-- Unfolding lemma for `Papers.arxiv_2101_07795.likelihoodRatioDiag`. -/
lemma likelihoodRatioDiag_def (p r : StdSimplex ℝ≥0 ι) :
    likelihoodRatioDiag p r =
      Matrix.diagonal fun j ↦ Real.sqrt (r.weights j : ℝ) / Real.sqrt (p.weights j : ℝ) :=
  rfl

@[simp, grind =]
lemma likelihoodRatioDiag_apply_same (p r : StdSimplex ℝ≥0 ι) (j : ι) :
    likelihoodRatioDiag p r j j = Real.sqrt (r.weights j : ℝ) / Real.sqrt (p.weights j : ℝ) := by
  simp [likelihoodRatioDiag_def]

@[simp]
lemma likelihoodRatioDiag_apply_of_ne (p r : StdSimplex ℝ≥0 ι) {j k : ι} (hjk : j ≠ k) :
    likelihoodRatioDiag p r j k = 0 := by
  simp [likelihoodRatioDiag_def, hjk]

/-- Matrix symmetry $L^T = L$. -/
@[simp]
theorem transpose_likelihoodRatioDiag (p r : StdSimplex ℝ≥0 ι) :
    (likelihoodRatioDiag p r)ᵀ = likelihoodRatioDiag p r := by
  simp [likelihoodRatioDiag_def]

end LikelihoodRatioDiagBasic

section DualReflection

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma vecMulVec_mul_diagProbMatrix_mulVec (p : StdSimplex ℝ≥0 ι) (u ζ : ι → ℝ) :
    (Matrix.vecMulVec u u * diagProbMatrix p) *ᵥ ζ = probInner p u ζ • u := by
  ext i
  simp only [mulVec, dotProduct, diagProbMatrix_def, Matrix.mul_diagonal, Matrix.vecMulVec_apply,
    Pi.smul_apply, smul_eq_mul, probInner_eq_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private lemma vecMulVec_mul_diagProbMatrix_mul_vecMulVec (p : StdSimplex ℝ≥0 ι)
    (a b c d : ι → ℝ) :
    Matrix.vecMulVec a b * diagProbMatrix p * Matrix.vecMulVec c d =
      probInner p b c • Matrix.vecMulVec a d := by
  ext i j
  simp only [Matrix.mul_apply, diagProbMatrix_def, Matrix.diagonal_apply, Matrix.vecMulVec_apply,
    Matrix.smul_apply, smul_eq_mul, probInner_eq_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_eq_single k]
  · simp only [↓reduceIte]
    ring
  · intro m _ hmk
    simp [hmk]
  · intro hk
    exact absurd (Finset.mem_univ k) hk

private lemma probInner_neg_left (p : StdSimplex ℝ≥0 ι) (ξ η : ι → ℝ) :
    probInner p (-ξ) η = -probInner p ξ η := by
  simp [probInner_eq_sum, Finset.sum_neg_distrib]

private lemma probInner_neg_right (p : StdSimplex ℝ≥0 ι) (ξ η : ι → ℝ) :
    probInner p ξ (-η) = -probInner p ξ η := by
  simp [probInner_eq_sum, Finset.sum_neg_distrib]

private lemma probInner_sub_left (p : StdSimplex ℝ≥0 ι) (ξ η ζ : ι → ℝ) :
    probInner p (ξ - η) ζ = probInner p ξ ζ - probInner p η ζ := by
  simp [probInner_eq_sum, sub_mul, mul_sub, Finset.sum_sub_distrib]

private lemma probInner_sub_right (p : StdSimplex ℝ≥0 ι) (ξ η ζ : ι → ℝ) :
    probInner p ξ (η - ζ) = probInner p ξ η - probInner p ξ ζ := by
  simp [probInner_eq_sum, mul_sub, Finset.sum_sub_distrib]

private lemma probInner_sub_self_pos_of_ne {p : StdSimplex ℝ≥0 ι} (hp : ∀ j, 0 < p.weights j)
    {ξ η : ι → ℝ} (hξη : ξ ≠ η) :
    0 < probInner p (ξ - η) (ξ - η) := by
  have hnonneg : 0 ≤ probInner p (ξ - η) (ξ - η) := probInner_self_nonneg p (ξ - η)
  refine lt_of_le_of_ne hnonneg (Ne.symm fun hzero ↦ hξη ?_)
  rw [probInner_eq_sum] at hzero
  have hall := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
    mul_nonneg (NNReal.coe_nonneg _) (mul_self_nonneg _)).mp hzero
  ext j
  have hj := hall j (Finset.mem_univ j)
  have hpj : (p.weights j : ℝ) ≠ 0 := (NNReal.coe_pos.mpr (hp j)).ne'
  rcases mul_eq_zero.mp hj with h0 | hsq
  · exact absurd h0 hpj
  · exact sub_eq_zero.mp (mul_self_eq_zero.mp hsq)

/-- Normalization scalar $c = 2 / \|\xi - \eta\|_P^2$ for the dual-space $P$-reflection
$U_{\xi,\eta}$. -/
def probReflectCoeff (p : StdSimplex ℝ≥0 ι) (ξ η : ι → ℝ) : ℝ :=
  2 / probInner p (ξ - η) (ξ - η)

/-- Unfolding lemma for `Papers.arxiv_2101_07795.probReflectCoeff`. -/
lemma probReflectCoeff_def (p : StdSimplex ℝ≥0 ι) (ξ η : ι → ℝ) :
    probReflectCoeff p ξ η = 2 / probInner p (ξ - η) (ξ - η) :=
  rfl

@[simp, grind =]
lemma probReflectCoeff_self (p : StdSimplex ℝ≥0 ι) (ξ : ι → ℝ) :
    probReflectCoeff p ξ ξ = 0 := by
  simp [probReflectCoeff_def, probInner_def]

/-- Symmetry `probReflectCoeff p ξ η = probReflectCoeff p η ξ`. -/
theorem probReflectCoeff_comm (p : StdSimplex ℝ≥0 ι) (ξ η : ι → ℝ) :
    probReflectCoeff p ξ η = probReflectCoeff p η ξ := by
  have hsub : η - ξ = -(ξ - η) := (neg_sub ξ η).symm
  rw [probReflectCoeff_def, probReflectCoeff_def, hsub, probInner_neg_left, probInner_neg_right,
    neg_neg]

/-- Expansion $\|\xi - \eta\|_P^2 = 2(1 - \langle \xi, \eta \rangle_P)$ for $P$-unit vectors. -/
theorem probInner_sub_self_of_unit {p : StdSimplex ℝ≥0 ι} {ξ η : ι → ℝ}
    (hξ : probInner p ξ ξ = 1) (hη : probInner p η η = 1) :
    probInner p (ξ - η) (ξ - η) = 2 * (1 - probInner p ξ η) := by
  rw [probInner_sub_left, probInner_sub_right, probInner_sub_right, hξ, hη, probInner_comm p η ξ]
  ring

/-- Unit-vector formula $c = 1 / (1 - \langle \xi, \eta \rangle_P)$ for $P$-unit vectors `ξ` and
`η`. -/
theorem probReflectCoeff_eq_one_div {p : StdSimplex ℝ≥0 ι} {ξ η : ι → ℝ}
    (hξ : probInner p ξ ξ = 1) (hη : probInner p η η = 1) :
    probReflectCoeff p ξ η = 1 / (1 - probInner p ξ η) := by
  rw [probReflectCoeff_def, probInner_sub_self_of_unit hξ hη]
  by_cases hx : 1 - probInner p ξ η = 0
  · simp [hx]
  · simpa using mul_div_mul_left (1 : ℝ) (1 - probInner p ξ η) (two_ne_zero : (2 : ℝ) ≠ 0)

/-- Dual-space $P$-reflection matrix $U_{\xi,\eta} = I - c(\xi - \eta)(\xi - \eta)^T D_p$. -/
def probReflectMatrix (p : StdSimplex ℝ≥0 ι) (ξ η : ι → ℝ) : Matrix ι ι ℝ :=
  1 - probReflectCoeff p ξ η • (Matrix.vecMulVec (ξ - η) (ξ - η) * diagProbMatrix p)

/-- Unfolding lemma for `Papers.arxiv_2101_07795.probReflectMatrix`. -/
lemma probReflectMatrix_def (p : StdSimplex ℝ≥0 ι) (ξ η : ι → ℝ) :
    probReflectMatrix p ξ η =
      1 - probReflectCoeff p ξ η • (Matrix.vecMulVec (ξ - η) (ξ - η) * diagProbMatrix p) :=
  rfl

@[simp, grind =]
lemma probReflectMatrix_apply (p : StdSimplex ℝ≥0 ι) (ξ η : ι → ℝ) (i j : ι) :
    probReflectMatrix p ξ η i j =
      (1 : Matrix ι ι ℝ) i j -
        probReflectCoeff p ξ η * ((ξ i - η i) * ((ξ j - η j) * (p.weights j : ℝ))) := by
  simp [probReflectMatrix_def, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    diagProbMatrix_def, Matrix.mul_diagonal, Matrix.vecMulVec_apply, mul_assoc]

@[simp, grind =]
lemma probReflectMatrix_self (p : StdSimplex ℝ≥0 ι) (ξ : ι → ℝ) :
    probReflectMatrix p ξ ξ = 1 := by
  simp [probReflectMatrix_def]

/-- Symmetry `probReflectMatrix p ξ η = probReflectMatrix p η ξ`. -/
theorem probReflectMatrix_comm (p : StdSimplex ℝ≥0 ι) (ξ η : ι → ℝ) :
    probReflectMatrix p ξ η = probReflectMatrix p η ξ := by
  ext i j
  rw [probReflectMatrix_apply, probReflectMatrix_apply, probReflectCoeff_comm]
  ring

/-- Action of `probReflectMatrix p ξ η` on any vector `ζ : ι → ℝ`. -/
theorem probReflectMatrix_mulVec (p : StdSimplex ℝ≥0 ι) (ξ η ζ : ι → ℝ) :
    probReflectMatrix p ξ η *ᵥ ζ =
      ζ - (probReflectCoeff p ξ η * probInner p (ξ - η) ζ) • (ξ - η) := by
  rw [probReflectMatrix_def, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
    vecMulVec_mul_diagProbMatrix_mulVec, smul_smul]

/-- Involution property $U_{\xi,\eta}^2 = I$. -/
@[simp, grind =]
theorem probReflectMatrix_mul_self (p : StdSimplex ℝ≥0 ι) (ξ η : ι → ℝ) :
    probReflectMatrix p ξ η * probReflectMatrix p ξ η = 1 := by
  let u := ξ - η
  let M := Matrix.vecMulVec u u * diagProbMatrix p
  let c := probReflectCoeff p ξ η
  have hM2 : M * M = probInner p u u • M := by
    calc
      M * M = (Matrix.vecMulVec u u * diagProbMatrix p * Matrix.vecMulVec u u) *
          diagProbMatrix p := by
        simp only [M, Matrix.mul_assoc]
      _ = probInner p u u • M := by
        rw [vecMulVec_mul_diagProbMatrix_mul_vecMulVec, smul_mul_assoc]
  have hc : c * c * probInner p u u = 2 * c := by
    by_cases hd : probInner p u u = 0
    · simp [c, u, probReflectCoeff_def, hd]
    · simp only [c, u, probReflectCoeff_def]
      field_simp [hd]
  change (1 - c • M) * (1 - c • M) = 1
  rw [mul_sub, Matrix.mul_one, sub_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.smul_mul,
    smul_smul, hM2, smul_smul, hc, two_mul, add_smul]
  abel

/-- `probReflectMatrix p ξ η` sends `ξ` to `η` for $P$-unit vectors when
`hp : ∀ j, 0 < p.weights j`. -/
theorem probReflectMatrix_mulVec_left {p : StdSimplex ℝ≥0 ι} (hp : ∀ j, 0 < p.weights j)
    {ξ η : ι → ℝ} (hξ : probInner p ξ ξ = 1) (hη : probInner p η η = 1) :
    probReflectMatrix p ξ η *ᵥ ξ = η := by
  by_cases hξη : ξ = η
  · subst hξη
    simp
  · have hd : probInner p (ξ - η) (ξ - η) ≠ 0 :=
      (probInner_sub_self_pos_of_ne hp hξη).ne'
    have hdu : 2 * probInner p (ξ - η) ξ = probInner p (ξ - η) (ξ - η) := by
      rw [probInner_sub_left, hξ, probInner_comm p η ξ, probInner_sub_self_of_unit hξ hη]
    have hc : probReflectCoeff p ξ η * probInner p (ξ - η) ξ = 1 := by
      rw [probReflectCoeff_def]
      field_simp [hd]
      exact hdu
    rw [probReflectMatrix_mulVec, hc, one_smul, sub_sub_cancel]

/-- `probReflectMatrix p ξ η` sends `η` to `ξ` for $P$-unit vectors when
`hp : ∀ j, 0 < p.weights j`. -/
theorem probReflectMatrix_mulVec_right {p : StdSimplex ℝ≥0 ι} (hp : ∀ j, 0 < p.weights j)
    {ξ η : ι → ℝ} (hξ : probInner p ξ ξ = 1) (hη : probInner p η η = 1) :
    probReflectMatrix p ξ η *ᵥ η = ξ := by
  rw [probReflectMatrix_comm, probReflectMatrix_mulVec_left hp hη hξ]

/-- `probReflectMatrix p ξ η` fixes any vector `ζ` that is $P$-orthogonal to both `ξ` and `η`. -/
theorem probReflectMatrix_mulVec_of_probInner_eq_zero (p : StdSimplex ℝ≥0 ι) {ξ η ζ : ι → ℝ}
    (hξζ : probInner p ξ ζ = 0) (hηζ : probInner p η ζ = 0) :
    probReflectMatrix p ξ η *ᵥ ζ = ζ := by
  rw [probReflectMatrix_mulVec, probInner_sub_left, hξζ, hηζ, sub_zero, mul_zero, zero_smul,
    sub_zero]

/-- $P$-isometry identity $U_{\xi,\eta}^T D_p U_{\xi,\eta} = D_p$. -/
theorem transpose_probReflectMatrix_mul_diagProbMatrix_mul (p : StdSimplex ℝ≥0 ι) (ξ η : ι → ℝ) :
    (probReflectMatrix p ξ η)ᵀ * diagProbMatrix p * probReflectMatrix p ξ η =
      diagProbMatrix p := by
  let u := ξ - η
  let E := Matrix.vecMulVec u u
  let D := diagProbMatrix p
  let c := probReflectCoeff p ξ η
  have hD : Dᵀ = D := transpose_diagProbMatrix p
  have hEDE : E * D * E = probInner p u u • E :=
    vecMulVec_mul_diagProbMatrix_mul_vecMulVec p u u u u
  have hc : c * c * probInner p u u = 2 * c := by
    by_cases hd : probInner p u u = 0
    · simp [c, u, probReflectCoeff_def, hd]
    · simp only [c, u, probReflectCoeff_def]
      field_simp [hd]
  have hU : (probReflectMatrix p ξ η)ᵀ = 1 - c • (D * E) := by
    simp only [probReflectMatrix_def, Matrix.transpose_sub, Matrix.transpose_one,
      Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_vecMulVec, hD, E, D, c, u]
  rw [hU]
  change (1 - c • (D * E)) * D * (1 - c • (E * D)) = D
  calc
    (1 - c • (D * E)) * D * (1 - c • (E * D))
        = D - c • (D * E * D) - c • (D * E * D) +
            (c * c) • (D * (E * D * E) * D) := by
          simp only [sub_mul, mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul,
            Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
          abel
    _ = D - (2 * c) • (D * E * D) + (c * c * probInner p u u) • (D * E * D) := by
          rw [hEDE, Matrix.mul_smul, Matrix.smul_mul, smul_smul, two_mul, add_smul]
          abel
    _ = D := by rw [hc]; abel

/-- Preservation of the weighted inner product $\langle U_{\xi,\eta}\zeta_1, U_{\xi,\eta}\zeta_2
\rangle_P = \langle \zeta_1, \zeta_2 \rangle_P$. -/
theorem probInner_probReflectMatrix_mulVec (p : StdSimplex ℝ≥0 ι) (ξ η ζ₁ ζ₂ : ι → ℝ) :
    probInner p (probReflectMatrix p ξ η *ᵥ ζ₁) (probReflectMatrix p ξ η *ᵥ ζ₂) =
      probInner p ζ₁ ζ₂ := by
  rw [probInner_def, ← Matrix.vecMul_transpose, ← Matrix.dotProduct_mulVec,
    Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    transpose_probReflectMatrix_mul_diagProbMatrix_mul, ← probInner_def]

@[simp, grind =]
lemma mulVec_likelihoodRatioDiag_apply (p r : StdSimplex ℝ≥0 ι) (ψ : ι → ℝ) (j : ι) :
    (likelihoodRatioDiag p r *ᵥ ψ) j =
      (Real.sqrt (r.weights j : ℝ) / Real.sqrt (p.weights j : ℝ)) * ψ j := by
  simp [likelihoodRatioDiag_def, Matrix.mulVec_diagonal]

/-- Congruence identity $L D_p L = D_r$ when `hp : ∀ j, 0 < p.weights j`. -/
theorem likelihoodRatioDiag_mul_diagProbMatrix_mul {p : StdSimplex ℝ≥0 ι}
    (hp : ∀ j, 0 < p.weights j) (r : StdSimplex ℝ≥0 ι) :
    likelihoodRatioDiag p r * diagProbMatrix p * likelihoodRatioDiag p r = diagProbMatrix r := by
  rw [likelihoodRatioDiag_def, diagProbMatrix_def, diagProbMatrix_def,
    Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1 with j
  have hpj : 0 < (p.weights j : ℝ) := NNReal.coe_pos.mpr (hp j)
  have hsp : Real.sqrt (p.weights j : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hpj).ne'
  calc
    Real.sqrt (r.weights j : ℝ) / Real.sqrt (p.weights j : ℝ) * (p.weights j : ℝ) *
        (Real.sqrt (r.weights j : ℝ) / Real.sqrt (p.weights j : ℝ))
      = (Real.sqrt (r.weights j : ℝ) * Real.sqrt (r.weights j : ℝ)) *
          ((p.weights j : ℝ) / (Real.sqrt (p.weights j : ℝ) * Real.sqrt (p.weights j : ℝ))) := by
        ring
    _ = (r.weights j : ℝ) := by
        rw [Real.mul_self_sqrt (NNReal.coe_nonneg _), Real.mul_self_sqrt hpj.le,
          div_self hpj.ne', mul_one]

/-- Inner-product transport $\langle L\psi_1, L\psi_2 \rangle_P = \langle \psi_1, \psi_2 \rangle_R$
when `hp : ∀ j, 0 < p.weights j`. -/
theorem probInner_likelihoodRatioDiag_mulVec {p : StdSimplex ℝ≥0 ι}
    (hp : ∀ j, 0 < p.weights j) (r : StdSimplex ℝ≥0 ι) (ψ₁ ψ₂ : ι → ℝ) :
    probInner p (likelihoodRatioDiag p r *ᵥ ψ₁) (likelihoodRatioDiag p r *ᵥ ψ₂) =
      probInner r ψ₁ ψ₂ := by
  rw [probInner_def, ← Matrix.vecMul_transpose, transpose_likelihoodRatioDiag,
    ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    likelihoodRatioDiag_mul_diagProbMatrix_mul hp r, ← probInner_def]

/-- Known-parameter Khmaladze rotation matrix $U_{q_0, L s_0} L$ with
$q_0 = s_0 = \mathrm{onesVec}\,\iota$. -/
def knownParamRotation (p r : StdSimplex ℝ≥0 ι) : Matrix ι ι ℝ :=
  probReflectMatrix p (onesVec ι) (likelihoodRatioDiag p r *ᵥ onesVec ι) *
    likelihoodRatioDiag p r

/-- Unfolding lemma for `Papers.arxiv_2101_07795.knownParamRotation`. -/
lemma knownParamRotation_def (p r : StdSimplex ℝ≥0 ι) :
    knownParamRotation p r =
      probReflectMatrix p (onesVec ι) (likelihoodRatioDiag p r *ᵥ onesVec ι) *
        likelihoodRatioDiag p r :=
  rfl

/-- `knownParamRotation p r` sends $s_0 = \mathrm{onesVec}\,\iota$ to
$q_0 = \mathrm{onesVec}\,\iota$. -/
theorem knownParamRotation_mulVec_onesVec {p : StdSimplex ℝ≥0 ι}
    (hp : ∀ j, 0 < p.weights j) (r : StdSimplex ℝ≥0 ι) :
    knownParamRotation p r *ᵥ onesVec ι = onesVec ι := by
  have hunit :
      probInner p (likelihoodRatioDiag p r *ᵥ onesVec ι)
        (likelihoodRatioDiag p r *ᵥ onesVec ι) = 1 := by
    rw [probInner_likelihoodRatioDiag_mulVec hp, probInner_onesVec_self]
  rw [knownParamRotation_def, ← Matrix.mulVec_mulVec]
  exact probReflectMatrix_mulVec_right hp (probInner_onesVec_self p) hunit

/-- Inner-product transport $\langle U L \psi_1, U L \psi_2 \rangle_P =
\langle \psi_1, \psi_2 \rangle_R$ for `knownParamRotation p r`. -/
theorem probInner_knownParamRotation_mulVec {p : StdSimplex ℝ≥0 ι}
    (hp : ∀ j, 0 < p.weights j) (r : StdSimplex ℝ≥0 ι) (ψ₁ ψ₂ : ι → ℝ) :
    probInner p (knownParamRotation p r *ᵥ ψ₁) (knownParamRotation p r *ᵥ ψ₂) =
      probInner r ψ₁ ψ₂ := by
  rw [knownParamRotation_def, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    probInner_probReflectMatrix_mulVec, probInner_likelihoodRatioDiag_mulVec hp]

/-- Covariance equivalence (`\eqref{e 54}`):
$\mathrm{Cov}(v_P^{q_0}(U L \psi_1), v_P^{q_0}(U L \psi_2)) =
\mathrm{Cov}(v_R^{s_0}(\psi_1), v_R^{s_0}(\psi_2))$. -/
theorem covariance_bbFunc_knownParamRotation {p : StdSimplex ℝ≥0 ι}
    (hp : ∀ j, 0 < p.weights j) (r : StdSimplex ℝ≥0 ι) (ψ₁ ψ₂ : ι → ℝ) :
    cov[bbFunc p (knownParamRotation p r *ᵥ ψ₁),
        bbFunc p (knownParamRotation p r *ᵥ ψ₂);
        stdGaussian (EuclideanSpace ℝ ι)] =
      cov[bbFunc r ψ₁, bbFunc r ψ₂; stdGaussian (EuclideanSpace ℝ ι)] := by
  rw [covariance_bbFunc, covariance_bbFunc, probInner_knownParamRotation_mulVec hp]
  conv_lhs =>
    rw [← knownParamRotation_mulVec_onesVec hp r,
      probInner_knownParamRotation_mulVec hp, probInner_knownParamRotation_mulVec hp]

/-- Gaussian law equivalence under the known-parameter rotation $U L$: $v_P^{q_0}(U L \psi)$ and
$v_R^{s_0}(\psi)$ have the exact same centered Gaussian distribution under `stdGaussian`. -/
theorem map_bbFunc_knownParamRotation_stdGaussian {p : StdSimplex ℝ≥0 ι}
    (hp : ∀ j, 0 < p.weights j) (r : StdSimplex ℝ≥0 ι) (ψ : ι → ℝ) :
    (stdGaussian (EuclideanSpace ℝ ι)).map (bbFunc p (knownParamRotation p r *ᵥ ψ)) =
      (stdGaussian (EuclideanSpace ℝ ι)).map (bbFunc r ψ) := by
  rw [map_bbFunc_stdGaussian, map_bbFunc_stdGaussian]
  refine congrArg (gaussianReal 0) (Subtype.ext ?_)
  change probInner p (knownParamRotation p r *ᵥ ψ) (knownParamRotation p r *ᵥ ψ) -
      probInner p (knownParamRotation p r *ᵥ ψ) (onesVec ι) ^ 2 =
    probInner r ψ ψ - probInner r ψ (onesVec ι) ^ 2
  rw [probInner_knownParamRotation_mulVec hp]
  conv_lhs =>
    rw [← knownParamRotation_mulVec_onesVec hp r, probInner_knownParamRotation_mulVec hp]

end DualReflection

/-! ### Section 2.6: Score Function Normalization and $q$-Projected $P$-Brownian Motion -/

section ScoreAndProjectedBM

variable {ι : Type*}

/-- Unnormalized score matrix $Q_{jk} = \dot{P}_{jk} / p_j$. -/
def rawScoreMatrix {κ : Type*} (p : StdSimplex ℝ≥0 ι) (dP : ι → κ → ℝ) : Matrix ι κ ℝ :=
  Matrix.of fun j k ↦ dP j k / (p.weights j : ℝ)

/-- Unfolding lemma for `Papers.arxiv_2101_07795.rawScoreMatrix`. -/
lemma rawScoreMatrix_def {κ : Type*} (p : StdSimplex ℝ≥0 ι) (dP : ι → κ → ℝ) :
    rawScoreMatrix p dP = Matrix.of fun j k ↦ dP j k / (p.weights j : ℝ) :=
  rfl

@[simp, grind =]
lemma rawScoreMatrix_apply {κ : Type*} (p : StdSimplex ℝ≥0 ι) (dP : ι → κ → ℝ) (j : ι) (k : κ) :
    rawScoreMatrix p dP j k = dP j k / (p.weights j : ℝ) :=
  rfl

/-- Pearson Jacobian matrix $B_{jk} = \dot{P}_{jk} / \sqrt{p_j}$. -/
def pearsonJacobianMatrix {κ : Type*} (p : StdSimplex ℝ≥0 ι) (dP : ι → κ → ℝ) :
    Matrix ι κ ℝ :=
  Matrix.of fun j k ↦ dP j k / Real.sqrt (p.weights j : ℝ)

/-- Unfolding lemma for `Papers.arxiv_2101_07795.pearsonJacobianMatrix`. -/
lemma pearsonJacobianMatrix_def {κ : Type*} (p : StdSimplex ℝ≥0 ι) (dP : ι → κ → ℝ) :
    pearsonJacobianMatrix p dP = Matrix.of fun j k ↦ dP j k / Real.sqrt (p.weights j : ℝ) :=
  rfl

@[simp, grind =]
lemma pearsonJacobianMatrix_apply {κ : Type*} (p : StdSimplex ℝ≥0 ι) (dP : ι → κ → ℝ)
    (j : ι) (k : κ) :
    pearsonJacobianMatrix p dP j k = dP j k / Real.sqrt (p.weights j : ℝ) :=
  rfl

/-- Fisher information matrix $\Gamma = B^T B$ (`\eqref{e 56}`). -/
def fisherInfoMatrix {κ : Type*} [Fintype ι] (p : StdSimplex ℝ≥0 ι) (dP : ι → κ → ℝ) :
    Matrix κ κ ℝ :=
  (pearsonJacobianMatrix p dP)ᵀ * pearsonJacobianMatrix p dP

/-- Unfolding lemma for `Papers.arxiv_2101_07795.fisherInfoMatrix`. -/
lemma fisherInfoMatrix_def {κ : Type*} [Fintype ι] (p : StdSimplex ℝ≥0 ι) (dP : ι → κ → ℝ) :
    fisherInfoMatrix p dP = (pearsonJacobianMatrix p dP)ᵀ * pearsonJacobianMatrix p dP :=
  rfl

/-- Normalized score matrix $(q_1, \dots, q_K) = Q \Gamma^{-1/2}$. -/
def normScoreMatrix {κ : Type*} [Fintype κ] (p : StdSimplex ℝ≥0 ι) (dP : ι → κ → ℝ)
    (ginvSqrt : Matrix κ κ ℝ) : Matrix ι κ ℝ :=
  rawScoreMatrix p dP * ginvSqrt

/-- Unfolding lemma for `Papers.arxiv_2101_07795.normScoreMatrix`. -/
lemma normScoreMatrix_def {κ : Type*} [Fintype κ] (p : StdSimplex ℝ≥0 ι) (dP : ι → κ → ℝ)
    (ginvSqrt : Matrix κ κ ℝ) :
    normScoreMatrix p dP ginvSqrt = rawScoreMatrix p dP * ginvSqrt :=
  rfl

/-- Augmented score family `(q_0, q_1, ..., q_K)` indexed by `Option κ` with `none ↦ onesVec ι`. -/
def augScoreVec {κ : Type*} [Fintype κ] (p : StdSimplex ℝ≥0 ι) (dP : ι → κ → ℝ)
    (ginvSqrt : Matrix κ κ ℝ) : Option κ → ι → ℝ
  | none => onesVec ι
  | some k => fun j ↦ normScoreMatrix p dP ginvSqrt j k

/-- Unfolding lemma for `Papers.arxiv_2101_07795.augScoreVec`. -/
lemma augScoreVec_def {κ : Type*} [Fintype κ] (p : StdSimplex ℝ≥0 ι) (dP : ι → κ → ℝ)
    (ginvSqrt : Matrix κ κ ℝ) (a : Option κ) :
    augScoreVec p dP ginvSqrt a = match a with
      | none => onesVec ι
      | some k => fun j ↦ normScoreMatrix p dP ginvSqrt j k := by
  cases a <;> rfl

@[simp, grind =]
lemma augScoreVec_none {κ : Type*} [Fintype κ] (p : StdSimplex ℝ≥0 ι) (dP : ι → κ → ℝ)
    (ginvSqrt : Matrix κ κ ℝ) :
    augScoreVec p dP ginvSqrt none = onesVec ι :=
  rfl

@[simp, grind =]
lemma augScoreVec_some {κ : Type*} [Fintype κ] (p : StdSimplex ℝ≥0 ι) (dP : ι → κ → ℝ)
    (ginvSqrt : Matrix κ κ ℝ) (k : κ) :
    augScoreVec p dP ginvSqrt (some k) = fun j ↦ normScoreMatrix p dP ginvSqrt j k :=
  rfl

/-- Multiplication identity $D_p Q = (\partial p_j / \partial \theta_k)$. -/
theorem diagProbMatrix_mul_rawScoreMatrix {κ : Type*} [Fintype ι] [DecidableEq ι]
    {p : StdSimplex ℝ≥0 ι} (hp : ∀ j, 0 < p.weights j) (dP : ι → κ → ℝ) :
    diagProbMatrix p * rawScoreMatrix p dP = Matrix.of dP := by
  ext j k
  have hpj : (p.weights j : ℝ) ≠ 0 := (NNReal.coe_pos.mpr (hp j)).ne'
  simp [diagProbMatrix_def, Matrix.diagonal_mul, div_eq_mul_inv, mul_left_comm, hpj]

/-- Factorization $D_p^{1/2} Q = B$ (`\eqref{e 47}`). -/
theorem diagSqrtProbMatrix_mul_rawScoreMatrix {κ : Type*} [Fintype ι] [DecidableEq ι]
    {p : StdSimplex ℝ≥0 ι} (hp : ∀ j, 0 < p.weights j) (dP : ι → κ → ℝ) :
    diagSqrtProbMatrix p * rawScoreMatrix p dP = pearsonJacobianMatrix p dP := by
  ext j k
  have hpj : 0 < (p.weights j : ℝ) := NNReal.coe_pos.mpr (hp j)
  have hsp : Real.sqrt (p.weights j : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hpj).ne'
  simp only [diagSqrtProbMatrix_def, Matrix.diagonal_mul, rawScoreMatrix_apply,
    pearsonJacobianMatrix_apply]
  calc
    Real.sqrt (p.weights j : ℝ) * (dP j k / (p.weights j : ℝ))
      = Real.sqrt (p.weights j : ℝ) *
          (dP j k / (Real.sqrt (p.weights j : ℝ) * Real.sqrt (p.weights j : ℝ))) := by
        rw [Real.mul_self_sqrt hpj.le]
    _ = dP j k / Real.sqrt (p.weights j : ℝ) := by
        field_simp [hsp]

/-- Quadratic-form Fisher information identity $\Gamma = B^T B = Q^T D_p Q$ (`\eqref{e 56}`). -/
theorem fisherInfoMatrix_eq_transpose_mul_diagProbMatrix_mul {κ : Type*} [Fintype ι]
    [DecidableEq ι] {p : StdSimplex ℝ≥0 ι} (hp : ∀ j, 0 < p.weights j) (dP : ι → κ → ℝ) :
    fisherInfoMatrix p dP =
      (rawScoreMatrix p dP)ᵀ * diagProbMatrix p * rawScoreMatrix p dP := by
  rw [fisherInfoMatrix_def, ← diagSqrtProbMatrix_mul_rawScoreMatrix hp, Matrix.transpose_mul,
    transpose_diagSqrtProbMatrix, Matrix.mul_assoc,
    ← Matrix.mul_assoc (diagSqrtProbMatrix p), diagSqrtProbMatrix_mul_self,
    ← Matrix.mul_assoc]

/-- Orthogonality $B^T \sqrt{p} = 0$ when column sums of $\dot{P}$ vanish. -/
theorem transpose_pearsonJacobianMatrix_mulVec_sqrtProbVec {κ : Type*} [Fintype ι]
    {p : StdSimplex ℝ≥0 ι} (hp : ∀ j, 0 < p.weights j) {dP : ι → κ → ℝ}
    (hdP : ∀ k, ∑ j : ι, dP j k = 0) :
    (pearsonJacobianMatrix p dP)ᵀ *ᵥ sqrtProbVec p = 0 := by
  ext k
  simp only [mulVec, dotProduct, Matrix.transpose_apply, pearsonJacobianMatrix_apply,
    sqrtProbVec_apply, Pi.zero_apply]
  have hterm (j : ι) : dP j k / Real.sqrt (p.weights j : ℝ) * Real.sqrt (p.weights j : ℝ) =
      dP j k := by
    have hsp : Real.sqrt (p.weights j : ℝ) ≠ 0 :=
      (Real.sqrt_pos.mpr (NNReal.coe_pos.mpr (hp j))).ne'
    exact div_mul_cancel₀ _ hsp
  simp_rw [hterm]
  exact hdP k

/-- Augmented score orthonormality $\langle q_a, q_b \rangle_P = \delta_{ab}$ (`\eqref{e 15}`)
for `a b : Option κ`. -/
theorem probInner_augScoreVec {κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {p : StdSimplex ℝ≥0 ι} (hp : ∀ j, 0 < p.weights j) {dP : ι → κ → ℝ}
    (hdP : ∀ k, ∑ j : ι, dP j k = 0) {ginvSqrt : Matrix κ κ ℝ}
    (hginv : ginvSqrtᵀ * fisherInfoMatrix p dP * ginvSqrt = 1) (a b : Option κ) :
    probInner p (augScoreVec p dP ginvSqrt a) (augScoreVec p dP ginvSqrt b) =
      if a = b then 1 else 0 := by
  have hzero (k : κ) :
      probInner p (onesVec ι) (fun j ↦ normScoreMatrix p dP ginvSqrt j k) = 0 := by
    simp only [probInner_eq_sum, onesVec_apply, one_mul, normScoreMatrix_def, Matrix.mul_apply,
      rawScoreMatrix_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    have hsum : (∑ j : ι, (p.weights j : ℝ) * (dP j l / (p.weights j : ℝ) * ginvSqrt l k)) =
        (∑ j : ι, dP j l) * ginvSqrt l k := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hpj : (p.weights j : ℝ) ≠ 0 := (NNReal.coe_pos.mpr (hp j)).ne'
      field_simp [hpj]
    rw [hsum, hdP l, zero_mul]
  cases a with
  | none =>
    cases b with
    | none => simp
    | some k => simp [hzero k]
  | some k =>
    cases b with
    | none =>
      rw [probInner_comm]
      simp [hzero k]
    | some l =>
      have hkl :
          probInner p (fun j ↦ normScoreMatrix p dP ginvSqrt j k)
            (fun j ↦ normScoreMatrix p dP ginvSqrt j l) =
            ((normScoreMatrix p dP ginvSqrt)ᵀ * diagProbMatrix p *
              normScoreMatrix p dP ginvSqrt) k l := by
        simp only [probInner_eq_sum, Matrix.mul_apply, Matrix.transpose_apply,
          diagProbMatrix_def, Matrix.diagonal_apply, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_eq_single j]
        · simp only [↓reduceIte]
          ring
        · intro m _ hmj
          simp [hmj]
        · intro hj
          exact absurd (Finset.mem_univ j) hj
      have hnorm :
          (normScoreMatrix p dP ginvSqrt)ᵀ * diagProbMatrix p * normScoreMatrix p dP ginvSqrt =
            1 := by
        calc
          (normScoreMatrix p dP ginvSqrt)ᵀ * diagProbMatrix p * normScoreMatrix p dP ginvSqrt
              = ginvSqrtᵀ * ((rawScoreMatrix p dP)ᵀ * diagProbMatrix p * rawScoreMatrix p dP) *
                  ginvSqrt := by
                simp only [normScoreMatrix_def, Matrix.transpose_mul, Matrix.mul_assoc]
          _ = ginvSqrtᵀ * fisherInfoMatrix p dP * ginvSqrt := by
                rw [fisherInfoMatrix_eq_transpose_mul_diagProbMatrix_mul hp]
          _ = 1 := hginv
      simp only [augScoreVec_some, Option.some.injEq, hkl, hnorm, Matrix.one_apply]

/-- Orthonormality predicate $\langle q_a, q_b \rangle_P = \delta_{ab}$ in $L^2_P$. -/
def IsProbOrthonormal [Fintype ι] [DecidableEq ι] (p : StdSimplex ℝ≥0 ι)
    {α : Type*} (q : α → ι → ℝ) : Prop :=
  ∀ a b, probInner p (q a) (q b) = @ite ℝ (a = b) (Classical.propDecidable _) 1 0

/-- The augmented score family `augScoreVec` is $P$-orthonormal (`\eqref{e 15}`). -/
theorem isProbOrthonormal_augScoreVec {κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] {p : StdSimplex ℝ≥0 ι} (hp : ∀ j, 0 < p.weights j) {dP : ι → κ → ℝ}
    (hdP : ∀ k, ∑ j : ι, dP j k = 0) {ginvSqrt : Matrix κ κ ℝ}
    (hginv : ginvSqrtᵀ * fisherInfoMatrix p dP * ginvSqrt = 1) :
    IsProbOrthonormal p (augScoreVec p dP ginvSqrt) := by
  intro a b
  convert probInner_augScoreVec hp hdP hginv a b

/-- Standardized $q$-projection matrix $\widehat{\pi}_{\sqrt{p}} =
I - \sum_a D_p^{1/2} q_a q_a^T D_p^{1/2}$ (`\eqref{e 20}`). -/
def hatProjMatrix [Fintype ι] [DecidableEq ι] {α : Type*} [Fintype α]
    (p : StdSimplex ℝ≥0 ι) (q : α → ι → ℝ) : Matrix ι ι ℝ :=
  1 - ∑ a : α, diagSqrtProbMatrix p * Matrix.vecMulVec (q a) (q a) * diagSqrtProbMatrix p

/-- Unfolding lemma for `Papers.arxiv_2101_07795.hatProjMatrix`. -/
lemma hatProjMatrix_def [Fintype ι] [DecidableEq ι] {α : Type*} [Fintype α]
    (p : StdSimplex ℝ≥0 ι) (q : α → ι → ℝ) :
    hatProjMatrix p q =
      1 - ∑ a : α, diagSqrtProbMatrix p * Matrix.vecMulVec (q a) (q a) * diagSqrtProbMatrix p :=
  rfl

@[simp, grind =]
lemma hatProjMatrix_apply [Fintype ι] [DecidableEq ι] {α : Type*} [Fintype α]
    (p : StdSimplex ℝ≥0 ι) (q : α → ι → ℝ) (i j : ι) :
    hatProjMatrix p q i j =
      (1 : Matrix ι ι ℝ) i j -
        ∑ a : α,
          (Real.sqrt (p.weights i : ℝ) * q a i) *
            (q a j * Real.sqrt (p.weights j : ℝ)) := by
  simp only [hatProjMatrix_def, Matrix.sub_apply, Matrix.sum_apply, diagSqrtProbMatrix_def,
    Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.vecMulVec_apply]
  congr 1
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  ring

/-- Primal $q$-projection matrix $\Pi_P^q = I - \sum_a D_p q_a q_a^T$ (`\eqref{e 22}`). -/
def qPrimalProj [Fintype ι] [DecidableEq ι] {α : Type*} [Fintype α]
    (p : StdSimplex ℝ≥0 ι) (q : α → ι → ℝ) : Matrix ι ι ℝ :=
  1 - ∑ a : α, diagProbMatrix p * Matrix.vecMulVec (q a) (q a)

/-- Unfolding lemma for `Papers.arxiv_2101_07795.qPrimalProj`. -/
lemma qPrimalProj_def [Fintype ι] [DecidableEq ι] {α : Type*} [Fintype α]
    (p : StdSimplex ℝ≥0 ι) (q : α → ι → ℝ) :
    qPrimalProj p q = 1 - ∑ a : α, diagProbMatrix p * Matrix.vecMulVec (q a) (q a) :=
  rfl

@[simp, grind =]
lemma qPrimalProj_apply [Fintype ι] [DecidableEq ι] {α : Type*} [Fintype α]
    (p : StdSimplex ℝ≥0 ι) (q : α → ι → ℝ) (i j : ι) :
    qPrimalProj p q i j =
      (1 : Matrix ι ι ℝ) i j - ∑ a : α, (p.weights i : ℝ) * (q a i * q a j) := by
  simp [qPrimalProj_def, Matrix.sum_apply, diagProbMatrix_def, Matrix.diagonal_mul,
    Matrix.vecMulVec_apply]

/-- Hat-matrix expansion $B (B^T B)^{-1} B^T = \sum_{k=1}^K D_p^{1/2} q_k q_k^T D_p^{1/2}$
(`\eqref{e 3}`). -/
theorem pearsonJacobianMatrix_mul_inv_mul_transpose {κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {p : StdSimplex ℝ≥0 ι} (hp : ∀ j, 0 < p.weights j)
    (dP : ι → κ → ℝ) {ginvSqrt : Matrix κ κ ℝ}
    (hginv_sq : ginvSqrt * ginvSqrtᵀ = (fisherInfoMatrix p dP)⁻¹) :
    pearsonJacobianMatrix p dP * (fisherInfoMatrix p dP)⁻¹ * (pearsonJacobianMatrix p dP)ᵀ =
      ∑ k : κ,
        diagSqrtProbMatrix p *
          Matrix.vecMulVec (fun j ↦ normScoreMatrix p dP ginvSqrt j k)
            (fun j ↦ normScoreMatrix p dP ginvSqrt j k) *
          diagSqrtProbMatrix p := by
  let S := diagSqrtProbMatrix p
  let Q := rawScoreMatrix p dP
  let Qn := normScoreMatrix p dP ginvSqrt
  have hB : pearsonJacobianMatrix p dP = S * Q :=
    (diagSqrtProbMatrix_mul_rawScoreMatrix hp dP).symm
  have hQn : Qn * Qnᵀ =
      ∑ k : κ, Matrix.vecMulVec (fun j ↦ Qn j k) (fun j ↦ Qn j k) := by
    ext i j
    simp [Matrix.mul_apply, Matrix.sum_apply, Matrix.vecMulVec_apply]
  calc
    pearsonJacobianMatrix p dP * (fisherInfoMatrix p dP)⁻¹ * (pearsonJacobianMatrix p dP)ᵀ
        = (S * Q) * (ginvSqrt * ginvSqrtᵀ) * (S * Q)ᵀ := by
          rw [hB, hginv_sq]
    _ = S * ((Q * ginvSqrt) * (Q * ginvSqrt)ᵀ) * S := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
          rw [transpose_diagSqrtProbMatrix]
    _ = S * (Qn * Qnᵀ) * S := rfl
    _ = ∑ k : κ, S * Matrix.vecMulVec (fun j ↦ Qn j k) (fun j ↦ Qn j k) * S := by
          rw [hQn, Matrix.mul_sum, Matrix.sum_mul]

/-- Projected Pearson decomposition $\pi_{\sqrt{p}} - B(B^T B)^{-1} B^T = \widehat{\pi}_{\sqrt{p}}$
(`\eqref{e 20}`). -/
theorem pearsonProjMatrix_sub_proj_eq_hatProjMatrix {κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {p : StdSimplex ℝ≥0 ι} (hp : ∀ j, 0 < p.weights j)
    (dP : ι → κ → ℝ) {ginvSqrt : Matrix κ κ ℝ}
    (hginv_sq : ginvSqrt * ginvSqrtᵀ = (fisherInfoMatrix p dP)⁻¹) :
    pearsonProjMatrix p -
        pearsonJacobianMatrix p dP * (fisherInfoMatrix p dP)⁻¹ * (pearsonJacobianMatrix p dP)ᵀ =
      hatProjMatrix p (augScoreVec p dP ginvSqrt) := by
  have h0 :
      Matrix.vecMulVec (sqrtProbVec p) (sqrtProbVec p) =
        diagSqrtProbMatrix p * Matrix.vecMulVec (onesVec ι) (onesVec ι) *
          diagSqrtProbMatrix p := by
    ext i j
    simp [diagSqrtProbMatrix_def, Matrix.diagonal_mul, Matrix.mul_diagonal,
      Matrix.vecMulVec_apply, onesVec_apply]
  rw [pearsonProjMatrix_eq_one_sub_vecMulVec, h0,
    pearsonJacobianMatrix_mul_inv_mul_transpose hp dP hginv_sq, hatProjMatrix_def,
    Fintype.sum_option, augScoreVec_none]
  simp only [augScoreVec_some]
  abel

/-- Matrix symmetry $\widehat{\pi}_{\sqrt{p}}^T = \widehat{\pi}_{\sqrt{p}}$. -/
@[simp, grind =]
theorem transpose_hatProjMatrix [Fintype ι] [DecidableEq ι] {α : Type*} [Fintype α]
    (p : StdSimplex ℝ≥0 ι) (q : α → ι → ℝ) :
    (hatProjMatrix p q)ᵀ = hatProjMatrix p q := by
  ext i j
  simp only [hatProjMatrix_apply, Matrix.transpose_apply, Matrix.one_apply, eq_comm]
  congr 1
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  ring

/-- Idempotence $\widehat{\pi}_{\sqrt{p}}^2 = \widehat{\pi}_{\sqrt{p}}$ under $P$-orthonormality
of `q`. -/
theorem hatProjMatrix_mul_self [Fintype ι] [DecidableEq ι] {α : Type*} [Fintype α]
    {p : StdSimplex ℝ≥0 ι} {q : α → ι → ℝ} (hq : IsProbOrthonormal p q) :
    hatProjMatrix p q * hatProjMatrix p q = hatProjMatrix p q := by
  let S := diagSqrtProbMatrix p
  let A (a : α) : Matrix ι ι ℝ := S * Matrix.vecMulVec (q a) (q a) * S
  have hAB (a b : α) :
      A a * A b = probInner p (q a) (q b) • (S * Matrix.vecMulVec (q a) (q b) * S) := by
    calc
      A a * A b = S * (Matrix.vecMulVec (q a) (q a) * (S * S) *
          Matrix.vecMulVec (q b) (q b)) * S := by
        simp only [A, Matrix.mul_assoc]
      _ = probInner p (q a) (q b) • (S * Matrix.vecMulVec (q a) (q b) * S) := by
        rw [diagSqrtProbMatrix_mul_self, vecMulVec_mul_diagProbMatrix_mul_vecMulVec,
          Matrix.mul_smul, Matrix.smul_mul]
  have hsum : (∑ a : α, A a) * (∑ b : α, A b) = ∑ a : α, A a := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum]
    simp_rw [hAB, hq a]
    rw [Finset.sum_eq_single a]
    · simp [A]
    · intro b _ hba
      simp [hba.symm]
    · intro ha
      exact absurd (Finset.mem_univ a) ha
  change (1 - ∑ a : α, A a) * (1 - ∑ a : α, A a) = 1 - ∑ a : α, A a
  rw [mul_sub, Matrix.mul_one, sub_mul, Matrix.one_mul, hsum]
  abel

/-- Intertwining identity $D_p^{1/2} \widehat{\pi}_{\sqrt{p}} = \Pi_P^q D_p^{1/2}$. -/
theorem diagSqrtProbMatrix_mul_hatProjMatrix [Fintype ι] [DecidableEq ι] {α : Type*} [Fintype α]
    (p : StdSimplex ℝ≥0 ι) (q : α → ι → ℝ) :
    diagSqrtProbMatrix p * hatProjMatrix p q = qPrimalProj p q * diagSqrtProbMatrix p := by
  let S := diagSqrtProbMatrix p
  rw [hatProjMatrix_def, qPrimalProj_def, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
    Matrix.one_mul, Matrix.mul_sum, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  calc
    S * (S * Matrix.vecMulVec (q a) (q a) * S)
        = (S * S) * Matrix.vecMulVec (q a) (q a) * S := by
      simp only [Matrix.mul_assoc]
    _ = diagProbMatrix p * Matrix.vecMulVec (q a) (q a) * S := by
      rw [diagSqrtProbMatrix_mul_self]

/-- Idempotence $(\Pi_P^q)^2 = \Pi_P^q$ (`\eqref{e 22}`) under $P$-orthonormality of `q`. -/
theorem qPrimalProj_mul_self [Fintype ι] [DecidableEq ι] {α : Type*} [Fintype α]
    {p : StdSimplex ℝ≥0 ι} {q : α → ι → ℝ} (hq : IsProbOrthonormal p q) :
    qPrimalProj p q * qPrimalProj p q = qPrimalProj p q := by
  let D := diagProbMatrix p
  let A (a : α) : Matrix ι ι ℝ := D * Matrix.vecMulVec (q a) (q a)
  have hAB (a b : α) :
      A a * A b = probInner p (q a) (q b) • (D * Matrix.vecMulVec (q a) (q b)) := by
    calc
      A a * A b = D * (Matrix.vecMulVec (q a) (q a) * D * Matrix.vecMulVec (q b) (q b)) := by
        simp only [A, Matrix.mul_assoc]
      _ = probInner p (q a) (q b) • (D * Matrix.vecMulVec (q a) (q b)) := by
        rw [vecMulVec_mul_diagProbMatrix_mul_vecMulVec, Matrix.mul_smul]
  have hsum : (∑ a : α, A a) * (∑ b : α, A b) = ∑ a : α, A a := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum]
    simp_rw [hAB, hq a]
    rw [Finset.sum_eq_single a]
    · simp [A]
    · intro b _ hba
      simp [hba.symm]
    · intro ha
      exact absurd (Finset.mem_univ a) ha
  change (1 - ∑ a : α, A a) * (1 - ∑ a : α, A a) = 1 - ∑ a : α, A a
  rw [mul_sub, Matrix.mul_one, sub_mul, Matrix.one_mul, hsum]
  abel

/-- Product identity $\Pi_P^q D_p = D_p - \sum_a D_p q_a q_a^T D_p$. -/
theorem qPrimalProj_mul_diagProbMatrix [Fintype ι] [DecidableEq ι] {α : Type*} [Fintype α]
    (p : StdSimplex ℝ≥0 ι) (q : α → ι → ℝ) :
    qPrimalProj p q * diagProbMatrix p =
      diagProbMatrix p -
        ∑ a : α, diagProbMatrix p * Matrix.vecMulVec (q a) (q a) * diagProbMatrix p := by
  rw [qPrimalProj_def, Matrix.sub_mul, Matrix.one_mul, Finset.sum_mul]

/-- Product identity $D_p (\Pi_P^q)^T = D_p - \sum_a D_p q_a q_a^T D_p$. -/
theorem diagProbMatrix_mul_transpose_qPrimalProj [Fintype ι] [DecidableEq ι] {α : Type*}
    [Fintype α] (p : StdSimplex ℝ≥0 ι) (q : α → ι → ℝ) :
    diagProbMatrix p * (qPrimalProj p q)ᵀ =
      diagProbMatrix p -
        ∑ a : α, diagProbMatrix p * Matrix.vecMulVec (q a) (q a) * diagProbMatrix p := by
  rw [qPrimalProj_def, Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_sum,
    Matrix.mul_sub, Matrix.mul_one, Matrix.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Matrix.transpose_mul, transpose_diagProbMatrix, Matrix.transpose_vecMulVec, Matrix.mul_assoc]

/-- Self-adjointness $\Pi_P^q D_p = D_p (\Pi_P^q)^T$ (`\eqref{e 22}`). -/
theorem qPrimalProj_mul_diagProbMatrix_eq_mul_transpose [Fintype ι] [DecidableEq ι] {α : Type*}
    [Fintype α] (p : StdSimplex ℝ≥0 ι) (q : α → ι → ℝ) :
    qPrimalProj p q * diagProbMatrix p = diagProbMatrix p * (qPrimalProj p q)ᵀ := by
  rw [qPrimalProj_mul_diagProbMatrix, diagProbMatrix_mul_transpose_qPrimalProj]

/-- Sandwiched covariance identity $\Pi_P^q D_p (\Pi_P^q)^T =
D_p - \sum_a D_p q_a q_a^T D_p$ (`\eqref{e 22}`). -/
theorem qPrimalProj_mul_diagProbMatrix_mul_transpose [Fintype ι] [DecidableEq ι] {α : Type*}
    [Fintype α] {p : StdSimplex ℝ≥0 ι} {q : α → ι → ℝ} (hq : IsProbOrthonormal p q) :
    qPrimalProj p q * diagProbMatrix p * (qPrimalProj p q)ᵀ =
      diagProbMatrix p -
        ∑ a : α, diagProbMatrix p * Matrix.vecMulVec (q a) (q a) * diagProbMatrix p := by
  conv_lhs =>
    rw [Matrix.mul_assoc, ← qPrimalProj_mul_diagProbMatrix_eq_mul_transpose,
      ← Matrix.mul_assoc, qPrimalProj_mul_self hq]
  exact qPrimalProj_mul_diagProbMatrix p q

/-- Trace identity $\mathrm{tr}(\widehat{\pi}_{\sqrt{p}}) = |\iota| - |\alpha|$ under
$P$-orthonormality of `q`. -/
theorem trace_hatProjMatrix [Fintype ι] [DecidableEq ι] {α : Type*} [Fintype α]
    {p : StdSimplex ℝ≥0 ι} {q : α → ι → ℝ} (hq : IsProbOrthonormal p q) :
    (hatProjMatrix p q).trace = (Fintype.card ι : ℝ) - (Fintype.card α : ℝ) := by
  rw [hatProjMatrix_def, Matrix.trace_sub, Matrix.trace_one, Matrix.trace_sum]
  congr 1
  have hterm (a : α) :
      (diagSqrtProbMatrix p * Matrix.vecMulVec (q a) (q a) * diagSqrtProbMatrix p).trace = 1 := by
    have h1 := hq a a
    simp only [↓reduceIte, probInner_eq_sum] at h1
    simp only [Matrix.trace, Matrix.diag_apply, diagSqrtProbMatrix_def, Matrix.diagonal_mul,
      Matrix.mul_diagonal, Matrix.vecMulVec_apply]
    calc
      ∑ j : ι, Real.sqrt (p.weights j : ℝ) * (q a j * q a j) * Real.sqrt (p.weights j : ℝ)
        = ∑ j : ι, (p.weights j : ℝ) * (q a j * q a j) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          calc
            Real.sqrt (p.weights j : ℝ) * (q a j * q a j) * Real.sqrt (p.weights j : ℝ)
              = (Real.sqrt (p.weights j : ℝ) * Real.sqrt (p.weights j : ℝ)) * (q a j * q a j) := by
                ring
            _ = (p.weights j : ℝ) * (q a j * q a j) := by
                rw [Real.mul_self_sqrt (NNReal.coe_nonneg _)]
      _ = 1 := h1
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]

/-- Projected standard Gaussian map $\widehat{Y} = \widehat{\pi}_{\sqrt{p}} Z$ (`\eqref{e 20}`). -/
def qProjGaussianMap [Fintype ι] [DecidableEq ι] {α : Type*} [Fintype α]
    (p : StdSimplex ℝ≥0 ι) (q : α → ι → ℝ) :
    EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
  Matrix.toEuclideanCLM (𝕜 := ℝ) (hatProjMatrix p q)

/-- Unfolding lemma for `Papers.arxiv_2101_07795.qProjGaussianMap`. -/
lemma qProjGaussianMap_def [Fintype ι] [DecidableEq ι] {α : Type*} [Fintype α]
    (p : StdSimplex ℝ≥0 ι) (q : α → ι → ℝ) :
    qProjGaussianMap p q = Matrix.toEuclideanCLM (𝕜 := ℝ) (hatProjMatrix p q) :=
  rfl

@[simp, grind =]
lemma ofLp_qProjGaussianMap [Fintype ι] [DecidableEq ι] {α : Type*} [Fintype α]
    (p : StdSimplex ℝ≥0 ι) (q : α → ι → ℝ) (z : EuclideanSpace ℝ ι) :
    (qProjGaussianMap p q z).ofLp = hatProjMatrix p q *ᵥ z.ofLp :=
  rfl

private lemma dotProduct_ofLp_eq_innerSL_rot [Fintype ι] (u : ι → ℝ) :
    (fun z : EuclideanSpace ℝ ι ↦ u ⬝ᵥ z.ofLp) = ⇑(innerSL ℝ (WithLp.toLp 2 u)) := by
  ext z
  simp only [innerSL_apply_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct]
  exact Finset.sum_congr rfl fun j _ ↦ mul_comm (u j) (z j)

private lemma integral_sq_dotProduct_stdGaussian [Fintype ι] (u : ι → ℝ) :
    ∫ z, (u ⬝ᵥ z.ofLp) ^ 2 ∂(stdGaussian (EuclideanSpace ℝ ι)) = u ⬝ᵥ u := by
  let L := innerSL ℝ (WithLp.toLp 2 u)
  have hfun : (fun z : EuclideanSpace ℝ ι ↦ (u ⬝ᵥ z.ofLp) ^ 2) = fun z ↦ (L z) ^ 2 := by
    ext z
    rw [congrFun (dotProduct_ofLp_eq_innerSL_rot u) z]
  rw [hfun]
  have hvar : Var[L; stdGaussian (EuclideanSpace ℝ ι)] = u ⬝ᵥ u := by
    rw [← covariance_self L.continuous.aemeasurable]
    change cov[fun z ↦ ⟪WithLp.toLp 2 u, z⟫, fun z ↦ ⟪WithLp.toLp 2 u, z⟫;
      stdGaussian (EuclideanSpace ℝ ι)] = u ⬝ᵥ u
    rw [← covarianceBilin_apply_eq_cov IsGaussian.memLp_two_id, covarianceBilin_stdGaussian,
      innerSL_apply_apply, PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial, dotProduct]
  rw [variance_eq_integral L.continuous.aemeasurable] at hvar
  simpa only [integral_strongDual_stdGaussian L, sub_zero] using hvar

private lemma integral_sum_univ_stdGaussian {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {β : Type*} (s : Finset β) (f : β → Ω → ℝ)
    (hf : ∀ b ∈ s, Integrable (f b) μ) :
    ∫ ω, ∑ b ∈ s, f b ω ∂μ = ∑ b ∈ s, ∫ ω, f b ω ∂μ := by
  classical
  have hint_sum : ∀ t : Finset β, (∀ b ∈ t, Integrable (f b) μ) →
      Integrable (fun ω ↦ ∑ b ∈ t, f b ω) μ := by
    intro t
    induction t using Finset.induction_on with
    | empty => intro _; simp
    | insert c t hc iht =>
      intro hft
      simp only [Finset.sum_insert hc]
      exact (hft c (Finset.mem_insert_self c t)).add
        (iht fun b hb ↦ hft b (Finset.mem_insert_of_mem hb))
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (hint_sum s fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)),
      ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)]

/-- Expected squared norm $\mathbb{E}[\widehat{Y}^T \widehat{Y}] = |\iota| - |\alpha|$ under
`stdGaussian (EuclideanSpace ℝ ι)`. -/
theorem integral_norm_sq_qProjGaussianMap_stdGaussian [Fintype ι] [DecidableEq ι]
    {α : Type*} [Fintype α] {p : StdSimplex ℝ≥0 ι} {q : α → ι → ℝ}
    (hq : IsProbOrthonormal p q) :
    ∫ z, ‖qProjGaussianMap p q z‖ ^ 2 ∂(stdGaussian (EuclideanSpace ℝ ι)) =
      (Fintype.card ι : ℝ) - (Fintype.card α : ℝ) := by
  let H := hatProjMatrix p q
  have hnorm (z : EuclideanSpace ℝ ι) :
      ‖qProjGaussianMap p q z‖ ^ 2 = ∑ i : ι, (H i ⬝ᵥ z.ofLp) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      ofLp_qProjGaussianMap, dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change (H i ⬝ᵥ z.ofLp) * (H i ⬝ᵥ z.ofLp) = _
    rw [sq]
  have hint (i : ι) :
      Integrable (fun z : EuclideanSpace ℝ ι ↦ (H i ⬝ᵥ z.ofLp) ^ 2)
        (stdGaussian (EuclideanSpace ℝ ι)) := by
    have hfun : (fun z : EuclideanSpace ℝ ι ↦ (H i ⬝ᵥ z.ofLp) ^ 2) =
        fun z ↦ (innerSL ℝ (WithLp.toLp 2 (H i)) z) ^ 2 := by
      ext z
      rw [congrFun (dotProduct_ofLp_eq_innerSL_rot (H i)) z]
    rw [hfun]
    exact ((IsGaussian.memLp_two_id.continuousLinearMap_comp
      (innerSL ℝ (WithLp.toLp 2 (H i)))).integrable_norm_rpow two_ne_zero
      ENNReal.ofNat_ne_top).congr
      (Filter.Eventually.of_forall fun z ↦ by simp [Real.norm_eq_abs, sq_abs])
  simp_rw [hnorm]
  rw [integral_sum_univ_stdGaussian _ Finset.univ _ fun i _ ↦ hint i]
  simp_rw [integral_sq_dotProduct_stdGaussian]
  have htr : (∑ i : ι, H i ⬝ᵥ H i) = (Hᵀ * H).trace := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
      dotProduct]
    rw [Finset.sum_comm]
  rw [htr, transpose_hatProjMatrix, hatProjMatrix_mul_self hq, trace_hatProjMatrix hq]

/-- Degrees-of-freedom specialization $\mathbb{E}[\widehat{Y}^T \widehat{Y}] = N - (K + 1)$ for an
augmented orthonormal family indexed by `Option (Fin K)`. -/
theorem integral_norm_sq_qProjGaussianMap_option_stdGaussian [Fintype ι] [DecidableEq ι]
    {K : ℕ} {p : StdSimplex ℝ≥0 ι} {q : Option (Fin K) → ι → ℝ}
    (hq : IsProbOrthonormal p q) :
    ∫ z, ‖qProjGaussianMap p q z‖ ^ 2 ∂(stdGaussian (EuclideanSpace ℝ ι)) =
      (Fintype.card ι : ℝ) - ((K : ℝ) + 1) := by
  rw [integral_norm_sq_qProjGaussianMap_stdGaussian hq]
  simp [Fintype.card_option, Fintype.card_fin]

/-- Function-parametric $q$-projected $P$-Brownian motion
$v_P^q(\varphi) = w_P((\Pi_P^q)^T \varphi)$. -/
def qProjBbFunc [Fintype ι] [DecidableEq ι] {α : Type*} [Fintype α]
    (p : StdSimplex ℝ≥0 ι) (q : α → ι → ℝ) (φ : ι → ℝ) (z : EuclideanSpace ℝ ι) : ℝ :=
  bmFunc p ((qPrimalProj p q)ᵀ *ᵥ φ) z

/-- Unfolding lemma for `Papers.arxiv_2101_07795.qProjBbFunc`. -/
lemma qProjBbFunc_def [Fintype ι] [DecidableEq ι] {α : Type*} [Fintype α]
    (p : StdSimplex ℝ≥0 ι) (q : α → ι → ℝ) (φ : ι → ℝ) (z : EuclideanSpace ℝ ι) :
    qProjBbFunc p q φ z = bmFunc p ((qPrimalProj p q)ᵀ *ᵥ φ) z :=
  rfl

private lemma transpose_qPrimalProj_mulVec [Fintype ι] [DecidableEq ι] {α : Type*} [Fintype α]
    (p : StdSimplex ℝ≥0 ι) (q : α → ι → ℝ) (φ : ι → ℝ) :
    (qPrimalProj p q)ᵀ *ᵥ φ = φ - ∑ a : α, probInner p φ (q a) • q a := by
  ext j
  simp only [mulVec, dotProduct, Matrix.transpose_apply, qPrimalProj_apply, Matrix.one_apply,
    sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    probInner_eq_sum]
  congr 1
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

private lemma bmFunc_sum_left [Fintype ι] [DecidableEq ι] {α : Type*}
    (p : StdSimplex ℝ≥0 ι) (s : Finset α) (f : α → ι → ℝ) (z : EuclideanSpace ℝ ι) :
    bmFunc p (∑ a ∈ s, f a) z = ∑ a ∈ s, bmFunc p (f a) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- Orthogonal projection expansion
$v_P^q(\varphi) = w_P(\varphi) - \sum_a \langle \varphi, q_a \rangle_P\,w_P(q_a)$. -/
theorem qProjBbFunc_eq_bmFunc_sub [Fintype ι] [DecidableEq ι] {α : Type*} [Fintype α]
    (p : StdSimplex ℝ≥0 ι) (q : α → ι → ℝ) (φ : ι → ℝ) (z : EuclideanSpace ℝ ι) :
    qProjBbFunc p q φ z = bmFunc p φ z - ∑ a : α, probInner p φ (q a) * bmFunc p (q a) z := by
  rw [qProjBbFunc_def, transpose_qPrimalProj_mulVec, bmFunc_sub_left, bmFunc_sum_left]
  simp_rw [bmFunc_smul_left]

/-- Vanishing on basis score functions: $v_P^q(q_a) = 0$ under $P$-orthonormality of `q`. -/
theorem qProjBbFunc_basis_eq_zero [Fintype ι] [DecidableEq ι] {α : Type*} [Fintype α]
    {p : StdSimplex ℝ≥0 ι} {q : α → ι → ℝ} (hq : IsProbOrthonormal p q) (a : α)
    (z : EuclideanSpace ℝ ι) :
    qProjBbFunc p q (q a) z = 0 := by
  classical
  rw [qProjBbFunc_eq_bmFunc_sub]
  simp_rw [hq a]
  simp

private lemma diagProbMatrix_mul_vecMulVec_mul_diagProbMatrix_apply [Fintype ι] [DecidableEq ι]
    (p : StdSimplex ℝ≥0 ι) (u : ι → ℝ) (j k : ι) :
    (diagProbMatrix p * Matrix.vecMulVec u u * diagProbMatrix p) j k =
      (p.weights j : ℝ) * u j * (u k * (p.weights k : ℝ)) := by
  simp only [diagProbMatrix_def, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.vecMulVec_apply]
  ring

/-- Covariance of $q$-projected $P$-Brownian motion:
$\mathrm{Cov}(v_P^q(\varphi), v_P^q(\psi)) = \langle \varphi, \psi \rangle_P -
\sum_a \langle \varphi, q_a \rangle_P \langle \psi, q_a \rangle_P$. -/
theorem covariance_qProjBbFunc [Fintype ι] [DecidableEq ι] {α : Type*} [Fintype α]
    {p : StdSimplex ℝ≥0 ι} {q : α → ι → ℝ} (hq : IsProbOrthonormal p q) (φ ψ : ι → ℝ) :
    cov[qProjBbFunc p q φ, qProjBbFunc p q ψ; stdGaussian (EuclideanSpace ℝ ι)] =
      probInner p φ ψ - ∑ a : α, probInner p φ (q a) * probInner p ψ (q a) := by
  rw [funext (qProjBbFunc_def p q φ), funext (qProjBbFunc_def p q ψ), covariance_bmFunc,
    probInner_def, ← Matrix.vecMul_transpose, Matrix.transpose_transpose,
    ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    qPrimalProj_mul_diagProbMatrix_mul_transpose hq, Matrix.sub_mulVec, dotProduct_sub,
    ← probInner_def]
  congr 1
  simp only [dotProduct, mulVec, Matrix.sum_apply,
    diagProbMatrix_mul_vecMulVec_mul_diagProbMatrix_apply, probInner_eq_sum]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  conv_lhs =>
    enter [2, j]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

private lemma aemeasurable_qProjBbFunc [Fintype ι] [DecidableEq ι] {α : Type*} [Fintype α]
    (p : StdSimplex ℝ≥0 ι) (q : α → ι → ℝ) (φ : ι → ℝ) :
    AEMeasurable (qProjBbFunc p q φ) (stdGaussian (EuclideanSpace ℝ ι)) := by
  have hfun : qProjBbFunc p q φ =
      fun z ↦ (diagSqrtProbMatrix p *ᵥ ((qPrimalProj p q)ᵀ *ᵥ φ)) ⬝ᵥ z.ofLp := by
    ext z
    rw [qProjBbFunc_def, bmFunc_def, bmIncrementVec_ofLp, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose, transpose_diagSqrtProbMatrix]
  rw [hfun, dotProduct_ofLp_eq_innerSL_rot]
  exact (innerSL ℝ _).continuous.measurable.aemeasurable

/-- Variance $\mathrm{Var}(v_P^q(\varphi)) =
\langle \varphi, \varphi \rangle_P - \sum_a \langle \varphi, q_a \rangle_P^2$. -/
theorem variance_qProjBbFunc [Fintype ι] [DecidableEq ι] {α : Type*} [Fintype α]
    {p : StdSimplex ℝ≥0 ι} {q : α → ι → ℝ} (hq : IsProbOrthonormal p q) (φ : ι → ℝ) :
    Var[qProjBbFunc p q φ; stdGaussian (EuclideanSpace ℝ ι)] =
      probInner p φ φ - ∑ a : α, probInner p φ (q a) ^ 2 := by
  rw [← covariance_self (aemeasurable_qProjBbFunc p q φ), covariance_qProjBbFunc hq]
  simp_rw [sq]

/-- Nonnegativity
$\langle \varphi, \varphi \rangle_P - \sum_a \langle \varphi, q_a \rangle_P^2 \ge 0$
under $P$-orthonormality of `q`. -/
theorem sub_sum_sq_probInner_nonneg [Fintype ι] [DecidableEq ι] {α : Type*} [Fintype α]
    {p : StdSimplex ℝ≥0 ι} {q : α → ι → ℝ} (hq : IsProbOrthonormal p q) (φ : ι → ℝ) :
    0 ≤ probInner p φ φ - ∑ a : α, probInner p φ (q a) ^ 2 := by
  rw [← variance_qProjBbFunc hq]
  exact variance_nonneg _ _

/-- Under `stdGaussian`, $v_P^q(\varphi)$ has centered Gaussian law
$\mathcal{N}(0, \langle \varphi, \varphi \rangle_P - \sum_a \langle \varphi, q_a \rangle_P^2)$. -/
theorem map_qProjBbFunc_stdGaussian [Fintype ι] [DecidableEq ι] {α : Type*} [Fintype α]
    {p : StdSimplex ℝ≥0 ι} {q : α → ι → ℝ} (hq : IsProbOrthonormal p q) (φ : ι → ℝ) :
    (stdGaussian (EuclideanSpace ℝ ι)).map (qProjBbFunc p q φ) =
      gaussianReal 0 (⟨probInner p φ φ - ∑ a : α, probInner p φ (q a) ^ 2,
        sub_sum_sq_probInner_nonneg hq φ⟩ : ℝ≥0) := by
  have hfun := funext (qProjBbFunc_def p q φ)
  rw [hfun, map_bmFunc_stdGaussian]
  refine congrArg (gaussianReal 0) (Subtype.ext ?_)
  change probInner p ((qPrimalProj p q)ᵀ *ᵥ φ) ((qPrimalProj p q)ᵀ *ᵥ φ) = _
  rw [← variance_bmFunc, ← hfun, variance_qProjBbFunc hq]

end ScoreAndProjectedBM

/-! ### Section 2.7: Succession of Reflections and General Khmaladze Rotation -/

section GeneralKhmaladzeRotation

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Inductive chain of $P$-reflections `V_0 = I, V_{j+1} = U_{q_j, V_j u_j} V_j` (``). -/
def reflectionChain (p : StdSimplex ℝ≥0 ι) {m : ℕ} (q u : Fin m → ι → ℝ)
    (t : Fin (m + 1)) : Matrix ι ι ℝ :=
  Nat.rec 1
    (fun j prev ↦
      if hj : j < m then
        probReflectMatrix p (q ⟨j, hj⟩) (prev *ᵥ u ⟨j, hj⟩) * prev
      else 1)
    t.val

@[simp, grind =]
lemma reflectionChain_zero (p : StdSimplex ℝ≥0 ι) {m : ℕ} (q u : Fin m → ι → ℝ) :
    reflectionChain p q u 0 = 1 :=
  rfl

@[simp, grind =]
lemma reflectionChain_succ (p : StdSimplex ℝ≥0 ι) {m : ℕ} (q u : Fin m → ι → ℝ) (j : Fin m) :
    reflectionChain p q u j.succ =
      probReflectMatrix p (q j) (reflectionChain p q u j.castSucc *ᵥ u j) *
        reflectionChain p q u j.castSucc := by
  simp [reflectionChain, j.isLt]

/-- Every partial product $V_t$ in `reflectionChain` is a $P$-isometry: $V_t^T D_p V_t = D_p$. -/
theorem reflectionChain_isometry (p : StdSimplex ℝ≥0 ι) {m : ℕ} (q u : Fin m → ι → ℝ)
    (t : Fin (m + 1)) :
    (reflectionChain p q u t)ᵀ * diagProbMatrix p * reflectionChain p q u t =
      diagProbMatrix p := by
  induction t using Fin.inductionOn with
  | zero => simp
  | succ j ih =>
    let V := reflectionChain p q u j.castSucc
    let W := probReflectMatrix p (q j) (V *ᵥ u j)
    rw [reflectionChain_succ]
    change (W * V)ᵀ * diagProbMatrix p * (W * V) = diagProbMatrix p
    calc
      (W * V)ᵀ * diagProbMatrix p * (W * V)
          = Vᵀ * (Wᵀ * diagProbMatrix p * W) * V := by
            simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = Vᵀ * diagProbMatrix p * V := by
            rw [transpose_probReflectMatrix_mul_diagProbMatrix_mul]
      _ = diagProbMatrix p := ih

private lemma probInner_reflectionChain_mulVec (p : StdSimplex ℝ≥0 ι) {m : ℕ}
    (q u : Fin m → ι → ℝ) (t : Fin (m + 1)) (x y : ι → ℝ) :
    probInner p (reflectionChain p q u t *ᵥ x) (reflectionChain p q u t *ᵥ y) =
      probInner p x y := by
  rw [probInner_def, ← Matrix.vecMul_transpose, ← Matrix.dotProduct_mulVec,
    Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, reflectionChain_isometry, ← probInner_def]

/-- Inductive alignment: for every $k < t$, the partial product $V_t$ maps $u_k$ to $q_k$. -/
theorem reflectionChain_mulVec_of_lt {p : StdSimplex ℝ≥0 ι} (hp : ∀ j, 0 < p.weights j)
    {m : ℕ} {q u : Fin m → ι → ℝ} (hq : IsProbOrthonormal p q)
    (hu : IsProbOrthonormal p u) (t : Fin (m + 1)) {k : Fin m} (hk : k.val < t.val) :
    reflectionChain p q u t *ᵥ u k = q k := by
  induction t using Fin.inductionOn with
  | zero => exact absurd hk (Nat.not_lt_zero _)
  | succ j ih =>
    rw [reflectionChain_succ, ← Matrix.mulVec_mulVec]
    have hk_le : k.val ≤ j.val := Nat.lt_succ_iff.mp hk
    rcases eq_or_lt_of_le hk_le with hkj_val | hkj_lt
    · have hkj : k = j := Fin.ext hkj_val
      subst hkj
      have hqj : probInner p (q k) (q k) = 1 := by simp [hq k k]
      have huj :
          probInner p (reflectionChain p q u k.castSucc *ᵥ u k)
            (reflectionChain p q u k.castSucc *ᵥ u k) = 1 := by
        rw [probInner_reflectionChain_mulVec]
        simp [hu k k]
      exact probReflectMatrix_mulVec_right hp hqj huj
    · have hprev : reflectionChain p q u j.castSucc *ᵥ u k = q k := ih hkj_lt
      rw [hprev]
      have hne : j ≠ k := Fin.ne_of_val_ne (Nat.ne_of_gt hkj_lt)
      have h1 : probInner p (q j) (q k) = 0 := by simp [hq j k, hne]
      have h2 : probInner p (reflectionChain p q u j.castSucc *ᵥ u j) (q k) = 0 := by
        rw [← hprev, probInner_reflectionChain_mulVec]
        simp [hu j k, hne]
      exact probReflectMatrix_mulVec_of_probInner_eq_zero p h1 h2

/-- General Khmaladze rotation matrix $V_K = \prod_{j=0}^K W_j$ mapping $L s_k \mapsto q_k$
for $0 \le k \le K$ (``). -/
def khmaladzeRotationMatrix (p r : StdSimplex ℝ≥0 ι) {m : ℕ} (q s : Fin m → ι → ℝ) :
    Matrix ι ι ℝ :=
  reflectionChain p q (fun j ↦ likelihoodRatioDiag p r *ᵥ s j) (Fin.last m)

/-- Unfolding lemma for `Papers.arxiv_2101_07795.khmaladzeRotationMatrix`. -/
lemma khmaladzeRotationMatrix_def (p r : StdSimplex ℝ≥0 ι) {m : ℕ} (q s : Fin m → ι → ℝ) :
    khmaladzeRotationMatrix p r q s =
      reflectionChain p q (fun j ↦ likelihoodRatioDiag p r *ᵥ s j) (Fin.last m) :=
  rfl

/-- $P$-isometry $V_K^T D_p V_K = D_p$ of the general Khmaladze rotation. -/
theorem khmaladzeRotationMatrix_isometry (p r : StdSimplex ℝ≥0 ι) {m : ℕ}
    (q s : Fin m → ι → ℝ) :
    (khmaladzeRotationMatrix p r q s)ᵀ * diagProbMatrix p * khmaladzeRotationMatrix p r q s =
      diagProbMatrix p :=
  reflectionChain_isometry p q (fun j ↦ likelihoodRatioDiag p r *ᵥ s j) (Fin.last m)

/-- Inner-product transport $\langle V_K L \psi_1, V_K L \psi_2 \rangle_P =
\langle \psi_1, \psi_2 \rangle_R$ for `khmaladzeRotationMatrix p r q s`. -/
theorem probInner_khmaladzeRotationMatrix_mulVec {p : StdSimplex ℝ≥0 ι}
    (hp : ∀ j, 0 < p.weights j) (r : StdSimplex ℝ≥0 ι) {m : ℕ} (q s : Fin m → ι → ℝ)
    (ψ₁ ψ₂ : ι → ℝ) :
    probInner p (khmaladzeRotationMatrix p r q s *ᵥ (likelihoodRatioDiag p r *ᵥ ψ₁))
      (khmaladzeRotationMatrix p r q s *ᵥ (likelihoodRatioDiag p r *ᵥ ψ₂)) =
      probInner r ψ₁ ψ₂ := by
  rw [khmaladzeRotationMatrix_def, probInner_reflectionChain_mulVec,
    probInner_likelihoodRatioDiag_mulVec hp]

/-- Score alignment $V_K (L s_k) = q_k$ for all $k : \mathrm{Fin}\,m$ (``). -/
theorem khmaladzeRotationMatrix_mulVec {p r : StdSimplex ℝ≥0 ι} (hp : ∀ j, 0 < p.weights j)
    {m : ℕ} {q s : Fin m → ι → ℝ} (hq : IsProbOrthonormal p q) (hs : IsProbOrthonormal r s)
    (k : Fin m) :
    khmaladzeRotationMatrix p r q s *ᵥ (likelihoodRatioDiag p r *ᵥ s k) = q k := by
  have hu : IsProbOrthonormal p (fun j ↦ likelihoodRatioDiag p r *ᵥ s j) := fun a b ↦ by
    rw [probInner_likelihoodRatioDiag_mulVec hp, hs a b]
  exact reflectionChain_mulVec_of_lt hp hq hu (Fin.last m) k.isLt

/-- General Khmaladze covariance equivalence (`\eqref{e 23}`):
$\mathrm{Cov}(v_P^q(V_K L \psi_1), v_P^q(V_K L \psi_2)) =
\mathrm{Cov}(v_R^s(\psi_1), v_R^s(\psi_2))$. -/
theorem covariance_qProjBbFunc_khmaladzeRotation {p r : StdSimplex ℝ≥0 ι}
    (hp : ∀ j, 0 < p.weights j) {m : ℕ} {q s : Fin m → ι → ℝ}
    (hq : IsProbOrthonormal p q) (hs : IsProbOrthonormal r s) (ψ₁ ψ₂ : ι → ℝ) :
    cov[qProjBbFunc p q (khmaladzeRotationMatrix p r q s *ᵥ (likelihoodRatioDiag p r *ᵥ ψ₁)),
        qProjBbFunc p q (khmaladzeRotationMatrix p r q s *ᵥ (likelihoodRatioDiag p r *ᵥ ψ₂));
        stdGaussian (EuclideanSpace ℝ ι)] =
      cov[qProjBbFunc r s ψ₁, qProjBbFunc r s ψ₂; stdGaussian (EuclideanSpace ℝ ι)] := by
  rw [covariance_qProjBbFunc hq, covariance_qProjBbFunc hs,
    probInner_khmaladzeRotationMatrix_mulVec hp]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← khmaladzeRotationMatrix_mulVec hp hq hs k,
    probInner_khmaladzeRotationMatrix_mulVec hp, probInner_khmaladzeRotationMatrix_mulVec hp]

/-- Gaussian law equivalence under the general Khmaladze rotation $V_K L$: $v_P^q(V_K L \psi)$ and
$v_R^s(\psi)$ have the exact same centered Gaussian distribution under `stdGaussian`. -/
theorem map_qProjBbFunc_khmaladzeRotation_stdGaussian {p r : StdSimplex ℝ≥0 ι}
    (hp : ∀ j, 0 < p.weights j) {m : ℕ} {q s : Fin m → ι → ℝ}
    (hq : IsProbOrthonormal p q) (hs : IsProbOrthonormal r s) (ψ : ι → ℝ) :
    (stdGaussian (EuclideanSpace ℝ ι)).map
        (qProjBbFunc p q (khmaladzeRotationMatrix p r q s *ᵥ (likelihoodRatioDiag p r *ᵥ ψ))) =
      (stdGaussian (EuclideanSpace ℝ ι)).map (qProjBbFunc r s ψ) := by
  rw [map_qProjBbFunc_stdGaussian hq, map_qProjBbFunc_stdGaussian hs]
  refine congrArg (gaussianReal 0) (Subtype.ext ?_)
  change probInner p (khmaladzeRotationMatrix p r q s *ᵥ (likelihoodRatioDiag p r *ᵥ ψ))
      (khmaladzeRotationMatrix p r q s *ᵥ (likelihoodRatioDiag p r *ᵥ ψ)) -
      ∑ k : Fin m, probInner p
        (khmaladzeRotationMatrix p r q s *ᵥ (likelihoodRatioDiag p r *ᵥ ψ)) (q k) ^ 2 =
    probInner r ψ ψ - ∑ k : Fin m, probInner r ψ (s k) ^ 2
  rw [probInner_khmaladzeRotationMatrix_mulVec hp]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← khmaladzeRotationMatrix_mulVec hp hq hs k, probInner_khmaladzeRotationMatrix_mulVec hp]

end GeneralKhmaladzeRotation

/-! ### Concrete Non-Degenerate Three-Cell Witness (`m = 2`) -/

section Witness

/-- Concrete non-degenerate `Fin 3` witness with `m = 2`, distinct strictly positive simplex
points `p = (1/9, 4/9, 4/9)` and `r = (4/9, 1/9, 4/9)`, $P$-orthonormal score pair `(q_0, q_1)`,
and $R$-orthonormal score pair `(s_0, s_1)`, verifying $V_1^T D_p V_1 = D_p$,
$V_1 L s_k = q_k$, and covariance equivalence `\eqref{e 23}`. -/
theorem exists_fin_three_khmaladze_rotation_witness :
    ∃ (p r : StdSimplex ℝ≥0 (Fin 3)) (q s : Fin 2 → Fin 3 → ℝ),
      p ≠ r ∧
      (∀ j, 0 < p.weights j) ∧
      (∀ j, 0 < r.weights j) ∧
      IsProbOrthonormal p q ∧
      IsProbOrthonormal r s ∧
      (khmaladzeRotationMatrix p r q s)ᵀ * diagProbMatrix p * khmaladzeRotationMatrix p r q s =
        diagProbMatrix p ∧
      (∀ k : Fin 2,
        khmaladzeRotationMatrix p r q s *ᵥ (likelihoodRatioDiag p r *ᵥ s k) = q k) ∧
      (∀ ψ₁ ψ₂ : Fin 3 → ℝ,
        cov[qProjBbFunc p q (khmaladzeRotationMatrix p r q s *ᵥ (likelihoodRatioDiag p r *ᵥ ψ₁)),
            qProjBbFunc p q (khmaladzeRotationMatrix p r q s *ᵥ (likelihoodRatioDiag p r *ᵥ ψ₂));
            stdGaussian (EuclideanSpace ℝ (Fin 3))] =
          cov[qProjBbFunc r s ψ₁, qProjBbFunc r s ψ₂;
            stdGaussian (EuclideanSpace ℝ (Fin 3))]) := by
  let wp : Fin 3 → ℝ≥0 := ![1 / 9, 4 / 9, 4 / 9]
  let wr : Fin 3 → ℝ≥0 := ![4 / 9, 1 / 9, 4 / 9]
  let p : StdSimplex ℝ≥0 (Fin 3) :=
    { weights := Finsupp.equivFunOnFinite.symm wp
      nonneg := fun _ ↦ bot_le
      total := by
        rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_three]
        simp only [Finsupp.coe_equivFunOnFinite_symm, wp, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val]
        ext
        push_cast
        norm_num }
  let r : StdSimplex ℝ≥0 (Fin 3) :=
    { weights := Finsupp.equivFunOnFinite.symm wr
      nonneg := fun _ ↦ bot_le
      total := by
        rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_three]
        simp only [Finsupp.coe_equivFunOnFinite_symm, wr, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val]
        ext
        push_cast
        norm_num }
  let q : Fin 2 → Fin 3 → ℝ :=
    fun i ↦ if i = 0 then onesVec (Fin 3) else ![0, 3 / Real.sqrt 8, -(3 / Real.sqrt 8)]
  let s : Fin 2 → Fin 3 → ℝ :=
    fun i ↦ if i = 0 then onesVec (Fin 3) else ![3 / Real.sqrt 8, 0, -(3 / Real.sqrt 8)]
  have hne : p ≠ r := by
    intro h
    have h0 : p.weights 0 = r.weights 0 :=
      congrArg (fun u : StdSimplex ℝ≥0 (Fin 3) ↦ u.weights 0) h
    simp only [p, r, Finsupp.coe_equivFunOnFinite_symm, wp, wr, Matrix.cons_val_zero] at h0
    have h0' : ((1 / 9 : ℝ≥0) : ℝ) = ((4 / 9 : ℝ≥0) : ℝ) := congrArg NNReal.toReal h0
    norm_num at h0'
  have hp_pos : ∀ j : Fin 3, 0 < p.weights j := by
    intro j
    rw [← NNReal.coe_pos]
    fin_cases j <;> simp [p, wp]
  have hr_pos : ∀ j : Fin 3, 0 < r.weights j := by
    intro j
    rw [← NNReal.coe_pos]
    fin_cases j <;> simp [r, wr]
  have hsq8 : Real.sqrt 8 ^ 2 = 8 := Real.sq_sqrt (by norm_num)
  have hterm : (3 / Real.sqrt 8) * (3 / Real.sqrt 8) = 9 / 8 := by
    rw [← sq, div_pow, hsq8]
    norm_num
  have hq_orth : IsProbOrthonormal p q := by
    intro a b
    fin_cases a <;> fin_cases b
    · simp [q]
    · simp only [probInner_eq_sum, Fin.sum_univ_three, Fin.zero_eta, Fin.mk_one, q,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, onesVec_apply,
        Finsupp.coe_equivFunOnFinite_symm, p, wp, NNReal.coe_div, NNReal.coe_ofNat,
        NNReal.coe_one, Fin.reduceEq, ↓reduceIte]
      ring
    · simp only [probInner_eq_sum, Fin.sum_univ_three, Fin.zero_eta, Fin.mk_one, q,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, onesVec_apply,
        Finsupp.coe_equivFunOnFinite_symm, p, wp, NNReal.coe_div, NNReal.coe_ofNat,
        NNReal.coe_one, Fin.reduceEq, ↓reduceIte]
      ring
    · simp only [probInner_eq_sum, Fin.sum_univ_three, Fin.mk_one, q,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Finsupp.coe_equivFunOnFinite_symm, p, wp, NNReal.coe_div, NNReal.coe_ofNat,
        NNReal.coe_one, Fin.reduceEq, ↓reduceIte]
      linarith
  have hs_orth : IsProbOrthonormal r s := by
    intro a b
    fin_cases a <;> fin_cases b
    · simp [s]
    · simp only [probInner_eq_sum, Fin.sum_univ_three, Fin.zero_eta, Fin.mk_one, s,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, onesVec_apply,
        Finsupp.coe_equivFunOnFinite_symm, r, wr, NNReal.coe_div, NNReal.coe_ofNat,
        NNReal.coe_one, Fin.reduceEq, ↓reduceIte]
      ring
    · simp only [probInner_eq_sum, Fin.sum_univ_three, Fin.zero_eta, Fin.mk_one, s,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, onesVec_apply,
        Finsupp.coe_equivFunOnFinite_symm, r, wr, NNReal.coe_div, NNReal.coe_ofNat,
        NNReal.coe_one, Fin.reduceEq, ↓reduceIte]
      ring
    · simp only [probInner_eq_sum, Fin.sum_univ_three, Fin.mk_one, s,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Finsupp.coe_equivFunOnFinite_symm, r, wr, NNReal.coe_div, NNReal.coe_ofNat,
        NNReal.coe_one, Fin.reduceEq, ↓reduceIte]
      linarith
  exact ⟨p, r, q, s, hne, hp_pos, hr_pos, hq_orth, hs_orth,
    khmaladzeRotationMatrix_isometry p r q s,
    khmaladzeRotationMatrix_mulVec hp_pos hq_orth hs_orth,
    covariance_qProjBbFunc_khmaladzeRotation hp_pos hq_orth hs_orth⟩

end Witness

end Papers.arxiv_2101_07795
