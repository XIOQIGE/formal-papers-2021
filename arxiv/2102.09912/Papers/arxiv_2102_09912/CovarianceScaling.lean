/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan O. Bauer, "Correlation Based Principal
   Loading Analysis", arXiv:2102.09912 (v1), https://arxiv.org/abs/2102.09912. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_09912.PrincipalLoading

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Covariance Variance Scaling: Simple-Eigenpair Perturbation, Derivatives, and Limits

Formalizes the analytic results of Section 4 (``) of Jan O. Bauer,
*"Correlation Based Principal Loading Analysis"* (`arXiv:2102.09912v1`):

1. **Diagonal-variance and multiplicative-scale covariance families**: `diagEntryPerturb A d t`
   ($\mathbf{A} + t \mathbf{e}_d \mathbf{e}_d^\top$) and `multScaleCov A d c`
   ($\mathbf{D}_d(c) \mathbf{A} \mathbf{D}_d(c)$), with Hermiticity, positive-definiteness,
   quadratic-form, and trace (``) APIs.
2. **Smooth simple-eigenpair perturbation & Hellmann–Feynman / Rayleigh–Schrödinger formulas**:
   for any $C^n$ ($n \ge 1$) family of real symmetric matrices `A : ℝ → Matrix ι ι ℝ` at a simple
   eigenpair of `A 0`, existence of smooth $C^n$ unit-eigenvector and eigenvalue branches `(w, lam)`
   near `0` with exact first-order derivatives, specialized to `diagEntryPerturb`,
   the Hellmann–Feynman weight identity $\sum_m p_{md} = 1$ (``), and
   Case II (`p_{\delta d} = 0 \Rightarrow v_\delta^{(d)} = 0` and zero eigenvector derivative).
3. **Repaired dominant-eigenpair derivative theorems (``,
   ``, ``)**: for the strictly dominant simple
   eigenvalue with $0 < |v_0^{(d)}| < 1$, `(w t d) ^ 2` and `|w t d|` strictly increase at $t = 0$,
   the aggregate off-target loading sum $\sum_{i \neq d} (w_0^{(i)})^2$ and aggregate off-eigenindex
   loading sum $\sum_{k \neq i_0} (w_k^{(d)})^2$ strictly decrease, and in dimension $M = 2$ every
   individual coordinatewise derivative claim holds at the dominant eigenpair.
4. **Global Rayleigh monotonicity and asymptotic limits ($\mathrm{Var}(X_d) \to +\infty$)**:
   global Rayleigh monotonicity `(V₁ d 0) ^ 2 ≤ (V₂ d 0) ^ 2` for $t_1 < t_2$, exact convergence
   $\lim_{t \to +\infty} (V(t)_{d,0})^2 = 1$ and $\lim_{t \to +\infty} V(t)_{i,0} = 0$ ($i \neq d$)
   under both additive variance perturbation and multiplicative variable rescaling
   ($c \to +\infty$), and a joint $2 \times 2$ positive-definite sample covariance witness.

## Main declarations

* `Papers.arxiv_2102_09912.diagEntryPerturb`, `Papers.arxiv_2102_09912.multScaleCov`,
  `Papers.arxiv_2102_09912.trace_diagEntryPerturb`,
  `Papers.arxiv_2102_09912.sum_eigenSlope_weights_eq_one`
* `Papers.arxiv_2102_09912.exists_contDiffAt_simpleEigenpair`,
  `Papers.arxiv_2102_09912.hasDerivAt_simpleEigenpair_diagEntryPerturb`,
  `Papers.arxiv_2102_09912.diagEntryPerturb_mulVec_eq_of_coord_zero`,
  `Papers.arxiv_2102_09912.caseTwo_zero_deriv_of_vanishing_eigenSlope`
* `Papers.arxiv_2102_09912.dominantEigenpair_target_deriv_pos`,
  `Papers.arxiv_2102_09912.dominantEigenpair_row_offDiag_sum_deriv_neg`,
  `Papers.arxiv_2102_09912.twoByTwo_dominantEigenpair_deriv`
* `Papers.arxiv_2102_09912.topEigCol_rayleigh_max`,
  `Papers.arxiv_2102_09912.dominantEigenvector_sq_mono`,
  `Papers.arxiv_2102_09912.tendsto_dominantEigenvector_diagEntryPerturb`,
  `Papers.arxiv_2102_09912.tendsto_dominantEigenvector_multScaleCov`,
  `Papers.arxiv_2102_09912.covarianceScaling_finTwo_witness`

## Source correspondence

`CorrPLA.tex` (`arXiv:2102.09912v1`):
* Section 4 (``, ``, ``, Case II L256–265):
  `diagEntryPerturb`, `multScaleCov`, `trace_diagEntryPerturb`, `sum_eigenSlope_weights_eq_one`,
  `exists_contDiffAt_simpleEigenpair`, `hasDerivAt_simpleEigenpair_diagEntryPerturb`,
  `diagEntryPerturb_mulVec_eq_of_coord_zero`, `caseTwo_zero_deriv_of_vanishing_eigenSlope`.
* Section 4 (``, repaired statements for ``,
  ``, ``, and L198/L289 limits):
  `dominantEigenpair_target_deriv_pos`, `dominantEigenpair_row_offDiag_sum_deriv_neg`,
  `twoByTwo_dominantEigenpair_deriv`, `topEigCol_rayleigh_max`, `dominantEigenvector_sq_mono`,
  `tendsto_dominantEigenvector_diagEntryPerturb`, `tendsto_dominantEigenvector_multScaleCov`,
  `covarianceScaling_finTwo_witness`.

## Formalization Notes

Unrestricted coordinatewise sign claims in Theorem 4.1 (``), Corollary 4.1
(``), and Corollary 4.2 (``) do not hold at arbitrary
eigenindices $\delta$ for $M \ge 3$ or at non-dominant eigenindices for $M = 2$, and the Case II
formula at L256–265 yields zero rather than positive derivative when $p_{\delta d} = 0$. Explicit
counterexamples are formalized in `Papers.arxiv_2102_09912.Errata`, while the valid
dominant-eigenpair, aggregate-sum, $M = 2$, and asymptotic limit theorems are proved here.
-/

public section

namespace Papers.arxiv_2102_09912

open Matrix Filter

open scoped Topology InnerProductSpace Matrix.Norms.Frobenius ContDiff

/-! ### 1. Diagonal-Variance and Multiplicative-Scale Covariance Families -/

section PerturbFamilies

section PerturbBasic

variable {ι : Type*} [DecidableEq ι]

/-- Additive variance perturbation $A(t) = A + t \mathbf{e}_d \mathbf{e}_d^\top$, increasing the
`d`-th diagonal variance $\hat{\tilde{\sigma}}_{dd}$ by `t` while keeping all other entries
constant. -/
def diagEntryPerturb (A : Matrix ι ι ℝ) (d : ι) (t : ℝ) : Matrix ι ι ℝ :=
  A + t • Matrix.single d d 1

/-- Definitional expansion of `diagEntryPerturb`. -/
theorem diagEntryPerturb_def (A : Matrix ι ι ℝ) (d : ι) (t : ℝ) :
    diagEntryPerturb A d t = A + t • Matrix.single d d 1 := by
  rfl

@[simp, grind =]
theorem diagEntryPerturb_apply (A : Matrix ι ι ℝ) (d : ι) (t : ℝ) (i j : ι) :
    diagEntryPerturb A d t i j = A i j + if i = d ∧ j = d then t else 0 := by
  by_cases hi : i = d <;> by_cases hj : j = d
  · subst hi; subst hj; simp [diagEntryPerturb, Matrix.single]
  · subst hi; simp [diagEntryPerturb, Matrix.single, hj, Ne.symm hj]
  · subst hj; simp [diagEntryPerturb, Matrix.single, hi, Ne.symm hi]
  · simp [diagEntryPerturb, Matrix.single, hi, Ne.symm hi]

@[simp]
theorem diagEntryPerturb_zero (A : Matrix ι ι ℝ) (d : ι) : diagEntryPerturb A d 0 = A := by
  simp [diagEntryPerturb]

/-- Symmetry (`IsHermitian`) of `diagEntryPerturb A d t` when `A` is symmetric. -/
theorem isHermitian_diagEntryPerturb {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (d : ι) (t : ℝ) :
    (diagEntryPerturb A d t).IsHermitian := by
  ext i j
  have hT := congrFun (congrFun hA.eq j) i
  simp only [conjTranspose_apply, star_trivial] at hT
  simp only [conjTranspose_apply, star_trivial, diagEntryPerturb_apply, hT, and_comm]

/-- Derivative of `t ↦ diagEntryPerturb A d t` is `Matrix.single d d 1`. -/
theorem hasDerivAt_diagEntryPerturb [Finite ι] (A : Matrix ι ι ℝ) (d : ι) (t₀ : ℝ) :
    HasDerivAt (diagEntryPerturb A d) (Matrix.single d d 1) t₀ := by
  let _ : Fintype ι := Fintype.ofFinite ι
  have h1 := (hasDerivAt_id t₀).smul_const (Matrix.single d d (1 : ℝ))
  rw [one_smul] at h1
  exact h1.const_add A

/-- Real-analyticity (`ContDiff ℝ ω`) of the affine perturbation `diagEntryPerturb A d`. -/
theorem contDiff_diagEntryPerturb [Fintype ι] (A : Matrix ι ι ℝ) (d : ι) :
    ContDiff ℝ ω (diagEntryPerturb A d) :=
  contDiff_const.add (contDiff_id.smul contDiff_const)

end PerturbBasic

section PerturbFintype

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Multiplicative variable rescaling $A_{\mathrm{mult}}(c) = D_d(c) A D_d(c)$ corresponding to
scaling $X_d \mapsto c X_d$ (``). -/
def multScaleCov (A : Matrix ι ι ℝ) (d : ι) (c : ℝ) : Matrix ι ι ℝ :=
  Matrix.diagonal (fun i ↦ if i = d then c else 1) * A *
    Matrix.diagonal (fun i ↦ if i = d then c else 1)

/-- Definitional expansion of `multScaleCov`. -/
theorem multScaleCov_def (A : Matrix ι ι ℝ) (d : ι) (c : ℝ) :
    multScaleCov A d c = Matrix.diagonal (fun i ↦ if i = d then c else 1) * A *
      Matrix.diagonal (fun i ↦ if i = d then c else 1) := by
  rfl

@[simp, grind =]
theorem multScaleCov_apply (A : Matrix ι ι ℝ) (d : ι) (c : ℝ) (i j : ι) :
    multScaleCov A d c i j = (if i = d then c else 1) * A i j * (if j = d then c else 1) := by
  simp [multScaleCov, Matrix.diagonal_mul, Matrix.mul_diagonal, mul_assoc]

@[simp]
theorem multScaleCov_one (A : Matrix ι ι ℝ) (d : ι) : multScaleCov A d 1 = A := by
  ext i j; simp

/-- Symmetry (`IsHermitian`) of `multScaleCov A d c` when `A` is symmetric. -/
theorem isHermitian_multScaleCov {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (d : ι) (c : ℝ) :
    (multScaleCov A d c).IsHermitian := by
  ext i j
  have hT := congrFun (congrFun hA.eq j) i
  simp only [conjTranspose_apply, star_trivial] at hT
  simp only [conjTranspose_apply, star_trivial, multScaleCov_apply, hT]
  ring

/-- Positive definiteness of `multScaleCov A d c` for positive-definite `A` and nonzero `c`. -/
theorem posDef_multScaleCov {A : Matrix ι ι ℝ} (hA : A.PosDef) (d : ι) {c : ℝ} (hc : c ≠ 0) :
    (multScaleCov A d c).PosDef := by
  let D : Matrix ι ι ℝ := Matrix.diagonal fun i ↦ if i = d then c else 1
  have hu : IsUnit D := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal]
    exact isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ ↦ by
      split_ifs <;> simp [hc])
  have hDstar : star D = D := by
    rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
    exact Matrix.diagonal_transpose _
  have hform : multScaleCov A d c = D * A * star D := by
    rw [multScaleCov_def, hDstar]
  rw [hform]
  exact (Matrix.IsUnit.posDef_star_right_conjugate_iff hu (x := A)).mpr hA

/-- Quadratic-form expansion $\mathbf{x}^\top (A + t \mathbf{e}_d \mathbf{e}_d^\top) \mathbf{x} =
\mathbf{x}^\top A \mathbf{x} + t x_d^2$. -/
theorem dotProduct_diagEntryPerturb (A : Matrix ι ι ℝ) (d : ι) (t : ℝ) (x : ι → ℝ) :
    x ⬝ᵥ (diagEntryPerturb A d t *ᵥ x) = x ⬝ᵥ (A *ᵥ x) + t * (x d) ^ 2 := by
  simp only [dotProduct, Matrix.mulVec, diagEntryPerturb_apply, Finset.mul_sum]
  have hsplit : (∑ i, ∑ j, x i * ((A i j + if i = d ∧ j = d then t else 0) * x j)) =
      (∑ i, ∑ j, x i * (A i j * x j)) +
        ∑ i, ∑ j, x i * ((if i = d ∧ j = d then t else 0) * x j) := by
    simp_rw [add_mul, mul_add, Finset.sum_add_distrib]
  rw [hsplit]
  congr 1
  have hsingle : ∀ i : ι, (∑ j : ι, x i * ((if i = d ∧ j = d then t else 0) * x j)) =
      if i = d then t * (x d) ^ 2 else 0 := fun i ↦ by
    by_cases hid : i = d
    · subst hid
      simp [sq, mul_comm, mul_left_comm]
    · simp [hid]
  simp_rw [hsingle]
  simp

/-- Trace identity (``): adding `t` to diagonal entry `(d, d)` increases the
matrix trace by `t`. -/
theorem trace_diagEntryPerturb (A : Matrix ι ι ℝ) (d : ι) (t : ℝ) :
    (diagEntryPerturb A d t).trace = A.trace + t := by
  simp only [Matrix.trace, Matrix.diag, diagEntryPerturb_apply, and_self]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp

end PerturbFintype

end PerturbFamilies

/-! ### 2. Smooth Simple-Eigenpair Perturbation and Hellmann–Feynman Formulas -/

section SimpleEigenPerturb

/-- Hellmann–Feynman eigenvalue-slope weights (``): for any orthonormal
eigenbasis `b` and coordinate `d`, the weights $p_{md} = (b_m^{(d)})^2$ lie in $[0, 1]$ and
satisfy $\sum_m p_{md} = 1$. -/
theorem sum_eigenSlope_weights_eq_one {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ (EuclideanSpace ℝ ι)) (d : ι) :
    (∀ m, 0 ≤ (b m d) ^ 2 ∧ (b m d) ^ 2 ≤ 1) ∧ ∑ m, (b m d) ^ 2 = 1 := by
  classical
  have hsum : ∑ m, (b m d) ^ 2 = 1 := by
    have hnorm : ‖EuclideanSpace.single d (1 : ℝ)‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_single_left]
      simp
    have hsq := b.sum_sq_inner_right (EuclideanSpace.single d (1 : ℝ))
    rw [hnorm] at hsq
    simpa [EuclideanSpace.inner_single_right] using hsq
  refine ⟨fun m ↦ ⟨sq_nonneg _, ?_⟩, hsum⟩
  rw [← hsum]
  exact Finset.single_le_sum (fun k _ ↦ sq_nonneg (b k d)) (Finset.mem_univ m)

section DecidablePerturb

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private noncomputable def simpleReducedResolvent
    (b : OrthonormalBasis ι ℝ (EuclideanSpace ℝ ι)) (lam₀ : ι → ℝ) (i₀ : ι) :
    EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
  ∑ k ∈ Finset.univ.erase i₀,
    (lam₀ k - lam₀ i₀)⁻¹ • ContinuousLinearMap.smulRight (innerSL ℝ (b k)) (b k)

private lemma simpleReducedResolvent_inner_self
    (b : OrthonormalBasis ι ℝ (EuclideanSpace ℝ ι)) (lam₀ : ι → ℝ) (i₀ : ι)
    (y : EuclideanSpace ℝ ι) :
    ⟪b i₀, simpleReducedResolvent b lam₀ i₀ y⟫_ℝ = 0 := by
  simp only [simpleReducedResolvent, sum_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    innerSL_apply_apply, inner_sum, inner_smul_right]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  have hki : i₀ ≠ k := (Finset.mem_erase.1 hk).1.symm
  rw [b.inner_eq_zero hki, mul_zero, mul_zero]

private lemma simpleReducedResolvent_apply_basis_self
    (b : OrthonormalBasis ι ℝ (EuclideanSpace ℝ ι)) (lam₀ : ι → ℝ) (i₀ : ι) :
    simpleReducedResolvent b lam₀ i₀ (b i₀) = 0 := by
  simp only [simpleReducedResolvent, sum_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    innerSL_apply_apply]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  have hki : k ≠ i₀ := (Finset.mem_erase.1 hk).1
  rw [b.inner_eq_zero hki, zero_smul, smul_zero]

private lemma simpleReducedResolvent_left_inv {A₀ : Matrix ι ι ℝ}
    (b : OrthonormalBasis ι ℝ (EuclideanSpace ℝ ι)) (lam₀ : ι → ℝ) (i₀ : ι)
    (hAb : ∀ k, A₀.toEuclideanLin (b k) = lam₀ k • b k)
    (hsimple : ∀ k ≠ i₀, lam₀ k ≠ lam₀ i₀) (y : EuclideanSpace ℝ ι) :
    let L₀ : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
      LinearMap.toContinuousLinearMap A₀.toEuclideanLin
    (L₀ - lam₀ i₀ • (1 : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι))
      (simpleReducedResolvent b lam₀ i₀ y) = y - ⟪b i₀, y⟫_ℝ • b i₀ := by
  intro L₀
  have hL₀b : ∀ k, (L₀ - lam₀ i₀ • (1 : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)) (b k) =
      (lam₀ k - lam₀ i₀) • b k := fun k ↦ by
    change A₀.toEuclideanLin (b k) - lam₀ i₀ • b k = _
    rw [hAb k, sub_smul]
  simp only [simpleReducedResolvent, sum_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    innerSL_apply_apply, map_sum, map_smul, hL₀b, smul_smul]
  have hterm : ∀ k ∈ Finset.univ.erase i₀,
      ((lam₀ k - lam₀ i₀)⁻¹ * ⟪b k, y⟫_ℝ * (lam₀ k - lam₀ i₀)) • b k =
        ⟪b k, y⟫_ℝ • b k := fun k hk ↦ by
    have hne : lam₀ k - lam₀ i₀ ≠ 0 := sub_ne_zero.mpr (hsimple k (Finset.mem_erase.1 hk).1)
    rw [mul_assoc, mul_comm ⟪b k, y⟫_ℝ, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]
  rw [Finset.sum_congr rfl hterm]
  have hrep := b.sum_repr' y
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)] at hrep
  exact eq_sub_of_add_eq' hrep

private lemma simpleReducedResolvent_right_inv {A₀ : Matrix ι ι ℝ}
    (hA₀ : A₀.IsHermitian)
    (b : OrthonormalBasis ι ℝ (EuclideanSpace ℝ ι)) (lam₀ : ι → ℝ) (i₀ : ι)
    (hAb : ∀ k, A₀.toEuclideanLin (b k) = lam₀ k • b k)
    (hsimple : ∀ k ≠ i₀, lam₀ k ≠ lam₀ i₀) (dh : EuclideanSpace ℝ ι) :
    let L₀ : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
      LinearMap.toContinuousLinearMap A₀.toEuclideanLin
    simpleReducedResolvent b lam₀ i₀
      ((L₀ - lam₀ i₀ • (1 : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)) dh) =
      dh - ⟪b i₀, dh⟫_ℝ • b i₀ := by
  intro L₀
  have hsymm : A₀.toEuclideanLin.IsSymmetric := isSymmetric_toEuclideanLin_iff.mpr hA₀
  have hinner : ∀ k,
      ⟪b k, (L₀ - lam₀ i₀ • (1 : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)) dh⟫_ℝ =
        (lam₀ k - lam₀ i₀) * ⟪b k, dh⟫_ℝ := fun k ↦ by
    change ⟪b k, A₀.toEuclideanLin dh - lam₀ i₀ • dh⟫_ℝ = _
    rw [inner_sub_right, inner_smul_right, ← hsymm (b k) dh, hAb k, inner_smul_left,
      sub_mul]
    simp
  simp only [simpleReducedResolvent, sum_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    innerSL_apply_apply, hinner, smul_smul]
  have hterm : ∀ k ∈ Finset.univ.erase i₀,
      ((lam₀ k - lam₀ i₀)⁻¹ * ((lam₀ k - lam₀ i₀) * ⟪b k, dh⟫_ℝ)) • b k =
        ⟪b k, dh⟫_ℝ • b k := fun k hk ↦ by
    have hne : lam₀ k - lam₀ i₀ ≠ 0 := sub_ne_zero.mpr (hsimple k (Finset.mem_erase.1 hk).1)
    rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]
  rw [Finset.sum_congr rfl hterm]
  have hrep := b.sum_repr' dh
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)] at hrep
  exact eq_sub_of_add_eq' hrep

private noncomputable def simpleEigenPerturbCLE {A₀ A' : Matrix ι ι ℝ}
    (hA₀ : A₀.IsHermitian)
    (b : OrthonormalBasis ι ℝ (EuclideanSpace ℝ ι)) (lam₀ : ι → ℝ) (i₀ : ι)
    (hAb : ∀ k, A₀.toEuclideanLin (b k) = lam₀ k • b k)
    (hsimple : ∀ k ≠ i₀, lam₀ k ≠ lam₀ i₀) :
    (ℝ × (EuclideanSpace ℝ ι × ℝ)) ≃L[ℝ] (ℝ × (EuclideanSpace ℝ ι × ℝ)) := by
  let E := EuclideanSpace ℝ ι
  let h₀ : E := b i₀
  let μ₀ : ℝ := lam₀ i₀
  let L₀ : E →L[ℝ] E := LinearMap.toContinuousLinearMap A₀.toEuclideanLin
  let L' : E →L[ℝ] E := LinearMap.toContinuousLinearMap A'.toEuclideanLin
  let R : E →L[ℝ] E := simpleReducedResolvent b lam₀ i₀
  let ν₀ : E →L[ℝ] ℝ := innerSL ℝ h₀
  let M : (E × ℝ) →L[ℝ] (E × ℝ) :=
    ((L₀ - μ₀ • (1 : E →L[ℝ] E)).comp (ContinuousLinearMap.fst ℝ E ℝ) -
      (ContinuousLinearMap.toSpanSingleton ℝ h₀).comp (ContinuousLinearMap.snd ℝ E ℝ)).prod
      (ν₀.comp (ContinuousLinearMap.fst ℝ E ℝ))
  let Minv : (E × ℝ) →L[ℝ] (E × ℝ) :=
    ((ContinuousLinearMap.toSpanSingleton ℝ h₀).comp (ContinuousLinearMap.snd ℝ E ℝ) +
      R.comp (ContinuousLinearMap.fst ℝ E ℝ)).prod
      ((-ν₀).comp (ContinuousLinearMap.fst ℝ E ℝ))
  have hsymm : A₀.toEuclideanLin.IsSymmetric := isSymmetric_toEuclideanLin_iff.mpr hA₀
  have hνh : ν₀ h₀ = 1 := by simp [ν₀, h₀, b.norm_eq_one i₀]
  have hνL : ν₀ (L₀ h₀) = μ₀ := by simp [ν₀, L₀, h₀, μ₀, hAb i₀, hνh]
  have hMMinv : ∀ w : E × ℝ, M (Minv w) = w := fun ⟨y, z⟩ ↦ by
    apply Prod.ext
    · change (L₀ - μ₀ • (1 : E →L[ℝ] E)) (z • h₀ + R y) - (-ν₀ y) • h₀ = y
      have hLh₀ : (L₀ - μ₀ • (1 : E →L[ℝ] E)) (z • h₀) = 0 := by
        simp [L₀, h₀, μ₀, map_smul, hAb i₀]
      rw [map_add, hLh₀, zero_add, simpleReducedResolvent_left_inv b lam₀ i₀ hAb hsimple y]
      simp [ν₀, h₀]
    · change ν₀ (z • h₀ + R y) = z
      rw [map_add, map_smul, hνh, smul_eq_mul, mul_one]
      have hRy : ν₀ (R y) = 0 := simpleReducedResolvent_inner_self b lam₀ i₀ y
      rw [hRy, add_zero]
  have hMinvM : ∀ v : E × ℝ, Minv (M v) = v := fun ⟨dh, dlam⟩ ↦ by
    apply Prod.ext
    · change ν₀ dh • h₀ + R ((L₀ - μ₀ • (1 : E →L[ℝ] E)) dh - dlam • h₀) = dh
      rw [map_sub, map_smul, simpleReducedResolvent_right_inv hA₀ b lam₀ i₀ hAb hsimple dh,
        simpleReducedResolvent_apply_basis_self b lam₀ i₀, smul_zero, sub_zero]
      simp [ν₀, h₀]
    · change -ν₀ ((L₀ - μ₀ • (1 : E →L[ℝ] E)) dh - dlam • h₀) = dlam
      have hνLdh : ν₀ ((L₀ - μ₀ • (1 : E →L[ℝ] E)) dh) = 0 := by
        change ⟪h₀, A₀.toEuclideanLin dh - μ₀ • dh⟫_ℝ = 0
        rw [inner_sub_right, ← hsymm h₀ dh, hAb i₀, inner_smul_left, inner_smul_right]
        simp [h₀, μ₀]
      rw [map_sub, hνLdh, zero_sub, map_smul, hνh, smul_eq_mul, mul_one, neg_neg]
  let c : E × ℝ := (L' h₀, 0)
  let D : (ℝ × (E × ℝ)) →L[ℝ] (ℝ × (E × ℝ)) :=
    (ContinuousLinearMap.fst ℝ ℝ (E × ℝ)).prod
      ((ContinuousLinearMap.toSpanSingleton ℝ c).comp (ContinuousLinearMap.fst ℝ ℝ (E × ℝ)) +
        M.comp (ContinuousLinearMap.snd ℝ ℝ (E × ℝ)))
  let Dinv : (ℝ × (E × ℝ)) →L[ℝ] (ℝ × (E × ℝ)) :=
    (ContinuousLinearMap.fst ℝ ℝ (E × ℝ)).prod
      (Minv.comp (ContinuousLinearMap.snd ℝ ℝ (E × ℝ) -
        (ContinuousLinearMap.toSpanSingleton ℝ c).comp (ContinuousLinearMap.fst ℝ ℝ (E × ℝ))))
  exact ContinuousLinearEquiv.equivOfInverse D Dinv
    (fun ⟨dt, v⟩ ↦ by
      apply Prod.ext
      · rfl
      · change Minv (dt • c + M v - dt • c) = v
        rw [add_sub_cancel_left, hMinvM])
    (fun ⟨dt, w⟩ ↦ by
      apply Prod.ext
      · rfl
      · change dt • c + M (Minv (w - dt • c)) = w
        rw [hMMinv, add_sub_cancel])

/-- **Smooth simple-eigenpair perturbation theorem (``, Hellmann–Feynman and
Rayleigh–Schrödinger derivatives)**: if `A : ℝ → Matrix ι ι ℝ` is `C^n` (`1 ≤ n` in
`WithTop ℕ∞`, including `C^∞` and real-analytic `C^ω`) at `0`, `A 0` is symmetric with
orthonormal eigenbasis `(b, lam₀)`, and `i₀` is a simple eigenvalue (`∀ k ≠ i₀, lam₀ k ≠ lam₀ i₀`),
then there exist `C^n` unit-eigenvector and eigenvalue branches `(w, lam)` near `0` satisfying
`w 0 = b i₀`, `lam 0 = lam₀ i₀`, `(A t) (w t) = lam t • w t`, `‖w t‖ = 1`, and exact first
derivatives `lam'(0)` and `w'(0)`. -/
theorem exists_contDiffAt_simpleEigenpair {n : WithTop ℕ∞} (hn : (1 : WithTop ℕ∞) ≤ n)
    {A : ℝ → Matrix ι ι ℝ} {A' : Matrix ι ι ℝ} (hA : ContDiffAt ℝ n A 0)
    (hA' : HasDerivAt A A' 0) (hA₀ : (A 0).IsHermitian)
    (b : OrthonormalBasis ι ℝ (EuclideanSpace ℝ ι)) (lam₀ : ι → ℝ) (i₀ : ι)
    (hAb : ∀ k, (A 0).toEuclideanLin (b k) = lam₀ k • b k)
    (hsimple : ∀ k ≠ i₀, lam₀ k ≠ lam₀ i₀) :
    ∃ (w : ℝ → EuclideanSpace ℝ ι) (lam : ℝ → ℝ),
      ContDiffAt ℝ n w 0 ∧
      ContDiffAt ℝ n lam 0 ∧
      w 0 = b i₀ ∧
      lam 0 = lam₀ i₀ ∧
      (∀ᶠ t in 𝓝 0, (A t).toEuclideanLin (w t) = lam t • w t ∧ ‖w t‖ = 1) ∧
      HasDerivAt lam ⟪b i₀, A'.toEuclideanLin (b i₀)⟫_ℝ 0 ∧
      HasDerivAt w
        (∑ k ∈ Finset.univ.erase i₀,
          (⟪b k, A'.toEuclideanLin (b i₀)⟫_ℝ / (lam₀ i₀ - lam₀ k)) • b k) 0 := by
  have hn0 : n ≠ 0 := by rintro rfl; simp at hn
  let E := EuclideanSpace ℝ ι
  let h₀ : E := b i₀
  let μ₀ : ℝ := lam₀ i₀
  let toCLM : Matrix ι ι ℝ →L[ℝ] (E →L[ℝ] E) :=
    (LinearMap.toContinuousLinearMap.toLinearMap.comp
      (Matrix.toEuclideanLin (𝕜 := ℝ) (m := ι) (n := ι)).toLinearMap).toContinuousLinearMap
  let L : ℝ → (E →L[ℝ] E) := fun t ↦ toCLM (A t)
  have hL_cd : ContDiffAt ℝ n L 0 :=
    ContDiffAt.comp (f := A) (g := toCLM) 0 toCLM.contDiff.contDiffAt hA
  have hL_deriv : HasDerivAt L (toCLM A') 0 := toCLM.hasFDerivAt.comp_hasDerivAt 0 hA'
  let Φ : ℝ × (E × ℝ) → ℝ × (E × ℝ) :=
    fun z ↦ (z.1, (L z.1 z.2.1 - z.2.2 • z.2.1, ⟪h₀, z.2.1⟫_ℝ - 1))
  let z₀ : ℝ × (E × ℝ) := (0, (h₀, μ₀))
  have hΦz₀ : Φ z₀ = (0, (0, 0)) := by
    simp [Φ, z₀, L, toCLM, hAb i₀, h₀, μ₀, b.norm_eq_one i₀]
  have hΦ_cd : ContDiffAt ℝ n Φ z₀ := by
    have h1 : ContDiffAt ℝ n (fun z : ℝ × (E × ℝ) ↦ z.1) z₀ := contDiffAt_fst
    have h2 : ContDiffAt ℝ n (fun z : ℝ × (E × ℝ) ↦ L z.1) z₀ :=
      ContDiffAt.comp (g := L) (f := Prod.fst) z₀ hL_cd contDiffAt_fst
    have h3 : ContDiffAt ℝ n (fun z : ℝ × (E × ℝ) ↦ z.2.1) z₀ :=
      contDiffAt_fst.comp z₀ contDiffAt_snd
    have h4 : ContDiffAt ℝ n (fun z : ℝ × (E × ℝ) ↦ z.2.2) z₀ :=
      contDiffAt_snd.comp z₀ contDiffAt_snd
    have h5 : ContDiffAt ℝ n (fun z : ℝ × (E × ℝ) ↦ L z.1 z.2.1 - z.2.2 • z.2.1) z₀ :=
      (h2.clm_apply h3).sub (h4.smul h3)
    have h6 : ContDiffAt ℝ n (fun z : ℝ × (E × ℝ) ↦ (innerSL ℝ h₀) z.2.1 - 1) z₀ :=
      ((innerSL ℝ h₀).contDiff.contDiffAt.comp z₀ h3).sub contDiffAt_const
    exact h1.prodMk (h5.prodMk h6)
  let DΦ := simpleEigenPerturbCLE (A₀ := A 0) (A' := A') hA₀ b lam₀ i₀ hAb hsimple
  have hΦ_fderiv : HasFDerivAt Φ (DΦ : (ℝ × (E × ℝ)) →L[ℝ] (ℝ × (E × ℝ))) z₀ := by
    have hf1 : HasFDerivAt (fun z : ℝ × (E × ℝ) ↦ z.1)
        (ContinuousLinearMap.fst ℝ ℝ (E × ℝ)) z₀ := hasFDerivAt_fst
    have hfL : HasFDerivAt (fun z : ℝ × (E × ℝ) ↦ L z.1) _ z₀ :=
      HasFDerivAt.comp (g := L) (f := Prod.fst) z₀ hL_deriv.hasFDerivAt hasFDerivAt_fst
    have hfh : HasFDerivAt (fun z : ℝ × (E × ℝ) ↦ z.2.1)
        ((ContinuousLinearMap.fst ℝ E ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (E × ℝ))) z₀ :=
      hasFDerivAt_fst.comp z₀ hasFDerivAt_snd
    have hflam : HasFDerivAt (fun z : ℝ × (E × ℝ) ↦ z.2.2)
        ((ContinuousLinearMap.snd ℝ E ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (E × ℝ))) z₀ :=
      hasFDerivAt_snd.comp z₀ hasFDerivAt_snd
    have hf6 : HasFDerivAt (fun z : ℝ × (E × ℝ) ↦ ⟪h₀, z.2.1⟫_ℝ - 1) _ z₀ :=
      ((innerSL ℝ h₀).hasFDerivAt.comp z₀ hfh).sub_const 1
    have hprod := hf1.prodMk (((hfL.clm_apply hfh).sub (hflam.smul hfh)).prodMk hf6)
    convert hprod using 1
    apply ContinuousLinearMap.ext
    rintro ⟨dt, dh, dlam⟩
    apply Prod.ext
    · rfl
    · apply Prod.ext
      · simp [DΦ, simpleEigenPerturbCLE, L, toCLM, z₀, h₀, μ₀]
        abel
      · simp [DΦ, simpleEigenPerturbCLE, h₀]
  let Ψ : ℝ × (E × ℝ) → ℝ × (E × ℝ) := hΦ_cd.localInverse hΦ_fderiv hn0
  have hΨ_cd : ContDiffAt ℝ n Ψ (0, (0, 0)) := by
    rw [← hΦz₀]
    exact hΦ_cd.to_localInverse hΦ_fderiv hn0
  have hΨ_zero : Ψ (0, (0, 0)) = z₀ := by
    rw [← hΦz₀]
    exact hΦ_cd.localInverse_apply_image hΦ_fderiv hn0
  have hΨ_rinv : ∀ᶠ z in 𝓝 (0, (0, 0)), Φ (Ψ z) = z := by
    rw [← hΦz₀]
    exact (hΦ_cd.hasStrictFDerivAt hΦ_fderiv hn0).eventually_right_inverse
  let ι_map : ℝ → ℝ × (E × ℝ) := fun t ↦ (t, (0, 0))
  have hι_cd : ContDiff ℝ n ι_map := contDiff_id.prodMk contDiff_const
  let u : ℝ → E := fun t ↦ (Ψ (ι_map t)).2.1
  let lam : ℝ → ℝ := fun t ↦ (Ψ (ι_map t)).2.2
  have hΨι_cd : ContDiffAt ℝ n (fun t ↦ Ψ (ι_map t)) 0 :=
    ContDiffAt.comp (0 : ℝ) hΨ_cd (hι_cd.contDiffAt (x := (0 : ℝ)))
  have hu_cd : ContDiffAt ℝ n u 0 := (contDiffAt_fst.comp _ contDiffAt_snd).comp 0 hΨι_cd
  have hlam_cd : ContDiffAt ℝ n lam 0 := (contDiffAt_snd.comp _ contDiffAt_snd).comp 0 hΨι_cd
  have hu0 : u 0 = h₀ := by simp [u, ι_map, hΨ_zero, z₀]
  have hlam0 : lam 0 = μ₀ := by simp [lam, ι_map, hΨ_zero, z₀]
  have hι_tendsto : Tendsto ι_map (𝓝 0) (𝓝 (0, (0, 0))) :=
    hι_cd.continuous.continuousAt.tendsto
  have h_ev_eq : ∀ᶠ t in 𝓝 0,
      (A t).toEuclideanLin (u t) = lam t • u t ∧ ⟪h₀, u t⟫_ℝ = 1 := by
    filter_upwards [hι_tendsto.eventually hΨ_rinv] with t ht
    have h1 : (Ψ (ι_map t)).1 = t := congr_arg Prod.fst ht
    have h2 : L (Ψ (ι_map t)).1 (u t) - lam t • u t = 0 := congr_arg (fun w ↦ w.2.1) ht
    have h3 : ⟪h₀, u t⟫_ℝ - 1 = 0 := congr_arg (fun w ↦ w.2.2) ht
    rw [h1] at h2
    exact ⟨sub_eq_zero.mp h2, sub_eq_zero.mp h3⟩
  have h_ev_ne : ∀ᶠ t in 𝓝 0, u t ≠ 0 := by
    filter_upwards [h_ev_eq] with t ht h0
    rw [h0, inner_zero_right] at ht
    exact zero_ne_one ht.2
  have hu_diff : DifferentiableAt ℝ u 0 := hu_cd.differentiableAt hn0
  have hlam_diff : DifferentiableAt ℝ lam 0 := hlam_cd.differentiableAt hn0
  have hnorm_u_cd : ContDiffAt ℝ n (fun t ↦ ‖u t‖) 0 := by
    have hne : u 0 ≠ 0 := by rw [hu0]; exact b.orthonormal.ne_zero i₀
    exact hu_cd.norm ℝ hne
  let w : ℝ → E := fun t ↦ ‖u t‖⁻¹ • u t
  have hw_cd : ContDiffAt ℝ n w 0 := by
    have hinv : ContDiffAt ℝ n (fun t ↦ ‖u t‖⁻¹) 0 :=
      (contDiffAt_inv ℝ (by rw [hu0, b.norm_eq_one i₀]; exact one_ne_zero)).comp 0 hnorm_u_cd
    exact hinv.smul hu_cd
  have hw0 : w 0 = b i₀ := by
    have hn1 : ‖u 0‖ = 1 := by rw [hu0]; exact b.norm_eq_one i₀
    change ‖u 0‖⁻¹ • u 0 = b i₀
    rw [hn1, inv_one, one_smul, hu0]
  have hw_ev : ∀ᶠ t in 𝓝 0, (A t).toEuclideanLin (w t) = lam t • w t ∧ ‖w t‖ = 1 := by
    filter_upwards [h_ev_eq, h_ev_ne] with t ⟨heig, _⟩ hne
    refine ⟨?_, ?_⟩
    · change (A t).toEuclideanLin (‖u t‖⁻¹ • u t) = lam t • (‖u t‖⁻¹ • u t)
      rw [map_smul, heig, smul_comm]
    · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne)]
  have h_ev_inner0 : (fun t ↦ ⟪h₀, u t⟫_ℝ) =ᶠ[𝓝 0] fun _ ↦ (1 : ℝ) :=
    h_ev_eq.mono fun t ht ↦ ht.2
  have hu'_inner0 : ⟪h₀, deriv u 0⟫_ℝ = 0 := by
    have hc : HasDerivAt (fun t ↦ ⟪h₀, u t⟫_ℝ) ⟪h₀, deriv u 0⟫_ℝ 0 :=
      (innerSL ℝ h₀).hasFDerivAt.comp_hasDerivAt 0 hu_diff.hasDerivAt
    have hd1 : HasDerivAt (fun _ : ℝ ↦ (1 : ℝ)) 0 0 := hasDerivAt_const 0 1
    rw [← (hc.congr_of_eventuallyEq h_ev_inner0.symm).deriv, hd1.deriv]
  have heig_deriv :
      A'.toEuclideanLin h₀ + (A 0).toEuclideanLin (deriv u 0) =
        μ₀ • deriv u 0 + deriv lam 0 • h₀ := by
    have hL_eval : HasDerivAt (fun t ↦ L t (u t))
        ((toCLM A') h₀ + L 0 (deriv u 0)) 0 := by
      simpa [hu0] using hL_deriv.clm_apply hu_diff.hasDerivAt
    have hR_eval := hlam_diff.hasDerivAt.smul hu_diff.hasDerivAt
    rw [hu0, hlam0] at hR_eval
    have hev : (lam • u) =ᶠ[𝓝 0] fun t ↦ L t (u t) :=
      h_ev_eq.mono fun t ht ↦ ht.1.symm
    exact (hL_eval.congr_of_eventuallyEq hev).unique hR_eval
  have hsymm : (A 0).toEuclideanLin.IsSymmetric := isSymmetric_toEuclideanLin_iff.mpr hA₀
  have hh0_self : ⟪h₀, h₀⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, b.norm_eq_one i₀, one_pow]
  have hlam'_eq : deriv lam 0 = ⟪h₀, A'.toEuclideanLin h₀⟫_ℝ := by
    have h1 := congrArg (fun x ↦ ⟪h₀, x⟫_ℝ) heig_deriv
    rw [inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
      ← hsymm h₀ (deriv u 0), show h₀ = b i₀ from rfl, hAb i₀, real_inner_smul_left,
      hu'_inner0, hh0_self] at h1
    linarith
  have hu'_eq : deriv u 0 =
      ∑ k ∈ Finset.univ.erase i₀, (⟪b k, A'.toEuclideanLin h₀⟫_ℝ / (μ₀ - lam₀ k)) • b k := by
    have hinner_k : ∀ k ∈ Finset.univ.erase i₀,
        ⟪b k, deriv u 0⟫_ℝ = ⟪b k, A'.toEuclideanLin h₀⟫_ℝ / (μ₀ - lam₀ k) := fun k hk ↦ by
      have hki : k ≠ i₀ := (Finset.mem_erase.1 hk).1
      have h1 := congrArg (fun x ↦ ⟪b k, x⟫_ℝ) heig_deriv
      rw [inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
        ← hsymm (b k) (deriv u 0), hAb k, real_inner_smul_left,
        show h₀ = b i₀ from rfl, b.inner_eq_zero hki] at h1
      have hne : μ₀ - lam₀ k ≠ 0 := sub_ne_zero.mpr (Ne.symm (hsimple k hki))
      exact eq_div_of_mul_eq hne (by linarith)
    have hrep := (b.sum_repr' (deriv u 0)).symm
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
      show ⟪b i₀, deriv u 0⟫_ℝ = 0 from hu'_inner0, zero_smul, zero_add] at hrep
    rw [hrep]
    exact Finset.sum_congr rfl fun k hk ↦ by rw [hinner_k k hk]
  have hw_hasDeriv : HasDerivAt w (deriv u 0) 0 := by
    have hsq_deriv : HasDerivAt (fun t ↦ ⟪u t, u t⟫_ℝ) 0 0 := by
      have h := hu_diff.hasDerivAt.inner ℝ hu_diff.hasDerivAt
      simpa [hu0, h₀, hu'_inner0, real_inner_comm] using h
    have hsqrt_deriv : HasDerivAt (fun t ↦ Real.sqrt ⟪u t, u t⟫_ℝ) 0 0 := by
      have hpos : ⟪u 0, u 0⟫_ℝ ≠ 0 := by rw [hu0, hh0_self]; exact one_ne_zero
      simpa using hsq_deriv.sqrt hpos
    have hnorm_deriv : HasDerivAt (fun t ↦ ‖u t‖) 0 0 := by
      refine hsqrt_deriv.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)
      change ‖u t‖ = Real.sqrt ⟪u t, u t⟫_ℝ
      rw [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
    have hne : ‖u 0‖ ≠ 0 := by rw [hu0, b.norm_eq_one i₀]; exact one_ne_zero
    have hinv_deriv := hnorm_deriv.inv hne
    rw [neg_zero, zero_div] at hinv_deriv
    have hsm := hinv_deriv.smul hu_diff.hasDerivAt
    have hn1 : ‖u 0‖ = 1 := by rw [hu0]; exact b.norm_eq_one i₀
    change HasDerivAt w (‖u 0‖⁻¹ • deriv u 0 + (0 : ℝ) • u 0) 0 at hsm
    rw [hn1, inv_one, one_smul, zero_smul, add_zero] at hsm
    exact hsm
  refine ⟨w, lam, hw_cd, hlam_cd, hw0, hlam0, hw_ev, ?_, ?_⟩
  · simpa [hlam'_eq] using hlam_diff.hasDerivAt
  · simpa [hu'_eq, h₀, μ₀] using hw_hasDeriv

private lemma single_one_inner_toEuclideanLin (d : ι) (u v : EuclideanSpace ℝ ι) :
    ⟪u, (Matrix.single d d (1 : ℝ)).toEuclideanLin v⟫_ℝ = u d * v d := by
  rw [PiLp.inner_apply]
  trans ∑ i : ι, (if i = d then v d else 0) * u i
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hid : i = d
    · subst hid
      simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.single, RCLike.inner_apply,
        conj_trivial]
    · simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.single, hid, Ne.symm hid,
        RCLike.inner_apply, conj_trivial]
  · simp [mul_comm]

/-- Coordinate derivative helper: if `HasDerivAt f f' t₀` and `f t₀ ≠ 0`, then
`HasDerivAt (fun t ↦ |f t|) (Real.sign (f t₀) * f') t₀`. -/
theorem hasDerivAt_abs_of_ne_zero {f : ℝ → ℝ} {f' t₀ : ℝ}
    (hf : HasDerivAt f f' t₀) (hne : f t₀ ≠ 0) :
    HasDerivAt (fun t ↦ |f t|) (Real.sign (f t₀) * f') t₀ := by
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · rw [Real.sign_of_neg hneg, neg_one_mul]
    have hev : (fun t ↦ |f t|) =ᶠ[𝓝 t₀] fun t ↦ -f t :=
      (hf.continuousAt.eventually (Iio_mem_nhds hneg)).mono fun t ht ↦ abs_of_neg ht
    exact hf.neg.congr_of_eventuallyEq hev
  · rw [Real.sign_of_pos hpos, one_mul]
    have hev : (fun t ↦ |f t|) =ᶠ[𝓝 t₀] f :=
      (hf.continuousAt.eventually (Ioi_mem_nhds hpos)).mono fun t ht ↦ abs_of_pos ht
    exact hf.congr_of_eventuallyEq hev

/-- **Exact first-order formulas for diagonal variance perturbation (`diagEntryPerturb A d`)**:
along the smooth simple eigenpair `(w, lam)` at `t = 0`:
1. `lam'(0) = (b i₀ d) ^ 2 ∈ [0, 1]` (`eq:lambdachange` weight $p_{\delta d}$);
2. `(w t i)'(0) = b i₀ d * ∑ k ≠ i₀, b k d * b k i / (lam₀ i₀ - lam₀ k)`;
3. `((w t d) ^ 2)'(0) = 2 * b i₀ d ^ 2 * ∑ k ≠ i₀, b k d ^ 2 / (lam₀ i₀ - lam₀ k)`. -/
theorem hasDerivAt_simpleEigenpair_diagEntryPerturb
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (b : OrthonormalBasis ι ℝ (EuclideanSpace ℝ ι)) (lam₀ : ι → ℝ) (i₀ d : ι)
    (hAb : ∀ k, A.toEuclideanLin (b k) = lam₀ k • b k)
    (hsimple : ∀ k ≠ i₀, lam₀ k ≠ lam₀ i₀) :
    ∃ (w : ℝ → EuclideanSpace ℝ ι) (lam : ℝ → ℝ),
      ContDiffAt ℝ ω w 0 ∧
      ContDiffAt ℝ ω lam 0 ∧
      w 0 = b i₀ ∧
      lam 0 = lam₀ i₀ ∧
      (∀ᶠ t in 𝓝 0, (diagEntryPerturb A d t).toEuclideanLin (w t) = lam t • w t ∧ ‖w t‖ = 1) ∧
      HasDerivAt lam ((b i₀ d) ^ 2) 0 ∧
      (∀ i, HasDerivAt (fun t ↦ w t i)
        (b i₀ d * ∑ k ∈ Finset.univ.erase i₀, b k d * b k i / (lam₀ i₀ - lam₀ k)) 0) ∧
      HasDerivAt (fun t ↦ (w t d) ^ 2)
        (2 * (b i₀ d) ^ 2 * ∑ k ∈ Finset.univ.erase i₀, (b k d) ^ 2 / (lam₀ i₀ - lam₀ k)) 0 := by
  have hA₀ : (diagEntryPerturb A d 0).IsHermitian := by simpa using hA
  have hAb₀ : ∀ k, (diagEntryPerturb A d 0).toEuclideanLin (b k) = lam₀ k • b k := by
    simpa using hAb
  obtain ⟨w, lam, hw_cd, hlam_cd, hw0, hlam0, hw_ev, hlam_deriv, hw_deriv⟩ :=
    exists_contDiffAt_simpleEigenpair (n := ω) (by decide)
      (contDiff_diagEntryPerturb A d).contDiffAt
      (hasDerivAt_diagEntryPerturb A d 0) hA₀ b lam₀ i₀ hAb₀ hsimple
  rw [single_one_inner_toEuclideanLin] at hlam_deriv
  have hw'_coord : ∀ i, HasDerivAt (fun t ↦ w t i)
      (b i₀ d * ∑ k ∈ Finset.univ.erase i₀, b k d * b k i / (lam₀ i₀ - lam₀ k)) 0 := by
    intro i
    let proj_i : EuclideanSpace ℝ ι →L[ℝ] ℝ := EuclideanSpace.proj i
    have hp := (proj_i.hasFDerivAt (x := w 0)).comp_hasDerivAt 0 hw_deriv
    change HasDerivAt (fun t ↦ w t i) (proj_i _) 0 at hp
    simp only [proj_i, map_sum, map_smul, EuclideanSpace.coe_proj, smul_eq_mul,
      single_one_inner_toEuclideanLin] at hp
    convert hp using 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  have hw_sq_deriv : HasDerivAt (fun t ↦ (w t d) ^ 2)
      (2 * (b i₀ d) ^ 2 * ∑ k ∈ Finset.univ.erase i₀, (b k d) ^ 2 / (lam₀ i₀ - lam₀ k)) 0 := by
    have hp : HasDerivAt (fun t ↦ w t d * w t d)
        ((b i₀ d * ∑ k ∈ Finset.univ.erase i₀, b k d * b k d / (lam₀ i₀ - lam₀ k)) * w 0 d +
          w 0 d * (b i₀ d * ∑ k ∈ Finset.univ.erase i₀, b k d * b k d / (lam₀ i₀ - lam₀ k))) 0 :=
      (hw'_coord d).mul (hw'_coord d)
    rw [hw0] at hp
    have hmul : (fun t ↦ (w t d) ^ 2) = fun t ↦ w t d * w t d := funext fun t ↦ sq (w t d)
    rw [← hmul] at hp
    convert hp using 1
    simp only [sq]
    ring
  refine ⟨w, lam, hw_cd, hlam_cd, hw0, hlam0, hw_ev, ?_, hw'_coord, hw_sq_deriv⟩
  simpa [sq] using hlam_deriv

/-- If an eigenvector `v` of `A` has zero `d`-th coordinate (`v d = 0`), then `v` remains an
exact constant eigenvector of `diagEntryPerturb A d t` with the same eigenvalue `μ` for all `t`
(``, Case II). -/
theorem diagEntryPerturb_mulVec_eq_of_coord_zero {A : Matrix ι ι ℝ} {d : ι} {v : ι → ℝ} {μ : ℝ}
    (hAv : A *ᵥ v = μ • v) (hvd : v d = 0) (t : ℝ) :
    diagEntryPerturb A d t *ᵥ v = μ • v := by
  have hsingle : Matrix.single d d (1 : ℝ) *ᵥ v = 0 := by
    ext i
    by_cases hid : i = d
    · subst hid; simp [Matrix.mulVec, dotProduct, Matrix.single, hvd]
    · simp [Matrix.mulVec, dotProduct, Matrix.single, Ne.symm hid]
  rw [diagEntryPerturb_def, Matrix.add_mulVec, Matrix.smul_mulVec, hsingle, smul_zero, add_zero,
    hAv]

/-- **Case II vanishing derivative remark (``, L256–265)**: whenever the eigenvalue
derivative $p_{\delta d} = \lambda_\delta'(0)$ vanishes for `diagEntryPerturb`, the loading
`b i₀ d` must vanish as well, forcing `deriv w 0 = 0` and `(w t i)'(0) = 0` for every coordinate
`i` (refuting the paper's Case II derivative formula `|v_\delta^{(d)}| / |λ_\delta| > 0`). -/
theorem caseTwo_zero_deriv_of_vanishing_eigenSlope
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (b : OrthonormalBasis ι ℝ (EuclideanSpace ℝ ι)) (lam₀ : ι → ℝ) (i₀ d : ι)
    (hAb : ∀ k, A.toEuclideanLin (b k) = lam₀ k • b k)
    (hsimple : ∀ k ≠ i₀, lam₀ k ≠ lam₀ i₀)
    {w : ℝ → EuclideanSpace ℝ ι} {lam : ℝ → ℝ}
    (hw0 : w 0 = b i₀)
    (h_ev : ∀ᶠ t in 𝓝 0,
      (diagEntryPerturb A d t).toEuclideanLin (w t) = lam t • w t ∧ ‖w t‖ = 1)
    (hw_diff : DifferentiableAt ℝ w 0) (hlam_diff : DifferentiableAt ℝ lam 0)
    (hp0 : deriv lam 0 = 0) :
    b i₀ d = 0 ∧ deriv w 0 = 0 ∧ ∀ i, deriv (fun t ↦ w t i) 0 = 0 := by
  have h0_ev : (diagEntryPerturb A d 0).toEuclideanLin (w 0) = lam 0 • w 0 :=
    (h_ev.self_of_nhds).1
  rw [diagEntryPerturb_zero, hw0, hAb i₀] at h0_ev
  have hlam0 : lam 0 = lam₀ i₀ := smul_left_injective ℝ (b.orthonormal.ne_zero i₀) h0_ev.symm
  let toCLM : Matrix ι ι ℝ →L[ℝ] (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) :=
    (LinearMap.toContinuousLinearMap.toLinearMap.comp
      (Matrix.toEuclideanLin (𝕜 := ℝ) (m := ι) (n := ι)).toLinearMap).toContinuousLinearMap
  have hT := toCLM.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_diagEntryPerturb A d 0)
  have hlhs := hT.clm_apply hw_diff.hasDerivAt
  have hrhs := hlam_diff.hasDerivAt.smul hw_diff.hasDerivAt
  have hev_eq : (lam • w) =ᶠ[𝓝 0] fun t ↦ toCLM (diagEntryPerturb A d t) (w t) :=
    h_ev.mono fun t ht ↦ ht.1.symm
  have heig_deriv_raw := (hlhs.congr_of_eventuallyEq hev_eq).unique hrhs
  have heig_deriv : (Matrix.single d d (1 : ℝ)).toEuclideanLin (b i₀) +
      A.toEuclideanLin (deriv w 0) = lam₀ i₀ • deriv w 0 := by
    have hraw : (Matrix.single d d (1 : ℝ)).toEuclideanLin (w 0) +
        (diagEntryPerturb A d 0).toEuclideanLin (deriv w 0) =
        lam 0 • deriv w 0 + deriv lam 0 • w 0 := heig_deriv_raw
    rw [diagEntryPerturb_zero, hw0, hp0, hlam0, zero_smul, add_zero] at hraw
    exact hraw
  have hsymm : A.toEuclideanLin.IsSymmetric := isSymmetric_toEuclideanLin_iff.mpr hA
  have hbd0 : b i₀ d = 0 := by
    have h1 := congrArg (fun x ↦ ⟪b i₀, x⟫_ℝ) heig_deriv
    rw [inner_add_right, single_one_inner_toEuclideanLin, inner_smul_right,
      ← hsymm (b i₀) (deriv w 0), hAb i₀, real_inner_smul_left] at h1
    have hsq0 : (b i₀ d) ^ 2 = 0 := by nlinarith
    exact sq_eq_zero_iff.mp hsq0
  have horth_self : ⟪b i₀, deriv w 0⟫_ℝ = 0 := by
    have hinner_ev : (fun t ↦ ⟪w t, w t⟫_ℝ) =ᶠ[𝓝 0] fun _ ↦ (1 : ℝ) := by
      filter_upwards [h_ev] with t ht
      rw [real_inner_self_eq_norm_sq, ht.2, one_pow]
    have hinner_d : HasDerivAt (fun t ↦ ⟪w t, w t⟫_ℝ)
        (⟪b i₀, deriv w 0⟫_ℝ + ⟪deriv w 0, b i₀⟫_ℝ) 0 := by
      simpa [hw0] using hw_diff.hasDerivAt.inner ℝ hw_diff.hasDerivAt
    have h0 : ⟪b i₀, deriv w 0⟫_ℝ + ⟪deriv w 0, b i₀⟫_ℝ = 0 :=
      (hinner_d.congr_of_eventuallyEq hinner_ev.symm).unique (hasDerivAt_const 0 1)
    have hcomm : ⟪deriv w 0, b i₀⟫_ℝ = ⟪b i₀, deriv w 0⟫_ℝ := real_inner_comm (b i₀) (deriv w 0)
    linarith
  have horth_all : ∀ k, ⟪b k, deriv w 0⟫_ℝ = 0 := by
    intro k
    by_cases hki : k = i₀
    · subst hki; exact horth_self
    · have h1 := congrArg (fun x ↦ ⟪b k, x⟫_ℝ) heig_deriv
      rw [inner_add_right, single_one_inner_toEuclideanLin, hbd0, mul_zero, zero_add,
        inner_smul_right, ← hsymm (b k) (deriv w 0), hAb k, real_inner_smul_left] at h1
      have hne : lam₀ k - lam₀ i₀ ≠ 0 := sub_ne_zero.mpr (hsimple k hki)
      have hmul : (lam₀ k - lam₀ i₀) * ⟪b k, deriv w 0⟫_ℝ = 0 := by linarith
      exact (mul_eq_zero.mp hmul).resolve_left hne
  have hw'_zero : deriv w 0 = 0 := by
    rw [← b.sum_repr' (deriv w 0)]
    simp [horth_all]
  have hcoord_zero : ∀ i, deriv (fun t ↦ w t i) 0 = 0 := by
    intro i
    let proj_i : EuclideanSpace ℝ ι →L[ℝ] ℝ := EuclideanSpace.proj i
    have hp := (proj_i.hasFDerivAt (x := w 0)).comp_hasDerivAt 0 hw_diff.hasDerivAt
    have hp' : HasDerivAt (fun t ↦ w t i) (proj_i (deriv w 0)) 0 := hp
    rw [hw'_zero, map_zero] at hp'
    exact hp'.deriv
  exact ⟨hbd0, hw'_zero, hcoord_zero⟩

end DecidablePerturb

end SimpleEigenPerturb

/-! ### 3. Repaired Dominant-Eigenpair Derivative Theorems -/

section DominantEigenpairDerivs

private lemma hasDerivAt_sq_eq_two_abs_mul {f : ℝ → ℝ} {f' t₀ : ℝ}
    (hf : HasDerivAt f f' t₀) (hne : f t₀ ≠ 0) :
    HasDerivAt (fun t ↦ (f t) ^ 2) (2 * |f t₀| * (Real.sign (f t₀) * f')) t₀ := by
  have hp : HasDerivAt (fun t ↦ f t * f t) (f' * f t₀ + f t₀ * f') t₀ := hf.mul hf
  have hsq : (fun t ↦ (f t) ^ 2) = fun t ↦ f t * f t := funext fun t ↦ sq (f t)
  rw [← hsq] at hp
  convert hp using 1
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · rw [abs_of_neg hneg, Real.sign_of_neg hneg]
    ring
  · rw [abs_of_pos hpos, Real.sign_of_pos hpos]
    ring

private lemma dominant_rayleigh_sum_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : OrthonormalBasis ι ℝ (EuclideanSpace ℝ ι)) (lam₀ : ι → ℝ) (i₀ d : ι)
    (hdom : ∀ k ≠ i₀, lam₀ k < lam₀ i₀) (hb_lt : |b i₀ d| < 1) :
    0 < ∑ k ∈ Finset.univ.erase i₀, (b k d) ^ 2 / (lam₀ i₀ - lam₀ k) := by
  have hsum1 := (sum_eigenSlope_weights_eq_one b d).2
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)] at hsum1
  have hbd_sq_lt : (b i₀ d) ^ 2 < 1 := by
    have h1 : |b i₀ d| ^ 2 < 1 ^ 2 :=
      sq_lt_sq.mpr (by simpa [abs_abs] using hb_lt)
    simpa [sq_abs] using h1
  have hrest_pos : 0 < ∑ k ∈ Finset.univ.erase i₀, (b k d) ^ 2 := by linarith
  have hex : ∃ k ∈ Finset.univ.erase i₀, 0 < (b k d) ^ 2 := by
    by_contra! hle
    have hz : ∑ k ∈ Finset.univ.erase i₀, (b k d) ^ 2 = 0 :=
      Finset.sum_eq_zero fun k hk ↦ le_antisymm (hle k hk) (sq_nonneg _)
    linarith
  rcases hex with ⟨k₁, hk₁, hbk₁⟩
  have hterm_pos : 0 < (b k₁ d) ^ 2 / (lam₀ i₀ - lam₀ k₁) :=
    div_pos hbk₁ (sub_pos.mpr (hdom k₁ (Finset.mem_erase.1 hk₁).1))
  have hle : (b k₁ d) ^ 2 / (lam₀ i₀ - lam₀ k₁) ≤
      ∑ k ∈ Finset.univ.erase i₀, (b k d) ^ 2 / (lam₀ i₀ - lam₀ k) :=
    Finset.single_le_sum (f := fun k ↦ (b k d) ^ 2 / (lam₀ i₀ - lam₀ k))
      (fun k hk ↦ div_nonneg (sq_nonneg _) (sub_pos.mpr (hdom k (Finset.mem_erase.1 hk).1)).le)
      hk₁
  exact lt_of_lt_of_le hterm_pos hle

/-- **Repaired dominant-eigenpair derivative theorem (``,
``)**: for a symmetric matrix `A` with orthonormal eigenbasis `(b, lam₀)`,
strictly dominant simple eigenvalue `lam₀ i₀` (`∀ k ≠ i₀, lam₀ k < lam₀ i₀`), and target
coordinate loading `0 < |b i₀ d| < 1`, there exist real-analytic (`ContDiffAt ℝ ω`) unit-eigenpair
branches `(w, lam)` at `0` such that:
1. `0 < deriv (fun t ↦ (w t d) ^ 2) 0`;
2. `0 < deriv (fun t ↦ |w t d|) 0` (and `0 < deriv (fun t ↦ w t d) 0` when `0 < b i₀ d`);
3. `deriv (fun t ↦ ∑ i ∈ Finset.univ.erase d, (w t i) ^ 2) 0 < 0` (the aggregate off-target
   squared loading sum strictly decreases);
4. `∃ i ≠ d, b i₀ i ≠ 0 ∧ deriv (fun t ↦ |w t i|) 0 < 0`. -/
theorem dominantEigenpair_target_deriv_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (b : OrthonormalBasis ι ℝ (EuclideanSpace ℝ ι)) (lam₀ : ι → ℝ) (i₀ d : ι)
    (hAb : ∀ k, A.toEuclideanLin (b k) = lam₀ k • b k)
    (hdom : ∀ k ≠ i₀, lam₀ k < lam₀ i₀)
    (hb_pos : 0 < |b i₀ d|) (hb_lt : |b i₀ d| < 1) :
    ∃ (w : ℝ → EuclideanSpace ℝ ι) (lam : ℝ → ℝ),
      ContDiffAt ℝ ω w 0 ∧
      ContDiffAt ℝ ω lam 0 ∧
      w 0 = b i₀ ∧
      lam 0 = lam₀ i₀ ∧
      (∀ᶠ t in 𝓝 0, (diagEntryPerturb A d t).toEuclideanLin (w t) = lam t • w t ∧ ‖w t‖ = 1) ∧
      0 < deriv (fun t ↦ (w t d) ^ 2) 0 ∧
      0 < deriv (fun t ↦ |w t d|) 0 ∧
      (0 < b i₀ d → 0 < deriv (fun t ↦ w t d) 0) ∧
      deriv (fun t ↦ ∑ i ∈ Finset.univ.erase d, (w t i) ^ 2) 0 < 0 ∧
      ∃ i ≠ d, b i₀ i ≠ 0 ∧ deriv (fun t ↦ |w t i|) 0 < 0 := by
  have hsimple : ∀ k ≠ i₀, lam₀ k ≠ lam₀ i₀ := fun k hk ↦ (hdom k hk).ne
  obtain ⟨w, lam, hw_cd, hlam_cd, hw0, hlam0, hw_ev, _, hw_coord, hw_sq⟩ :=
    hasDerivAt_simpleEigenpair_diagEntryPerturb hA b lam₀ i₀ d hAb hsimple
  have hbd_ne : b i₀ d ≠ 0 := abs_pos.mp hb_pos
  have hS_pos : 0 < ∑ k ∈ Finset.univ.erase i₀, (b k d) ^ 2 / (lam₀ i₀ - lam₀ k) :=
    dominant_rayleigh_sum_pos b lam₀ i₀ d hdom hb_lt
  have hsq_pos : 0 < deriv (fun t ↦ (w t d) ^ 2) 0 := by
    rw [hw_sq.deriv]
    exact mul_pos (mul_pos two_pos (sq_pos_of_ne_zero hbd_ne)) hS_pos
  have hw0d_ne : w 0 d ≠ 0 := by rw [hw0]; exact hbd_ne
  have habs_deriv := hasDerivAt_abs_of_ne_zero (hw_coord d).differentiableAt.hasDerivAt hw0d_ne
  have habs_sq := hasDerivAt_sq_eq_two_abs_mul (hw_coord d).differentiableAt.hasDerivAt hw0d_ne
  have habs_pos : 0 < deriv (fun t ↦ |w t d|) 0 := by
    have heq : 2 * |w 0 d| * deriv (fun t ↦ |w t d|) 0 = deriv (fun t ↦ (w t d) ^ 2) 0 := by
      rw [habs_deriv.deriv]
      exact habs_sq.deriv.symm
    have h2abs : 0 < 2 * |w 0 d| := mul_pos two_pos (abs_pos.mpr hw0d_ne)
    nlinarith
  have hpos_coord : 0 < b i₀ d → 0 < deriv (fun t ↦ w t d) 0 := fun hpos ↦ by
    rw [(hw_coord d).deriv]
    have hrew : (∑ k ∈ Finset.univ.erase i₀, b k d * b k d / (lam₀ i₀ - lam₀ k)) =
        ∑ k ∈ Finset.univ.erase i₀, (b k d) ^ 2 / (lam₀ i₀ - lam₀ k) :=
      Finset.sum_congr rfl fun k _ ↦ by rw [sq]
    rw [hrew]
    exact mul_pos hpos hS_pos
  have hev_off : (fun t ↦ ∑ i ∈ Finset.univ.erase d, (w t i) ^ 2) =ᶠ[𝓝 0]
      fun t ↦ 1 - (w t d) ^ 2 := by
    filter_upwards [hw_ev] with t ht
    have hn : ∑ i : ι, (w t i) ^ 2 = 1 := by
      have h1 : ‖w t‖ ^ 2 = 1 := by rw [ht.2, one_pow]
      rw [EuclideanSpace.norm_sq_eq] at h1
      simpa [Real.norm_eq_abs, sq_abs] using h1
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ d)] at hn
    linarith
  have hoff_deriv : HasDerivAt (fun t ↦ ∑ i ∈ Finset.univ.erase d, (w t i) ^ 2)
      (-deriv (fun t ↦ (w t d) ^ 2) 0) 0 := by
    have h1 : HasDerivAt (fun t ↦ 1 - (w t d) ^ 2)
        (0 - deriv (fun t ↦ (w t d) ^ 2) 0) 0 :=
      (hasDerivAt_const 0 1).sub hw_sq.differentiableAt.hasDerivAt
    rw [zero_sub] at h1
    exact h1.congr_of_eventuallyEq hev_off
  have hoff_neg : deriv (fun t ↦ ∑ i ∈ Finset.univ.erase d, (w t i) ^ 2) 0 < 0 := by
    rw [hoff_deriv.deriv]
    linarith
  have hterm_sq : ∀ i : ι, HasDerivAt (fun t ↦ (w t i) ^ 2)
      (2 * b i₀ i * deriv (fun t ↦ w t i) 0) 0 := fun i ↦ by
    have hc := (hw_coord i).differentiableAt.hasDerivAt
    have hp : HasDerivAt (fun t ↦ w t i * w t i)
        (deriv (fun t ↦ w t i) 0 * w 0 i + w 0 i * deriv (fun t ↦ w t i) 0) 0 := hc.mul hc
    rw [hw0] at hp
    have hsq : (fun t ↦ (w t i) ^ 2) = fun t ↦ w t i * w t i := funext fun t ↦ sq (w t i)
    rw [← hsq] at hp
    convert hp using 1
    ring
  have hsum_deriv : HasDerivAt (fun t ↦ ∑ i ∈ Finset.univ.erase d, (w t i) ^ 2)
      (∑ i ∈ Finset.univ.erase d, 2 * b i₀ i * deriv (fun t ↦ w t i) 0) 0 := by
    have hs := HasDerivAt.sum (u := Finset.univ.erase d)
      (A := fun i t ↦ (w t i) ^ 2) (A' := fun i ↦ 2 * b i₀ i * deriv (fun t ↦ w t i) 0)
      fun i _ ↦ hterm_sq i
    have hfn : (∑ i ∈ Finset.univ.erase d, fun t ↦ (w t i) ^ 2) =
        fun t ↦ ∑ i ∈ Finset.univ.erase d, (w t i) ^ 2 := by
      ext t; simp
    rwa [hfn] at hs
  have hsum_neg : ∑ i ∈ Finset.univ.erase d, 2 * b i₀ i * deriv (fun t ↦ w t i) 0 < 0 := by
    rw [← hsum_deriv.deriv]; exact hoff_neg
  have hex_i : ∃ i ∈ Finset.univ.erase d, 2 * b i₀ i * deriv (fun t ↦ w t i) 0 < 0 := by
    by_contra! hge
    linarith [Finset.sum_nonneg hge]
  rcases hex_i with ⟨i, hi_mem, hi_neg⟩
  have hid : i ≠ d := (Finset.mem_erase.1 hi_mem).1
  have hbi_ne : b i₀ i ≠ 0 := fun h0 ↦ by rw [h0, mul_zero, zero_mul] at hi_neg; linarith
  have hw0i_ne : w 0 i ≠ 0 := by rw [hw0]; exact hbi_ne
  have hi_abs := hasDerivAt_abs_of_ne_zero (hw_coord i).differentiableAt.hasDerivAt hw0i_ne
  have hi_abs_neg : deriv (fun t ↦ |w t i|) 0 < 0 := by
    rw [hi_abs.deriv, hw0]
    rcases lt_or_gt_of_ne hbi_ne with hneg | hpos
    · rw [Real.sign_of_neg hneg]; nlinarith
    · rw [Real.sign_of_pos hpos]; nlinarith
  exact ⟨w, lam, hw_cd, hlam_cd, hw0, hlam0, hw_ev, hsq_pos, habs_pos, hpos_coord, hoff_neg,
    ⟨i, hid, hbi_ne, hi_abs_neg⟩⟩

/-- **Repaired aggregate row-sum derivative theorem (``)**: if all
eigenvalues in `lam₀` are pairwise distinct and `lam₀ i₀` is strictly dominant with
`0 < |b i₀ d| < 1`, then along smooth unit-eigenpair branches `(w k, lam k)` for every `k : ι`,
the sum of squared `d`-th loadings over all non-dominant eigenvectors strictly decreases at
`t = 0`: `deriv (fun t ↦ ∑ k ∈ Finset.univ.erase i₀, (w k t d) ^ 2) 0 < 0`. -/
theorem dominantEigenpair_row_offDiag_sum_deriv_neg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (b : OrthonormalBasis ι ℝ (EuclideanSpace ℝ ι)) (lam₀ : ι → ℝ) (i₀ d : ι)
    (hAb : ∀ k, A.toEuclideanLin (b k) = lam₀ k • b k)
    (hdistinct : Pairwise fun j k ↦ lam₀ j ≠ lam₀ k)
    (hdom : ∀ k ≠ i₀, lam₀ k < lam₀ i₀)
    (hb_pos : 0 < |b i₀ d|) (hb_lt : |b i₀ d| < 1) :
    ∃ (w : ι → ℝ → EuclideanSpace ℝ ι) (lam : ι → ℝ → ℝ),
      (∀ k, ContDiffAt ℝ ω (w k) 0 ∧ ContDiffAt ℝ ω (lam k) 0 ∧
        w k 0 = b k ∧ lam k 0 = lam₀ k ∧
        ∀ᶠ t in 𝓝 0,
          (diagEntryPerturb A d t).toEuclideanLin (w k t) = lam k t • w k t ∧ ‖w k t‖ = 1) ∧
      deriv (fun t ↦ ∑ k ∈ Finset.univ.erase i₀, (w k t d) ^ 2) 0 < 0 := by
  have hex_all : ∀ k : ι, ∃ (wk : ℝ → EuclideanSpace ℝ ι) (lamk : ℝ → ℝ),
      ContDiffAt ℝ ω wk 0 ∧ ContDiffAt ℝ ω lamk 0 ∧ wk 0 = b k ∧ lamk 0 = lam₀ k ∧
      (∀ᶠ t in 𝓝 0,
        (diagEntryPerturb A d t).toEuclideanLin (wk t) = lamk t • wk t ∧ ‖wk t‖ = 1) ∧
      (k = i₀ → 0 < deriv (fun t ↦ (wk t d) ^ 2) 0) := fun k ↦ by
    by_cases hk : k = i₀
    · subst hk
      obtain ⟨w₀, μ₀, hw₀_cd, hμ₀_cd, hw₀0, hμ₀0, hw₀_ev, hsq_pos, _, _, _, _⟩ :=
        dominantEigenpair_target_deriv_pos hA b lam₀ k d hAb hdom hb_pos hb_lt
      exact ⟨w₀, μ₀, hw₀_cd, hμ₀_cd, hw₀0, hμ₀0, hw₀_ev, fun _ ↦ hsq_pos⟩
    · obtain ⟨wk, μk, hwk_cd, hμk_cd, hwk0, hμk0, hwk_ev, _, _, _⟩ :=
        hasDerivAt_simpleEigenpair_diagEntryPerturb hA b lam₀ k d hAb (fun j hj ↦ hdistinct hj)
      exact ⟨wk, μk, hwk_cd, hμk_cd, hwk0, hμk0, hwk_ev, fun h ↦ absurd h hk⟩
  choose w lam hprops using hex_all
  have hw_ev_all : ∀ᶠ t in 𝓝 0, ∀ k,
      (diagEntryPerturb A d t).toEuclideanLin (w k t) = lam k t • w k t ∧ ‖w k t‖ = 1 :=
    eventually_all.mpr fun k ↦ (hprops k).2.2.2.2.1
  have hlam_sep : ∀ᶠ t in 𝓝 0, Pairwise fun j k ↦ lam j t ≠ lam k t := by
    have hpairs : ∀ᶠ t in 𝓝 0, ∀ p : ι × ι, p.1 ≠ p.2 → lam p.1 t ≠ lam p.2 t :=
      eventually_all.mpr fun p ↦ by
        by_cases hp : p.1 = p.2
        · exact Eventually.of_forall fun _ h ↦ absurd hp h
        · have hc1 := ((hprops p.1).2.1.differentiableAt (by decide)).continuousAt
          have hc2 := ((hprops p.2).2.1.differentiableAt (by decide)).continuousAt
          have hne0 : lam p.1 0 - lam p.2 0 ≠ 0 := by
            rw [(hprops p.1).2.2.2.1, (hprops p.2).2.2.2.1]
            exact sub_ne_zero.mpr (hdistinct hp)
          exact ((hc1.sub hc2).eventually_ne hne0).mono fun _ ht _ ↦ sub_ne_zero.mp ht
    exact hpairs.mono fun t ht j k hjk ↦ ht (j, k) hjk
  have _ : Nonempty ι := ⟨i₀⟩
  have hrow_sum_ev : (fun t ↦ ∑ k ∈ Finset.univ.erase i₀, (w k t d) ^ 2) =ᶠ[𝓝 0]
      fun t ↦ 1 - (w i₀ t d) ^ 2 := by
    filter_upwards [hw_ev_all, hlam_sep] with t ht hsep
    have hsymm_t : (diagEntryPerturb A d t).toEuclideanLin.IsSymmetric :=
      isSymmetric_toEuclideanLin_iff.mpr (isHermitian_diagEntryPerturb hA d t)
    have hon : Orthonormal ℝ (fun k ↦ w k t) := by
      rw [orthonormal_iff_ite]
      intro j k
      by_cases hjk : j = k
      · subst hjk; simp [(ht j).2]
      · simp only [hjk, ↓reduceIte]
        have h1 := hsymm_t (w j t) (w k t)
        rw [(ht j).1, (ht k).1, real_inner_smul_left, inner_smul_right] at h1
        have hmul : (lam j t - lam k t) * ⟪w j t, w k t⟫_ℝ = 0 := by linarith
        exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr (hsep hjk))
    let bas := basisOfOrthonormalOfCardEqFinrank hon finrank_euclideanSpace.symm
    have hon_bas : Orthonormal ℝ bas := by rwa [coe_basisOfOrthonormalOfCardEqFinrank]
    let bt : OrthonormalBasis ι ℝ (EuclideanSpace ℝ ι) := bas.toOrthonormalBasis hon_bas
    have hbt : ∀ k, bt k = w k t := fun k ↦ by simp [bt, bas]
    have hsum1 := (sum_eigenSlope_weights_eq_one bt d).2
    simp_rw [hbt] at hsum1
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)] at hsum1
    linarith
  have hw0_diff : DifferentiableAt ℝ (fun t ↦ (w i₀ t d) ^ 2) 0 := by
    let proj_d : EuclideanSpace ℝ ι →L[ℝ] ℝ := EuclideanSpace.proj d
    have hc : DifferentiableAt ℝ (fun t ↦ w i₀ t d) 0 :=
      proj_d.differentiableAt.comp 0 ((hprops i₀).1.differentiableAt (by decide))
    exact hc.pow 2
  have hoff_deriv := ((hasDerivAt_const 0 1).sub hw0_diff.hasDerivAt).congr_of_eventuallyEq
    hrow_sum_ev
  refine ⟨w, lam, fun k ↦ ⟨(hprops k).1, (hprops k).2.1, (hprops k).2.2.1, (hprops k).2.2.2.1,
    (hprops k).2.2.2.2.1⟩, ?_⟩
  rw [hoff_deriv.deriv]
  linarith [(hprops i₀).2.2.2.2.2 rfl]

/-- **`Fin 2` exact coordinatewise derivative theorem (``,
``, `` for $M = 2$)**: for any `2 × 2` symmetric matrix
`A` with sorted eigendecomposition `IsSortedEigenDecomp A lam₀ V`, strict spectral gap
`lam₀ 1 < lam₀ 0`, distinct coordinates `i ≠ d`, and nonzero dominant eigenvector entries
`V d 0 ≠ 0`, `V i 0 ≠ 0`, there exist real-analytic (`ContDiffAt ℝ ω`) unit-eigenpair branches
`(w₀, μ₀)` and `(w₁, μ₁)` at `0` such that Theorem 4.1, Corollary 4.1, and Corollary 4.2 all hold
coordinatewise at `t = 0`:
1. `deriv (fun t ↦ |w₀ t i|) 0 < 0`;
2. `0 < deriv (fun t ↦ |w₀ t d|) 0` (and `0 < deriv (fun t ↦ w₀ t d) 0` when `0 < V d 0`);
3. `deriv (fun t ↦ |w₁ t d|) 0 < 0`. -/
theorem twoByTwo_dominantEigenpair_deriv
    {A : Matrix (Fin 2) (Fin 2) ℝ} {lam₀ : Fin 2 → ℝ} {V : Matrix (Fin 2) (Fin 2) ℝ}
    (heig : IsSortedEigenDecomp A lam₀ V) (hgap : lam₀ 1 < lam₀ 0)
    {d i : Fin 2} (hid : i ≠ d) (hVd : V d 0 ≠ 0) (hVi : V i 0 ≠ 0) :
    ∃ (w₀ w₁ : ℝ → EuclideanSpace ℝ (Fin 2)) (μ₀ μ₁ : ℝ → ℝ),
      ContDiffAt ℝ ω w₀ 0 ∧ ContDiffAt ℝ ω μ₀ 0 ∧
      ContDiffAt ℝ ω w₁ 0 ∧ ContDiffAt ℝ ω μ₁ 0 ∧
      w₀ 0 = WithLp.toLp 2 (eigCol V 0) ∧ μ₀ 0 = lam₀ 0 ∧
      w₁ 0 = WithLp.toLp 2 (eigCol V 1) ∧ μ₁ 0 = lam₀ 1 ∧
      (∀ᶠ t in 𝓝 0,
        (diagEntryPerturb A d t).toEuclideanLin (w₀ t) = μ₀ t • w₀ t ∧ ‖w₀ t‖ = 1) ∧
      (∀ᶠ t in 𝓝 0,
        (diagEntryPerturb A d t).toEuclideanLin (w₁ t) = μ₁ t • w₁ t ∧ ‖w₁ t‖ = 1) ∧
      deriv (fun t ↦ |w₀ t i|) 0 < 0 ∧
      0 < deriv (fun t ↦ |w₀ t d|) 0 ∧
      (0 < V d 0 → 0 < deriv (fun t ↦ w₀ t d) 0) ∧
      deriv (fun t ↦ |w₁ t d|) 0 < 0 := by
  have hA : A.IsHermitian := isHermitian_of_isSortedEigenDecomp heig
  let v : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun k ↦ WithLp.toLp 2 (eigCol V k)
  have hon : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]; intro j k
    have hdot := eigCol_dot_eigCol heig j k
    rw [PiLp.inner_apply]
    simpa [v, RCLike.inner_apply, conj_trivial, dotProduct, mul_comm] using hdot
  let bas := basisOfOrthonormalOfCardEqFinrank hon finrank_euclideanSpace.symm
  have hon_bas : Orthonormal ℝ bas := by rwa [coe_basisOfOrthonormalOfCardEqFinrank]
  let b : OrthonormalBasis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) := bas.toOrthonormalBasis hon_bas
  have hb_eq : ∀ k, b k = WithLp.toLp 2 (eigCol V k) := fun k ↦ by simp [b, bas, v]
  have hb_coord : ∀ k j, b k j = V j k := fun k j ↦ by simp [hb_eq]
  have hAb : ∀ k, A.toEuclideanLin (b k) = lam₀ k • b k := fun k ↦ by
    ext j; simpa [hb_eq, Matrix.toLpLin_apply] using congrFun (mulVec_eigCol heig k) j
  have hdom : ∀ k ≠ (0 : Fin 2), lam₀ k < lam₀ 0 := fun k hk ↦ by
    fin_cases k; exacts [absurd rfl hk, hgap]
  have hdistinct : Pairwise fun j k ↦ lam₀ j ≠ lam₀ k := fun j k hjk ↦ by
    fin_cases j <;> fin_cases k <;> first | exact absurd rfl hjk | exact hgap.ne' | exact hgap.ne
  have herase_d : Finset.univ.erase d = ({i} : Finset (Fin 2)) := by
    fin_cases d <;> fin_cases i <;> first | exact absurd rfl hid | decide
  have herase_0 : Finset.univ.erase (0 : Fin 2) = ({1} : Finset (Fin 2)) := by decide
  have hb_pos : 0 < |b 0 d| := by rw [hb_coord]; exact abs_pos.mpr hVd
  have hVd_sq_lt : (V d 0) ^ 2 < 1 := by
    have hcol0 := sum_sq_eigCol heig 0
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ d), herase_d, Finset.sum_singleton] at hcol0
    linarith [sq_pos_of_ne_zero hVi]
  have hb_lt : |b 0 d| < 1 := by
    rw [hb_coord]
    by_contra! hge
    have hsq_ge : 1 ≤ |V d 0| ^ 2 := by nlinarith
    rw [sq_abs] at hsq_ge
    linarith
  obtain ⟨w, lam, hprops, hrow_neg⟩ :=
    dominantEigenpair_row_offDiag_sum_deriv_neg hA b lam₀ 0 d hAb hdistinct hdom hb_pos hb_lt
  let w₁ := w 1
  let μ₁ := lam 1
  have hw₁0 : w₁ 0 = b 1 := (hprops 1).2.2.1
  have hw₁_sq_neg : deriv (fun t ↦ (w₁ t d) ^ 2) 0 < 0 := by simpa [w₁, herase_0] using hrow_neg
  have hVd1_ne : V d 1 ≠ 0 := fun h0 ↦ by
    have hrow_d := sum_sq_row_of_isSortedEigenDecomp heig d
    rw [Fin.sum_univ_two, h0, zero_pow two_ne_zero, add_zero] at hrow_d
    linarith
  have hw₁d_diff : DifferentiableAt ℝ (fun t ↦ w₁ t d) 0 := by
    let proj_d : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj d
    exact proj_d.differentiableAt.comp 0 ((hprops 1).1.differentiableAt (by decide))
  have hw₁0d_ne : w₁ 0 d ≠ 0 := by rw [hw₁0, hb_coord]; exact hVd1_ne
  have hw₁_abs_deriv := hasDerivAt_abs_of_ne_zero hw₁d_diff.hasDerivAt hw₁0d_ne
  have hw₁_sq_deriv := hasDerivAt_sq_eq_two_abs_mul hw₁d_diff.hasDerivAt hw₁0d_ne
  have hw₁_abs_neg : deriv (fun t ↦ |w₁ t d|) 0 < 0 := by
    rw [hw₁_sq_deriv.deriv] at hw₁_sq_neg
    rw [hw₁_abs_deriv.deriv]
    nlinarith [mul_pos two_pos (abs_pos.mpr hw₁0d_ne)]
  obtain ⟨u₀, ν₀, hu₀_cd, hν₀_cd, hu₀0, hν₀0, hu₀_ev, _, hu₀_abs_d_pos, hu₀_pos_d,
      hu₀_off_neg, _⟩ :=
    dominantEigenpair_target_deriv_pos hA b lam₀ 0 d hAb hdom hb_pos hb_lt
  have hu₀_i_sq_neg : deriv (fun t ↦ (u₀ t i) ^ 2) 0 < 0 := by simpa [herase_d] using hu₀_off_neg
  have hu₀i_diff : DifferentiableAt ℝ (fun t ↦ u₀ t i) 0 := by
    let proj_i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj i
    exact proj_i.differentiableAt.comp 0 (hu₀_cd.differentiableAt (by decide))
  have hu₀0i_ne : u₀ 0 i ≠ 0 := by rw [hu₀0, hb_coord]; exact hVi
  have hu₀_abs_i_deriv := hasDerivAt_abs_of_ne_zero hu₀i_diff.hasDerivAt hu₀0i_ne
  have hu₀_sq_i_deriv := hasDerivAt_sq_eq_two_abs_mul hu₀i_diff.hasDerivAt hu₀0i_ne
  have hu₀_abs_i_neg : deriv (fun t ↦ |u₀ t i|) 0 < 0 := by
    rw [hu₀_sq_i_deriv.deriv] at hu₀_i_sq_neg
    rw [hu₀_abs_i_deriv.deriv]
    nlinarith [mul_pos two_pos (abs_pos.mpr hu₀0i_ne)]
  refine ⟨u₀, w₁, ν₀, μ₁, hu₀_cd, hν₀_cd, (hprops 1).1, (hprops 1).2.1,
    by rw [hu₀0, hb_eq], hν₀0, by rw [hw₁0, hb_eq], (hprops 1).2.2.2.1,
    hu₀_ev, (hprops 1).2.2.2.2, hu₀_abs_i_neg, hu₀_abs_d_pos,
    fun hpos ↦ hu₀_pos_d (by rwa [hb_coord]), hw₁_abs_neg⟩

end DominantEigenpairDerivs

/-! ### 4. Global Rayleigh Monotonicity and Asymptotic Limits ($\mathrm{Var}(X_d) \to +\infty$) -/

section GlobalMonotonicityAndLimits

/-- **Rayleigh quotient maximality of the top sorted eigenvector**: for any sorted orthogonal
eigendecomposition `IsSortedEigenDecomp B lam V` on `Fin (M + 1)` and any unit vector `u`
(`u ⬝ᵥ u = 1`), `u ⬝ᵥ (B *ᵥ u) ≤ eigCol V 0 ⬝ᵥ (B *ᵥ eigCol V 0)`. -/
theorem topEigCol_rayleigh_max {M : ℕ} {B : Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ}
    {lam : Fin (M + 1) → ℝ} {V : Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ}
    (heig : IsSortedEigenDecomp B lam V) {u : Fin (M + 1) → ℝ} (hu : u ⬝ᵥ u = 1) :
    u ⬝ᵥ (B *ᵥ u) ≤ eigCol V 0 ⬝ᵥ (B *ᵥ eigCol V 0) := by
  rcases (isSortedEigenDecomp_iff).1 heig with ⟨hV, hanti, hdecomp⟩
  have hVVt : V * Vᵀ = 1 := by rwa [mem_orthogonalGroup_iff] at hV
  let c : Fin (M + 1) → ℝ := Vᵀ *ᵥ u
  have hc_eq : u ᵥ* V = c := (mulVec_transpose V u).symm
  have hc_norm : ∑ k, (c k) ^ 2 = 1 := by
    have hdot : c ⬝ᵥ c = 1 := by
      calc (Vᵀ *ᵥ u) ⬝ᵥ (Vᵀ *ᵥ u)
          = ((Vᵀ *ᵥ u) ᵥ* Vᵀ) ⬝ᵥ u := dotProduct_mulVec (Vᵀ *ᵥ u) Vᵀ u
        _ = (V *ᵥ (Vᵀ *ᵥ u)) ⬝ᵥ u := by rw [vecMul_transpose]
        _ = ((V * Vᵀ) *ᵥ u) ⬝ᵥ u := by rw [mulVec_mulVec]
        _ = u ⬝ᵥ u := by rw [hVVt, one_mulVec]
        _ = 1 := hu
    simpa [dotProduct, sq] using hdot
  have hquad : u ⬝ᵥ (B *ᵥ u) = ∑ k, lam k * (c k) ^ 2 := by
    calc u ⬝ᵥ (B *ᵥ u)
        = u ⬝ᵥ ((V * diagonal lam * Vᵀ) *ᵥ u) := by rw [hdecomp]
      _ = u ⬝ᵥ (V *ᵥ (diagonal lam *ᵥ c)) := by
          rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec]
      _ = (u ᵥ* V) ⬝ᵥ (diagonal lam *ᵥ c) := dotProduct_mulVec u V (diagonal lam *ᵥ c)
      _ = c ⬝ᵥ (diagonal lam *ᵥ c) := by rw [hc_eq]
      _ = ∑ k, lam k * (c k) ^ 2 := by
          simp only [dotProduct, mulVec_diagonal]
          exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hquad, eigCol_dot_mulVec_eigCol heig 0]
  calc ∑ k, lam k * (c k) ^ 2
      ≤ ∑ k, lam 0 * (c k) ^ 2 :=
        Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right (hanti (Fin.zero_le k)) (sq_nonneg _)
    _ = lam 0 * ∑ k, (c k) ^ 2 := (Finset.mul_sum _ _ _).symm
    _ = lam 0 := by rw [hc_norm, mul_one]

/-- **Global Rayleigh monotonicity of the dominant squared loading**: if `t₁ < t₂` and
`diagEntryPerturb A d t₁`, `diagEntryPerturb A d t₂` have sorted eigendecompositions `(lam₁, V₁)`
and `(lam₂, V₂)` on `Fin (M + 1)`, then `(V₁ d 0) ^ 2 ≤ (V₂ d 0) ^ 2` unconditionally (even across
eigenvalue crossings or multiplicities). -/
theorem dominantEigenvector_sq_mono {M : ℕ} (A : Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ)
    (d : Fin (M + 1)) {t₁ t₂ : ℝ} (ht : t₁ < t₂)
    {lam₁ lam₂ : Fin (M + 1) → ℝ} {V₁ V₂ : Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ}
    (heig₁ : IsSortedEigenDecomp (diagEntryPerturb A d t₁) lam₁ V₁)
    (heig₂ : IsSortedEigenDecomp (diagEntryPerturb A d t₂) lam₂ V₂) :
    (V₁ d 0) ^ 2 ≤ (V₂ d 0) ^ 2 := by
  have h12 := topEigCol_rayleigh_max heig₂ (eigCol_dot_self heig₁ 0)
  have h21 := topEigCol_rayleigh_max heig₁ (eigCol_dot_self heig₂ 0)
  rw [dotProduct_diagEntryPerturb, dotProduct_diagEntryPerturb] at h12 h21
  simp only [eigCol_apply] at h12 h21
  exact le_of_mul_le_mul_left (by linarith : (t₂ - t₁) * (V₁ d 0) ^ 2 ≤ (t₂ - t₁) * (V₂ d 0) ^ 2)
    (sub_pos.mpr ht)

private lemma abs_coord_le_one_of_dot_self {ι : Type*} [Fintype ι] {v : ι → ℝ}
    (hv : v ⬝ᵥ v = 1) (i : ι) : |v i| ≤ 1 := by
  have hsq : (v i) ^ 2 ≤ 1 := by
    have hsum : ∑ k, (v k) ^ 2 = 1 := by simpa [dotProduct, sq] using hv
    rw [← hsum]
    exact Finset.single_le_sum (f := fun k ↦ (v k) ^ 2)
      (fun k _ ↦ sq_nonneg (v k)) (Finset.mem_univ i)
  by_contra! hgt
  have h1 : 1 < |v i| ^ 2 := by nlinarith
  rw [sq_abs] at h1
  linarith

private lemma abs_dotProduct_mulVec_le_sum_abs {ι : Type*} [Fintype ι]
    (A : Matrix ι ι ℝ) {v : ι → ℝ} (hv : v ⬝ᵥ v = 1) :
    |v ⬝ᵥ (A *ᵥ v)| ≤ ∑ i, ∑ j, |A i j| := by
  have hcoord : ∀ i, |v i| ≤ 1 := abs_coord_le_one_of_dot_self hv
  have hexp : v ⬝ᵥ (A *ᵥ v) = ∑ i, ∑ j, v i * A i j * v j := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hexp]
  calc |∑ i, ∑ j, v i * A i j * v j|
      ≤ ∑ i, |∑ j, v i * A i j * v j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ∑ j, |v i * A i j * v j| :=
        Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ∑ j, |A i j| := by
        refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
        rw [abs_mul, abs_mul]
        have h1 := mul_le_mul_of_nonneg_right (hcoord i) (abs_nonneg (A i j))
        have h2 := mul_le_mul_of_nonneg_left (hcoord j) (abs_nonneg (A i j))
        nlinarith [abs_nonneg (v j), abs_nonneg (A i j)]

/-- **Asymptotic convergence of the dominant eigenvector under additive variance increase
(``, L198 & L289)**: as `t → +∞`, any family of sorted eigendecompositions
`IsSortedEigenDecomp (diagEntryPerturb A d t) (lam t) (V t)` satisfies
`(V t d 0) ^ 2 → 1`, `|V t d 0| → 1`, and `V t i 0 → 0` for every off-target coordinate `i ≠ d`. -/
theorem tendsto_dominantEigenvector_diagEntryPerturb {M : ℕ}
    (A : Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ) (d : Fin (M + 1))
    {lam : ℝ → Fin (M + 1) → ℝ} {V : ℝ → Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ}
    (heig : ∀ t, IsSortedEigenDecomp (diagEntryPerturb A d t) (lam t) (V t)) :
    Tendsto (fun t ↦ (V t d 0) ^ 2) atTop (𝓝 1) ∧
    Tendsto (fun t ↦ |V t d 0|) atTop (𝓝 1) ∧
    ∀ i ≠ d, Tendsto (fun t ↦ V t i 0) atTop (𝓝 0) := by
  let ed : Fin (M + 1) → ℝ := Pi.single d 1
  have hed_unit : ed ⬝ᵥ ed = 1 := by simp [ed]
  have hed_quad : ∀ t, ed ⬝ᵥ (diagEntryPerturb A d t *ᵥ ed) = A d d + t := fun t ↦ by
    rw [dotProduct_diagEntryPerturb]
    have h1 : ed ⬝ᵥ (A *ᵥ ed) = A d d := by simp [ed, Matrix.mulVec_single]
    have h2 : ed d = 1 := Pi.single_eq_same d 1
    rw [h1, h2]; ring
  let C : ℝ := |∑ i, ∑ j, |A i j| - A d d|
  have h1_sub_tendsto : Tendsto (fun t ↦ 1 - (V t d 0) ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun t ↦ ?_) ?_
      (by simpa [mul_zero] using (tendsto_const_nhds (x := C)).mul tendsto_inv_atTop_zero)
    · have hsum := sum_sq_eigCol (heig t) 0
      have hle : (V t d 0) ^ 2 ≤ 1 := by
        rw [← hsum]
        exact Finset.single_le_sum (f := fun k ↦ (V t k 0) ^ 2)
          (fun k _ ↦ sq_nonneg _) (Finset.mem_univ d)
      linarith
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      have hray := topEigCol_rayleigh_max (heig t) hed_unit
      rw [hed_quad t, dotProduct_diagEntryPerturb, eigCol_apply] at hray
      have hquad_le : eigCol (V t) 0 ⬝ᵥ (A *ᵥ eigCol (V t) 0) ≤ ∑ i, ∑ j, |A i j| :=
        (le_abs_self _).trans (abs_dotProduct_mulVec_le_sum_abs A (eigCol_dot_self (heig t) 0))
      have hle_C : ∑ i, ∑ j, |A i j| - A d d ≤ C := le_abs_self _
      have hmul : t * (1 - (V t d 0) ^ 2) ≤ C := by linarith
      calc 1 - (V t d 0) ^ 2
          = t⁻¹ * (t * (1 - (V t d 0) ^ 2)) := by rw [← mul_assoc, inv_mul_cancel₀ ht.ne', one_mul]
        _ ≤ t⁻¹ * C := mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr ht.le)
        _ = C * t⁻¹ := mul_comm _ _
  have hsq_tendsto : Tendsto (fun t ↦ (V t d 0) ^ 2) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h1_sub_tendsto
  have habs_tendsto : Tendsto (fun t ↦ |V t d 0|) atTop (𝓝 1) := by
    have hsqrt := (Real.continuous_sqrt.continuousAt.tendsto).comp hsq_tendsto
    rw [Real.sqrt_one] at hsqrt
    exact hsqrt.congr fun t ↦ Real.sqrt_sq_eq_abs (V t d 0)
  have hoff_tendsto : ∀ i ≠ d, Tendsto (fun t ↦ V t i 0) atTop (𝓝 0) := fun i hid ↦ by
    have hsq_i : Tendsto (fun t ↦ (V t i 0) ^ 2) atTop (𝓝 0) := by
      refine squeeze_zero (fun _ ↦ sq_nonneg _) (fun t ↦ ?_) h1_sub_tendsto
      have hcol := sum_sq_eigCol (heig t) 0
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ d)] at hcol
      have hle : (V t i 0) ^ 2 ≤ ∑ k ∈ Finset.univ.erase d, (V t k 0) ^ 2 :=
        Finset.single_le_sum (f := fun k ↦ (V t k 0) ^ 2) (fun k _ ↦ sq_nonneg _)
          (Finset.mem_erase.mpr ⟨hid, Finset.mem_univ i⟩)
      linarith
    have habs_i := (Real.continuous_sqrt.continuousAt.tendsto).comp hsq_i
    rw [Real.sqrt_zero] at habs_i
    exact tendsto_zero_iff_norm_tendsto_zero.mpr
      (by simpa [Real.norm_eq_abs] using habs_i.congr fun t ↦ Real.sqrt_sq_eq_abs (V t i 0))
  exact ⟨hsq_tendsto, habs_tendsto, hoff_tendsto⟩

/-- **Asymptotic convergence of the dominant eigenvector under multiplicative variable rescaling
(``, L273 & L289)**: if `0 < A d d` (in particular for any positive-definite
covariance `A.PosDef`), then as the variable scale factor `c → +∞`, any family of sorted
eigendecompositions `IsSortedEigenDecomp (multScaleCov A d c) (lam c) (V c)` satisfies
`(V c d 0) ^ 2 → 1` and `V c i 0 → 0` for every `i ≠ d`. -/
theorem tendsto_dominantEigenvector_multScaleCov {M : ℕ}
    {A : Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ} (d : Fin (M + 1)) (hdd : 0 < A d d)
    {lam : ℝ → Fin (M + 1) → ℝ} {V : ℝ → Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ}
    (heig : ∀ c > 0, IsSortedEigenDecomp (multScaleCov A d c) (lam c) (V c)) :
    Tendsto (fun c ↦ (V c d 0) ^ 2) atTop (𝓝 1) ∧
    ∀ i ≠ d, Tendsto (fun c ↦ V c i 0) atTop (𝓝 0) := by
  let ed : Fin (M + 1) → ℝ := Pi.single d 1
  have hed_unit : ed ⬝ᵥ ed = 1 := by simp [ed]
  have hed_quad : ∀ c, ed ⬝ᵥ (multScaleCov A d c *ᵥ ed) = c ^ 2 * A d d := fun c ↦ by
    have h1 : ed ⬝ᵥ (multScaleCov A d c *ᵥ ed) = multScaleCov A d c d d := by
      simp [ed, Matrix.mulVec_single]
    rw [h1, multScaleCov_apply]; simp [sq]; ring
  let C₁ : ℝ := ∑ i, ∑ j, (|A i j| + |A j i|)
  let C₂ : ℝ := ∑ i, ∑ j, |A i j|
  have h1_sub_tendsto : Tendsto (fun c ↦ 1 - (V c d 0) ^ 2) atTop (𝓝 0) := by
    have hlim_rhs : Tendsto (fun c : ℝ ↦ (C₁ / A d d) * c⁻¹ + (C₂ / A d d) * (c⁻¹) ^ 2)
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun c : ℝ ↦ (C₁ / A d d) * c⁻¹) atTop (𝓝 0) := by
        simpa [mul_zero] using (tendsto_const_nhds (x := C₁ / A d d)).mul tendsto_inv_atTop_zero
      have h2 : Tendsto (fun c : ℝ ↦ (C₂ / A d d) * (c⁻¹) ^ 2) atTop (𝓝 0) := by
        simpa [mul_zero, zero_pow two_ne_zero] using
          (tendsto_const_nhds (x := C₂ / A d d)).mul (tendsto_inv_atTop_zero.pow 2)
      simpa using h1.add h2
    refine squeeze_zero' ?_ ?_ hlim_rhs
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with c hc
      have hsum := sum_sq_eigCol (heig c hc) 0
      have hle : (V c d 0) ^ 2 ≤ 1 := by
        rw [← hsum]
        exact Finset.single_le_sum (f := fun k ↦ (V c k 0) ^ 2)
          (fun k _ ↦ sq_nonneg _) (Finset.mem_univ d)
      linarith
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with c hc
      let v := eigCol (V c) 0
      have hv_abs : ∀ k, |v k| ≤ 1 := abs_coord_le_one_of_dot_self (eigCol_dot_self (heig c hc) 0)
      have hray := topEigCol_rayleigh_max (heig c hc) hed_unit
      rw [hed_quad c] at hray
      have hquad_bound : v ⬝ᵥ (multScaleCov A d c *ᵥ v) ≤
          c ^ 2 * A d d * (v d) ^ 2 + c * C₁ + C₂ := by
        have hexp : v ⬝ᵥ (multScaleCov A d c *ᵥ v) =
            ∑ i, ∑ j, v i * multScaleCov A d c i j * v j := by
          simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
        rw [hexp]
        have hterm : ∀ i j : Fin (M + 1),
            v i * multScaleCov A d c i j * v j ≤
              (if i = d ∧ j = d then c ^ 2 * A d d * (v d) ^ 2 else 0) +
                c * (|A i j| + |A j i|) + |A i j| := fun i j ↦ by
          have hij_abs : |v i * v j| ≤ 1 := by
            rw [abs_mul]
            have h1 := mul_le_mul_of_nonneg_right (hv_abs i) (abs_nonneg (v j))
            nlinarith [hv_abs j, abs_nonneg (v j)]
          have hij_prod : A i j * (v i * v j) ≤ |A i j| := by
            calc A i j * (v i * v j) ≤ |A i j * (v i * v j)| := le_abs_self _
              _ = |A i j| * |v i * v j| := abs_mul _ _
              _ ≤ |A i j| * 1 := mul_le_mul_of_nonneg_left hij_abs (abs_nonneg _)
              _ = |A i j| := mul_one _
          by_cases hid : i = d <;> by_cases hjd : j = d
          · rw [hid, hjd] at hij_prod ⊢
            simp only [and_self, ↓reduceIte, multScaleCov_apply]
            have h_eq : v d * (c * A d d * c) * v d = c ^ 2 * A d d * (v d) ^ 2 := by ring
            have hnn : 0 ≤ c * (|A d d| + |A d d|) + |A d d| := by positivity
            linarith
          · rw [hid] at hij_prod ⊢
            simp only [hjd, and_false, ↓reduceIte, multScaleCov_apply, zero_add]
            have h_eq : v d * (c * A d j * 1) * v j = c * (A d j * (v d * v j)) := by ring
            have hle2 : c * (A d j * (v d * v j)) ≤ c * (|A d j| + |A j d|) :=
              mul_le_mul_of_nonneg_left (hij_prod.trans (le_add_of_nonneg_right (abs_nonneg _)))
                hc.le
            linarith [abs_nonneg (A d j)]
          · rw [hjd] at hij_prod ⊢
            simp only [hid, false_and, ↓reduceIte, multScaleCov_apply, zero_add]
            have h_eq : v i * (1 * A i d * c) * v d = c * (A i d * (v i * v d)) := by ring
            have hle2 : c * (A i d * (v i * v d)) ≤ c * (|A i d| + |A d i|) :=
              mul_le_mul_of_nonneg_left (hij_prod.trans (le_add_of_nonneg_right (abs_nonneg _)))
                hc.le
            linarith [abs_nonneg (A i d)]
          · simp only [hid, hjd, and_self, ↓reduceIte, multScaleCov_apply, zero_add]
            have h_eq : v i * (1 * A i j * 1) * v j = A i j * (v i * v j) := by ring
            have hnn : 0 ≤ c * (|A i j| + |A j i|) := by positivity
            linarith
        calc ∑ i, ∑ j, v i * multScaleCov A d c i j * v j
            ≤ ∑ i, ∑ j, ((if i = d ∧ j = d then c ^ 2 * A d d * (v d) ^ 2 else 0) +
                c * (|A i j| + |A j i|) + |A i j|) :=
              Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hterm i j
          _ = (∑ i, ∑ j, if i = d ∧ j = d then c ^ 2 * A d d * (v d) ^ 2 else 0) +
              c * C₁ + C₂ := by simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]; ring
          _ = c ^ 2 * A d d * (v d) ^ 2 + c * C₁ + C₂ := by
              have hinner : ∀ i : Fin (M + 1),
                  (∑ j : Fin (M + 1), if i = d ∧ j = d then c ^ 2 * A d d * (v d) ^ 2 else 0) =
                    if i = d then c ^ 2 * A d d * (v d) ^ 2 else 0 := fun i ↦ by
                by_cases hid : i = d
                · subst hid; simp
                · simp [hid]
              simp_rw [hinner]; simp
      have hmul_ineq : c ^ 2 * A d d * (1 - (V c d 0) ^ 2) ≤ c * C₁ + C₂ := by
        have hvd : v d = V c d 0 := eigCol_apply (V c) 0 d
        rw [hvd] at hquad_bound
        linarith
      calc 1 - (V c d 0) ^ 2
          ≤ (c * C₁ + C₂) / (c ^ 2 * A d d) :=
            (le_div_iff₀' (mul_pos (sq_pos_of_pos hc) hdd)).mpr hmul_ineq
        _ = (C₁ / A d d) * c⁻¹ + (C₂ / A d d) * (c⁻¹) ^ 2 := by field_simp [hc.ne', hdd.ne']
  have hsq_tendsto : Tendsto (fun c ↦ (V c d 0) ^ 2) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h1_sub_tendsto
  have hoff_tendsto : ∀ i ≠ d, Tendsto (fun c ↦ V c i 0) atTop (𝓝 0) := fun i hid ↦ by
    have hsq_i : Tendsto (fun c ↦ (V c i 0) ^ 2) atTop (𝓝 0) := by
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ sq_nonneg _) ?_ h1_sub_tendsto
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with c hc
      have hcol := sum_sq_eigCol (heig c hc) 0
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ d)] at hcol
      have hle : (V c i 0) ^ 2 ≤ ∑ k ∈ Finset.univ.erase d, (V c k 0) ^ 2 :=
        Finset.single_le_sum (f := fun k ↦ (V c k 0) ^ 2) (fun k _ ↦ sq_nonneg _)
          (Finset.mem_erase.mpr ⟨hid, Finset.mem_univ i⟩)
      linarith
    have habs_i := (Real.continuous_sqrt.continuousAt.tendsto).comp hsq_i
    rw [Real.sqrt_zero] at habs_i
    exact tendsto_zero_iff_norm_tendsto_zero.mpr
      (by simpa [Real.norm_eq_abs] using habs_i.congr fun c ↦ Real.sqrt_sq_eq_abs (V c i 0))
  exact ⟨hsq_tendsto, hoff_tendsto⟩

/-- **Joint `2 × 2` positive-definite sample covariance witness**: on
$A = \begin{pmatrix} 2 & 1 \\ 1 & 2 \end{pmatrix}$, `A` is strictly positive definite, realized as
the exact `Matrix.sampleCovariance` of a `2 × 2` data matrix, and admits sorted eigendecomposition
`lam₀ = ![3, 1]` with `lam₀ 1 < lam₀ 0`, `0 < V 0 0`, `V 1 0 ≠ 0`, jointly instantiating all
hypotheses and coordinatewise derivative conclusions of `twoByTwo_dominantEigenpair_deriv`. -/
theorem covarianceScaling_finTwo_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![2, 1; 1, 2]
    let s : ℝ := (Real.sqrt 2)⁻¹
    let lam₀ : Fin 2 → ℝ := ![3, 1]
    let V : Matrix (Fin 2) (Fin 2) ℝ := !![s, s; s, -s]
    A.PosDef ∧
    (∃ X : Matrix (Fin 2) (Fin 2) ℝ, Matrix.sampleCovariance X = A) ∧
    IsSortedEigenDecomp A lam₀ V ∧
    lam₀ 1 < lam₀ 0 ∧
    0 < V 0 0 ∧
    V 1 0 ≠ 0 ∧
    ∃ (w₀ w₁ : ℝ → EuclideanSpace ℝ (Fin 2)) (μ₀ μ₁ : ℝ → ℝ),
      w₀ 0 = WithLp.toLp 2 (eigCol V 0) ∧
      w₁ 0 = WithLp.toLp 2 (eigCol V 1) ∧
      (∀ᶠ t in 𝓝 0,
        (diagEntryPerturb A 0 t).toEuclideanLin (w₀ t) = μ₀ t • w₀ t ∧ ‖w₀ t‖ = 1) ∧
      (∀ᶠ t in 𝓝 0,
        (diagEntryPerturb A 0 t).toEuclideanLin (w₁ t) = μ₁ t • w₁ t ∧ ‖w₁ t‖ = 1) ∧
      deriv (fun t ↦ |w₀ t 1|) 0 < 0 ∧
      0 < deriv (fun t ↦ w₀ t 0) 0 ∧
      deriv (fun t ↦ |w₁ t 0|) 0 < 0 := by
  intro A s lam₀ V
  have hs_pos : 0 < s := inv_pos.mpr (Real.sqrt_pos.mpr two_pos)
  have hs_sq : s * s = (2 : ℝ)⁻¹ := by
    dsimp [s]; rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
  have hV_orth : V ∈ Matrix.orthogonalGroup (Fin 2) ℝ := by
    rw [mem_orthogonalGroup_iff]; ext i j
    fin_cases i <;> fin_cases j <;>
      simp [V, Matrix.mul_apply, Fin.sum_univ_two] <;> linarith [hs_sq]
  have hanti : Antitone lam₀ := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp [lam₀] at hij ⊢
  have hdecomp : A = V * diagonal lam₀ * Vᵀ := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A, V, lam₀, Matrix.mul_apply, Matrix.vecMul_diagonal, Fin.sum_univ_two] <;>
      linarith [hs_sq]
  have heig : IsSortedEigenDecomp A lam₀ V :=
    (isSortedEigenDecomp_iff).2 ⟨hV_orth, hanti, hdecomp⟩
  have hposDef : A.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨isHermitian_of_isSortedEigenDecomp heig, fun x hx ↦ ?_⟩
    have hx_ne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra! h0
      exact hx (by ext k; fin_cases k <;> simp [h0])
    have hq : star x ⬝ᵥ (A *ᵥ x) = (x 0 + x 1) ^ 2 + (x 0) ^ 2 + (x 1) ^ 2 := by
      simp [A, dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring
    rw [hq]
    rcases hx_ne with h0 | h1
    · nlinarith [sq_pos_of_ne_zero h0, sq_nonneg (x 0 + x 1), sq_nonneg (x 1)]
    · nlinarith [sq_pos_of_ne_zero h1, sq_nonneg (x 0 + x 1), sq_nonneg (x 0)]
  have hgap : lam₀ 1 < lam₀ 0 := by simp [lam₀]
  have hV00 : 0 < V 0 0 := by simpa [V] using hs_pos
  have hV10 : V 1 0 ≠ 0 := by simpa [V] using hs_pos.ne'
  obtain ⟨w₀, w₁, μ₀, μ₁, _, _, _, _, hw₀0, _, hw₁0, _, hw₀_ev, hw₁_ev,
      hd_i, _, hd_pos, hd_w₁⟩ :=
    twoByTwo_dominantEigenpair_deriv heig hgap (d := 0) (i := 1) (by decide) hV00.ne' hV10
  exact ⟨hposDef, posDef_eq_sampleCovariance (by decide) hposDef, heig, hgap, hV00, hV10,
    w₀, w₁, μ₀, μ₁, hw₀0, hw₁0, hw₀_ev, hw₁_ev, hd_i, hd_pos hV00, hd_w₁⟩

end GlobalMonotonicityAndLimits

end Papers.arxiv_2102_09912
