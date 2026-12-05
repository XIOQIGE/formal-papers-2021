module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shaoyu Dai, Yang Liu, Yifei Pan, "$L^2$
   estimate for polynomials of the Laplace operator with Gaussian measure", arXiv:2106.03938,
   https://arxiv.org/abs/2106.03938. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Papers.arxiv_2106_03938.PolynomialEstimate
public import Papers.arxiv_2106_03938.Remarks

import PaperLib.Analysis.SeveralComplexVariablesDbar.FriedrichsApproximation.WeightedSpace
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Polynomial Laplace $L^2$ Estimates and Bounded Right Inverses for Scaled Gaussian Weights

This module extends the global weighted $L^2$ solvability estimate (with respect to
`Complex.expWeightMeasure` and `MeasureTheory.MemLpLoc`) and bounded $\mathbb{C}$-linear
right-inverse construction for monic polynomials $P(\Delta)$ of the Laplace operator on
`EuclideanSpace ℝ (Fin n)` ($n \ge 1$) from the unit Gaussian weight $e^{-\|y\|^2}$ to general
scaled and translated Gaussian weights $e^{-\lambda \|x - x_0\|^2}$ ($\lambda > 0$,
$x_0 \in \mathbb{R}^n$) under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2106.03938».rescaledMonicPoly`: the rescaled polynomial
  $\widetilde{P}(X) = \lambda^{-m} P(\lambda X)$ for $P \in \mathbb{C}[X]$ of degree
  $m = \mathrm{natDegree}(P)$, with explicit coefficient formula `coeff_rescaledMonicPoly`,
  degree preservation `natDegree_rescaledMonicPoly`, and monicity `monic_rescaledMonicPoly`.
* `Papers.«arxiv-2106.03938».polyLaplacian_comp_fromUnitGaussianCoord`,
  `Papers.«arxiv-2106.03938».polyLaplacian_comp_toUnitGaussianCoord`,
  `Papers.«arxiv-2106.03938».hasWeakPolyLaplacian_scaledGaussianWeight_of_unit`: pointwise and
  distributional rescaling of $P(\Delta)$ between unit Gaussian coordinates and
  $(\lambda, x_0)$-scaled coordinates.
* `Papers.«arxiv-2106.03938».exists_weakPolyLaplacian_scaledGaussian`,
  `Papers.«arxiv-2106.03938».exists_weakPolyLaplacian_scaledGaussian_of_monic`,
  `Papers.«arxiv-2106.03938».exists_weakPolyLaplacian_scaledGaussian_weightedNorm`: global
  existence of weak solutions $u \in L^2(\mathbb{R}^n, e^{-\lambda \|x - x_0\|^2})$ to
  $P(\Delta)u = f$ satisfying
  $\int_{\mathbb{R}^n} |u(x)|^2 e^{-\lambda \|x - x_0\|^2}\,dx \le
  \frac{1}{\lambda^{2m} (8n)^m} \int_{\mathbb{R}^n} |f(x)|^2 e^{-\lambda \|x - x_0\|^2}\,dx$.
* `Papers.«arxiv-2106.03938».scaledPolyLaplacianRightInverse`: bounded $\mathbb{C}$-linear right
  inverse $Q_{\lambda, x_0}$ on
  `Lp ℂ 2 (Complex.expWeightMeasure volume (scaledGaussianWeight lam x₀))` with distributional
  right-inverse property `hasWeakPolyLaplacian_scaledPolyLaplacianRightInverse`, injectivity
  `scaledPolyLaplacianRightInverse_injective`, and operator norm bound
  `norm_scaledPolyLaplacianRightInverse_le`.
* `Papers.«arxiv-2106.03938».exists_nonzero_weakPolyLaplacian_scaledGaussian`,
  `Papers.«arxiv-2106.03938».exists_nonzero_weakPolyLaplacian_scaledGaussian_fin_two`: general and
  concrete ($n = 2$, $m = 2$, $P(X) = X^2 + (1 + i)X + 2$, $x_0 = e_0$, $\lambda = 3$) non-vacuity
  witnesses with strictly positive solution energy.

## Source correspondence

* Section 4, Remark 1, Corollary 4.1 (`\label{thzy}`, `main.tex`,
  lines 419--461):
  - Rescaled polynomial $\widetilde{P}(\Delta) = \Delta^m + \frac{a_{m-1}}{\lambda}\Delta^{m-1} +
    \cdots + \frac{a_0}{\lambda^m}$ (lines 440--441): `rescaledMonicPoly`, `rescaledMonicPoly_def`,
    `coeff_rescaledMonicPoly`, `monic_rescaledMonicPoly`, `natDegree_rescaledMonicPoly`,
    `polyLaplacian_rescaledMonicPoly_eq`.
  - Equations `(\ref{103})`--`(\ref{110})` operator and weak-solution transfer (lines 443--459):
    `polyLaplacian_comp_fromUnitGaussianCoord`, `polyLaplacian_comp_toUnitGaussianCoord`,
    `hasWeakPolyLaplacian_scaledGaussianWeight_of_unit`.
  - Main scaled Gaussian solvability and norm estimate (lines 422--428, 456--460):
    `exists_weakPolyLaplacian_scaledGaussian`,
    `exists_weakPolyLaplacian_scaledGaussian_of_monic`,
    `exists_weakPolyLaplacian_scaledGaussian_weightedNorm`,
    `scaledPolyLaplacianRightInverse`,
    `hasWeakPolyLaplacian_scaledPolyLaplacianRightInverse`,
    `norm_scaledPolyLaplacianRightInverse_le`.

## Formalization notes

None.
-/

@[expose] public section

open Filter Function InnerProductSpace Laplacian MeasureTheory Metric Polynomial Set
  TopologicalSpace
open scoped ContDiff Topology

namespace Papers.arxiv_2106_03938

private lemma continuous_gaussianWeight' (n : ℕ) : Continuous (gaussianWeight n) :=
  (contDiff_gaussianWeight n (k := ∞)).continuous

private lemma measurable_gaussianWeight' (n : ℕ) : Measurable (gaussianWeight n) :=
  (continuous_gaussianWeight' n).measurable

private lemma continuous_scaledGaussianWeight {n : ℕ} (lam : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    Continuous (scaledGaussianWeight lam x₀) :=
  (contDiff_scaledGaussianWeight (k := ∞) lam x₀).continuous

private lemma measurable_scaledGaussianWeight {n : ℕ} (lam : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    Measurable (scaledGaussianWeight lam x₀) :=
  (continuous_scaledGaussianWeight lam x₀).measurable

private lemma quasiMeasurePreserving_toUnitGaussianCoord' {n : ℕ} {lam : ℝ} (hlam : 0 < lam)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    QuasiMeasurePreserving (toUnitGaussianCoord lam x₀) volume volume := by
  have hsmul : QuasiMeasurePreserving
      (fun z : EuclideanSpace ℝ (Fin n) ↦ √lam • z) volume volume :=
    Measure.quasiMeasurePreserving_smul volume (Real.sqrt_pos.mpr hlam).ne'
  have hsub : QuasiMeasurePreserving
      (fun x : EuclideanSpace ℝ (Fin n) ↦ x - x₀) volume volume :=
    (measurePreserving_sub_right volume x₀).quasiMeasurePreserving
  rw [toUnitGaussianCoord_def]
  exact hsmul.comp hsub

private lemma quasiMeasurePreserving_fromUnitGaussianCoord' {n : ℕ} {lam : ℝ} (hlam : 0 < lam)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    QuasiMeasurePreserving (fromUnitGaussianCoord lam x₀) volume volume := by
  have hadd : QuasiMeasurePreserving
      (fun z : EuclideanSpace ℝ (Fin n) ↦ z + x₀) volume volume :=
    (measurePreserving_add_right volume x₀).quasiMeasurePreserving
  have hsmul : QuasiMeasurePreserving
      (fun y : EuclideanSpace ℝ (Fin n) ↦ (√lam)⁻¹ • y) volume volume :=
    Measure.quasiMeasurePreserving_smul volume (inv_ne_zero (Real.sqrt_pos.mpr hlam).ne')
  rw [fromUnitGaussianCoord_def]
  exact hadd.comp hsmul

/-! ### 1. Rescaled Polynomial $\widetilde{P}$ and Operator / Distributional Transfer -/

section RescaledPolynomial

/-- Rescaled polynomial $\widetilde{P}(X) = \lambda^{-m} P(\lambda X)$ associated with scale
$\lambda \in \mathbb{R}$ and $P \in \mathbb{C}[X]$ of degree $m = \mathrm{natDegree}(P)$. -/
noncomputable def rescaledMonicPoly (lam : ℝ) (P : Polynomial ℂ) : Polynomial ℂ :=
  Polynomial.C ((lam : ℂ)⁻¹ ^ P.natDegree) * P.comp (Polynomial.C (lam : ℂ) * Polynomial.X)

/-- Defining formula for `rescaledMonicPoly`. -/
theorem rescaledMonicPoly_def (lam : ℝ) (P : Polynomial ℂ) :
    rescaledMonicPoly lam P =
      Polynomial.C ((lam : ℂ)⁻¹ ^ P.natDegree) *
        P.comp (Polynomial.C (lam : ℂ) * Polynomial.X) :=
  rfl

/-- Rescaling the zero polynomial gives zero. -/
@[simp]
theorem rescaledMonicPoly_zero (lam : ℝ) :
    rescaledMonicPoly lam 0 = 0 := by
  simp [rescaledMonicPoly_def]

/-- At unit scale $\lambda = 1$, `rescaledMonicPoly 1 P = P`. -/
@[simp]
theorem rescaledMonicPoly_one_left (P : Polynomial ℂ) :
    rescaledMonicPoly 1 P = P := by
  simp [rescaledMonicPoly_def]

private lemma coeff_comp_C_mul_X (c : ℂ) (P : Polynomial ℂ) (k : ℕ) :
    (P.comp (Polynomial.C c * Polynomial.X)).coeff k = P.coeff k * c ^ k := by
  induction P using Polynomial.induction_on' with
  | add P₁ P₂ ih₁ ih₂ =>
    rw [Polynomial.add_comp, Polynomial.coeff_add, Polynomial.coeff_add, ih₁, ih₂, add_mul]
  | monomial j a =>
    have hcomp : (Polynomial.monomial j a).comp (Polynomial.C c * Polynomial.X) =
        Polynomial.monomial j (a * c ^ j) := by
      rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.C_comp,
        Polynomial.X_pow_comp, mul_pow, ← Polynomial.C_pow, ← mul_assoc, ← Polynomial.C_mul,
        Polynomial.C_mul_X_pow_eq_monomial]
    rw [hcomp]
    by_cases hjk : j = k
    · subst hjk; simp
    · simp [Ne.symm hjk]

/-- Coefficient formula for `rescaledMonicPoly lam P` at an arbitrary index `k : ℕ`. -/
theorem coeff_rescaledMonicPoly_eq_mul (lam : ℝ) (P : Polynomial ℂ) (k : ℕ) :
    (rescaledMonicPoly lam P).coeff k =
      ((lam : ℂ)⁻¹ ^ P.natDegree) * (P.coeff k * (lam : ℂ) ^ k) := by
  rw [rescaledMonicPoly_def, Polynomial.coeff_C_mul, coeff_comp_C_mul_X]

/-- For $\lambda > 0$ and $k \le \mathrm{natDegree}(P)$, the $k$-th coefficient of
`rescaledMonicPoly lam P` is $a_k / \lambda^{m - k}$. -/
theorem coeff_rescaledMonicPoly {lam : ℝ} (hlam : 0 < lam) (P : Polynomial ℂ)
    {k : ℕ} (hk : k ≤ P.natDegree) :
    (rescaledMonicPoly lam P).coeff k = P.coeff k / (lam : ℂ) ^ (P.natDegree - k) := by
  have hlam_c : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam.ne'
  have hsplit : P.natDegree = (P.natDegree - k) + k := (Nat.sub_add_cancel hk).symm
  have hcancel : (lam : ℂ)⁻¹ ^ k * (lam : ℂ) ^ k = 1 := by
    rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero k hlam_c)]
  rw [coeff_rescaledMonicPoly_eq_mul]
  conv_lhs => rw [hsplit]
  rw [pow_add, inv_pow (lam : ℂ) (P.natDegree - k), div_eq_mul_inv]
  linear_combination P.coeff k * ((lam : ℂ) ^ (P.natDegree - k))⁻¹ * hcancel

/-- For $\lambda > 0$, `rescaledMonicPoly lam P` has the same `natDegree` as `P`. -/
theorem natDegree_rescaledMonicPoly {lam : ℝ} (hlam : 0 < lam) (P : Polynomial ℂ) :
    (rescaledMonicPoly lam P).natDegree = P.natDegree := by
  by_cases hP0 : P = 0
  · subst hP0
    simp
  · apply le_antisymm
    · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_
      rw [coeff_rescaledMonicPoly_eq_mul, Polynomial.coeff_eq_zero_of_natDegree_lt hk,
        zero_mul, mul_zero]
    · refine Polynomial.le_natDegree_of_ne_zero ?_
      rw [coeff_rescaledMonicPoly hlam P le_rfl, Nat.sub_self, pow_zero, div_one]
      exact Polynomial.leadingCoeff_ne_zero.mpr hP0

/-- For $\lambda > 0$ and monic $P \in \mathbb{C}[X]$, `rescaledMonicPoly lam P` is monic. -/
theorem monic_rescaledMonicPoly {lam : ℝ} (hlam : 0 < lam) {P : Polynomial ℂ} (hP : P.Monic) :
    (rescaledMonicPoly lam P).Monic := by
  rw [Polynomial.Monic, Polynomial.leadingCoeff, natDegree_rescaledMonicPoly hlam P,
    coeff_rescaledMonicPoly hlam P le_rfl, Nat.sub_self, pow_zero, div_one,
    ← Polynomial.leadingCoeff]
  exact hP.leadingCoeff

/-- Explicit operator expansion of $\widetilde{P}(\Delta)\phi$:
$\widetilde{P}(\Delta)\phi = \Delta^m \phi + \sum_{k=0}^{m-1} \frac{a_k}{\lambda^{m-k}} \Delta^k
\phi$ for $\lambda > 0$ and monic $P \in \mathbb{C}[X]$ of degree $m = \mathrm{natDegree}(P)$. -/
theorem polyLaplacian_rescaledMonicPoly_eq {n : ℕ} {lam : ℝ} (hlam : 0 < lam)
    {P : Polynomial ℂ} (hP : P.Monic) (ϕ : EuclideanSpace ℝ (Fin n) → ℂ)
    (y : EuclideanSpace ℝ (Fin n)) :
    polyLaplacian (rescaledMonicPoly lam P) ϕ y =
      InnerProductSpace.iteratedLaplacian P.natDegree ϕ y +
        ∑ k ∈ Finset.range P.natDegree,
          (P.coeff k / (lam : ℂ) ^ (P.natDegree - k)) *
            InnerProductSpace.iteratedLaplacian k ϕ y := by
  rw [polyLaplacian_monic_eq (monic_rescaledMonicPoly hlam hP),
    natDegree_rescaledMonicPoly hlam P]
  refine congrArg (InnerProductSpace.iteratedLaplacian P.natDegree ϕ y + ·)
    (Finset.sum_congr rfl fun k hk ↦ ?_)
  rw [coeff_rescaledMonicPoly hlam P (Nat.le_of_lt (Finset.mem_range.mp hk))]

/-- Pointwise operator rescaling under `fromUnitGaussianCoord`: for $\lambda > 0$,
$\widetilde{P}(\Delta)(\phi \circ \mathrm{fromUnitGaussianCoord})(y) =
\lambda^{-m} (P(\Delta)\phi)(\mathrm{fromUnitGaussianCoord}(y))$. -/
theorem polyLaplacian_comp_fromUnitGaussianCoord {n : ℕ} {lam : ℝ} (hlam : 0 < lam)
    (x₀ : EuclideanSpace ℝ (Fin n)) (P : Polynomial ℂ)
    (ϕ : EuclideanSpace ℝ (Fin n) → ℂ) (y : EuclideanSpace ℝ (Fin n)) :
    polyLaplacian (rescaledMonicPoly lam P)
        (fun z ↦ ϕ (fromUnitGaussianCoord lam x₀ z)) y =
      ((lam : ℂ)⁻¹ ^ P.natDegree) * polyLaplacian P ϕ (fromUnitGaussianCoord lam x₀ y) := by
  have hlam_c : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam.ne'
  rw [polyLaplacian_eq_sum_range_natDegree_succ, natDegree_rescaledMonicPoly hlam P,
    polyLaplacian_eq_sum_range_natDegree_succ, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [coeff_rescaledMonicPoly_eq_mul,
    iteratedLaplacian_comp_fromUnitGaussianCoord hlam x₀ k ϕ y, Complex.real_smul]
  push_cast
  have hcancel : (lam : ℂ) ^ k * (lam : ℂ)⁻¹ ^ k = 1 := by
    rw [inv_pow, mul_inv_cancel₀ (pow_ne_zero k hlam_c)]
  linear_combination
    ((lam : ℂ)⁻¹ ^ P.natDegree) * P.coeff k *
      InnerProductSpace.iteratedLaplacian k ϕ (fromUnitGaussianCoord lam x₀ y) * hcancel

/-- Dual pointwise operator rescaling under `toUnitGaussianCoord`: for $\lambda > 0$,
$P(\Delta)(v \circ \mathrm{toUnitGaussianCoord})(x) =
\lambda^m (\widetilde{P}(\Delta)v)(\mathrm{toUnitGaussianCoord}(x))$. -/
theorem polyLaplacian_comp_toUnitGaussianCoord {n : ℕ} {lam : ℝ} (hlam : 0 < lam)
    (x₀ : EuclideanSpace ℝ (Fin n)) (P : Polynomial ℂ)
    (v : EuclideanSpace ℝ (Fin n) → ℂ) (x : EuclideanSpace ℝ (Fin n)) :
    polyLaplacian P (fun z ↦ v (toUnitGaussianCoord lam x₀ z)) x =
      ((lam : ℂ) ^ P.natDegree) *
        polyLaplacian (rescaledMonicPoly lam P) v (toUnitGaussianCoord lam x₀ x) := by
  have hlam_c : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam.ne'
  rw [polyLaplacian_eq_sum_range_natDegree_succ, polyLaplacian_eq_sum_range_natDegree_succ,
    natDegree_rescaledMonicPoly hlam P, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [coeff_rescaledMonicPoly_eq_mul,
    iteratedLaplacian_comp_toUnitGaussianCoord hlam x₀ k v x, Complex.real_smul]
  push_cast
  have hcancel : (lam : ℂ) ^ P.natDegree * (lam : ℂ)⁻¹ ^ P.natDegree = 1 := by
    rw [inv_pow, mul_inv_cancel₀ (pow_ne_zero P.natDegree hlam_c)]
  linear_combination
    -(P.coeff k * (lam : ℂ) ^ k *
      InnerProductSpace.iteratedLaplacian k v (toUnitGaussianCoord lam x₀ x) * hcancel)

/-- Distributional weak-solution transfer from unit Gaussian coordinates to $(\lambda, x_0)$-scaled
coordinates: if $\lambda > 0$ and $v$ solves $\widetilde{P}(\Delta)v = f \circ
\mathrm{fromUnitGaussianCoord}$ weakly, then $u(x) = \lambda^{-m} v(\sqrt{\lambda}(x - x_0))$
solves $P(\Delta)u = f$ weakly on $\mathbb{R}^n$. -/
theorem hasWeakPolyLaplacian_scaledGaussianWeight_of_unit {n : ℕ} {lam : ℝ} (hlam : 0 < lam)
    (x₀ : EuclideanSpace ℝ (Fin n)) (P : Polynomial ℂ)
    {v f : EuclideanSpace ℝ (Fin n) → ℂ}
    (hv : HasWeakPolyLaplacian (rescaledMonicPoly lam P) v
      (fun y ↦ f (fromUnitGaussianCoord lam x₀ y))) :
    HasWeakPolyLaplacian P
      (fun x ↦ ((lam : ℂ) ^ P.natDegree)⁻¹ * v (toUnitGaussianCoord lam x₀ x)) f := by
  obtain ⟨hv_loc, hg_loc, hpair⟩ := hasWeakPolyLaplacian_iff.mp hv
  have hu_loc :
      MemLpLoc (fun x ↦ ((lam : ℂ) ^ P.natDegree)⁻¹ * v (toUnitGaussianCoord lam x₀ x))
        2 univ volume :=
    memLpLoc_const_mul ((memLpLoc_comp_toUnitGaussianCoord_iff hlam x₀).mpr hv_loc)
      (((lam : ℂ) ^ P.natDegree)⁻¹)
  have hf_loc : MemLpLoc f 2 univ volume :=
    (memLpLoc_comp_fromUnitGaussianCoord_iff hlam x₀).mp hg_loc
  rw [hasWeakPolyLaplacian_iff]
  refine ⟨hu_loc, hf_loc, fun ϕ hϕ hϕc ↦ ?_⟩
  let ψ : EuclideanSpace ℝ (Fin n) → ℂ := fun y ↦ ϕ (fromUnitGaussianCoord lam x₀ y)
  have hψ : ContDiff ℝ ∞ ψ := hϕ.comp (contDiff_fromUnitGaussianCoord lam x₀)
  have hψc : HasCompactSupport ψ :=
    (hasCompactSupport_comp_fromUnitGaussianCoord_iff hlam x₀).mpr hϕc
  have heq := hpair ψ hψ hψc
  have hpow_c : (((√lam) ^ n : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (pow_ne_zero n (Real.sqrt_pos.mpr hlam).ne')
  have hlhs : ∫ y, v y * polyLaplacian (rescaledMonicPoly lam P) ψ y =
      (((√lam) ^ n : ℝ) : ℂ) *
        ∫ x, (((lam : ℂ) ^ P.natDegree)⁻¹ * v (toUnitGaussianCoord lam x₀ x)) *
          polyLaplacian P ϕ x := by
    have hfn : (fun y ↦ v y * polyLaplacian (rescaledMonicPoly lam P) ψ y) =
        fun y ↦ (fun x ↦ (((lam : ℂ) ^ P.natDegree)⁻¹ * v (toUnitGaussianCoord lam x₀ x)) *
          polyLaplacian P ϕ x) (fromUnitGaussianCoord lam x₀ y) := by
      ext y
      dsimp only [ψ]
      rw [polyLaplacian_comp_fromUnitGaussianCoord hlam x₀ P ϕ y,
        toUnitGaussianCoord_fromUnitGaussianCoord hlam, inv_pow]
      ring
    rw [hfn,
      integral_comp_fromUnitGaussianCoord hlam x₀
        (fun x ↦ (((lam : ℂ) ^ P.natDegree)⁻¹ * v (toUnitGaussianCoord lam x₀ x)) *
          polyLaplacian P ϕ x),
      Complex.real_smul]
  have hrhs : ∫ y, f (fromUnitGaussianCoord lam x₀ y) * ψ y =
      (((√lam) ^ n : ℝ) : ℂ) * ∫ x, f x * ϕ x := by
    have hfn : (fun y ↦ f (fromUnitGaussianCoord lam x₀ y) * ψ y) =
        fun y ↦ (fun x ↦ f x * ϕ x) (fromUnitGaussianCoord lam x₀ y) := rfl
    rw [hfn, integral_comp_fromUnitGaussianCoord hlam x₀ (fun x ↦ f x * ϕ x), Complex.real_smul]
  rw [hlhs, hrhs] at heq
  exact mul_left_cancel₀ hpow_c heq

end RescaledPolynomial

/-! ### 2. Global Solvability and Bounded Linear Right Inverse for Scaled Gaussian Weights -/

section ScaledGaussianSolvability

/-- Global weak solvability of $P(\Delta)u = f$ in $L^2(\mathbb{R}^n, e^{-\lambda \|x - x_0\|^2})$
($n \ge 1$, $\lambda > 0$, $x_0 \in \mathbb{R}^n$) for a monic polynomial $P \in \mathbb{C}[X]$ of
degree $m = \mathrm{natDegree}(P) \ge 1$, with the scaled Gaussian $L^2$ norm estimate
$\int_{\mathbb{R}^n} |u(x)|^2 e^{-\lambda \|x - x_0\|^2}\,dx \le
\frac{1}{\lambda^{2m} (8n)^m} \int_{\mathbb{R}^n} |f(x)|^2 e^{-\lambda \|x - x_0\|^2}\,dx$. -/
theorem exists_weakPolyLaplacian_scaledGaussian {n : ℕ} (hn : 1 ≤ n)
    {lam : ℝ} (hlam : 0 < lam) (x₀ : EuclideanSpace ℝ (Fin n))
    {P : Polynomial ℂ} (hP : P.Monic) (hm : 1 ≤ P.natDegree)
    {f : EuclideanSpace ℝ (Fin n) → ℂ}
    (hf : MemLp f 2 (Complex.expWeightMeasure volume (scaledGaussianWeight lam x₀))) :
    ∃ u : EuclideanSpace ℝ (Fin n) → ℂ,
      MemLp u 2 (Complex.expWeightMeasure volume (scaledGaussianWeight lam x₀)) ∧
      HasWeakPolyLaplacian P u f ∧
      ∫ x, ‖u x‖ ^ 2 * Real.exp (-lam * ‖x - x₀‖ ^ 2) ≤
        (1 / (lam ^ (2 * P.natDegree) * (8 * (n : ℝ)) ^ P.natDegree)) *
          ∫ x, ‖f x‖ ^ 2 * Real.exp (-lam * ‖x - x₀‖ ^ 2) := by
  let g : EuclideanSpace ℝ (Fin n) → ℂ := fun y ↦ f (fromUnitGaussianCoord lam x₀ y)
  have hg : MemLp g 2 (Complex.expWeightMeasure volume (gaussianWeight n)) :=
    (memLp_scaledGaussianWeight_iff hlam x₀).mp hf
  have hP_tilde : (rescaledMonicPoly lam P).Monic := monic_rescaledMonicPoly hlam hP
  have hdeg : (rescaledMonicPoly lam P).natDegree = P.natDegree :=
    natDegree_rescaledMonicPoly hlam P
  have hm_tilde : 1 ≤ (rescaledMonicPoly lam P).natDegree := hdeg.symm ▸ hm
  obtain ⟨v, hv_mem, hv_weak, hv_norm⟩ :=
    exists_weakPolyLaplacian_gaussian hn hP_tilde hm_tilde hg
  rw [hdeg] at hv_norm
  let u : EuclideanSpace ℝ (Fin n) → ℂ :=
    fun x ↦ ((lam : ℂ) ^ P.natDegree)⁻¹ * v (toUnitGaussianCoord lam x₀ x)
  have hu_comp : (fun y ↦ u (fromUnitGaussianCoord lam x₀ y)) =
      fun y ↦ ((lam : ℂ) ^ P.natDegree)⁻¹ * v y := by
    ext y
    dsimp only [u]
    rw [toUnitGaussianCoord_fromUnitGaussianCoord hlam]
  have hu_mem : MemLp u 2 (Complex.expWeightMeasure volume (scaledGaussianWeight lam x₀)) := by
    rw [memLp_scaledGaussianWeight_iff hlam x₀, hu_comp]
    exact hv_mem.const_mul (((lam : ℂ) ^ P.natDegree)⁻¹)
  have hu_weak : HasWeakPolyLaplacian P u f :=
    hasWeakPolyLaplacian_scaledGaussianWeight_of_unit hlam x₀ P hv_weak
  refine ⟨u, hu_mem, hu_weak, ?_⟩
  have hjac_pos : 0 < (√lam) ^ n := pow_pos (Real.sqrt_pos.mpr hlam) n
  have hu_int : (√lam) ^ n * ∫ x, ‖u x‖ ^ 2 * Real.exp (-lam * ‖x - x₀‖ ^ 2) =
      (1 / lam ^ (2 * P.natDegree)) * ∫ y, ‖v y‖ ^ 2 * Real.exp (-‖y‖ ^ 2) := by
    rw [← integral_norm_sq_comp_fromUnitGaussianCoord_mul_exp hlam x₀ u]
    have hpt : (fun y ↦ ‖u (fromUnitGaussianCoord lam x₀ y)‖ ^ 2 * Real.exp (-‖y‖ ^ 2)) =
        fun y ↦ (1 / lam ^ (2 * P.natDegree)) * (‖v y‖ ^ 2 * Real.exp (-‖y‖ ^ 2)) := by
      ext y
      have huy : u (fromUnitGaussianCoord lam x₀ y) = ((lam : ℂ) ^ P.natDegree)⁻¹ * v y :=
        congrFun hu_comp y
      rw [huy, norm_mul, norm_inv, norm_pow, Complex.norm_of_nonneg hlam.le, mul_pow, inv_pow,
        ← pow_mul, mul_comm P.natDegree 2, one_div, mul_assoc]
    rw [hpt, integral_const_mul]
  have hf_int : ∫ y, ‖g y‖ ^ 2 * Real.exp (-‖y‖ ^ 2) =
      (√lam) ^ n * ∫ x, ‖f x‖ ^ 2 * Real.exp (-lam * ‖x - x₀‖ ^ 2) :=
    integral_norm_sq_comp_fromUnitGaussianCoord_mul_exp hlam x₀ f
  refine le_of_mul_le_mul_left ?_ hjac_pos
  calc (√lam) ^ n * ∫ x, ‖u x‖ ^ 2 * Real.exp (-lam * ‖x - x₀‖ ^ 2)
      = (1 / lam ^ (2 * P.natDegree)) * ∫ y, ‖v y‖ ^ 2 * Real.exp (-‖y‖ ^ 2) := hu_int
    _ ≤ (1 / lam ^ (2 * P.natDegree)) *
          ((1 / (8 * (n : ℝ)) ^ P.natDegree) * ∫ y, ‖g y‖ ^ 2 * Real.exp (-‖y‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left hv_norm (by positivity)
    _ = (√lam) ^ n *
          ((1 / (lam ^ (2 * P.natDegree) * (8 * (n : ℝ)) ^ P.natDegree)) *
            ∫ x, ‖f x‖ ^ 2 * Real.exp (-lam * ‖x - x₀‖ ^ 2)) := by
        rw [hf_int]
        ring

/-- Global weak solvability of $P(\Delta)u = f$ in $L^2(\mathbb{R}^n, e^{-\lambda \|x - x_0\|^2})$
($n \ge 1$, $\lambda > 0$, $x_0 \in \mathbb{R}^n$) for arbitrary monic $P \in \mathbb{C}[X]$ of any
nonnegative degree $m = \mathrm{natDegree}(P) \ge 0$ (including $P = 1$). -/
theorem exists_weakPolyLaplacian_scaledGaussian_of_monic {n : ℕ} (hn : 1 ≤ n)
    {lam : ℝ} (hlam : 0 < lam) (x₀ : EuclideanSpace ℝ (Fin n))
    {P : Polynomial ℂ} (hP : P.Monic)
    {f : EuclideanSpace ℝ (Fin n) → ℂ}
    (hf : MemLp f 2 (Complex.expWeightMeasure volume (scaledGaussianWeight lam x₀))) :
    ∃ u : EuclideanSpace ℝ (Fin n) → ℂ,
      MemLp u 2 (Complex.expWeightMeasure volume (scaledGaussianWeight lam x₀)) ∧
      HasWeakPolyLaplacian P u f ∧
      ∫ x, ‖u x‖ ^ 2 * Real.exp (-lam * ‖x - x₀‖ ^ 2) ≤
        (1 / (lam ^ (2 * P.natDegree) * (8 * (n : ℝ)) ^ P.natDegree)) *
          ∫ x, ‖f x‖ ^ 2 * Real.exp (-lam * ‖x - x₀‖ ^ 2) := by
  rcases eq_or_ne P.natDegree 0 with hm0 | hm_pos
  · have hP1 : P = 1 := eq_one_of_monic_natDegree_zero hP hm0
    refine ⟨f, hf, ?_, ?_⟩
    · rw [hP1, hasWeakPolyLaplacian_iff]
      have hf_loc :=
        memLpLoc_of_memLp_expWeightMeasure (continuous_scaledGaussianWeight lam x₀) hf
      exact ⟨hf_loc, hf_loc, fun ϕ _ _ ↦ by rw [polyLaplacian_one]⟩
    · rw [hm0, mul_zero, pow_zero, pow_zero, mul_one, div_one, one_mul]
  · exact exists_weakPolyLaplacian_scaledGaussian hn hlam x₀ hP
      (Nat.one_le_iff_ne_zero.mpr hm_pos) hf

/-- Weighted-norm formulation of `exists_weakPolyLaplacian_scaledGaussian_of_monic`. -/
theorem exists_weakPolyLaplacian_scaledGaussian_weightedNorm {n : ℕ} (hn : 1 ≤ n)
    {lam : ℝ} (hlam : 0 < lam) (x₀ : EuclideanSpace ℝ (Fin n))
    {P : Polynomial ℂ} (hP : P.Monic)
    {f : EuclideanSpace ℝ (Fin n) → ℂ}
    (hf : MemLp f 2 (Complex.expWeightMeasure volume (scaledGaussianWeight lam x₀))) :
    ∃ u : EuclideanSpace ℝ (Fin n) → ℂ,
      MemLp u 2 (Complex.expWeightMeasure volume (scaledGaussianWeight lam x₀)) ∧
      HasWeakPolyLaplacian P u f ∧
      weightedNorm (scaledGaussianWeight lam x₀) u ^ 2 ≤
        (1 / (lam ^ (2 * P.natDegree) * (8 * (n : ℝ)) ^ P.natDegree)) *
          weightedNorm (scaledGaussianWeight lam x₀) f ^ 2 := by
  obtain ⟨u, hu_mem, hu_weak, hu_norm⟩ :=
    exists_weakPolyLaplacian_scaledGaussian_of_monic hn hlam x₀ hP hf
  refine ⟨u, hu_mem, hu_weak, ?_⟩
  rw [weightedNorm_sq_eq_integral, weightedNorm_sq_eq_integral]
  simpa only [scaledGaussianWeight_apply, ← neg_mul] using hu_norm

private lemma memLp_scaledGaussianWeight_of_unitLp {n : ℕ} {lam : ℝ} (hlam : 0 < lam)
    (x₀ : EuclideanSpace ℝ (Fin n))
    (v : Lp ℂ 2 (Complex.expWeightMeasure volume (gaussianWeight n))) :
    MemLp (fun x ↦ (v : EuclideanSpace ℝ (Fin n) → ℂ) (toUnitGaussianCoord lam x₀ x)) 2
      (Complex.expWeightMeasure volume (scaledGaussianWeight lam x₀)) := by
  rw [memLp_scaledGaussianWeight_iff hlam x₀]
  simpa only [toUnitGaussianCoord_fromUnitGaussianCoord hlam] using Lp.memLp v

private lemma norm_unitPullback_toLp {n : ℕ} {lam : ℝ} (hlam : 0 < lam)
    (x₀ : EuclideanSpace ℝ (Fin n))
    (f : Lp ℂ 2 (Complex.expWeightMeasure volume (scaledGaussianWeight lam x₀))) :
    ‖((memLp_scaledGaussianWeight_iff hlam x₀).mp (Lp.memLp f)).toLp
        (fun y ↦ (f : EuclideanSpace ℝ (Fin n) → ℂ) (fromUnitGaussianCoord lam x₀ y))‖ =
      √((√lam) ^ n) * ‖f‖ := by
  have hf := Lp.memLp f
  have hg := (memLp_scaledGaussianWeight_iff hlam x₀).mp hf
  have hf_eq : hf.toLp f = f := Lp.ext hf.coeFn_toLp
  have hsq :
      ‖hg.toLp (fun y ↦ (f : EuclideanSpace ℝ (Fin n) → ℂ) (fromUnitGaussianCoord lam x₀ y))‖ ^ 2 =
        (√((√lam) ^ n) * ‖f‖) ^ 2 := by
    rw [norm_toLp_sq_eq_weightedNorm_sq (measurable_gaussianWeight' n) hg,
      weightedNorm_sq_gaussianWeight_comp_fromUnitGaussianCoord hlam x₀ f,
      ← norm_toLp_sq_eq_weightedNorm_sq (measurable_scaledGaussianWeight lam x₀) hf, hf_eq,
      mul_pow, Real.sq_sqrt (by positivity)]
  rw [← Real.sqrt_sq (norm_nonneg _), hsq,
    Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))]

private lemma norm_scaledPullback_toLp {n : ℕ} {lam : ℝ} (hlam : 0 < lam)
    (x₀ : EuclideanSpace ℝ (Fin n))
    (v : Lp ℂ 2 (Complex.expWeightMeasure volume (gaussianWeight n))) :
    ‖(memLp_scaledGaussianWeight_of_unitLp hlam x₀ v).toLp
        (fun x ↦ (v : EuclideanSpace ℝ (Fin n) → ℂ) (toUnitGaussianCoord lam x₀ x))‖ =
      (√((√lam) ^ n))⁻¹ * ‖v‖ := by
  have hv := Lp.memLp v
  have hu := memLp_scaledGaussianWeight_of_unitLp hlam x₀ v
  have hv_eq : hv.toLp v = v := Lp.ext hv.coeFn_toLp
  have hsq :
      ‖hu.toLp (fun x ↦ (v : EuclideanSpace ℝ (Fin n) → ℂ) (toUnitGaussianCoord lam x₀ x))‖ ^ 2 =
        ((√((√lam) ^ n))⁻¹ * ‖v‖) ^ 2 := by
    rw [norm_toLp_sq_eq_weightedNorm_sq (measurable_scaledGaussianWeight lam x₀) hu,
      weightedNorm_sq_scaledGaussianWeight_comp_toUnitGaussianCoord hlam x₀ v,
      ← norm_toLp_sq_eq_weightedNorm_sq (measurable_gaussianWeight' n) hv, hv_eq,
      mul_pow, inv_pow, Real.sq_sqrt (by positivity)]
  rw [← Real.sqrt_sq (norm_nonneg _), hsq,
    Real.sqrt_sq (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (norm_nonneg _))]

/-- Bounded $\mathbb{C}$-linear coordinate pullback
$T_{\lambda, x_0} : L^2(\mathbb{R}^n, e^{-\lambda \|x - x_0\|^2}) \to
L^2(\mathbb{R}^n, e^{-\|y\|^2})$ sending $f$ to $y \mapsto f(\lambda^{-1/2} y + x_0)$. -/
noncomputable def toUnitGaussianLpCLM {n : ℕ} {lam : ℝ} (hlam : 0 < lam)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    Lp ℂ 2 (Complex.expWeightMeasure volume (scaledGaussianWeight lam x₀)) →L[ℂ]
      Lp ℂ 2 (Complex.expWeightMeasure volume (gaussianWeight n)) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦
        ((by exact (memLp_scaledGaussianWeight_iff hlam x₀).mp (Lp.memLp f)) :
          MemLp (fun y ↦ (f : EuclideanSpace ℝ (Fin n) → ℂ) (fromUnitGaussianCoord lam x₀ y)) 2
            (Complex.expWeightMeasure volume (gaussianWeight n))).toLp _
      map_add' := by
        intro f₁ f₂
        have hm1 := (memLp_scaledGaussianWeight_iff hlam x₀).mp (Lp.memLp f₁)
        have hm2 := (memLp_scaledGaussianWeight_iff hlam x₀).mp (Lp.memLp f₂)
        have hm12 := (memLp_scaledGaussianWeight_iff hlam x₀).mp (Lp.memLp (f₁ + f₂))
        have hae_vol :
            ((f₁ + f₂ :
              Lp ℂ 2 (Complex.expWeightMeasure volume (scaledGaussianWeight lam x₀))) :
                EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume] f₁ + f₂ :=
          (Complex.ae_expWeightMeasure_iff (measurable_scaledGaussianWeight lam x₀)).mp
            (Lp.coeFn_add f₁ f₂)
        have hae_pull :
            (fun y ↦ ((f₁ + f₂ :
              Lp ℂ 2 (Complex.expWeightMeasure volume (scaledGaussianWeight lam x₀))) :
                EuclideanSpace ℝ (Fin n) → ℂ) (fromUnitGaussianCoord lam x₀ y)) =ᵐ[volume]
            fun y ↦ f₁ (fromUnitGaussianCoord lam x₀ y) +
              f₂ (fromUnitGaussianCoord lam x₀ y) :=
          hae_vol.comp_tendsto (quasiMeasurePreserving_fromUnitGaussianCoord' hlam x₀).tendsto_ae
        have hae_g :=
          (Complex.ae_expWeightMeasure_iff (measurable_gaussianWeight' n)).mpr hae_pull
        refine Lp.ext ?_
        filter_upwards [hm12.coeFn_toLp, Lp.coeFn_add (hm1.toLp _) (hm2.toLp _),
          hm1.coeFn_toLp, hm2.coeFn_toLp, hae_g] with y h12 hadd h1 h2 hp
        rw [h12, hadd, Pi.add_apply, h1, h2]
        exact hp
      map_smul' := by
        intro c f
        have hm := (memLp_scaledGaussianWeight_iff hlam x₀).mp (Lp.memLp f)
        have hmc := (memLp_scaledGaussianWeight_iff hlam x₀).mp (Lp.memLp (c • f))
        have hae_vol :
            ((c • f :
              Lp ℂ 2 (Complex.expWeightMeasure volume (scaledGaussianWeight lam x₀))) :
                EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume]
              c • (f : EuclideanSpace ℝ (Fin n) → ℂ) :=
          (Complex.ae_expWeightMeasure_iff (measurable_scaledGaussianWeight lam x₀)).mp
            (Lp.coeFn_smul c f)
        have hae_pull :
            (fun y ↦ ((c • f :
              Lp ℂ 2 (Complex.expWeightMeasure volume (scaledGaussianWeight lam x₀))) :
                EuclideanSpace ℝ (Fin n) → ℂ) (fromUnitGaussianCoord lam x₀ y)) =ᵐ[volume]
            fun y ↦ c * f (fromUnitGaussianCoord lam x₀ y) :=
          hae_vol.comp_tendsto (quasiMeasurePreserving_fromUnitGaussianCoord' hlam x₀).tendsto_ae
        have hae_g :=
          (Complex.ae_expWeightMeasure_iff (measurable_gaussianWeight' n)).mpr hae_pull
        refine Lp.ext ?_
        filter_upwards [hmc.coeFn_toLp, Lp.coeFn_smul c (hm.toLp _), hm.coeFn_toLp, hae_g]
          with y hc hsm h1 hp
        rw [hc, RingHom.id_apply, hsm, Pi.smul_apply, smul_eq_mul, h1]
        exact hp }
    (√((√lam) ^ n))
    (by
      intro f
      exact (norm_unitPullback_toLp hlam x₀ f).le)

/-- Exact `Lp` norm scaling `‖toUnitGaussianLpCLM hlam x₀ f‖ = √((√lam) ^ n) * ‖f‖`. -/
theorem norm_toUnitGaussianLpCLM_apply {n : ℕ} {lam : ℝ} (hlam : 0 < lam)
    (x₀ : EuclideanSpace ℝ (Fin n))
    (f : Lp ℂ 2 (Complex.expWeightMeasure volume (scaledGaussianWeight lam x₀))) :
    ‖toUnitGaussianLpCLM hlam x₀ f‖ = √((√lam) ^ n) * ‖f‖ :=
  norm_unitPullback_toLp hlam x₀ f

/-- Bounded $\mathbb{C}$-linear inverse coordinate pullback
$S_{\lambda, x_0} : L^2(\mathbb{R}^n, e^{-\|y\|^2}) \to
L^2(\mathbb{R}^n, e^{-\lambda \|x - x_0\|^2})$ sending $v$ to
$x \mapsto v(\sqrt{\lambda}(x - x_0))$. -/
noncomputable def fromUnitGaussianLpCLM {n : ℕ} {lam : ℝ} (hlam : 0 < lam)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    Lp ℂ 2 (Complex.expWeightMeasure volume (gaussianWeight n)) →L[ℂ]
      Lp ℂ 2 (Complex.expWeightMeasure volume (scaledGaussianWeight lam x₀)) :=
  LinearMap.mkContinuous
    { toFun := fun v ↦
        ((by exact memLp_scaledGaussianWeight_of_unitLp hlam x₀ v) :
          MemLp (fun x ↦ (v : EuclideanSpace ℝ (Fin n) → ℂ) (toUnitGaussianCoord lam x₀ x)) 2
            (Complex.expWeightMeasure volume (scaledGaussianWeight lam x₀))).toLp _
      map_add' := by
        intro v₁ v₂
        have hm1 := memLp_scaledGaussianWeight_of_unitLp hlam x₀ v₁
        have hm2 := memLp_scaledGaussianWeight_of_unitLp hlam x₀ v₂
        have hm12 := memLp_scaledGaussianWeight_of_unitLp hlam x₀ (v₁ + v₂)
        have hae_vol :
            ((v₁ + v₂ : Lp ℂ 2 (Complex.expWeightMeasure volume (gaussianWeight n))) :
                EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume] v₁ + v₂ :=
          (Complex.ae_expWeightMeasure_iff (measurable_gaussianWeight' n)).mp
            (Lp.coeFn_add v₁ v₂)
        have hae_pull :
            (fun x ↦ ((v₁ + v₂ :
              Lp ℂ 2 (Complex.expWeightMeasure volume (gaussianWeight n))) :
                EuclideanSpace ℝ (Fin n) → ℂ) (toUnitGaussianCoord lam x₀ x)) =ᵐ[volume]
            fun x ↦ v₁ (toUnitGaussianCoord lam x₀ x) +
              v₂ (toUnitGaussianCoord lam x₀ x) :=
          hae_vol.comp_tendsto (quasiMeasurePreserving_toUnitGaussianCoord' hlam x₀).tendsto_ae
        have hae_s :=
          (Complex.ae_expWeightMeasure_iff (measurable_scaledGaussianWeight lam x₀)).mpr hae_pull
        refine Lp.ext ?_
        filter_upwards [hm12.coeFn_toLp, Lp.coeFn_add (hm1.toLp _) (hm2.toLp _),
          hm1.coeFn_toLp, hm2.coeFn_toLp, hae_s] with x h12 hadd h1 h2 hp
        rw [h12, hadd, Pi.add_apply, h1, h2]
        exact hp
      map_smul' := by
        intro c v
        have hm := memLp_scaledGaussianWeight_of_unitLp hlam x₀ v
        have hmc := memLp_scaledGaussianWeight_of_unitLp hlam x₀ (c • v)
        have hae_vol :
            ((c • v : Lp ℂ 2 (Complex.expWeightMeasure volume (gaussianWeight n))) :
                EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume]
              c • (v : EuclideanSpace ℝ (Fin n) → ℂ) :=
          (Complex.ae_expWeightMeasure_iff (measurable_gaussianWeight' n)).mp
            (Lp.coeFn_smul c v)
        have hae_pull :
            (fun x ↦ ((c • v :
              Lp ℂ 2 (Complex.expWeightMeasure volume (gaussianWeight n))) :
                EuclideanSpace ℝ (Fin n) → ℂ) (toUnitGaussianCoord lam x₀ x)) =ᵐ[volume]
            fun x ↦ c * v (toUnitGaussianCoord lam x₀ x) :=
          hae_vol.comp_tendsto (quasiMeasurePreserving_toUnitGaussianCoord' hlam x₀).tendsto_ae
        have hae_s :=
          (Complex.ae_expWeightMeasure_iff (measurable_scaledGaussianWeight lam x₀)).mpr hae_pull
        refine Lp.ext ?_
        filter_upwards [hmc.coeFn_toLp, Lp.coeFn_smul c (hm.toLp _), hm.coeFn_toLp, hae_s]
          with x hc hsm h1 hp
        rw [hc, RingHom.id_apply, hsm, Pi.smul_apply, smul_eq_mul, h1]
        exact hp }
    ((√((√lam) ^ n))⁻¹)
    (by
      intro v
      exact (norm_scaledPullback_toLp hlam x₀ v).le)

/-- Exact `Lp` norm scaling `‖fromUnitGaussianLpCLM hlam x₀ v‖ = (√((√lam) ^ n))⁻¹ * ‖v‖`. -/
theorem norm_fromUnitGaussianLpCLM_apply {n : ℕ} {lam : ℝ} (hlam : 0 < lam)
    (x₀ : EuclideanSpace ℝ (Fin n))
    (v : Lp ℂ 2 (Complex.expWeightMeasure volume (gaussianWeight n))) :
    ‖fromUnitGaussianLpCLM hlam x₀ v‖ = (√((√lam) ^ n))⁻¹ * ‖v‖ :=
  norm_scaledPullback_toLp hlam x₀ v

/-- Canonical bounded $\mathbb{C}$-linear right inverse
$Q_{\lambda, x_0} : L^2(\mathbb{R}^n, e^{-\lambda \|x - x_0\|^2}) \to
L^2(\mathbb{R}^n, e^{-\lambda \|x - x_0\|^2})$ of a monic polynomial differential operator
$P(\Delta)$ on $\mathbb{R}^n$ ($n \ge 1$) for $\lambda > 0$ and $x_0 \in \mathbb{R}^n$. -/
noncomputable def scaledPolyLaplacianRightInverse {n : ℕ} (hn : 1 ≤ n)
    {lam : ℝ} (hlam : 0 < lam) (x₀ : EuclideanSpace ℝ (Fin n))
    {P : Polynomial ℂ} (hP : P.Monic) :
    Lp ℂ 2 (Complex.expWeightMeasure volume (scaledGaussianWeight lam x₀)) →L[ℂ]
      Lp ℂ 2 (Complex.expWeightMeasure volume (scaledGaussianWeight lam x₀)) :=
  (((lam : ℂ) ^ P.natDegree)⁻¹) •
    (fromUnitGaussianLpCLM hlam x₀).comp
      ((polyLaplacianRightInverse hn (P := rescaledMonicPoly lam P)
          (monic_rescaledMonicPoly hlam hP)).comp
        (toUnitGaussianLpCLM hlam x₀))

/-- Defining formula for `scaledPolyLaplacianRightInverse`. -/
theorem scaledPolyLaplacianRightInverse_def {n : ℕ} (hn : 1 ≤ n)
    {lam : ℝ} (hlam : 0 < lam) (x₀ : EuclideanSpace ℝ (Fin n))
    {P : Polynomial ℂ} (hP : P.Monic) :
    scaledPolyLaplacianRightInverse hn hlam x₀ hP =
      (((lam : ℂ) ^ P.natDegree)⁻¹) •
        (fromUnitGaussianLpCLM hlam x₀).comp
          ((polyLaplacianRightInverse hn (P := rescaledMonicPoly lam P)
              (monic_rescaledMonicPoly hlam hP)).comp
            (toUnitGaussianLpCLM hlam x₀)) :=
  rfl

/-- Distributional right-inverse identity $P(\Delta)(Q_{\lambda, x_0} f) = f$ on $\mathbb{R}^n$
for every $f \in L^2(\mathbb{R}^n, e^{-\lambda \|x - x_0\|^2})$. -/
theorem hasWeakPolyLaplacian_scaledPolyLaplacianRightInverse {n : ℕ} (hn : 1 ≤ n)
    {lam : ℝ} (hlam : 0 < lam) (x₀ : EuclideanSpace ℝ (Fin n))
    {P : Polynomial ℂ} (hP : P.Monic)
    (f : Lp ℂ 2 (Complex.expWeightMeasure volume (scaledGaussianWeight lam x₀))) :
    HasWeakPolyLaplacian P (scaledPolyLaplacianRightInverse hn hlam x₀ hP f) f := by
  let hg := (memLp_scaledGaussianWeight_iff hlam x₀).mp (Lp.memLp f)
  let g_lp := toUnitGaussianLpCLM hlam x₀ f
  let v_lp := polyLaplacianRightInverse hn (monic_rescaledMonicPoly hlam hP) g_lp
  let hu := memLp_scaledGaussianWeight_of_unitLp hlam x₀ v_lp
  have hv_weak0 : HasWeakPolyLaplacian (rescaledMonicPoly lam P) v_lp g_lp :=
    hasWeakPolyLaplacian_polyLaplacianRightInverse hn (monic_rescaledMonicPoly hlam hP) g_lp
  have hg_eq : g_lp =
      hg.toLp (fun y ↦ (f : EuclideanSpace ℝ (Fin n) → ℂ) (fromUnitGaussianCoord lam x₀ y)) :=
    rfl
  have hg_ae : (g_lp : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume]
      fun y ↦ (f : EuclideanSpace ℝ (Fin n) → ℂ) (fromUnitGaussianCoord lam x₀ y) := by
    rw [hg_eq]
    exact (Complex.ae_expWeightMeasure_iff (measurable_gaussianWeight' n)).mp hg.coeFn_toLp
  have hv_weak : HasWeakPolyLaplacian (rescaledMonicPoly lam P) v_lp
      (fun y ↦ (f : EuclideanSpace ℝ (Fin n) → ℂ) (fromUnitGaussianCoord lam x₀ y)) :=
    hv_weak0.congr_ae EventuallyEq.rfl hg_ae
  have hu_weak : HasWeakPolyLaplacian P
      (fun x ↦ ((lam : ℂ) ^ P.natDegree)⁻¹ * v_lp (toUnitGaussianCoord lam x₀ x)) f :=
    hasWeakPolyLaplacian_scaledGaussianWeight_of_unit hlam x₀ P hv_weak
  have hsmul_eq : scaledPolyLaplacianRightInverse hn hlam x₀ hP f =
      (((lam : ℂ) ^ P.natDegree)⁻¹) •
        hu.toLp (fun x ↦ (v_lp : EuclideanSpace ℝ (Fin n) → ℂ) (toUnitGaussianCoord lam x₀ x)) :=
    rfl
  have hae_s :
      ((scaledPolyLaplacianRightInverse hn hlam x₀ hP f :
        Lp ℂ 2 (Complex.expWeightMeasure volume (scaledGaussianWeight lam x₀))) :
          EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[Complex.expWeightMeasure volume
            (scaledGaussianWeight lam x₀)]
      fun x ↦ ((lam : ℂ) ^ P.natDegree)⁻¹ * v_lp (toUnitGaussianCoord lam x₀ x) := by
    rw [hsmul_eq]
    filter_upwards [Lp.coeFn_smul (((lam : ℂ) ^ P.natDegree)⁻¹) (hu.toLp _), hu.coeFn_toLp]
      with x hsm hx
    rw [hsm, Pi.smul_apply, smul_eq_mul, hx]
  have hae_vol :=
    (Complex.ae_expWeightMeasure_iff (measurable_scaledGaussianWeight lam x₀)).mp hae_s
  exact hu_weak.congr_ae (EventuallyEq.symm hae_vol) EventuallyEq.rfl

/-- Right-inverse identity for `MemLp` representatives:
$P(\Delta)(Q_{\lambda, x_0}(f)) = f$ weakly on $\mathbb{R}^n$. -/
theorem hasWeakPolyLaplacian_scaledPolyLaplacianRightInverse_toLp {n : ℕ} (hn : 1 ≤ n)
    {lam : ℝ} (hlam : 0 < lam) (x₀ : EuclideanSpace ℝ (Fin n))
    {P : Polynomial ℂ} (hP : P.Monic)
    {f : EuclideanSpace ℝ (Fin n) → ℂ}
    (hf : MemLp f 2 (Complex.expWeightMeasure volume (scaledGaussianWeight lam x₀))) :
    HasWeakPolyLaplacian P (scaledPolyLaplacianRightInverse hn hlam x₀ hP (hf.toLp f)) f := by
  have h := hasWeakPolyLaplacian_scaledPolyLaplacianRightInverse hn hlam x₀ hP (hf.toLp f)
  have hae : (hf.toLp f : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume] f :=
    (Complex.ae_expWeightMeasure_iff (measurable_scaledGaussianWeight lam x₀)).mp hf.coeFn_toLp
  exact h.congr_ae EventuallyEq.rfl hae

/-- Operator norm estimate $\|Q_{\lambda, x_0}\| \le \frac{1}{\lambda^m (8n)^{m/2}}$ for
`scaledPolyLaplacianRightInverse`, where $m = \mathrm{natDegree}(P)$. -/
theorem norm_scaledPolyLaplacianRightInverse_le {n : ℕ} (hn : 1 ≤ n)
    {lam : ℝ} (hlam : 0 < lam) (x₀ : EuclideanSpace ℝ (Fin n))
    {P : Polynomial ℂ} (hP : P.Monic) :
    ‖scaledPolyLaplacianRightInverse hn hlam x₀ hP‖ ≤
      1 / (lam ^ P.natDegree * (8 * (n : ℝ)) ^ ((P.natDegree : ℝ) / 2)) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun f ↦ ?_
  let g_lp := toUnitGaussianLpCLM hlam x₀ f
  let Q_unit := polyLaplacianRightInverse hn (monic_rescaledMonicPoly hlam hP)
  let v_lp := Q_unit g_lp
  have happly : scaledPolyLaplacianRightInverse hn hlam x₀ hP f =
      (((lam : ℂ) ^ P.natDegree)⁻¹) • fromUnitGaussianLpCLM hlam x₀ v_lp := rfl
  have hjac_pos : 0 < √((√lam) ^ n) :=
    Real.sqrt_pos.mpr (pow_pos (Real.sqrt_pos.mpr hlam) n)
  have hnorm_S : ‖fromUnitGaussianLpCLM hlam x₀ v_lp‖ =
      (√((√lam) ^ n))⁻¹ * ‖v_lp‖ := norm_fromUnitGaussianLpCLM_apply hlam x₀ v_lp
  have hnorm_T : ‖g_lp‖ = √((√lam) ^ n) * ‖f‖ := norm_toUnitGaussianLpCLM_apply hlam x₀ f
  have hQ_bound : ‖Q_unit‖ ≤ 1 / (8 * (n : ℝ)) ^ ((P.natDegree : ℝ) / 2) := by
    simpa only [natDegree_rescaledMonicPoly hlam P] using
      norm_polyLaplacianRightInverse_le hn (monic_rescaledMonicPoly hlam hP)
  have hv_le : ‖v_lp‖ ≤
      (1 / (8 * (n : ℝ)) ^ ((P.natDegree : ℝ) / 2)) * (√((√lam) ^ n) * ‖f‖) := by
    calc ‖v_lp‖ ≤ ‖Q_unit‖ * ‖g_lp‖ := Q_unit.le_opNorm g_lp
      _ = ‖Q_unit‖ * (√((√lam) ^ n) * ‖f‖) := by rw [hnorm_T]
      _ ≤ (1 / (8 * (n : ℝ)) ^ ((P.natDegree : ℝ) / 2)) * (√((√lam) ^ n) * ‖f‖) :=
          mul_le_mul_of_nonneg_right hQ_bound (by positivity)
  rw [happly, norm_smul, norm_inv, norm_pow, Complex.norm_of_nonneg hlam.le, hnorm_S]
  calc (lam ^ P.natDegree)⁻¹ * ((√((√lam) ^ n))⁻¹ * ‖v_lp‖)
      ≤ (lam ^ P.natDegree)⁻¹ *
          ((√((√lam) ^ n))⁻¹ *
            ((1 / (8 * (n : ℝ)) ^ ((P.natDegree : ℝ) / 2)) *
              (√((√lam) ^ n) * ‖f‖))) := by
          gcongr
    _ = (1 / (lam ^ P.natDegree * (8 * (n : ℝ)) ^ ((P.natDegree : ℝ) / 2))) * ‖f‖ := by
          have hcancel : (√((√lam) ^ n))⁻¹ * √((√lam) ^ n) = 1 :=
            inv_mul_cancel₀ hjac_pos.ne'
          rw [one_div, one_div, mul_inv]
          linear_combination
            (lam ^ P.natDegree)⁻¹ *
              ((8 * (n : ℝ)) ^ ((P.natDegree : ℝ) / 2))⁻¹ * ‖f‖ * hcancel

/-- Pointwise squared `Lp` norm estimate
$\|Q_{\lambda, x_0} f\|^2 \le \frac{1}{\lambda^{2m} (8n)^m} \|f\|^2$ for
`scaledPolyLaplacianRightInverse`. -/
theorem norm_scaledPolyLaplacianRightInverse_apply_sq_le {n : ℕ} (hn : 1 ≤ n)
    {lam : ℝ} (hlam : 0 < lam) (x₀ : EuclideanSpace ℝ (Fin n))
    {P : Polynomial ℂ} (hP : P.Monic)
    (f : Lp ℂ 2 (Complex.expWeightMeasure volume (scaledGaussianWeight lam x₀))) :
    ‖scaledPolyLaplacianRightInverse hn hlam x₀ hP f‖ ^ 2 ≤
      (1 / (lam ^ (2 * P.natDegree) * (8 * (n : ℝ)) ^ P.natDegree)) * ‖f‖ ^ 2 := by
  have ha : (0 : ℝ) ≤ 8 * (n : ℝ) := by positivity
  have hle : ‖scaledPolyLaplacianRightInverse hn hlam x₀ hP f‖ ≤
      (1 / (lam ^ P.natDegree * (8 * (n : ℝ)) ^ ((P.natDegree : ℝ) / 2))) * ‖f‖ :=
    (ContinuousLinearMap.le_opNorm _ f).trans
      (mul_le_mul_of_nonneg_right (norm_scaledPolyLaplacianRightInverse_le hn hlam x₀ hP)
        (norm_nonneg f))
  have hrpow_sq : ((8 * (n : ℝ)) ^ ((P.natDegree : ℝ) / 2)) ^ 2 =
      (8 * (n : ℝ)) ^ P.natDegree := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul ha]
    have hexp : (P.natDegree : ℝ) / 2 * (2 : ℕ) = (P.natDegree : ℝ) := by push_cast; ring
    rw [hexp, Real.rpow_natCast]
  have hlam_sq : (lam ^ P.natDegree) ^ 2 = lam ^ (2 * P.natDegree) := by
    rw [← pow_mul, mul_comm P.natDegree 2]
  calc ‖scaledPolyLaplacianRightInverse hn hlam x₀ hP f‖ ^ 2
      ≤ ((1 / (lam ^ P.natDegree * (8 * (n : ℝ)) ^ ((P.natDegree : ℝ) / 2))) * ‖f‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hle 2
    _ = (1 / (lam ^ (2 * P.natDegree) * (8 * (n : ℝ)) ^ P.natDegree)) * ‖f‖ ^ 2 := by
        rw [mul_pow, one_div_pow, mul_pow, hlam_sq, hrpow_sq]

/-- Injectivity of `scaledPolyLaplacianRightInverse`: because $P(\Delta)(Q_{\lambda, x_0} f) = f$
weakly, $Q_{\lambda, x_0}$ has trivial kernel on
`Lp ℂ 2 (Complex.expWeightMeasure volume (scaledGaussianWeight lam x₀))`. -/
theorem scaledPolyLaplacianRightInverse_injective {n : ℕ} (hn : 1 ≤ n)
    {lam : ℝ} (hlam : 0 < lam) (x₀ : EuclideanSpace ℝ (Fin n))
    {P : Polynomial ℂ} (hP : P.Monic) :
    Function.Injective (scaledPolyLaplacianRightInverse hn hlam x₀ hP) := fun f₁ f₂ h12 ↦ by
  have hw1 := hasWeakPolyLaplacian_scaledPolyLaplacianRightInverse hn hlam x₀ hP f₁
  have hw2 := hasWeakPolyLaplacian_scaledPolyLaplacianRightInverse hn hlam x₀ hP f₂
  rw [h12] at hw1
  have hae_vol : (f₁ : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume] f₂ := hw1.ae_eq hw2
  exact Lp.ext
    ((Complex.ae_expWeightMeasure_iff (measurable_scaledGaussianWeight lam x₀)).mpr hae_vol)

end ScaledGaussianSolvability

/-! ### 3. Concrete Non-Degenerate Intended-Domain Witnesses -/

section NonVacuityWitnesses

/-- General non-vacuity witness on $\mathbb{R}^n$ ($n \ge 1$) for $\lambda > 0$,
$x_0 \in \mathbb{R}^n$, and monic $P \in \mathbb{C}[X]$ of degree $m \ge 1$: there exist nonzero
data $f \in L^2(\mathbb{R}^n, e^{-\lambda \|x - x_0\|^2})$ and a nonzero weak solution
$u \in L^2(\mathbb{R}^n, e^{-\lambda \|x - x_0\|^2})$ of $P(\Delta)u = f$ with strictly positive
weighted $L^2$ energy satisfying the scaled Gaussian bound. -/
theorem exists_nonzero_weakPolyLaplacian_scaledGaussian {n : ℕ} (hn : 1 ≤ n)
    {lam : ℝ} (hlam : 0 < lam) (x₀ : EuclideanSpace ℝ (Fin n))
    {P : Polynomial ℂ} (hP : P.Monic) (hm : 1 ≤ P.natDegree) :
    ∃ f u : EuclideanSpace ℝ (Fin n) → ℂ,
      MemLp f 2 (Complex.expWeightMeasure volume (scaledGaussianWeight lam x₀)) ∧
      MemLp u 2 (Complex.expWeightMeasure volume (scaledGaussianWeight lam x₀)) ∧
      HasWeakPolyLaplacian P u f ∧
      0 < ∫ x, ‖u x‖ ^ 2 * Real.exp (-lam * ‖x - x₀‖ ^ 2) ∧
      ∫ x, ‖u x‖ ^ 2 * Real.exp (-lam * ‖x - x₀‖ ^ 2) ≤
        (1 / (lam ^ (2 * P.natDegree) * (8 * (n : ℝ)) ^ P.natDegree)) *
          ∫ x, ‖f x‖ ^ 2 * Real.exp (-lam * ‖x - x₀‖ ^ 2) := by
  let η : ContDiffBump x₀ := ⟨1, 2, zero_lt_one, one_lt_two⟩
  let f : EuclideanSpace ℝ (Fin n) → ℂ := fun x ↦ (η x : ℂ)
  have hf_smooth : ContDiff ℝ ∞ f := Complex.ofRealCLM.contDiff.comp η.contDiff
  have hf_cpt : HasCompactSupport f := η.hasCompactSupport.comp_left Complex.ofReal_zero
  have hf_mem : MemLp f 2 (Complex.expWeightMeasure volume (scaledGaussianWeight lam x₀)) :=
    Complex.memLp_two_expWeightMeasure_of_continuous_hasCompactSupport
      (continuous_scaledGaussianWeight lam x₀) hf_smooth.continuous hf_cpt
  obtain ⟨u, hu_mem, hu_weak, hu_le⟩ :=
    exists_weakPolyLaplacian_scaledGaussian hn hlam x₀ hP hm hf_mem
  refine ⟨f, u, hf_mem, hu_mem, hu_weak, ?_, hu_le⟩
  by_contra! hu_nonpos
  have hu_int_nonneg : 0 ≤ ∫ x, ‖u x‖ ^ 2 * Real.exp (-lam * ‖x - x₀‖ ^ 2) :=
    integral_nonneg fun _ ↦ mul_nonneg (sq_nonneg _) (Real.exp_nonneg _)
  have hu_int_zero : ∫ x, ‖u x‖ ^ 2 * Real.exp (-scaledGaussianWeight lam x₀ x) = 0 := by
    simpa only [scaledGaussianWeight_apply, ← neg_mul] using le_antisymm hu_nonpos hu_int_nonneg
  have hu_mem_int := ((Complex.memLp_two_expWeightMeasure_iff
    (measurable_scaledGaussianWeight lam x₀)).mp hu_mem).2
  have hu_ae_zero_w :
      (fun x ↦ ‖u x‖ ^ 2 * Real.exp (-scaledGaussianWeight lam x₀ x)) =ᵐ[volume] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae
      (ae_of_all _ fun _ ↦ mul_nonneg (sq_nonneg _) (Real.exp_nonneg _)) hu_mem_int).mp hu_int_zero
  have hu_ae_zero : u =ᵐ[volume] 0 := by
    filter_upwards [hu_ae_zero_w] with x hx
    have hmul : ‖u x‖ ^ 2 * Real.exp (-scaledGaussianWeight lam x₀ x) = 0 := hx
    rcases mul_eq_zero.mp hmul with hsq | hexp
    · exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    · exact absurd hexp (Real.exp_ne_zero _)
  have h0_weak : HasWeakPolyLaplacian P (0 : EuclideanSpace ℝ (Fin n) → ℂ) 0 :=
    hasWeakPolyLaplacian_iff.mpr ⟨memLpLoc_zero, memLpLoc_zero, fun ϕ _ _ ↦ by simp⟩
  have hf_ae_zero : f =ᵐ[volume] 0 :=
    (hu_weak.congr_ae hu_ae_zero EventuallyEq.rfl).ae_eq h0_weak
  have hf_int_zero : ∫ x, ‖f x‖ ^ 2 * Real.exp (-lam * ‖x - x₀‖ ^ 2) = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hf_ae_zero] with x hx
    have hfx : f x = 0 := hx
    simp [hfx]
  have hf_pos : 0 < ∫ x, ‖f x‖ ^ 2 * Real.exp (-lam * ‖x - x₀‖ ^ 2) := by
    have hcont : Continuous (fun x ↦ ‖f x‖ ^ 2 * Real.exp (-lam * ‖x - x₀‖ ^ 2)) :=
      (hf_smooth.continuous.norm.pow 2).mul
        (Real.continuous_exp.comp
          (continuous_const.mul ((continuous_id.sub continuous_const).norm.pow 2)))
    have hcpt : HasCompactSupport (fun x ↦ ‖f x‖ ^ 2 * Real.exp (-lam * ‖x - x₀‖ ^ 2)) :=
      ((hf_cpt.comp_left norm_zero).comp_left (zero_pow two_ne_zero)).mul_right
    have hx₀ : ‖f x₀‖ ^ 2 * Real.exp (-lam * ‖x₀ - x₀‖ ^ 2) ≠ 0 := by
      have hη0 : η x₀ = 1 := η.one_of_mem_closedBall (mem_closedBall_self zero_le_one)
      simp [f, hη0]
    exact hcont.integral_pos_of_hasCompactSupport_nonneg_ne_zero hcpt
      (fun _ ↦ mul_nonneg (sq_nonneg _) (Real.exp_nonneg _)) hx₀
  linarith

/-- Concrete non-degenerate witness on `EuclideanSpace ℝ (Fin 2)` ($n = 2$) at scale $\lambda = 3$,
shifted center $x_0 = e_0$, and complex degree-$2$ monic polynomial
$P(X) = X^2 + (1 + i) X + 2$: simultaneously verifies monicity, $\mathrm{natDegree}(P) = 2$, and
existence of nonzero $f, u \in L^2(\mathbb{R}^2, e^{-3 \|x - e_0\|^2})$ solving $P(\Delta)u = f$
weakly with $0 < \int_{\mathbb{R}^2} |u(x)|^2 e^{-3 \|x - e_0\|^2}\,dx \le
\frac{1}{3^4 \cdot 16^2} \int_{\mathbb{R}^2} |f(x)|^2 e^{-3 \|x - e_0\|^2}\,dx$. -/
theorem exists_nonzero_weakPolyLaplacian_scaledGaussian_fin_two :
    (Polynomial.X ^ 2 + Polynomial.C (1 + Complex.I) * Polynomial.X +
      Polynomial.C (2 : ℂ)).Monic ∧
    (Polynomial.X ^ 2 + Polynomial.C (1 + Complex.I) * Polynomial.X +
      Polynomial.C (2 : ℂ)).natDegree = 2 ∧
    ∃ f u : EuclideanSpace ℝ (Fin 2) → ℂ,
      MemLp f 2
        (Complex.expWeightMeasure volume
          (scaledGaussianWeight 3 (EuclideanSpace.single 0 (1 : ℝ)))) ∧
      MemLp u 2
        (Complex.expWeightMeasure volume
          (scaledGaussianWeight 3 (EuclideanSpace.single 0 (1 : ℝ)))) ∧
      HasWeakPolyLaplacian
        (Polynomial.X ^ 2 + Polynomial.C (1 + Complex.I) * Polynomial.X +
          Polynomial.C (2 : ℂ)) u f ∧
      0 < ∫ x, ‖u x‖ ^ 2 *
        Real.exp (-3 * ‖x - EuclideanSpace.single 0 (1 : ℝ)‖ ^ 2) ∧
      ∫ x, ‖u x‖ ^ 2 *
        Real.exp (-3 * ‖x - EuclideanSpace.single 0 (1 : ℝ)‖ ^ 2) ≤
        (1 / (3 ^ 4 * 16 ^ 2)) *
          ∫ x, ‖f x‖ ^ 2 *
            Real.exp (-3 * ‖x - EuclideanSpace.single 0 (1 : ℝ)‖ ^ 2) := by
  let Q : Polynomial ℂ :=
    Polynomial.C (1 + Complex.I) * Polynomial.X + Polynomial.C (2 : ℂ)
  have hdeg_Q : Q.degree < (2 : ℕ) :=
    (Polynomial.degree_add_le _ _).trans_lt <| max_lt
      ((Polynomial.degree_C_mul_X_le (1 + Complex.I)).trans_lt (by decide))
      (Polynomial.degree_C_le.trans_lt (by decide))
  have hP_eq :
      Polynomial.X ^ 2 + Polynomial.C (1 + Complex.I) * Polynomial.X + Polynomial.C (2 : ℂ) =
        Polynomial.X ^ 2 + Q :=
    add_assoc _ _ _
  have hP_monic :
      (Polynomial.X ^ 2 + Polynomial.C (1 + Complex.I) * Polynomial.X +
        Polynomial.C (2 : ℂ)).Monic := by
    rw [hP_eq]
    exact Polynomial.monic_X_pow_add hdeg_Q
  have hP_deg :
      (Polynomial.X ^ 2 + Polynomial.C (1 + Complex.I) * Polynomial.X +
        Polynomial.C (2 : ℂ)).natDegree = 2 := by
    rw [hP_eq, Polynomial.natDegree_add_eq_left_of_degree_lt, Polynomial.natDegree_X_pow]
    rwa [Polynomial.degree_X_pow]
  refine ⟨hP_monic, hP_deg, ?_⟩
  obtain ⟨f, u, hf, hu, hweak, hpos, hle⟩ :=
    exists_nonzero_weakPolyLaplacian_scaledGaussian (by decide : 1 ≤ 2) (by norm_num : (0 : ℝ) < 3)
      (EuclideanSpace.single 0 (1 : ℝ)) hP_monic (by omega : 1 ≤ _)
  rw [hP_deg] at hle
  refine ⟨f, u, hf, hu, hweak, hpos, hle.trans_eq ?_⟩
  norm_num

end NonVacuityWitnesses

end Papers.arxiv_2106_03938
