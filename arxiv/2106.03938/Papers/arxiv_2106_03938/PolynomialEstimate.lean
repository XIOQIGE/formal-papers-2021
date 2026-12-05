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

public import PaperLib.Analysis.Harmonic.Polyharmonic
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Monic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2106_03938.GaussianCommutator
public import Papers.arxiv_2106_03938.ShiftedGaussian
public import Papers.arxiv_2106_03938.WeightedAdjoint

import PaperLib.Analysis.SeveralComplexVariablesDbar.FriedrichsApproximation.WeightedSpace
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-!
# Gaussian $L^2$ Estimates and Bounded Right Inverses for Polynomials of the Laplacian

Building on `Papers.«arxiv-2106.03938».ShiftedGaussian`, this module establishes the global
weighted $L^2(\mathbb{R}^n, e^{-\|x\|^2})$ solvability estimate and constructs explicit bounded
$\mathbb{C}$-linear right inverses for monic polynomials $P(\Delta)$ of the Laplace operator on
$\mathbb{R}^n$ ($n \ge 1$) under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2106.03938».polyLaplacian`, `Papers.«arxiv-2106.03938».HasWeakPolyLaplacian`:
  classical action $P(\Delta)\phi = \sum_k a_k \Delta^k \phi$ of a complex polynomial $P \in
  \mathbb{C}[X]$ on functions on $\mathbb{R}^n$, together with the distributional equation
  $\int_{\mathbb{R}^n} u \, P(\Delta)\phi\,dx = \int_{\mathbb{R}^n} f \phi\,dx$ for
  $u, f \in L^2_{\mathrm{loc}}(\mathbb{R}^n)$ (`MeasureTheory.MemLpLoc`), constant/identity laws
  (`hasWeakPolyLaplacian_one_of_memLpLoc`, `hasWeakPolyLaplacian_C_of_memLpLoc`), classical $C^{2m}$
  consistency (`hasWeakPolyLaplacian_of_contDiff`), and the distributional factorization law
  (`HasWeakPolyLaplacian.mul`).
* `Papers.«arxiv-2106.03938».exists_weakPolyLaplacian_gaussian`,
  `Papers.«arxiv-2106.03938».exists_weakPolyLaplacian_gaussian_of_monic`,
  `Papers.«arxiv-2106.03938».exists_weakPolyLaplacian_gaussian_weightedNorm`: global existence of
  weak solutions $u \in L^2(\mathbb{R}^n, e^{-\|x\|^2})$ to $P(\Delta)u = f$ with norm estimate
  $\int_{\mathbb{R}^n} |u|^2 e^{-\|x\|^2}\,dx \le \frac{1}{(8n)^m}
  \int_{\mathbb{R}^n} |f|^2 e^{-\|x\|^2}\,dx$ for monic $P \in \mathbb{C}[X]$ of degree $m$.
* `Papers.«arxiv-2106.03938».polyLaplacianRightInverse`,
  `Papers.«arxiv-2106.03938».laplacianRightInverse`: bounded $\mathbb{C}$-linear right inverses
  $Q$ and $Q_0$ on `Lp ℂ 2 (Complex.expWeightMeasure volume (gaussianWeight n))` satisfying
  $P(\Delta)(Qf) = f$ weakly (`hasWeakPolyLaplacian_polyLaplacianRightInverse`), injectivity
  (`polyLaplacianRightInverse_injective`), and $\|Q\| \le 1 / (8n)^{m/2}$
  (`norm_polyLaplacianRightInverse_le`).
* `Papers.«arxiv-2106.03938».exists_nonzero_weakPolyLaplacian_gaussian`: non-vacuity witness on
  $\mathbb{R}^n$ ($n \ge 1$) for monic $P \in \mathbb{C}[X]$ of degree $m \ge 1$.

## Source correspondence

* Polynomial operator $P(\Delta)$ and Section 3 factorization (`\label{th1.1}`,
  `main.tex`, lines 99--110, 381--415): `polyLaplacian`,
  `polyLaplacian_monic_eq`, `HasWeakPolyLaplacian`, `hasWeakPolyLaplacian_one_of_memLpLoc`,
  `hasWeakPolyLaplacian_C_of_memLpLoc`, `HasWeakPolyLaplacian.mul`, `monic_eq_prod_X_add_C`,
  `exists_weakPolyLaplacian_gaussian_of_monic`, and `exists_weakPolyLaplacian_gaussian`.
* Bounded linear right inverses $Q$ and $Q_0$ (lines 112--118):
  `polyLaplacianRightInverse`, `hasWeakPolyLaplacian_polyLaplacianRightInverse`,
  `norm_polyLaplacianRightInverse_le`, `laplacianRightInverse`,
  `hasWeakLaplacian_laplacianRightInverse`, `norm_laplacianRightInverse_le`, and
  `polyLaplacianRightInverse_X`.

## Formalization notes

None.
-/

public section

open ComplexConjugate Filter Function InnerProductSpace Laplacian MeasureTheory Metric Polynomial
  Set TopologicalSpace
open scoped ContDiff Topology

namespace Papers.arxiv_2106_03938

private lemma continuous_gaussianWeight (n : ℕ) : Continuous (gaussianWeight n) :=
  (contDiff_gaussianWeight n (k := ∞)).continuous

private lemma measurable_gaussianWeight (n : ℕ) : Measurable (gaussianWeight n) :=
  (continuous_gaussianWeight n).measurable

private lemma natCast_le_infty (m : ℕ) : (m : WithTop ℕ∞) ≤ ∞ := by
  change ((m : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞)
  exact WithTop.coe_le_coe.mpr le_top

private lemma infty_add_natCast_le_infty (m : ℕ) : (∞ : WithTop ℕ∞) + (m : ℕ) ≤ ∞ := by
  change ((⊤ : ℕ∞) : WithTop ℕ∞) + ((m : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞)
  rw [← WithTop.coe_add, top_add]

/-! ### 1. Polynomials of the Laplace Operator $P(\Delta)$ and Distributional Solutions -/

section PolyLaplacian

/-- Classical polynomial differential operator $P(\Delta)\phi(x) = \sum_{k} a_k \Delta^k \phi(x)$
associated with $P = \sum_k a_k X^k \in \mathbb{C}[X]$ acting on
$\phi : \mathbb{R}^n \to \mathbb{C}$. -/
noncomputable def polyLaplacian {n : ℕ} (P : Polynomial ℂ)
    (ϕ : EuclideanSpace ℝ (Fin n) → ℂ) : EuclideanSpace ℝ (Fin n) → ℂ :=
  fun x ↦ P.sum fun k c ↦ c * InnerProductSpace.iteratedLaplacian k ϕ x

/-- Defining formula for `polyLaplacian`. -/
theorem polyLaplacian_def {n : ℕ} (P : Polynomial ℂ) (ϕ : EuclideanSpace ℝ (Fin n) → ℂ) :
    polyLaplacian P ϕ =
      fun x ↦ P.sum fun k c ↦ c * InnerProductSpace.iteratedLaplacian k ϕ x := by rfl

/-- Pointwise evaluation of `polyLaplacian`. -/
@[grind =]
theorem polyLaplacian_apply {n : ℕ} (P : Polynomial ℂ)
    (ϕ : EuclideanSpace ℝ (Fin n) → ℂ) (x : EuclideanSpace ℝ (Fin n)) :
    polyLaplacian P ϕ x = P.sum fun k c ↦ c * InnerProductSpace.iteratedLaplacian k ϕ x := by rfl

/-- Expansion of `polyLaplacian P ϕ x` as a finite sum over `Finset.range (P.natDegree + 1)`. -/
theorem polyLaplacian_eq_sum_range_natDegree_succ {n : ℕ} (P : Polynomial ℂ)
    (ϕ : EuclideanSpace ℝ (Fin n) → ℂ) (x : EuclideanSpace ℝ (Fin n)) :
    polyLaplacian P ϕ x =
      ∑ k ∈ Finset.range (P.natDegree + 1),
        P.coeff k * InnerProductSpace.iteratedLaplacian k ϕ x :=
  Polynomial.sum_eq_of_subset _ (fun _ ↦ zero_mul _) supp_subset_range_natDegree_succ

/-- Explicit monic polynomial expansion
$P(\Delta)\phi = \Delta^m \phi + \sum_{k=0}^{m-1} a_k \Delta^k \phi$ for monic $P \in \mathbb{C}[X]$
of degree $m = \mathrm{natDegree}(P)$. -/
theorem polyLaplacian_monic_eq {n : ℕ} {P : Polynomial ℂ} (hP : P.Monic)
    (ϕ : EuclideanSpace ℝ (Fin n) → ℂ) (x : EuclideanSpace ℝ (Fin n)) :
    polyLaplacian P ϕ x =
      InnerProductSpace.iteratedLaplacian P.natDegree ϕ x +
        ∑ k ∈ Finset.range P.natDegree,
          P.coeff k * InnerProductSpace.iteratedLaplacian k ϕ x := by
  rw [polyLaplacian_eq_sum_range_natDegree_succ, Finset.sum_range_succ, coeff_natDegree,
    hP.leadingCoeff, one_mul, add_comm]

/-- The zero polynomial gives the zero operator. -/
@[simp]
theorem polyLaplacian_zero_left {n : ℕ} (ϕ : EuclideanSpace ℝ (Fin n) → ℂ) :
    polyLaplacian 0 ϕ = 0 := by ext x; simp [polyLaplacian]

/-- Every polynomial of the Laplacian maps the zero function to zero. -/
@[simp]
theorem polyLaplacian_zero_right {n : ℕ} (P : Polynomial ℂ) :
    polyLaplacian P (0 : EuclideanSpace ℝ (Fin n) → ℂ) = 0 := by
  ext x; simp [polyLaplacian, Polynomial.sum_def, InnerProductSpace.iteratedLaplacian_zero_fun]

/-- Action of a monomial $c X^k$ via $c \Delta^k$. -/
theorem polyLaplacian_monomial {n : ℕ} (k : ℕ) (c : ℂ) (ϕ : EuclideanSpace ℝ (Fin n) → ℂ) :
    polyLaplacian (Polynomial.monomial k c) ϕ =
      fun x ↦ c * InnerProductSpace.iteratedLaplacian k ϕ x := by
  ext x
  rw [polyLaplacian_apply,
    sum_monomial_index c (fun j a ↦ a * InnerProductSpace.iteratedLaplacian j ϕ x) (zero_mul _)]

/-- A constant polynomial $C(c)$ acts by pointwise multiplication by $c$. -/
@[simp]
theorem polyLaplacian_C {n : ℕ} (c : ℂ) (ϕ : EuclideanSpace ℝ (Fin n) → ℂ) :
    polyLaplacian (Polynomial.C c) ϕ = fun x ↦ c * ϕ x := by
  ext x
  rw [polyLaplacian_apply,
    sum_C_index (f := fun j a ↦ a * InnerProductSpace.iteratedLaplacian j ϕ x) (zero_mul _),
    InnerProductSpace.iteratedLaplacian_zero]

/-- The identity polynomial $1$ acts as the identity operator. -/
@[simp]
theorem polyLaplacian_one {n : ℕ} (ϕ : EuclideanSpace ℝ (Fin n) → ℂ) :
    polyLaplacian 1 ϕ = ϕ := by
  rw [← Polynomial.C_1, polyLaplacian_C]; ext x; exact one_mul (ϕ x)

/-- The indeterminate $X$ acts as the Laplacian $\Delta$. -/
@[simp]
theorem polyLaplacian_X {n : ℕ} (ϕ : EuclideanSpace ℝ (Fin n) → ℂ) :
    polyLaplacian Polynomial.X ϕ = Δ ϕ := by
  ext x
  rw [polyLaplacian_apply,
    sum_X_index (f := fun j a ↦ a * InnerProductSpace.iteratedLaplacian j ϕ x) (zero_mul _),
    one_mul, InnerProductSpace.iteratedLaplacian_one]

/-- Pure powers $X^k$ act as the iterated Laplacian $\Delta^k$. -/
@[simp]
theorem polyLaplacian_X_pow {n : ℕ} (k : ℕ) (ϕ : EuclideanSpace ℝ (Fin n) → ℂ) :
    polyLaplacian (Polynomial.X ^ k) ϕ = InnerProductSpace.iteratedLaplacian k ϕ := by
  have hmon : (Polynomial.X : Polynomial ℂ) ^ k = Polynomial.monomial k 1 := by
    rw [← C_mul_X_pow_eq_monomial, C_1, one_mul]
  rw [hmon, polyLaplacian_monomial]; ext x; exact one_mul _

/-- Additivity of `polyLaplacian` in the polynomial argument. -/
theorem polyLaplacian_add_left {n : ℕ} (P Q : Polynomial ℂ)
    (ϕ : EuclideanSpace ℝ (Fin n) → ℂ) :
    polyLaplacian (P + Q) ϕ = polyLaplacian P ϕ + polyLaplacian Q ϕ := by
  ext x; exact sum_add_index P Q _ (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)

/-- Complex scalar homogeneity of `polyLaplacian` in the polynomial argument. -/
theorem polyLaplacian_smul_left {n : ℕ} (c : ℂ) (P : Polynomial ℂ)
    (ϕ : EuclideanSpace ℝ (Fin n) → ℂ) :
    polyLaplacian (c • P) ϕ = c • polyLaplacian P ϕ := by
  ext x
  rw [polyLaplacian_apply, Pi.smul_apply,
    sum_smul_index P c (fun j a ↦ a * InnerProductSpace.iteratedLaplacian j ϕ x)
      (fun _ ↦ zero_mul _),
    polyLaplacian_apply, P.smul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by dsimp; ring

/-- Left multiplication by $C(c)$ scales `polyLaplacian` by $c$. -/
theorem polyLaplacian_C_mul {n : ℕ} (c : ℂ) (P : Polynomial ℂ)
    (ϕ : EuclideanSpace ℝ (Fin n) → ℂ) :
    polyLaplacian (Polynomial.C c * P) ϕ = c • polyLaplacian P ϕ := by
  rw [← Polynomial.smul_eq_C_mul]; exact polyLaplacian_smul_left c P ϕ

/-- Negation in the polynomial argument of `polyLaplacian`. -/
theorem polyLaplacian_neg_left {n : ℕ} (P : Polynomial ℂ)
    (ϕ : EuclideanSpace ℝ (Fin n) → ℂ) :
    polyLaplacian (-P) ϕ = -polyLaplacian P ϕ := by
  simpa using polyLaplacian_smul_left (-1 : ℂ) P ϕ

/-- Subtraction in the polynomial argument of `polyLaplacian`. -/
theorem polyLaplacian_sub_left {n : ℕ} (P Q : Polynomial ℂ)
    (ϕ : EuclideanSpace ℝ (Fin n) → ℂ) :
    polyLaplacian (P - Q) ϕ = polyLaplacian P ϕ - polyLaplacian Q ϕ := by
  rw [sub_eq_add_neg, polyLaplacian_add_left, polyLaplacian_neg_left, ← sub_eq_add_neg]

/-- Linear shift $X + C(\xi)$ acts as $\Delta \phi + \xi \phi$. -/
theorem polyLaplacian_X_add_C {n : ℕ} (ξ : ℂ) (ϕ : EuclideanSpace ℝ (Fin n) → ℂ) :
    polyLaplacian (Polynomial.X + Polynomial.C ξ) ϕ = fun x ↦ Δ ϕ x + ξ * ϕ x := by
  rw [polyLaplacian_add_left, polyLaplacian_X, polyLaplacian_C]; rfl

/-- Action of $P(\Delta)$ on a constant function multiplies by $P(0)$. -/
theorem polyLaplacian_const {n : ℕ} (P : Polynomial ℂ) (a : ℂ) :
    polyLaplacian P (fun _ : EuclideanSpace ℝ (Fin n) ↦ a) = fun _ ↦ P.eval 0 * a := by
  induction P using Polynomial.induction_on' with
  | add P₁ P₂ ih₁ ih₂ =>
    rw [polyLaplacian_add_left, ih₁, ih₂, eval_add]; ext x; simp [add_mul]
  | monomial k c =>
    cases k with
    | zero => rw [monomial_zero_left, polyLaplacian_C, eval_C]
    | succ k =>
      rw [polyLaplacian_monomial, eval_monomial, zero_pow (Nat.succ_ne_zero k), mul_zero, zero_mul,
        InnerProductSpace.iteratedLaplacian_const (by omega) a]
      ext x; simp

/-- Local congruence of `polyLaplacian` on neighborhoods. -/
theorem polyLaplacian_congr_nhds {n : ℕ} (P : Polynomial ℂ)
    {ϕ₁ ϕ₂ : EuclideanSpace ℝ (Fin n) → ℂ} {x : EuclideanSpace ℝ (Fin n)}
    (h : ϕ₁ =ᶠ[𝓝 x] ϕ₂) :
    polyLaplacian P ϕ₁ =ᶠ[𝓝 x] polyLaplacian P ϕ₂ := by
  have hall : ∀ᶠ y in 𝓝 x, ∀ k ∈ P.support,
      InnerProductSpace.iteratedLaplacian k ϕ₁ y =
        InnerProductSpace.iteratedLaplacian k ϕ₂ y :=
    (Filter.eventually_all_finset P.support).mpr fun k _ ↦
      InnerProductSpace.iteratedLaplacian_congr_nhds k h
  filter_upwards [hall] with y hy
  simp only [polyLaplacian_apply, Polynomial.sum_def]
  exact Finset.sum_congr rfl fun k hk ↦ by rw [hy k hk]

/-- Finite-order $C^m$ regularity of `polyLaplacian P ϕ`: applying $P(\Delta)$ lowers `ContDiff`
regularity by $2 \cdot \mathrm{natDegree}(P)$. -/
theorem contDiff_polyLaplacian_of_le {n : ℕ} {m l : WithTop ℕ∞}
    (P : Polynomial ℂ) {ϕ : EuclideanSpace ℝ (Fin n) → ℂ}
    (hϕ : ContDiff ℝ m ϕ) (hl : l + (2 * P.natDegree : ℕ) ≤ m) :
    ContDiff ℝ l (polyLaplacian P ϕ) := by
  have hfn : polyLaplacian P ϕ =
      fun x ↦ ∑ k ∈ Finset.range (P.natDegree + 1),
        P.coeff k * InnerProductSpace.iteratedLaplacian k ϕ x :=
    funext (polyLaplacian_eq_sum_range_natDegree_succ P ϕ)
  rw [hfn]
  refine ContDiff.sum fun k hk ↦ contDiff_const.mul (hϕ.iteratedLaplacian ?_)
  have hk_le : 2 * k ≤ 2 * P.natDegree := by have := Finset.mem_range.mp hk; omega
  exact (add_le_add_right (Nat.cast_le.mpr hk_le) l).trans hl

/-- Smoothness ($C^\infty$) is preserved by `polyLaplacian P`. -/
theorem contDiff_polyLaplacian {n : ℕ} (P : Polynomial ℂ)
    {ϕ : EuclideanSpace ℝ (Fin n) → ℂ} (hϕ : ContDiff ℝ ∞ ϕ) :
    ContDiff ℝ ∞ (polyLaplacian P ϕ) :=
  contDiff_polyLaplacian_of_le P hϕ (infty_add_natCast_le_infty _)

private lemma hasCompactSupport_iteratedLaplacian {n : ℕ} (k : ℕ)
    {ϕ : EuclideanSpace ℝ (Fin n) → ℂ} (hϕc : HasCompactSupport ϕ) :
    HasCompactSupport (InnerProductSpace.iteratedLaplacian k ϕ) := by
  induction k with
  | zero => rwa [InnerProductSpace.iteratedLaplacian_zero]
  | succ k ih => rw [InnerProductSpace.iteratedLaplacian_succ]; exact ih.laplacian

private lemma hasCompactSupport_finset_sum {n : ℕ} {ι : Type*} (s : Finset ι)
    (F : ι → EuclideanSpace ℝ (Fin n) → ℂ) (hF : ∀ i ∈ s, HasCompactSupport (F i)) :
    HasCompactSupport (fun x ↦ ∑ i ∈ s, F i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact (HasCompactSupport.zero : HasCompactSupport (0 : EuclideanSpace ℝ (Fin n) → ℂ))
  | insert a s ha ih =>
    have hfn : (fun x ↦ ∑ i ∈ insert a s, F i x) = F a + fun x ↦ ∑ i ∈ s, F i x := by
      ext x; simp [Finset.sum_insert ha]
    rw [hfn]
    exact (hF a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))

/-- Compact support is preserved by `polyLaplacian P` (with no smoothness assumption needed). -/
theorem hasCompactSupport_polyLaplacian {n : ℕ} (P : Polynomial ℂ)
    {ϕ : EuclideanSpace ℝ (Fin n) → ℂ} (hϕc : HasCompactSupport ϕ) :
    HasCompactSupport (polyLaplacian P ϕ) := by
  have hfn : polyLaplacian P ϕ =
      fun x ↦ ∑ k ∈ P.support, P.coeff k * InnerProductSpace.iteratedLaplacian k ϕ x := rfl
  rw [hfn]
  exact hasCompactSupport_finset_sum P.support _ fun k _ ↦
    (hasCompactSupport_iteratedLaplacian k hϕc).mul_left

private lemma iteratedLaplacian_add_of_contDiff {n : ℕ} (k : ℕ)
    {ϕ₁ ϕ₂ : EuclideanSpace ℝ (Fin n) → ℂ}
    (h₁ : ContDiff ℝ ∞ ϕ₁) (h₂ : ContDiff ℝ ∞ ϕ₂) :
    InnerProductSpace.iteratedLaplacian k (ϕ₁ + ϕ₂) =
      InnerProductSpace.iteratedLaplacian k ϕ₁ + InnerProductSpace.iteratedLaplacian k ϕ₂ := by
  ext x
  exact (InnerProductSpace.iteratedLaplacian_add_nhds
    (h₁.of_le (natCast_le_infty _)).contDiffAt
    (h₂.of_le (natCast_le_infty _)).contDiffAt).eq_of_nhds

private lemma iteratedLaplacian_const_smul_of_contDiff {n : ℕ} (k : ℕ) (c : ℂ)
    {ϕ : EuclideanSpace ℝ (Fin n) → ℂ} (hϕ : ContDiff ℝ ∞ ϕ) :
    InnerProductSpace.iteratedLaplacian k (c • ϕ) =
      c • InnerProductSpace.iteratedLaplacian k ϕ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [InnerProductSpace.iteratedLaplacian_succ, ih, InnerProductSpace.iteratedLaplacian_succ]
    ext x
    have hk_top : ContDiff ℝ ∞ (InnerProductSpace.iteratedLaplacian k ϕ) :=
      hϕ.iteratedLaplacian (infty_add_natCast_le_infty _)
    exact InnerProductSpace.laplacian_smul c (hk_top.of_le (natCast_le_infty 2)).contDiffAt

/-- Additivity of `polyLaplacian P` in the function argument for smooth functions. -/
theorem polyLaplacian_add_right {n : ℕ} (P : Polynomial ℂ)
    {ϕ₁ ϕ₂ : EuclideanSpace ℝ (Fin n) → ℂ}
    (h₁ : ContDiff ℝ ∞ ϕ₁) (h₂ : ContDiff ℝ ∞ ϕ₂) :
    polyLaplacian P (ϕ₁ + ϕ₂) = polyLaplacian P ϕ₁ + polyLaplacian P ϕ₂ := by
  induction P using Polynomial.induction_on' with
  | add P₁ P₂ ih₁ ih₂ =>
    rw [polyLaplacian_add_left, ih₁, ih₂, polyLaplacian_add_left, polyLaplacian_add_left]
    ext x; simp only [Pi.add_apply]; ring
  | monomial k c =>
    rw [polyLaplacian_monomial, polyLaplacian_monomial, polyLaplacian_monomial,
      iteratedLaplacian_add_of_contDiff k h₁ h₂]
    ext x; simp [mul_add]

/-- Complex scalar homogeneity of `polyLaplacian P` in the function argument for smooth
functions. -/
theorem polyLaplacian_const_smul_right {n : ℕ} (P : Polynomial ℂ) (c : ℂ)
    {ϕ : EuclideanSpace ℝ (Fin n) → ℂ} (hϕ : ContDiff ℝ ∞ ϕ) :
    polyLaplacian P (c • ϕ) = c • polyLaplacian P ϕ := by
  induction P using Polynomial.induction_on' with
  | add P₁ P₂ ih₁ ih₂ =>
    rw [polyLaplacian_add_left, ih₁, ih₂, polyLaplacian_add_left, smul_add]
  | monomial k a =>
    rw [polyLaplacian_monomial, polyLaplacian_monomial,
      iteratedLaplacian_const_smul_of_contDiff k c hϕ]
    ext x; simp only [Pi.smul_apply, smul_eq_mul]; ring

/-- Multiplicative algebra homomorphism property $(PQ)(\Delta)\phi = P(\Delta)(Q(\Delta)\phi)$ for
smooth functions $\phi : \mathbb{R}^n \to \mathbb{C}$. -/
theorem polyLaplacian_mul {n : ℕ} (P Q : Polynomial ℂ)
    {ϕ : EuclideanSpace ℝ (Fin n) → ℂ} (hϕ : ContDiff ℝ ∞ ϕ) :
    polyLaplacian (P * Q) ϕ = polyLaplacian P (polyLaplacian Q ϕ) := by
  induction P using Polynomial.induction_on' with
  | add P₁ P₂ ih₁ ih₂ =>
    rw [add_mul, polyLaplacian_add_left, ih₁, ih₂, polyLaplacian_add_left]
  | monomial j a =>
    induction Q using Polynomial.induction_on' with
    | add Q₁ Q₂ ihQ₁ ihQ₂ =>
      rw [mul_add, polyLaplacian_add_left, ihQ₁, ihQ₂, polyLaplacian_add_left,
        polyLaplacian_add_right _ (contDiff_polyLaplacian Q₁ hϕ) (contDiff_polyLaplacian Q₂ hϕ)]
    | monomial k b =>
      simp only [monomial_mul_monomial, polyLaplacian_monomial]
      have hsmul : (fun x ↦ b * InnerProductSpace.iteratedLaplacian k ϕ x) =
          b • InnerProductSpace.iteratedLaplacian k ϕ := rfl
      have hk_top : ContDiff ℝ ∞ (InnerProductSpace.iteratedLaplacian k ϕ) :=
        hϕ.iteratedLaplacian (infty_add_natCast_le_infty _)
      rw [hsmul, iteratedLaplacian_const_smul_of_contDiff j b hk_top]
      ext x; rw [Pi.smul_apply, smul_eq_mul, ← InnerProductSpace.iteratedLaplacian_add]; ring

/-- Translation covariance of `polyLaplacian`. -/
theorem polyLaplacian_comp_add_right {n : ℕ} (P : Polynomial ℂ)
    (ϕ : EuclideanSpace ℝ (Fin n) → ℂ) (a : EuclideanSpace ℝ (Fin n)) :
    polyLaplacian P (fun x ↦ ϕ (x + a)) = fun x ↦ polyLaplacian P ϕ (x + a) := by
  ext x
  simp only [polyLaplacian_apply, Polynomial.sum_def,
    InnerProductSpace.iteratedLaplacian_comp_add_right]

/-- Orthogonal covariance of `polyLaplacian` under linear isometric equivalences of
$\mathbb{R}^n$. -/
theorem polyLaplacian_comp_linearIsometryEquiv_right {n : ℕ} (P : Polynomial ℂ)
    (L : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (ϕ : EuclideanSpace ℝ (Fin n) → ℂ) :
    polyLaplacian P (ϕ ∘ L) = polyLaplacian P ϕ ∘ L := by
  ext x
  simp only [Function.comp_apply, polyLaplacian_apply, Polynomial.sum_def,
    InnerProductSpace.iteratedLaplacian_comp_linearIsometryEquiv_right]

/-- Dilation covariance of `polyLaplacian`: rescaling the argument by $r \in \mathbb{R}$ transforms
$P(\Delta)$ into $P(r^2 \Delta)$. -/
theorem polyLaplacian_comp_smul_right {n : ℕ} (P : Polynomial ℂ) (r : ℝ)
    (ϕ : EuclideanSpace ℝ (Fin n) → ℂ) :
    polyLaplacian P (fun x ↦ ϕ (r • x)) =
      fun x ↦ polyLaplacian (P.comp (Polynomial.C ((r : ℂ) ^ 2) * Polynomial.X)) ϕ (r • x) := by
  induction P using Polynomial.induction_on' with
  | add P₁ P₂ ih₁ ih₂ =>
    rw [polyLaplacian_add_left, ih₁, ih₂, add_comp, polyLaplacian_add_left]; rfl
  | monomial k c =>
    have hcomp : (Polynomial.monomial k c).comp (Polynomial.C ((r : ℂ) ^ 2) * Polynomial.X) =
        Polynomial.monomial k (c * (r : ℂ) ^ (2 * k)) := by
      rw [← C_mul_X_pow_eq_monomial, mul_comp, C_comp, X_pow_comp, mul_pow, ← C_pow, ← mul_assoc,
        ← C_mul, ← pow_mul, C_mul_X_pow_eq_monomial]
    rw [hcomp, polyLaplacian_monomial, polyLaplacian_monomial,
      InnerProductSpace.iteratedLaplacian_comp_smul_right]
    ext x; dsimp only; rw [Complex.real_smul, Complex.ofReal_pow]; ring

end PolyLaplacian

section WeakPolyLaplacian

private lemma locallyIntegrable_of_memLpLoc {n : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℂ}
    (hu : MemLpLoc u 2 univ volume) : LocallyIntegrable u volume :=
  locallyIntegrableOn_univ.1
    (hu.locallyIntegrableOn (by norm_num) isOpen_univ.isLocallyClosed)

private lemma integrable_mul_of_locallyIntegrable_of_hasCompactSupport {n : ℕ}
    {g η : EuclideanSpace ℝ (Fin n) → ℂ} (hg : LocallyIntegrable g volume)
    (hη : Continuous η) (hηc : HasCompactSupport η) :
    Integrable (fun x ↦ g x * η x) volume := by
  simpa only [smul_eq_mul, mul_comm (g _)] using
    hg.integrable_smul_right_of_hasCompactSupport hη hηc

/-- Distributional polynomial Laplace equation $P(\Delta)u = f$ on $\mathbb{R}^n$:
$u, f \in L^2_{\mathrm{loc}}(\mathbb{R}^n)$ and
$\int_{\mathbb{R}^n} u(x) \, (P(\Delta)\phi)(x)\,dx = \int_{\mathbb{R}^n} f(x) \phi(x)\,dx$
for all smooth compactly supported test functions $\phi : \mathbb{R}^n \to \mathbb{C}$. -/
def HasWeakPolyLaplacian {n : ℕ} (P : Polynomial ℂ)
    (u f : EuclideanSpace ℝ (Fin n) → ℂ) : Prop :=
  MemLpLoc u 2 univ volume ∧ MemLpLoc f 2 univ volume ∧
    ∀ ϕ : EuclideanSpace ℝ (Fin n) → ℂ, ContDiff ℝ ∞ ϕ → HasCompactSupport ϕ →
      ∫ x, u x * polyLaplacian P ϕ x = ∫ x, f x * ϕ x

/-- Defining formula for `HasWeakPolyLaplacian`. -/
theorem hasWeakPolyLaplacian_def {n : ℕ} (P : Polynomial ℂ)
    (u f : EuclideanSpace ℝ (Fin n) → ℂ) :
    HasWeakPolyLaplacian P u f =
      (MemLpLoc u 2 univ volume ∧ MemLpLoc f 2 univ volume ∧
        ∀ ϕ : EuclideanSpace ℝ (Fin n) → ℂ, ContDiff ℝ ∞ ϕ → HasCompactSupport ϕ →
          ∫ x, u x * polyLaplacian P ϕ x = ∫ x, f x * ϕ x) := by rfl

/-- Characterization of `HasWeakPolyLaplacian`. -/
@[grind =]
theorem hasWeakPolyLaplacian_iff {n : ℕ} {P : Polynomial ℂ}
    {u f : EuclideanSpace ℝ (Fin n) → ℂ} :
    HasWeakPolyLaplacian P u f ↔
      MemLpLoc u 2 univ volume ∧ MemLpLoc f 2 univ volume ∧
        ∀ ϕ : EuclideanSpace ℝ (Fin n) → ℂ, ContDiff ℝ ∞ ϕ → HasCompactSupport ϕ →
          ∫ x, u x * polyLaplacian P ϕ x = ∫ x, f x * ϕ x := by rfl

/-- For the polynomial $X$, `HasWeakPolyLaplacian Polynomial.X u f` agrees with
`HasWeakLaplacian u f`. -/
@[simp, grind =]
theorem hasWeakPolyLaplacian_X_iff {n : ℕ} {u f : EuclideanSpace ℝ (Fin n) → ℂ} :
    HasWeakPolyLaplacian Polynomial.X u f ↔ HasWeakLaplacian u f := by
  rw [hasWeakPolyLaplacian_iff, hasWeakLaplacian_iff]
  simp only [polyLaplacian_X]

/-- For the linear polynomial $X + C(\xi)$, `HasWeakPolyLaplacian (X + C ξ) u f` agrees with
`HasWeakShiftedLaplacian ξ u f`. -/
@[simp, grind =]
theorem hasWeakPolyLaplacian_X_add_C_iff {n : ℕ} (ξ : ℂ)
    {u f : EuclideanSpace ℝ (Fin n) → ℂ} :
    HasWeakPolyLaplacian (Polynomial.X + Polynomial.C ξ) u f ↔
      HasWeakShiftedLaplacian ξ u f := by
  rw [hasWeakPolyLaplacian_iff, hasWeakShiftedLaplacian_iff]
  simp only [polyLaplacian_X_add_C]

/-- Every $u \in L^2_{\mathrm{loc}}(\mathbb{R}^n)$ satisfies $1(\Delta)u = u$ weakly. -/
theorem hasWeakPolyLaplacian_one_of_memLpLoc {n : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℂ}
    (hu : MemLpLoc u 2 univ volume) : HasWeakPolyLaplacian 1 u u := by
  refine ⟨hu, hu, fun ϕ _ _ ↦ ?_⟩
  rw [polyLaplacian_one]

/-- Every $u \in L^2_{\mathrm{loc}}(\mathbb{R}^n)$ satisfies $(C c)(\Delta)u = c u$ weakly. -/
theorem hasWeakPolyLaplacian_C_of_memLpLoc {n : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℂ}
    (hu : MemLpLoc u 2 univ volume) (c : ℂ) :
    HasWeakPolyLaplacian (Polynomial.C c) u (fun x ↦ c * u x) := by
  refine ⟨hu, memLpLoc_const_mul hu c, fun ϕ _ _ ↦ ?_⟩
  rw [polyLaplacian_C]
  exact integral_congr_ae (ae_of_all _ fun _ ↦ by dsimp; ring)

private lemma integral_mul_iteratedLaplacian_eq {n : ℕ} (k : ℕ)
    {u ϕ : EuclideanSpace ℝ (Fin n) → ℂ} (hu : ContDiff ℝ (2 * k : ℕ) u)
    (hϕ : ContDiff ℝ ∞ ϕ) (hϕc : HasCompactSupport ϕ) :
    ∫ x, u x * InnerProductSpace.iteratedLaplacian k ϕ x =
      ∫ x, InnerProductSpace.iteratedLaplacian k u x * ϕ x := by
  induction k generalizing ϕ with
  | zero => rfl
  | succ k ih =>
    have hu_2k : ContDiff ℝ (2 * k : ℕ) u :=
      hu.of_le (Nat.cast_le.mpr (by omega))
    have hu_lap2 : ContDiff ℝ 2 (InnerProductSpace.iteratedLaplacian k u) := by
      refine hu.iteratedLaplacian ?_
      exact_mod_cast (show 2 + 2 * k ≤ 2 * (k + 1) by omega)
    rw [InnerProductSpace.iteratedLaplacian_succ' k ϕ,
      ih hu_2k (hϕ.laplacian (m := ∞) (by simp)) hϕc.laplacian,
      (hasWeakLaplacian_of_contDiff hu_lap2).2.2 ϕ hϕ hϕc]
    simp_rw [← InnerProductSpace.iteratedLaplacian_succ k u]

/-- Classical consistency: every $C^{2m}$ function $u : \mathbb{R}^n \to \mathbb{C}$ (where
$m = \mathrm{natDegree}(P)$) satisfies `HasWeakPolyLaplacian P u (polyLaplacian P u)`. -/
theorem hasWeakPolyLaplacian_of_contDiff {n : ℕ} (P : Polynomial ℂ)
    {u : EuclideanSpace ℝ (Fin n) → ℂ} (hu : ContDiff ℝ (2 * P.natDegree : ℕ) u) :
    HasWeakPolyLaplacian P u (polyLaplacian P u) := by
  have hPu_cont : Continuous (polyLaplacian P u) :=
    (contDiff_polyLaplacian_of_le P hu (by rw [zero_add])).continuous
  refine ⟨hu.continuous.continuousOn.memLpLoc_of_isFiniteMeasureOnCompacts,
    hPu_cont.continuousOn.memLpLoc_of_isFiniteMeasureOnCompacts,
    fun ϕ hϕ hϕc ↦ ?_⟩
  simp_rw [polyLaplacian_eq_sum_range_natDegree_succ, Finset.mul_sum, Finset.sum_mul]
  have hint_lhs : ∀ k ∈ Finset.range (P.natDegree + 1),
      Integrable (fun x ↦ u x * (P.coeff k * InnerProductSpace.iteratedLaplacian k ϕ x))
        volume := fun k _ ↦ by
    have hcont : Continuous (fun x ↦ P.coeff k * InnerProductSpace.iteratedLaplacian k ϕ x) :=
      continuous_const.mul
        ((hϕ.iteratedLaplacian (k := ∞) (infty_add_natCast_le_infty _)).continuous)
    exact integrable_mul_of_locallyIntegrable_of_hasCompactSupport
      (locallyIntegrable_of_memLpLoc
        hu.continuous.continuousOn.memLpLoc_of_isFiniteMeasureOnCompacts)
      hcont (hasCompactSupport_iteratedLaplacian k hϕc).mul_left
  have hint_rhs : ∀ k ∈ Finset.range (P.natDegree + 1),
      Integrable (fun x ↦ P.coeff k * InnerProductSpace.iteratedLaplacian k u x * ϕ x)
        volume := fun k hk ↦ by
    have hk_le : 2 * k ≤ 2 * P.natDegree := by
      have := Finset.mem_range.mp hk
      omega
    have hku : Continuous (InnerProductSpace.iteratedLaplacian k u) :=
      (hu.iteratedLaplacian (k := 0) (by rw [zero_add]; exact Nat.cast_le.mpr hk_le)).continuous
    exact integrable_mul_of_locallyIntegrable_of_hasCompactSupport
      (locallyIntegrable_of_memLpLoc
        (continuous_const.mul hku).continuousOn.memLpLoc_of_isFiniteMeasureOnCompacts)
      hϕ.continuous hϕc
  rw [integral_finsetSum _ hint_lhs, integral_finsetSum _ hint_rhs]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_le : 2 * k ≤ 2 * P.natDegree := by
    have := Finset.mem_range.mp hk
    omega
  have hu_k : ContDiff ℝ (2 * k : ℕ) u := hu.of_le (Nat.cast_le.mpr hk_le)
  have hl : (fun x ↦ u x * (P.coeff k * InnerProductSpace.iteratedLaplacian k ϕ x)) =
      fun x ↦ P.coeff k * (u x * InnerProductSpace.iteratedLaplacian k ϕ x) := by
    ext x; ring
  have hr : (fun x ↦ P.coeff k * InnerProductSpace.iteratedLaplacian k u x * ϕ x) =
      fun x ↦ P.coeff k * (InnerProductSpace.iteratedLaplacian k u x * ϕ x) := by
    ext x; ring
  rw [hl, hr, integral_const_mul, integral_const_mul,
    integral_mul_iteratedLaplacian_eq k hu_k hϕ hϕc]

/-- Smooth classical consistency: every $C^\infty$ function $u$ satisfies
`HasWeakPolyLaplacian P u (polyLaplacian P u)`. -/
theorem hasWeakPolyLaplacian_of_contDiff_top {n : ℕ} (P : Polynomial ℂ)
    {u : EuclideanSpace ℝ (Fin n) → ℂ} (hu : ContDiff ℝ ∞ u) :
    HasWeakPolyLaplacian P u (polyLaplacian P u) :=
  hasWeakPolyLaplacian_of_contDiff P (hu.of_le (natCast_le_infty _))

/-- Distributional composition / factorization law: if $P(\Delta)v = f$ weakly and
$Q(\Delta)u = v$ weakly, then $(PQ)(\Delta)u = f$ weakly. -/
theorem HasWeakPolyLaplacian.mul {n : ℕ} {P Q : Polynomial ℂ}
    {u v f : EuclideanSpace ℝ (Fin n) → ℂ}
    (hP : HasWeakPolyLaplacian P v f) (hQ : HasWeakPolyLaplacian Q u v) :
    HasWeakPolyLaplacian (P * Q) u f := by
  refine ⟨hQ.1, hP.2.1, fun ϕ hϕ hϕc ↦ ?_⟩
  have hPQ : polyLaplacian (P * Q) ϕ = polyLaplacian Q (polyLaplacian P ϕ) := by
    rw [mul_comm P Q, polyLaplacian_mul Q P hϕ]
  rw [hPQ, hQ.2.2 (polyLaplacian P ϕ) (contDiff_polyLaplacian P hϕ)
    (hasCompactSupport_polyLaplacian P hϕc), hP.2.2 ϕ hϕ hϕc]

/-- Almost-everywhere uniqueness of the right-hand side of `HasWeakPolyLaplacian`. -/
theorem HasWeakPolyLaplacian.ae_eq {n : ℕ} {P : Polynomial ℂ}
    {u f₁ f₂ : EuclideanSpace ℝ (Fin n) → ℂ}
    (h₁ : HasWeakPolyLaplacian P u f₁) (h₂ : HasWeakPolyLaplacian P u f₂) :
    f₁ =ᵐ[volume] f₂ := by
  have hloc : LocallyIntegrableOn (f₁ - f₂) univ volume :=
    (h₁.2.1.sub h₂.2.1).locallyIntegrableOn (by norm_num) isOpen_univ.isLocallyClosed
  have hzero := IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero isOpen_univ hloc
    fun g hg hgc _ ↦ by
      let ϕ : EuclideanSpace ℝ (Fin n) → ℂ := fun x ↦ (g x : ℂ)
      have hϕ : ContDiff ℝ ∞ ϕ := Complex.ofRealCLM.contDiff.comp hg
      have hϕc : HasCompactSupport ϕ := hgc.comp_left Complex.ofReal_zero
      have eq12 : ∫ x, f₁ x * ϕ x = ∫ x, f₂ x * ϕ x :=
        (h₁.2.2 ϕ hϕ hϕc).symm.trans (h₂.2.2 ϕ hϕ hϕc)
      have hi1 := integrable_mul_of_locallyIntegrable_of_hasCompactSupport
        (locallyIntegrable_of_memLpLoc h₁.2.1) hϕ.continuous hϕc
      have hi2 := integrable_mul_of_locallyIntegrable_of_hasCompactSupport
        (locallyIntegrable_of_memLpLoc h₂.2.1) hϕ.continuous hϕc
      have hsub : ∫ x, g x • (f₁ - f₂) x =
          (∫ x, f₁ x * ϕ x) - ∫ x, f₂ x * ϕ x := by
        rw [← integral_sub hi1 hi2]
        refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
        dsimp only [Pi.sub_apply, ϕ]
        rw [Complex.real_smul]; ring
      exact hsub.trans (sub_eq_zero.2 eq12)
  filter_upwards [hzero] with x hx
  exact sub_eq_zero.1 (hx (mem_univ x))

/-- Almost-everywhere congruence in both function arguments preserves `HasWeakPolyLaplacian`. -/
theorem HasWeakPolyLaplacian.congr_ae {n : ℕ} {P : Polynomial ℂ}
    {u₁ u₂ f₁ f₂ : EuclideanSpace ℝ (Fin n) → ℂ}
    (h : HasWeakPolyLaplacian P u₁ f₁) (hu : u₁ =ᵐ[volume] u₂) (hf : f₁ =ᵐ[volume] f₂) :
    HasWeakPolyLaplacian P u₂ f₂ := by
  refine ⟨h.1.congr_ae (by simpa using hu), h.2.1.congr_ae (by simpa using hf),
    fun ϕ hϕ hϕc ↦ ?_⟩
  have hl : ∫ x, u₂ x * polyLaplacian P ϕ x = ∫ x, u₁ x * polyLaplacian P ϕ x :=
    integral_congr_ae (hu.symm.mono fun x hx ↦ by dsimp; rw [hx])
  have hr : ∫ x, f₁ x * ϕ x = ∫ x, f₂ x * ϕ x :=
    integral_congr_ae (hf.mono fun x hx ↦ by dsimp; rw [hx])
  exact hl.trans ((h.2.2 ϕ hϕ hϕc).trans hr)

/-- Addition of weak polynomial Laplace equations. -/
theorem HasWeakPolyLaplacian.add {n : ℕ} {P : Polynomial ℂ}
    {u₁ u₂ f₁ f₂ : EuclideanSpace ℝ (Fin n) → ℂ}
    (h₁ : HasWeakPolyLaplacian P u₁ f₁) (h₂ : HasWeakPolyLaplacian P u₂ f₂) :
    HasWeakPolyLaplacian P (u₁ + u₂) (f₁ + f₂) := by
  refine ⟨h₁.1.add h₂.1, h₁.2.1.add h₂.2.1, fun ϕ hϕ hϕc ↦ ?_⟩
  have hPϕ_cont : Continuous (polyLaplacian P ϕ) := (contDiff_polyLaplacian P hϕ).continuous
  have hPϕc : HasCompactSupport (polyLaplacian P ϕ) := hasCompactSupport_polyLaplacian P hϕc
  simp only [Pi.add_apply, add_mul]
  rw [integral_add
      (integrable_mul_of_locallyIntegrable_of_hasCompactSupport
        (locallyIntegrable_of_memLpLoc h₁.1) hPϕ_cont hPϕc)
      (integrable_mul_of_locallyIntegrable_of_hasCompactSupport
        (locallyIntegrable_of_memLpLoc h₂.1) hPϕ_cont hPϕc),
    integral_add
      (integrable_mul_of_locallyIntegrable_of_hasCompactSupport
        (locallyIntegrable_of_memLpLoc h₁.2.1) hϕ.continuous hϕc)
      (integrable_mul_of_locallyIntegrable_of_hasCompactSupport
        (locallyIntegrable_of_memLpLoc h₂.2.1) hϕ.continuous hϕc),
    h₁.2.2 ϕ hϕ hϕc, h₂.2.2 ϕ hϕ hϕc]

/-- Complex scalar multiplication of a weak polynomial Laplace equation. -/
theorem HasWeakPolyLaplacian.const_smul {n : ℕ} {P : Polynomial ℂ}
    {u f : EuclideanSpace ℝ (Fin n) → ℂ}
    (h : HasWeakPolyLaplacian P u f) (c : ℂ) :
    HasWeakPolyLaplacian P (c • u) (c • f) := by
  refine ⟨memLpLoc_const_mul h.1 c, memLpLoc_const_mul h.2.1 c, fun ϕ hϕ hϕc ↦ ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul, h.2.2 ϕ hϕ hϕc]

/-- Negation of a weak polynomial Laplace equation. -/
theorem HasWeakPolyLaplacian.neg {n : ℕ} {P : Polynomial ℂ}
    {u f : EuclideanSpace ℝ (Fin n) → ℂ}
    (h : HasWeakPolyLaplacian P u f) :
    HasWeakPolyLaplacian P (-u) (-f) := by
  simpa using h.const_smul (-1 : ℂ)

/-- Subtraction of weak polynomial Laplace equations. -/
theorem HasWeakPolyLaplacian.sub {n : ℕ} {P : Polynomial ℂ}
    {u₁ u₂ f₁ f₂ : EuclideanSpace ℝ (Fin n) → ℂ}
    (h₁ : HasWeakPolyLaplacian P u₁ f₁) (h₂ : HasWeakPolyLaplacian P u₂ f₂) :
    HasWeakPolyLaplacian P (u₁ - u₂) (f₁ - f₂) := by
  simpa only [sub_eq_add_neg] using h₁.add h₂.neg

end WeakPolyLaplacian

/-! ### 2. Main Gaussian $L^2$ Estimate and Bounded Right Inverse for $P(\Delta)$ -/

section PolynomialEstimateAndRightInverse

private noncomputable def monicLinearFactors {P : Polynomial ℂ} (hP : P.Monic) :
    {L : List ℂ // L.length = P.natDegree ∧
      P = (L.map fun ξ ↦ Polynomial.X + Polynomial.C ξ).prod} := by
  refine ⟨P.roots.toList.map (- ·), ?_, ?_⟩
  · have hsp : P.Splits := IsAlgClosed.splits P
    rw [List.length_map, Multiset.length_toList, hsp.natDegree_eq_card_roots]
  · have hsp : P.Splits := IsAlgClosed.splits P
    have hmap : (P.roots.toList.map (- ·)).map (fun ξ ↦ Polynomial.X + Polynomial.C ξ) =
        P.roots.toList.map (fun r ↦ Polynomial.X - Polynomial.C r) := by
      rw [List.map_map]
      refine List.map_congr_left fun r _ ↦ ?_
      simp [sub_eq_add_neg]
    rw [hmap, ← Multiset.prod_coe, ← Multiset.map_coe, Multiset.coe_toList]
    exact hsp.eq_prod_roots_of_monic hP

/-- Factorization of any monic complex polynomial $P \in \mathbb{C}[X]$ of degree
$m = \mathrm{natDegree}(P)$ into linear factors $\prod_{j=1}^m (X + \xi_j)$ over $\mathbb{C}$. -/
theorem monic_eq_prod_X_add_C (P : Polynomial ℂ) (hP : P.Monic) :
    ∃ ξ : Fin P.natDegree → ℂ,
      P = ∏ j : Fin P.natDegree, (Polynomial.X + Polynomial.C (ξ j)) := by
  obtain ⟨L, hlen, hprod⟩ := monicLinearFactors hP
  refine ⟨fun j ↦ L.get (j.cast hlen.symm), ?_⟩
  have hL : L = List.ofFn (fun i : Fin L.length ↦ L.get i) := (List.ofFn_get L).symm
  calc P = (L.map fun ξ ↦ Polynomial.X + Polynomial.C ξ).prod := hprod
    _ = ∏ i : Fin L.length, (Polynomial.X + Polynomial.C (L.get i)) := by
        conv_lhs => rw [hL]
        rw [List.map_ofFn, List.prod_ofFn]
        rfl
    _ = ∏ j : Fin P.natDegree, (Polynomial.X + Polynomial.C (L.get (j.cast hlen.symm))) := by
        simpa [finCongr_apply] using
          (Equiv.prod_comp (finCongr hlen)
            fun j ↦ Polynomial.X + Polynomial.C (L.get (j.cast hlen.symm)))

private lemma monic_prod_map_X_add_C (L : List ℂ) :
    ((L.map fun ξ ↦ Polynomial.X + Polynomial.C ξ).prod).Monic := by
  induction L with
  | nil => exact monic_one
  | cons ξ L ih =>
    rw [List.map_cons, List.prod_cons]
    exact (monic_X_add_C ξ).mul ih

private lemma natDegree_prod_map_X_add_C (L : List ℂ) :
    ((L.map fun ξ ↦ Polynomial.X + Polynomial.C ξ).prod).natDegree = L.length := by
  induction L with
  | nil => simp
  | cons ξ L ih =>
    rw [List.map_cons, List.prod_cons,
      (monic_X_add_C ξ).natDegree_mul (monic_prod_map_X_add_C L),
      natDegree_X_add_C, ih, List.length_cons, add_comm]

/-- Global weak solvability of $P(\Delta)u = f$ in $L^2(\mathbb{R}^n, e^{-\|x\|^2})$ ($n \ge 1$)
for a monic polynomial $P(\Delta) = \Delta^m + a_{m-1}\Delta^{m-1} + \cdots + a_0$ of degree
$m \ge 1$, with the Gaussian $L^2$ norm estimate
$\int_{\mathbb{R}^n} |u(x)|^2 e^{-\|x\|^2}\,dx \le
\frac{1}{(8n)^m} \int_{\mathbb{R}^n} |f(x)|^2 e^{-\|x\|^2}\,dx$. -/
theorem exists_weakPolyLaplacian_gaussian {n : ℕ} (hn : 1 ≤ n)
    {P : Polynomial ℂ} (hP : P.Monic) (hm : 1 ≤ P.natDegree)
    {f : EuclideanSpace ℝ (Fin n) → ℂ}
    (hf : MemLp f 2 (Complex.expWeightMeasure volume (gaussianWeight n))) :
    ∃ u : EuclideanSpace ℝ (Fin n) → ℂ,
      MemLp u 2 (Complex.expWeightMeasure volume (gaussianWeight n)) ∧
      HasWeakPolyLaplacian P u f ∧
      ∫ x, ‖u x‖ ^ 2 * Real.exp (-‖x‖ ^ 2) ≤
        (1 / (8 * (n : ℝ)) ^ P.natDegree) * ∫ x, ‖f x‖ ^ 2 * Real.exp (-‖x‖ ^ 2) := by
  have hmain : ∀ m : ℕ, 1 ≤ m → ∀ (Q : Polynomial ℂ), Q.Monic → Q.natDegree = m →
      ∀ {g : EuclideanSpace ℝ (Fin n) → ℂ},
        MemLp g 2 (Complex.expWeightMeasure volume (gaussianWeight n)) →
        ∃ u : EuclideanSpace ℝ (Fin n) → ℂ,
          MemLp u 2 (Complex.expWeightMeasure volume (gaussianWeight n)) ∧
          HasWeakPolyLaplacian Q u g ∧
          ∫ x, ‖u x‖ ^ 2 * Real.exp (-‖x‖ ^ 2) ≤
            (1 / (8 * (n : ℝ)) ^ m) * ∫ x, ‖g x‖ ^ 2 * Real.exp (-‖x‖ ^ 2) := by
    intro m hm_le
    refine Nat.le_induction ?_ ?_ m hm_le
    · intro Q hQ hdeg g hg
      obtain ⟨L, hlen, hprod⟩ := monicLinearFactors hQ
      rw [hdeg] at hlen
      rcases L with _ | ⟨ξ, _ | _⟩
      · simp at hlen
      · rw [List.map_singleton, List.prod_singleton] at hprod
        obtain ⟨u, hu_mem, hu_weak, hu_norm⟩ := exists_weakShiftedLaplacian_gaussian hn ξ hg
        refine ⟨u, hu_mem, ?_, ?_⟩
        · rwa [hprod, hasWeakPolyLaplacian_X_add_C_iff]
        · simpa only [pow_one] using hu_norm
      · simp at hlen
    · intro k _ ih Q hQ hdeg g hg
      obtain ⟨L, hlen, hprod⟩ := monicLinearFactors hQ
      rw [hdeg] at hlen
      rcases L with _ | ⟨ξ, L'⟩
      · simp at hlen
      · rw [List.length_cons, Nat.add_right_cancel_iff] at hlen
        rw [List.map_cons, List.prod_cons] at hprod
        let Q' := (L'.map fun ζ ↦ Polynomial.X + Polynomial.C ζ).prod
        have hQ'_monic : Q'.Monic := monic_prod_map_X_add_C L'
        have hQ'_deg : Q'.natDegree = k := (natDegree_prod_map_X_add_C L').trans hlen
        obtain ⟨u₁, hu₁_mem, hu₁_weak, hu₁_norm⟩ := exists_weakShiftedLaplacian_gaussian hn ξ hg
        obtain ⟨u, hu_mem, hu_weak, hu_norm⟩ := ih Q' hQ'_monic hQ'_deg hu₁_mem
        have hcomp : HasWeakPolyLaplacian Q u g := by
          rw [hprod]
          exact (hasWeakPolyLaplacian_X_add_C_iff ξ |>.mpr hu₁_weak).mul hu_weak
        have hc_nonneg : (0 : ℝ) ≤ 1 / (8 * (n : ℝ)) ^ k := by positivity
        refine ⟨u, hu_mem, hcomp, ?_⟩
        calc ∫ x, ‖u x‖ ^ 2 * Real.exp (-‖x‖ ^ 2)
            ≤ (1 / (8 * (n : ℝ)) ^ k) * ∫ x, ‖u₁ x‖ ^ 2 * Real.exp (-‖x‖ ^ 2) := hu_norm
          _ ≤ (1 / (8 * (n : ℝ)) ^ k) *
                ((1 / (8 * (n : ℝ))) * ∫ x, ‖g x‖ ^ 2 * Real.exp (-‖x‖ ^ 2)) :=
              mul_le_mul_of_nonneg_left hu₁_norm hc_nonneg
          _ = (1 / (8 * (n : ℝ)) ^ (k + 1)) * ∫ x, ‖g x‖ ^ 2 * Real.exp (-‖x‖ ^ 2) := by
              rw [pow_succ]
              ring
  exact hmain P.natDegree hm P hP rfl hf

/-- Global weak solvability of $P(\Delta)u = f$ in $L^2(\mathbb{R}^n, e^{-\|x\|^2})$ ($n \ge 1$)
for arbitrary monic $P \in \mathbb{C}[X]$ of any nonnegative degree $m = \mathrm{natDegree}(P) \ge
0$ (including $P = 1$). -/
theorem exists_weakPolyLaplacian_gaussian_of_monic {n : ℕ} (hn : 1 ≤ n)
    {P : Polynomial ℂ} (hP : P.Monic)
    {f : EuclideanSpace ℝ (Fin n) → ℂ}
    (hf : MemLp f 2 (Complex.expWeightMeasure volume (gaussianWeight n))) :
    ∃ u : EuclideanSpace ℝ (Fin n) → ℂ,
      MemLp u 2 (Complex.expWeightMeasure volume (gaussianWeight n)) ∧
      HasWeakPolyLaplacian P u f ∧
      ∫ x, ‖u x‖ ^ 2 * Real.exp (-‖x‖ ^ 2) ≤
        (1 / (8 * (n : ℝ)) ^ P.natDegree) * ∫ x, ‖f x‖ ^ 2 * Real.exp (-‖x‖ ^ 2) := by
  rcases eq_or_ne P.natDegree 0 with hm0 | hm_pos
  · have hP1 : P = 1 := eq_one_of_monic_natDegree_zero hP hm0
    refine ⟨f, hf, ?_, ?_⟩
    · rw [hP1]
      exact hasWeakPolyLaplacian_one_of_memLpLoc
        (memLpLoc_of_memLp_expWeightMeasure (continuous_gaussianWeight n) hf)
    · rw [hm0, pow_zero, div_one, one_mul]
  · exact exists_weakPolyLaplacian_gaussian hn hP (Nat.one_le_iff_ne_zero.mpr hm_pos) hf

/-- Weighted-norm formulation of `exists_weakPolyLaplacian_gaussian_of_monic`. -/
theorem exists_weakPolyLaplacian_gaussian_weightedNorm {n : ℕ} (hn : 1 ≤ n)
    {P : Polynomial ℂ} (hP : P.Monic)
    {f : EuclideanSpace ℝ (Fin n) → ℂ}
    (hf : MemLp f 2 (Complex.expWeightMeasure volume (gaussianWeight n))) :
    ∃ u : EuclideanSpace ℝ (Fin n) → ℂ,
      MemLp u 2 (Complex.expWeightMeasure volume (gaussianWeight n)) ∧
      HasWeakPolyLaplacian P u f ∧
      weightedNorm (gaussianWeight n) u ^ 2 ≤
        (1 / (8 * (n : ℝ)) ^ P.natDegree) * weightedNorm (gaussianWeight n) f ^ 2 := by
  obtain ⟨u, hu_mem, hu_weak, hu_norm⟩ := exists_weakPolyLaplacian_gaussian_of_monic hn hP hf
  refine ⟨u, hu_mem, hu_weak, ?_⟩
  rw [weightedNorm_sq_eq_integral, weightedNorm_sq_eq_integral]
  simpa only [gaussianWeight_apply] using hu_norm

private noncomputable def linearFactorsRightInverse {n : ℕ} (hn : 1 ≤ n) :
    List ℂ →
      (Lp ℂ 2 (Complex.expWeightMeasure volume (gaussianWeight n)) →L[ℂ]
        Lp ℂ 2 (Complex.expWeightMeasure volume (gaussianWeight n)))
  | [] => ContinuousLinearMap.id ℂ _
  | ξ :: L => (shiftedLaplacianRightInverse hn ξ).comp (linearFactorsRightInverse hn L)

private lemma hasWeakPolyLaplacian_linearFactorsRightInverse {n : ℕ} (hn : 1 ≤ n) (L : List ℂ)
    (f : Lp ℂ 2 (Complex.expWeightMeasure volume (gaussianWeight n))) :
    HasWeakPolyLaplacian ((L.map fun ξ ↦ Polynomial.X + Polynomial.C ξ).prod)
      (linearFactorsRightInverse hn L f) f := by
  induction L with
  | nil =>
    simp only [List.map_nil, List.prod_nil, linearFactorsRightInverse,
      ContinuousLinearMap.id_apply]
    exact hasWeakPolyLaplacian_one_of_memLpLoc
      (memLpLoc_of_memLp_expWeightMeasure (continuous_gaussianWeight n) (Lp.memLp f))
  | cons ξ L ih =>
    simp only [List.map_cons, List.prod_cons, linearFactorsRightInverse,
      ContinuousLinearMap.comp_apply]
    have hR : HasWeakPolyLaplacian (Polynomial.X + Polynomial.C ξ)
        (shiftedLaplacianRightInverse hn ξ (linearFactorsRightInverse hn L f))
        (linearFactorsRightInverse hn L f) :=
      (hasWeakPolyLaplacian_X_add_C_iff ξ).mpr
        (hasWeakShiftedLaplacian_shiftedLaplacianRightInverse hn ξ _)
    rw [mul_comm]
    exact ih.mul hR

private lemma norm_linearFactorsRightInverse_le {n : ℕ} (hn : 1 ≤ n) (L : List ℂ) :
    ‖linearFactorsRightInverse hn L‖ ≤ 1 / (8 * (n : ℝ)) ^ ((L.length : ℝ) / 2) := by
  have ha : (0 : ℝ) < 8 * (n : ℝ) := by
    have : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    linarith
  induction L with
  | nil =>
    simp only [linearFactorsRightInverse, List.length_nil, CharP.cast_eq_zero, zero_div,
      Real.rpow_zero, div_one]
    exact ContinuousLinearMap.norm_id_le
  | cons ξ L ih =>
    simp only [linearFactorsRightInverse, List.length_cons]
    have hcomp := ContinuousLinearMap.opNorm_comp_le (shiftedLaplacianRightInverse hn ξ)
      (linearFactorsRightInverse hn L)
    have hmul : ‖shiftedLaplacianRightInverse hn ξ‖ * ‖linearFactorsRightInverse hn L‖ ≤
        (1 / √(8 * (n : ℝ))) * (1 / (8 * (n : ℝ)) ^ ((L.length : ℝ) / 2)) :=
      mul_le_mul (norm_shiftedLaplacianRightInverse_le hn ξ) ih (norm_nonneg _) (by positivity)
    refine hcomp.trans (hmul.trans_eq ?_)
    rw [Real.sqrt_eq_rpow, one_div_mul_one_div, ← Real.rpow_add ha]
    congr 2
    push_cast
    ring

/-- Canonical bounded $\mathbb{C}$-linear right inverse
$Q : L^2(\mathbb{R}^n, e^{-\|x\|^2}) \to L^2(\mathbb{R}^n, e^{-\|x\|^2})$ of a monic polynomial
differential operator $P(\Delta)$ on $\mathbb{R}^n$ ($n \ge 1$). -/
noncomputable def polyLaplacianRightInverse {n : ℕ} (hn : 1 ≤ n)
    {P : Polynomial ℂ} (hP : P.Monic) :
    Lp ℂ 2 (Complex.expWeightMeasure volume (gaussianWeight n)) →L[ℂ]
      Lp ℂ 2 (Complex.expWeightMeasure volume (gaussianWeight n)) :=
  linearFactorsRightInverse hn (monicLinearFactors hP).1

/-- Right-inverse identity $P(\Delta)(Qf) = f$ in the distributional sense on $\mathbb{R}^n$ for
every $f \in L^2(\mathbb{R}^n, e^{-\|x\|^2})$. -/
theorem hasWeakPolyLaplacian_polyLaplacianRightInverse {n : ℕ} (hn : 1 ≤ n)
    {P : Polynomial ℂ} (hP : P.Monic)
    (f : Lp ℂ 2 (Complex.expWeightMeasure volume (gaussianWeight n))) :
    HasWeakPolyLaplacian P (polyLaplacianRightInverse hn hP f) f := by
  have h := hasWeakPolyLaplacian_linearFactorsRightInverse hn (monicLinearFactors hP).1 f
  rwa [← (monicLinearFactors hP).2.2] at h

/-- Right-inverse identity for `MemLp` representatives: $P(\Delta)(Q(f)) = f$ weakly on
$\mathbb{R}^n$. -/
theorem hasWeakPolyLaplacian_polyLaplacianRightInverse_toLp {n : ℕ} (hn : 1 ≤ n)
    {P : Polynomial ℂ} (hP : P.Monic)
    {f : EuclideanSpace ℝ (Fin n) → ℂ}
    (hf : MemLp f 2 (Complex.expWeightMeasure volume (gaussianWeight n))) :
    HasWeakPolyLaplacian P (polyLaplacianRightInverse hn hP (hf.toLp f)) f := by
  have h := hasWeakPolyLaplacian_polyLaplacianRightInverse hn hP (hf.toLp f)
  have hae : (hf.toLp f : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume] f :=
    (Complex.ae_expWeightMeasure_iff (measurable_gaussianWeight n)).mp hf.coeFn_toLp
  exact h.congr_ae EventuallyEq.rfl hae

/-- Operator norm estimate $\|Q\| \le \frac{1}{(8n)^{m/2}}$ for
`polyLaplacianRightInverse`, where $m = \mathrm{natDegree}(P)$. -/
theorem norm_polyLaplacianRightInverse_le {n : ℕ} (hn : 1 ≤ n)
    {P : Polynomial ℂ} (hP : P.Monic) :
    ‖polyLaplacianRightInverse hn hP‖ ≤
      1 / (8 * (n : ℝ)) ^ ((P.natDegree : ℝ) / 2) := by
  have h := norm_linearFactorsRightInverse_le hn (monicLinearFactors hP).1
  rwa [(monicLinearFactors hP).2.1] at h

/-- Squared `Lp` norm bound
$\|Q f\|_{L^2(e^{-\|x\|^2})}^2 \le \frac{1}{(8n)^m} \|f\|_{L^2(e^{-\|x\|^2})}^2$
for `polyLaplacianRightInverse`. -/
theorem norm_polyLaplacianRightInverse_apply_sq_le {n : ℕ} (hn : 1 ≤ n)
    {P : Polynomial ℂ} (hP : P.Monic)
    (f : Lp ℂ 2 (Complex.expWeightMeasure volume (gaussianWeight n))) :
    ‖polyLaplacianRightInverse hn hP f‖ ^ 2 ≤
      (1 / (8 * (n : ℝ)) ^ P.natDegree) * ‖f‖ ^ 2 := by
  have ha : (0 : ℝ) ≤ 8 * (n : ℝ) := by positivity
  have hle : ‖polyLaplacianRightInverse hn hP f‖ ≤
      (1 / (8 * (n : ℝ)) ^ ((P.natDegree : ℝ) / 2)) * ‖f‖ :=
    (ContinuousLinearMap.le_opNorm _ f).trans
      (mul_le_mul_of_nonneg_right (norm_polyLaplacianRightInverse_le hn hP) (norm_nonneg f))
  have hrpow_sq : ((8 * (n : ℝ)) ^ ((P.natDegree : ℝ) / 2)) ^ 2 =
      (8 * (n : ℝ)) ^ P.natDegree := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul ha]
    have hexp : (P.natDegree : ℝ) / 2 * (2 : ℕ) = (P.natDegree : ℝ) := by push_cast; ring
    rw [hexp, Real.rpow_natCast]
  calc ‖polyLaplacianRightInverse hn hP f‖ ^ 2
      ≤ ((1 / (8 * (n : ℝ)) ^ ((P.natDegree : ℝ) / 2)) * ‖f‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hle 2
    _ = (1 / (8 * (n : ℝ)) ^ P.natDegree) * ‖f‖ ^ 2 := by
        rw [mul_pow, one_div_pow, hrpow_sq]

/-- Injectivity of `polyLaplacianRightInverse`: because $P(\Delta)(Qf) = f$ weakly, $Q$ has
trivial kernel on `Lp ℂ 2 (Complex.expWeightMeasure volume (gaussianWeight n))`. -/
theorem polyLaplacianRightInverse_injective {n : ℕ} (hn : 1 ≤ n)
    {P : Polynomial ℂ} (hP : P.Monic) :
    Function.Injective (polyLaplacianRightInverse hn hP) := fun f₁ f₂ h12 ↦ by
  have hw1 := hasWeakPolyLaplacian_polyLaplacianRightInverse hn hP f₁
  have hw2 := hasWeakPolyLaplacian_polyLaplacianRightInverse hn hP f₂
  rw [h12] at hw1
  have hae_vol : (f₁ : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume] f₂ := hw1.ae_eq hw2
  exact Lp.ext ((Complex.ae_expWeightMeasure_iff (measurable_gaussianWeight n)).mpr hae_vol)

/-- Canonical bounded $\mathbb{C}$-linear right inverse
$Q_0 : L^2(\mathbb{R}^n, e^{-\|x\|^2}) \to L^2(\mathbb{R}^n, e^{-\|x\|^2})$ of the Laplace
operator $\Delta$ on $\mathbb{R}^n$ ($n \ge 1$). -/
noncomputable def laplacianRightInverse {n : ℕ} (hn : 1 ≤ n) :
    Lp ℂ 2 (Complex.expWeightMeasure volume (gaussianWeight n)) →L[ℂ]
      Lp ℂ 2 (Complex.expWeightMeasure volume (gaussianWeight n)) :=
  shiftedLaplacianRightInverse hn 0

/-- Defining formula for `laplacianRightInverse`. -/
theorem laplacianRightInverse_def {n : ℕ} (hn : 1 ≤ n) :
    laplacianRightInverse hn = shiftedLaplacianRightInverse hn 0 := by rfl

/-- Right-inverse identity $\Delta(Q_0 f) = f$ in the weak sense on $\mathbb{R}^n$ for every
$f \in L^2(\mathbb{R}^n, e^{-\|x\|^2})$. -/
theorem hasWeakLaplacian_laplacianRightInverse {n : ℕ} (hn : 1 ≤ n)
    (f : Lp ℂ 2 (Complex.expWeightMeasure volume (gaussianWeight n))) :
    HasWeakLaplacian (laplacianRightInverse hn f) f := by
  rw [← hasWeakShiftedLaplacian_zero]
  exact hasWeakShiftedLaplacian_shiftedLaplacianRightInverse hn 0 f

/-- Operator norm bound $\|Q_0\| \le \frac{1}{\sqrt{8n}}$ for `laplacianRightInverse`. -/
theorem norm_laplacianRightInverse_le {n : ℕ} (hn : 1 ≤ n) :
    ‖laplacianRightInverse hn‖ ≤ 1 / √(8 * (n : ℝ)) :=
  norm_shiftedLaplacianRightInverse_le hn 0

/-- Specialization of `polyLaplacianRightInverse` at $P(X) = X$ recovers `laplacianRightInverse`. -/
theorem polyLaplacianRightInverse_X {n : ℕ} (hn : 1 ≤ n) :
    polyLaplacianRightInverse hn Polynomial.monic_X = laplacianRightInverse hn := by
  have hroots : (Polynomial.X : Polynomial ℂ).roots = {0} := Polynomial.roots_X
  have hlist : (monicLinearFactors Polynomial.monic_X).1 = [0] := by
    change (Polynomial.X : Polynomial ℂ).roots.toList.map (- ·) = [0]
    rw [hroots, Multiset.toList_singleton, List.map_singleton, neg_zero]
  change linearFactorsRightInverse hn (monicLinearFactors Polynomial.monic_X).1 = _
  rw [hlist]
  exact ContinuousLinearMap.comp_id (shiftedLaplacianRightInverse hn 0)

/-- Non-vacuity witness on $\mathbb{R}^n$ ($n \ge 1$) for any monic polynomial $P \in \mathbb{C}[X]$
of degree $m \ge 1$: there exist nonzero data $f \in L^2(\mathbb{R}^n, e^{-\|x\|^2})$ and a
nonzero weak solution $u \in L^2(\mathbb{R}^n, e^{-\|x\|^2})$ of $P(\Delta)u = f$ satisfying
$0 < \int_{\mathbb{R}^n} |u|^2 e^{-\|x\|^2}\,dx \le \frac{1}{(8n)^m}
\int_{\mathbb{R}^n} |f|^2 e^{-\|x\|^2}\,dx$. -/
theorem exists_nonzero_weakPolyLaplacian_gaussian {n : ℕ} (hn : 1 ≤ n)
    {P : Polynomial ℂ} (hP : P.Monic) (hm : 1 ≤ P.natDegree) :
    ∃ f u : EuclideanSpace ℝ (Fin n) → ℂ,
      MemLp f 2 (Complex.expWeightMeasure volume (gaussianWeight n)) ∧
      MemLp u 2 (Complex.expWeightMeasure volume (gaussianWeight n)) ∧
      HasWeakPolyLaplacian P u f ∧
      0 < ∫ x, ‖u x‖ ^ 2 * Real.exp (-‖x‖ ^ 2) ∧
      ∫ x, ‖u x‖ ^ 2 * Real.exp (-‖x‖ ^ 2) ≤
        (1 / (8 * (n : ℝ)) ^ P.natDegree) * ∫ x, ‖f x‖ ^ 2 * Real.exp (-‖x‖ ^ 2) := by
  let η : ContDiffBump (0 : EuclideanSpace ℝ (Fin n)) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  let f : EuclideanSpace ℝ (Fin n) → ℂ := fun x ↦ (η x : ℂ)
  have hf_smooth : ContDiff ℝ ∞ f := Complex.ofRealCLM.contDiff.comp η.contDiff
  have hf_cpt : HasCompactSupport f := η.hasCompactSupport.comp_left Complex.ofReal_zero
  have hf_mem : MemLp f 2 (Complex.expWeightMeasure volume (gaussianWeight n)) :=
    Complex.memLp_two_expWeightMeasure_of_continuous_hasCompactSupport
      (continuous_gaussianWeight n) hf_smooth.continuous hf_cpt
  obtain ⟨u, hu_mem, hu_weak, hu_le⟩ := exists_weakPolyLaplacian_gaussian hn hP hm hf_mem
  refine ⟨f, u, hf_mem, hu_mem, hu_weak, ?_, hu_le⟩
  by_contra! hu_nonpos
  have hu_int_nonneg : 0 ≤ ∫ x, ‖u x‖ ^ 2 * Real.exp (-‖x‖ ^ 2) :=
    integral_nonneg fun _ ↦ mul_nonneg (sq_nonneg _) (Real.exp_nonneg _)
  have hu_int_zero : ∫ x, ‖u x‖ ^ 2 * Real.exp (-gaussianWeight n x) = 0 := by
    simpa only [gaussianWeight_apply] using le_antisymm hu_nonpos hu_int_nonneg
  have hu_mem_int := ((Complex.memLp_two_expWeightMeasure_iff
    (measurable_gaussianWeight n)).mp hu_mem).2
  have hu_ae_zero_w : (fun x ↦ ‖u x‖ ^ 2 * Real.exp (-gaussianWeight n x)) =ᵐ[volume] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae
      (ae_of_all _ fun _ ↦ mul_nonneg (sq_nonneg _) (Real.exp_nonneg _)) hu_mem_int).mp hu_int_zero
  have hu_ae_zero : u =ᵐ[volume] 0 := by
    filter_upwards [hu_ae_zero_w] with x hx
    have hmul : ‖u x‖ ^ 2 * Real.exp (-gaussianWeight n x) = 0 := hx
    rcases mul_eq_zero.mp hmul with hsq | hexp
    · exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    · exact absurd hexp (Real.exp_ne_zero _)
  have h0_weak : HasWeakPolyLaplacian P (0 : EuclideanSpace ℝ (Fin n) → ℂ) 0 :=
    ⟨memLpLoc_zero, memLpLoc_zero, fun ϕ _ _ ↦ by simp⟩
  have hf_ae_zero : f =ᵐ[volume] 0 :=
    (hu_weak.congr_ae hu_ae_zero EventuallyEq.rfl).ae_eq h0_weak
  have hf_int_zero : ∫ x, ‖f x‖ ^ 2 * Real.exp (-‖x‖ ^ 2) = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hf_ae_zero] with x hx
    have hfx : f x = 0 := hx
    simp [hfx]
  have hf_pos : 0 < ∫ x, ‖f x‖ ^ 2 * Real.exp (-‖x‖ ^ 2) := by
    have hcont : Continuous (fun x ↦ ‖f x‖ ^ 2 * Real.exp (-‖x‖ ^ 2)) :=
      (hf_smooth.continuous.norm.pow 2).mul
        (Real.continuous_exp.comp (continuous_norm.pow 2).neg)
    have hcpt : HasCompactSupport (fun x ↦ ‖f x‖ ^ 2 * Real.exp (-‖x‖ ^ 2)) :=
      ((hf_cpt.comp_left norm_zero).comp_left (zero_pow two_ne_zero)).mul_right
    have h0 : ‖f 0‖ ^ 2 * Real.exp (-‖(0 : EuclideanSpace ℝ (Fin n))‖ ^ 2) ≠ 0 := by
      have hη0 : η 0 = 1 := η.one_of_mem_closedBall (mem_closedBall_self zero_le_one)
      simp [f, hη0]
    exact hcont.integral_pos_of_hasCompactSupport_nonneg_ne_zero hcpt
      (fun _ ↦ mul_nonneg (sq_nonneg _) (Real.exp_nonneg _)) h0
  linarith

end PolynomialEstimateAndRightInverse

end Papers.arxiv_2106_03938
