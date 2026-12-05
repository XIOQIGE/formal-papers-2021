module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaehoan Kim, Jaeyong Lee, "Identifiability
   of Covariance Kernels in the Gaussian Process Regression Model", arXiv:2108.04715,
   https://arxiv.org/abs/2108.04715, DOI: https://doi.org/10.7465/jkdi.2021.32.6.1373. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.PolyharmonicSpline.Basic
public import PaperLib.Probability.StochasticProcess.ProjectiveLimit.Gaussian
public import Mathlib.Analysis.InnerProductSpace.PiL2

import PaperLib.Analysis.CompletelyMonotone.Schoenberg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Covariance Kernels, Distance Sets, and Gaussian Process Realizations

This module formalizes the RBF and periodic covariance kernels, their Gram matrices, pairwise
distance sets, positive-semidefiniteness via Schoenberg's theorem, and canonical Gaussian process
law realizations for the mixed-kernel Gaussian process regression models of Kim and Lee
(`arXiv:2108.04715`) under standard Lean axioms.

## Main declarations

* `rbfKernel`, `rbfKernel_def`, `rbfKernel_apply`, `rbfKernel_real_apply`, `rbfKernel_symm`,
  `rbfKernel_self`, `rbfKernel_nonneg`, `rbfKernel_pos`: the radial basis function (RBF)
  covariance kernel $K_{\mathrm{RBF}}(x, y; (\sigma, l)) = \sigma^2 \exp(-\|x - y\|^2 / l^2)$.
* `periodicKernel`, `periodicKernel_def`, `periodicKernel_apply`, `periodicKernel_symm`,
  `periodicKernel_self`, `periodicKernel_nonneg`, `periodicKernel_pos`,
  `periodicKernel_eq_exp_cos`, `periodicKernel_eq_sq_of_sub_eq_int_mul`: the periodic covariance
  kernel $K_{\mathrm{period}}(x, y; (\tau, s)) = \tau^2 \exp(-2\sin^2(\pi(x - y)/p)/s^2)$.
* `rbfGramMatrix`, `periodicGramMatrix`: finite Gram matrices at design points $x_1, \dots, x_n$.
* `distanceSet`, `distanceFinset`, `mem_distanceSet`, `mem_distanceFinset`, `coe_distanceFinset`,
  `zero_mem_distanceSet`, `nonneg_of_mem_distanceSet`, `dist_mem_distanceSet`,
  `distanceSet_real_iff`: the pairwise distance set $X = \{\|x_i - x_j\|\}$.
* `isCovarianceKernel_rbfKernel`, `isCovarianceKernel_periodicKernel`,
  `isCovarianceKernel_rbfPeriodic`, `isCovarianceKernel_twoRBF`,
  `kernel_eq_of_gaussianProcessLaw_eq`, `gramMatrix_eq_of_gaussianProcessLaw_eq_rbfPeriodic`,
  `gramMatrix_eq_of_gaussianProcessLaw_eq_twoRBF`: covariance-kernel proofs via Schoenberg's
  theorem and path-space Gaussian process law to Gram-matrix equality bridges.
-/

@[expose] public section

namespace Papers.arxiv_2108_04715

/-! ### RBF and Periodic Covariance Kernels -/

section RBFKernel

variable {E : Type*} [SeminormedAddCommGroup E]

/-- The radial basis function (RBF) covariance kernel
$K_{\mathrm{RBF}}(x, y; (\sigma, l)) = \sigma^2 \exp(-\|x - y\|^2 / l^2)$ on a seminormed
additive commutative group, defined in terms of `RadialBasis.gaussianKernel`. -/
noncomputable def rbfKernel (σ l : ℝ) (x y : E) : ℝ :=
  σ ^ 2 * RadialBasis.gaussianKernel (1 / l ^ 2) x y

/-- Definitional formula for `rbfKernel` via `RadialBasis.gaussianKernel`. -/
theorem rbfKernel_def (σ l : ℝ) (x y : E) :
    rbfKernel σ l x y = σ ^ 2 * RadialBasis.gaussianKernel (1 / l ^ 2) x y := rfl

/-- Explicit exponential evaluation formula for `rbfKernel`. -/
@[simp, grind =]
theorem rbfKernel_apply (σ l : ℝ) (x y : E) :
    rbfKernel σ l x y = σ ^ 2 * Real.exp (-‖x - y‖ ^ 2 / l ^ 2) := by
  rw [rbfKernel_def, RadialBasis.gaussianKernel_def]
  congr 2
  ring

/-- Explicit exponential formula for `rbfKernel` on `ℝ`. -/
theorem rbfKernel_real_apply (σ l x y : ℝ) :
    rbfKernel σ l x y = σ ^ 2 * Real.exp (-(x - y) ^ 2 / l ^ 2) := by
  rw [rbfKernel_apply, Real.norm_eq_abs, sq_abs]

/-- Symmetry of `rbfKernel`: $K_{\mathrm{RBF}}(x, y) = K_{\mathrm{RBF}}(y, x)$. -/
theorem rbfKernel_symm (σ l : ℝ) (x y : E) : rbfKernel σ l x y = rbfKernel σ l y x := by
  rw [rbfKernel_def, rbfKernel_def, RadialBasis.gaussianKernel_symm]

/-- Diagonal value of `rbfKernel`: $K_{\mathrm{RBF}}(x, x) = \sigma^2$. -/
theorem rbfKernel_self (σ l : ℝ) (x : E) : rbfKernel σ l x x = σ ^ 2 := by
  simp

/-- Nonnegativity of `rbfKernel`. -/
theorem rbfKernel_nonneg (σ l : ℝ) (x y : E) : 0 ≤ rbfKernel σ l x y := by
  rw [rbfKernel_apply]
  positivity

/-- Strict positivity of `rbfKernel` when $\sigma \neq 0$. -/
theorem rbfKernel_pos {σ l : ℝ} (hσ : σ ≠ 0) (x y : E) : 0 < rbfKernel σ l x y := by
  rw [rbfKernel_apply]
  positivity

end RBFKernel

section PeriodicKernel

/-- The periodic covariance kernel
$K_{\mathrm{period}}(x, y; (\tau, s)) = \tau^2 \exp(-2 \sin^2(\pi(x - y)/p) / s^2)$
with period $p$ on $\mathbb{R}$. -/
noncomputable def periodicKernel (τ s p : ℝ) (x y : ℝ) : ℝ :=
  τ ^ 2 * Real.exp (-2 * Real.sin (Real.pi * (x - y) / p) ^ 2 / s ^ 2)

/-- Definitional formula for `periodicKernel`. -/
theorem periodicKernel_def (τ s p x y : ℝ) :
    periodicKernel τ s p x y =
      τ ^ 2 * Real.exp (-2 * Real.sin (Real.pi * (x - y) / p) ^ 2 / s ^ 2) := rfl

/-- Evaluation formula for `periodicKernel`. -/
@[simp, grind =]
theorem periodicKernel_apply (τ s p x y : ℝ) :
    periodicKernel τ s p x y =
      τ ^ 2 * Real.exp (-2 * Real.sin (Real.pi * (x - y) / p) ^ 2 / s ^ 2) := rfl

/-- Symmetry of `periodicKernel`: $K_{\mathrm{period}}(x, y) = K_{\mathrm{period}}(y, x)$. -/
theorem periodicKernel_symm (τ s p x y : ℝ) :
    periodicKernel τ s p x y = periodicKernel τ s p y x := by
  rw [periodicKernel_apply, periodicKernel_apply]
  have hsin : Real.sin (Real.pi * (x - y) / p) ^ 2 = Real.sin (Real.pi * (y - x) / p) ^ 2 := by
    rw [show Real.pi * (x - y) / p = -(Real.pi * (y - x) / p) by ring, Real.sin_neg, neg_sq]
  rw [hsin]

/-- Diagonal value of `periodicKernel`: $K_{\mathrm{period}}(x, x) = \tau^2$. -/
theorem periodicKernel_self (τ s p x : ℝ) : periodicKernel τ s p x x = τ ^ 2 := by
  simp

/-- Nonnegativity of `periodicKernel`. -/
theorem periodicKernel_nonneg (τ s p x y : ℝ) : 0 ≤ periodicKernel τ s p x y := by
  rw [periodicKernel_apply]
  positivity

/-- Strict positivity of `periodicKernel` when $\tau \neq 0$. -/
theorem periodicKernel_pos {τ s p : ℝ} (hτ : τ ≠ 0) (x y : ℝ) :
    0 < periodicKernel τ s p x y := by
  rw [periodicKernel_apply]
  positivity

/-- Half-angle cosine representation of `periodicKernel` for $s \neq 0$:
$K_{\mathrm{period}}(x, y) = \tau^2 \exp(-1/s^2) \exp(\cos(2\pi(x - y)/p)/s^2)$. -/
theorem periodicKernel_eq_exp_cos {τ s p x y : ℝ} (hs : s ≠ 0) :
    periodicKernel τ s p x y =
      τ ^ 2 * Real.exp (-1 / s ^ 2) *
        Real.exp (Real.cos (2 * Real.pi * (x - y) / p) / s ^ 2) := by
  rw [periodicKernel_apply, mul_assoc, ← Real.exp_add]
  have hcos : Real.cos (2 * Real.pi * (x - y) / p) =
      1 - 2 * Real.sin (Real.pi * (x - y) / p) ^ 2 := by
    rw [show 2 * Real.pi * (x - y) / p = 2 * (Real.pi * (x - y) / p) by ring, Real.cos_two_mul']
    linarith [Real.sin_sq_add_cos_sq (Real.pi * (x - y) / p)]
  have hexp : -2 * Real.sin (Real.pi * (x - y) / p) ^ 2 / s ^ 2 =
      -1 / s ^ 2 + Real.cos (2 * Real.pi * (x - y) / p) / s ^ 2 := by
    rw [hcos]
    field_simp [hs]
    ring
  rw [hexp]

/-- When $x - y = k p$ for an integer $k$ ($p \neq 0$), the periodic kernel equals $\tau^2$. -/
theorem periodicKernel_eq_sq_of_sub_eq_int_mul {τ s p x y : ℝ} (hp : p ≠ 0) {k : ℤ}
    (h : x - y = k * p) : periodicKernel τ s p x y = τ ^ 2 := by
  rw [periodicKernel_apply, h,
    show Real.pi * ((k : ℝ) * p) / p = (k : ℝ) * Real.pi by field_simp [hp],
    Real.sin_int_mul_pi]
  simp

end PeriodicKernel

/-! ### Gram Matrices and Pairwise Distance Sets -/

section GramMatrices

/-- The $n \times n$ RBF Gram matrix $[K_{\mathrm{RBF}}(x_i, x_j; (\sigma, l))]_{i, j}$. -/
noncomputable def rbfGramMatrix {E : Type*} [SeminormedAddCommGroup E] {n : ℕ}
    (σ l : ℝ) (x : Fin n → E) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ rbfKernel σ l (x i) (x j)

/-- Definitional formula for `rbfGramMatrix`. -/
theorem rbfGramMatrix_def {E : Type*} [SeminormedAddCommGroup E] {n : ℕ}
    (σ l : ℝ) (x : Fin n → E) :
    rbfGramMatrix σ l x = Matrix.of fun i j ↦ rbfKernel σ l (x i) (x j) := rfl

/-- Entrywise evaluation of `rbfGramMatrix`. -/
@[simp, grind =]
theorem rbfGramMatrix_apply {E : Type*} [SeminormedAddCommGroup E] {n : ℕ}
    (σ l : ℝ) (x : Fin n → E) (i j : Fin n) :
    rbfGramMatrix σ l x i j = rbfKernel σ l (x i) (x j) := rfl

/-- The $n \times n$ periodic Gram matrix $[K_{\mathrm{period}}(x_i, x_j; (\tau, s))]_{i, j}$. -/
noncomputable def periodicGramMatrix {n : ℕ} (τ s p : ℝ) (x : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ periodicKernel τ s p (x i) (x j)

/-- Definitional formula for `periodicGramMatrix`. -/
theorem periodicGramMatrix_def {n : ℕ} (τ s p : ℝ) (x : Fin n → ℝ) :
    periodicGramMatrix τ s p x = Matrix.of fun i j ↦ periodicKernel τ s p (x i) (x j) := rfl

/-- Entrywise evaluation of `periodicGramMatrix`. -/
@[simp, grind =]
theorem periodicGramMatrix_apply {n : ℕ} (τ s p : ℝ) (x : Fin n → ℝ) (i j : Fin n) :
    periodicGramMatrix τ s p x i j = periodicKernel τ s p (x i) (x j) := rfl

end GramMatrices

section DistanceSet

variable {E : Type*} [SeminormedAddCommGroup E]

/-- The set $X = \{\|x_i - x_j\| : 1 \le i, j \le n\}$ of pairwise distances among design points
$x : \mathrm{Fin}\,n \to E$. -/
def distanceSet {n : ℕ} (x : Fin n → E) : Set ℝ :=
  {d : ℝ | ∃ i j : Fin n, ‖x i - x j‖ = d}

/-- Definitional formula for `distanceSet`. -/
theorem distanceSet_def {n : ℕ} (x : Fin n → E) :
    distanceSet x = {d : ℝ | ∃ i j : Fin n, ‖x i - x j‖ = d} := rfl

/-- Finite-set version of `distanceSet`, constructed classically so no `[DecidableEq]` binder is
required. -/
noncomputable def distanceFinset {n : ℕ} (x : Fin n → E) : Finset ℝ :=
  let _ := Classical.decEq ℝ
  (Finset.univ ×ˢ Finset.univ).image fun p : Fin n × Fin n ↦ ‖x p.1 - x p.2‖

/-- Membership characterization for `distanceSet`. -/
@[simp, grind =]
theorem mem_distanceSet {n : ℕ} (x : Fin n → E) (d : ℝ) :
    d ∈ distanceSet x ↔ ∃ i j : Fin n, ‖x i - x j‖ = d := Iff.rfl

/-- Membership characterization for `distanceFinset`. -/
@[simp, grind =]
theorem mem_distanceFinset {n : ℕ} (x : Fin n → E) (d : ℝ) :
    d ∈ distanceFinset x ↔ ∃ i j : Fin n, ‖x i - x j‖ = d := by
  rw [distanceFinset, Finset.mem_image]
  constructor
  · rintro ⟨⟨i, j⟩, _, rfl⟩
    exact ⟨i, j, rfl⟩
  · rintro ⟨i, j, rfl⟩
    exact ⟨(i, j), Finset.mem_product.mpr ⟨Finset.mem_univ i, Finset.mem_univ j⟩, rfl⟩

/-- Coercion from `distanceFinset` to `Set ℝ` coincides with `distanceSet`. -/
@[simp]
theorem coe_distanceFinset {n : ℕ} (x : Fin n → E) :
    (distanceFinset x : Set ℝ) = distanceSet x := by
  ext d
  simp

/-- For $n > 0$, $0$ belongs to `distanceSet x`. -/
theorem zero_mem_distanceSet {n : ℕ} (hn : 0 < n) (x : Fin n → E) :
    (0 : ℝ) ∈ distanceSet x :=
  ⟨⟨0, hn⟩, ⟨0, hn⟩, by simp⟩

/-- Every element of `distanceSet x` is nonnegative. -/
theorem nonneg_of_mem_distanceSet {n : ℕ} {x : Fin n → E} {d : ℝ} (hd : d ∈ distanceSet x) :
    0 ≤ d := by
  obtain ⟨i, j, rfl⟩ := hd
  exact norm_nonneg _

/-- Every pairwise distance `‖x i - x j‖` belongs to `distanceSet x`. -/
theorem dist_mem_distanceSet {n : ℕ} (x : Fin n → E) (i j : Fin n) :
    ‖x i - x j‖ ∈ distanceSet x :=
  ⟨i, j, rfl⟩

/-- On $\mathbb{R}$, membership in `distanceSet x` is given by $|x_i - x_j| = d$. -/
theorem distanceSet_real_iff {n : ℕ} (x : Fin n → ℝ) (d : ℝ) :
    d ∈ distanceSet x ↔ ∃ i j : Fin n, |x i - x j| = d := by
  simp [mem_distanceSet, Real.norm_eq_abs]

end DistanceSet

/-! ### Covariance Kernels and Gaussian Process Realizations -/

section GaussianRealization

private lemma isCovarianceKernel_exp_neg_mul {T : Type*} {K : T → T → ℝ}
    (hK : TauCeti.IsConditionallyNegDef K) {t : ℝ} (ht : 0 ≤ t) :
    ProbabilityTheory.IsCovarianceKernel (fun x y ↦ Real.exp (-(t * K x y))) := by
  rw [ProbabilityTheory.isCovarianceKernel_iff]
  intro I
  have hpsd : Matrix.PosSemidef (fun x y : T ↦ Real.exp (-(t * K x y))) :=
    (TauCeti.isConditionallyNegDef_iff_posSemidef_real_exp_nonneg.mp hK) t ht
  exact hpsd.submatrix (Subtype.val : I → T)

private lemma isConditionallyNegDef_sin_sq (p : ℝ) :
    TauCeti.IsConditionallyNegDef (fun x y : ℝ ↦ 2 * Real.sin (Real.pi * (x - y) / p) ^ 2) := by
  rw [TauCeti.isConditionallyNegDef_iff]
  refine ⟨fun x y ↦ ?_, fun n x c hc ↦ ?_⟩
  · rw [show Real.pi * (x - y) / p = -(Real.pi * (y - x) / p) by ring, Real.sin_neg, neg_sq]
  · let θ : ℝ → ℝ := fun u ↦ 2 * Real.pi * u / p
    have hid (u v : ℝ) : 2 * Real.sin (Real.pi * (u - v) / p) ^ 2 =
        1 - (Real.cos (θ u) * Real.cos (θ v) + Real.sin (θ u) * Real.sin (θ v)) := by
      have hcos : Real.cos (θ u - θ v) = 1 - 2 * Real.sin (Real.pi * (u - v) / p) ^ 2 := by
        rw [show θ u - θ v = 2 * (Real.pi * (u - v) / p) by simp [θ]; ring, Real.cos_two_mul']
        linarith [Real.sin_sq_add_cos_sq (Real.pi * (u - v) / p)]
      linarith [Real.cos_sub (θ u) (θ v)]
    have hsq (f : Fin n → ℝ) :
        (∑ i, ∑ j, c i * c j * (f i * f j)) = (∑ i, c i * f i) ^ 2 := by
      simp_rw [sq, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    have hsum : (∑ i, ∑ j, c i * c j * (2 * Real.sin (Real.pi * (x i - x j) / p) ^ 2)) =
        (∑ i, c i) ^ 2 - (∑ i, c i * Real.cos (θ (x i))) ^ 2 -
          (∑ i, c i * Real.sin (θ (x i))) ^ 2 := by
      simp_rw [hid, mul_sub, mul_one, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        hsq (fun i ↦ Real.cos (θ (x i))), hsq (fun i ↦ Real.sin (θ (x i)))]
      have h1 : (∑ i, ∑ j, c i * c j) = (∑ i, c i) ^ 2 := by
        simp_rw [sq, Finset.sum_mul, Finset.mul_sum]
      rw [h1]
      ring
    rw [hsum, hc, zero_pow two_ne_zero]
    nlinarith [sq_nonneg (∑ i, c i * Real.cos (θ (x i))),
      sq_nonneg (∑ i, c i * Real.sin (θ (x i)))]

/-- Every RBF kernel `rbfKernel σ l` on a real inner product space is a positive-semidefinite
covariance kernel. -/
theorem isCovarianceKernel_rbfKernel {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] (σ l : ℝ) :
    ProbabilityTheory.IsCovarianceKernel (rbfKernel (E := E) σ l) := by
  have hexp : ProbabilityTheory.IsCovarianceKernel
      (fun x y : E ↦ Real.exp (-((1 / l ^ 2) * ‖x - y‖ ^ 2))) :=
    isCovarianceKernel_exp_neg_mul TauCeti.isConditionallyNegDef_norm_sub_sq (by positivity)
  have hsmul := hexp.smul (sq_nonneg σ)
  have heq : (fun x y : E ↦ σ ^ 2 * Real.exp (-((1 / l ^ 2) * ‖x - y‖ ^ 2))) =
      rbfKernel (E := E) σ l := by
    ext x y
    rw [rbfKernel_apply]
    congr 2
    ring
  exact heq ▸ hsmul

/-- Every periodic kernel `periodicKernel τ s p` on $\mathbb{R}$ is a positive-semidefinite
covariance kernel. -/
theorem isCovarianceKernel_periodicKernel (τ s p : ℝ) :
    ProbabilityTheory.IsCovarianceKernel (periodicKernel τ s p) := by
  have hexp : ProbabilityTheory.IsCovarianceKernel
      (fun x y : ℝ ↦ Real.exp (-((1 / s ^ 2) * (2 * Real.sin (Real.pi * (x - y) / p) ^ 2)))) :=
    isCovarianceKernel_exp_neg_mul (isConditionallyNegDef_sin_sq p) (by positivity)
  have hsmul := hexp.smul (sq_nonneg τ)
  have heq : (fun x y : ℝ ↦
        τ ^ 2 * Real.exp (-((1 / s ^ 2) * (2 * Real.sin (Real.pi * (x - y) / p) ^ 2)))) =
      periodicKernel τ s p := by
    ext x y
    rw [periodicKernel_apply]
    congr 2
    ring
  exact heq ▸ hsmul

/-- The RBF-periodic mixed kernel `rbfKernel σ l + periodicKernel τ s p` on $\mathbb{R}$ is a
covariance kernel. -/
theorem isCovarianceKernel_rbfPeriodic (σ l τ s p : ℝ) :
    ProbabilityTheory.IsCovarianceKernel
      (fun x y ↦ rbfKernel σ l x y + periodicKernel τ s p x y) :=
  (isCovarianceKernel_rbfKernel σ l).add (isCovarianceKernel_periodicKernel τ s p)

/-- The 2-RBF mixed kernel `rbfKernel σ₁ l₁ + rbfKernel σ₂ l₂` on any real inner product space
is a covariance kernel. -/
theorem isCovarianceKernel_twoRBF {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] (σ₁ l₁ σ₂ l₂ : ℝ) :
    ProbabilityTheory.IsCovarianceKernel
      (fun x y : E ↦ rbfKernel σ₁ l₁ x y + rbfKernel σ₂ l₂ x y) :=
  (isCovarianceKernel_rbfKernel σ₁ l₁).add (isCovarianceKernel_rbfKernel σ₂ l₂)

/-- Equality of two centered canonical Gaussian process laws implies pointwise equality of their
covariance kernels. -/
theorem kernel_eq_of_gaussianProcessLaw_eq {T : Type*} {K₁ K₂ : T → T → ℝ}
    {hK₁ : ProbabilityTheory.IsCovarianceKernel K₁}
    {hK₂ : ProbabilityTheory.IsCovarianceKernel K₂}
    (h : ProbabilityTheory.gaussianProcessLaw 0 K₁ hK₁ =
      ProbabilityTheory.gaussianProcessLaw 0 K₂ hK₂)
    (s t : T) : K₁ s t = K₂ s t := by
  rw [← ProbabilityTheory.covariance_eval_gaussianProcessLaw 0 K₁ hK₁ s t, h,
    ProbabilityTheory.covariance_eval_gaussianProcessLaw 0 K₂ hK₂ s t]

/-- Equality of centered RBF-periodic Gaussian process laws implies equality of the corresponding
summed Gram matrices on any finite node configuration $x : \mathrm{Fin}\,n \to \mathbb{R}$. -/
theorem gramMatrix_eq_of_gaussianProcessLaw_eq_rbfPeriodic
    {σ₁ l₁ τ₁ s₁ σ₂ l₂ τ₂ s₂ p : ℝ}
    {hK₁ : ProbabilityTheory.IsCovarianceKernel
      (fun u v ↦ rbfKernel σ₁ l₁ u v + periodicKernel τ₁ s₁ p u v)}
    {hK₂ : ProbabilityTheory.IsCovarianceKernel
      (fun u v ↦ rbfKernel σ₂ l₂ u v + periodicKernel τ₂ s₂ p u v)}
    (h : ProbabilityTheory.gaussianProcessLaw 0
        (fun u v ↦ rbfKernel σ₁ l₁ u v + periodicKernel τ₁ s₁ p u v) hK₁ =
      ProbabilityTheory.gaussianProcessLaw 0
        (fun u v ↦ rbfKernel σ₂ l₂ u v + periodicKernel τ₂ s₂ p u v) hK₂)
    {n : ℕ} (x : Fin n → ℝ) :
    rbfGramMatrix σ₁ l₁ x + periodicGramMatrix τ₁ s₁ p x =
      rbfGramMatrix σ₂ l₂ x + periodicGramMatrix τ₂ s₂ p x := by
  ext i j
  exact kernel_eq_of_gaussianProcessLaw_eq h (x i) (x j)

/-- Equality of centered 2-RBF Gaussian process laws implies equality of the corresponding summed
Gram matrices on any finite node configuration $x : \mathrm{Fin}\,n \to E$. -/
theorem gramMatrix_eq_of_gaussianProcessLaw_eq_twoRBF {E : Type*} [SeminormedAddCommGroup E]
    {σ₁₁ l₁₁ σ₁₂ l₁₂ σ₂₁ l₂₁ σ₂₂ l₂₂ : ℝ}
    {hK₁ : ProbabilityTheory.IsCovarianceKernel
      (fun u v : E ↦ rbfKernel σ₁₁ l₁₁ u v + rbfKernel σ₁₂ l₁₂ u v)}
    {hK₂ : ProbabilityTheory.IsCovarianceKernel
      (fun u v : E ↦ rbfKernel σ₂₁ l₂₁ u v + rbfKernel σ₂₂ l₂₂ u v)}
    (h : ProbabilityTheory.gaussianProcessLaw 0
        (fun u v : E ↦ rbfKernel σ₁₁ l₁₁ u v + rbfKernel σ₁₂ l₁₂ u v) hK₁ =
      ProbabilityTheory.gaussianProcessLaw 0
        (fun u v : E ↦ rbfKernel σ₂₁ l₂₁ u v + rbfKernel σ₂₂ l₂₂ u v) hK₂)
    {n : ℕ} (x : Fin n → E) :
    rbfGramMatrix σ₁₁ l₁₁ x + rbfGramMatrix σ₁₂ l₁₂ x =
      rbfGramMatrix σ₂₁ l₂₁ x + rbfGramMatrix σ₂₂ l₂₂ x := by
  ext i j
  exact kernel_eq_of_gaussianProcessLaw_eq h (x i) (x j)

end GaussianRealization

end Papers.arxiv_2108_04715
