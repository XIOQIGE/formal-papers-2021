module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Regina S. Burachik, Bethany I. Caldwell, and
   C. Yalçın Kaya, "A Generalized Multivariable Newton Method", arXiv:2103.14774 (v1),
   https://arxiv.org/abs/2103.14774. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2103_14774.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Hessian Operators, Spectral Quantities, and Generalized Newton Assumptions

Second-order coordinate Hessian tuples and quadratic-form vectors, real symmetric matrix eigenvalue
extrema and spectral radius, elementary interval square bounds, convergence-rate predicates,
standing assumptions $(H_0)$–$(H_3)$, local Jacobian and bi-Lipschitz estimates, and the
generalized multivariable Newton iteration on `EuclideanSpace ℝ (Fin n)`.

## Main declarations

- **Second-order Hessian tuples and norms**:
  `hessianTuple`, `hessianDiag`, `hessianQuadVec`, `hessianQuadVec_const`, `hessianTupleNorm`,
  `hessianDiagNorm`, `hessianTupleNorm_eq_norm_opNormVec`, `norm_hessianQuadVec_const_le`.
- **Symmetric spectral quantities**:
  `symmEigenvalues`, `symmEigenvalues_eq_spectrum`, `symmMinEigenvalue`, `symmMaxEigenvalue`,
  `symmSpectralRadius`, `norm_eq_symmSpectralRadius`, `symmSpectralRadius_eq_sSup`,
  `abs_symmMinEigenvalue_sub_le`, `abs_symmMaxEigenvalue_sub_le`,
  `abs_symmSpectralRadius_sub_le`, `hessianTupleNorm_eq_sqrt_sum_symmSpectralRadius_sq`.
- **Interval square bounds and convergence-rate predicates**:
  `sq_bounds_of_nonneg`, `sq_bounds_of_nonpos`, `sq_bounds_of_neg_pos`, `ConvergesWithOrder`,
  `ConvergesQuadraticallyWith`, `HasQuadraticErrorConstant`,
  `ConvergesQuadraticallyWith.hasQuadraticErrorConstant`.
- **Standing assumptions, local bounds, and iterations**:
  `AssumptionH0`, `AssumptionH1`, `AssumptionH2`, `AssumptionH3`, `GenNewtonAssumptions`,
  `exists_jacobian_norm_bounds`, `exists_localInv_bilipschitz_ball`,
  `genNewtonAssumptions_sub_const_id`, `fixedPointSeq`, `genNewtonStep`, `genNewtonSeq`,
  `genNewtonStep_eq_self_of_eq_zero`, `genNewtonStep_id`, `genNewtonSeq_eq_fixedPointSeq`.

## Source correspondence

Anchored to `gnewton.tex` (`arXiv:2103.14774v1`, Section 2):
- Definition 2.3: `hessianTuple`, `hessianDiag`, `hessianQuadVec`,
  `hessianQuadVec_const`, `hessianTupleNorm`, `hessianDiagNorm`,
  `hessianTupleNorm_eq_norm_opNormVec`, `norm_hessianQuadVec_const_le`.
- Definition 2.4 & Remark 2.3: `symmEigenvalues`, `symmMinEigenvalue`,
  `symmMaxEigenvalue`, `symmSpectralRadius`, `norm_eq_symmSpectralRadius`,
  `symmSpectralRadius_eq_sSup`, `hessianTupleNorm_eq_sqrt_sum_symmSpectralRadius_sq`.
- Fact 2.1: `sq_bounds_of_nonneg`, `sq_bounds_of_nonpos`, `sq_bounds_of_neg_pos`.
- Definition 2.5: `ConvergesWithOrder`, `ConvergesQuadraticallyWith`,
  `HasQuadraticErrorConstant`, `ConvergesQuadraticallyWith.hasQuadraticErrorConstant`.
- Main assumptions $(H_0)$–$(H_3)$ & Remarks 2.4–2.5:
  `AssumptionH0`, `AssumptionH1`, `AssumptionH2`, `AssumptionH3`, `GenNewtonAssumptions`,
  `exists_jacobian_norm_bounds`, `exists_localInv_bilipschitz_ball`,
  `genNewtonAssumptions_sub_const_id`.
- Definition 2.6 & Eq. (10): `fixedPointSeq`,
  `genNewtonStep`, `genNewtonSeq`, `genNewtonStep_eq_self_of_eq_zero`, `genNewtonStep_id`,
  `genNewtonSeq_eq_fixedPointSeq`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2103_14774

open Filter Set
open scoped Topology BigOperators InnerProductSpace ContDiff Matrix Matrix.Norms.L2Operator

/-! ### 1. Second-Order Hessian Operators -/

section HessianTupleOps
variable {n : ℕ} (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))

/-- The tuple `T_g(z¹, …, zⁿ)` of coordinate Hessian matrices `i ↦ ∇²g_i(zⁱ)`. -/
noncomputable def hessianTuple (z : Fin n → EuclideanSpace ℝ (Fin n)) :
    Fin n → Matrix (Fin n) (Fin n) ℝ := fun i ↦ coordHessian g i (z i)
theorem hessianTuple_def (z : Fin n → EuclideanSpace ℝ (Fin n)) :
    hessianTuple g z = fun i ↦ coordHessian g i (z i) := by rfl
@[simp, grind =] theorem hessianTuple_apply (z : Fin n → EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    hessianTuple g z i = coordHessian g i (z i) := by rfl

/-- Diagonal shorthand `T_g(x) := T_g(x, …, x)` evaluating every coordinate Hessian at `x`. -/
noncomputable def hessianDiag (x : EuclideanSpace ℝ (Fin n)) : Fin n → Matrix (Fin n) (Fin n) ℝ :=
  hessianTuple g (fun _ ↦ x)
theorem hessianDiag_def (x : EuclideanSpace ℝ (Fin n)) :
    hessianDiag g x = hessianTuple g (fun _ ↦ x) := by rfl
@[simp, grind =] theorem hessianDiag_apply (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    hessianDiag g x i = coordHessian g i x := by rfl

/-- Quadratic-form evaluation vector `T_g(z¹, …, zⁿ)_{(u¹, …, uⁿ)}` with `i`-th entry
`(uⁱ)ᵀ ∇²g_i(zⁱ) uⁱ`. -/
noncomputable def hessianQuadVec (z u : Fin n → EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i ↦ (u i).ofLp ⬝ᵥ (coordHessian g i (z i) *ᵥ (u i).ofLp)
theorem hessianQuadVec_def (z u : Fin n → EuclideanSpace ℝ (Fin n)) : hessianQuadVec g z u =
    WithLp.toLp 2 fun i ↦ (u i).ofLp ⬝ᵥ (coordHessian g i (z i) *ᵥ (u i).ofLp) := by rfl
@[simp, grind =] theorem hessianQuadVec_apply (z u : Fin n → EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (hessianQuadVec g z u).ofLp i = (u i).ofLp ⬝ᵥ (coordHessian g i (z i) *ᵥ (u i).ofLp) := by rfl

/-- Along a constant displacement `(w, …, w)`, `hessianQuadVec` equals
`quadFormVec (hessianTuple g z) w`. -/
theorem hessianQuadVec_const (z : Fin n → EuclideanSpace ℝ (Fin n)) (w : EuclideanSpace ℝ (Fin n)) :
    hessianQuadVec g z (fun _ ↦ w) = quadFormVec (hessianTuple g z) w := by
  ext i; simp

/-- Root-sum-of-squares `‖T_g(z¹, …, zⁿ)‖ := √(∑ᵢ ‖∇²g_i(zⁱ)‖²)` of coordinate Hessian norms. -/
noncomputable def hessianTupleNorm (z : Fin n → EuclideanSpace ℝ (Fin n)) : ℝ :=
  Real.sqrt (∑ i : Fin n, ‖coordHessian g i (z i)‖ ^ 2)
theorem hessianTupleNorm_def (z : Fin n → EuclideanSpace ℝ (Fin n)) :
    hessianTupleNorm g z = Real.sqrt (∑ i : Fin n, ‖coordHessian g i (z i)‖ ^ 2) := by rfl

/-- Diagonal shorthand `‖T_g(x)‖ := ‖T_g(x, …, x)‖`. -/
noncomputable def hessianDiagNorm (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  hessianTupleNorm g (fun _ ↦ x)
theorem hessianDiagNorm_def (x : EuclideanSpace ℝ (Fin n)) :
    hessianDiagNorm g x = hessianTupleNorm g (fun _ ↦ x) := by rfl

/-- `hessianTupleNorm g z` equals `‖opNormVec (hessianTuple g z)‖`. -/
theorem hessianTupleNorm_eq_norm_opNormVec (z : Fin n → EuclideanSpace ℝ (Fin n)) :
    hessianTupleNorm g z = ‖opNormVec (hessianTuple g z)‖ := by
  rw [hessianTupleNorm_def, EuclideanSpace.norm_eq]; congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [opNormVec_apply, hessianTuple_apply, Real.norm_eq_abs, sq_abs]

/-- Norm bound `‖T_g(z¹, …, zⁿ)_{(u, …, u)}‖ ≤ ‖u‖² * ‖T_g(z¹, …, zⁿ)‖`. -/
theorem norm_hessianQuadVec_const_le (z : Fin n → EuclideanSpace ℝ (Fin n))
    (u : EuclideanSpace ℝ (Fin n)) :
    ‖hessianQuadVec g z (fun _ ↦ u)‖ ≤ ‖u‖ ^ 2 * hessianTupleNorm g z := by
  rw [hessianQuadVec_const, hessianTupleNorm_eq_norm_opNormVec]
  exact norm_quadFormVec_le (hessianTuple g z) u

end HessianTupleOps

/-! ### 2. Symmetric Matrix Eigenvalues and Spectral Radius -/

section SymmSpectrum

/-- The set `Σ(A)` of real eigenvalues of a real symmetric `n × n` matrix `A`. -/
noncomputable def symmEigenvalues {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) :
    Set ℝ := Set.range (Matrix.isHermitian_iff_isSymm.mpr hA).eigenvalues
theorem symmEigenvalues_def {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) :
    symmEigenvalues hA = Set.range (Matrix.isHermitian_iff_isSymm.mpr hA).eigenvalues := by rfl
@[simp, grind =] theorem mem_symmEigenvalues_iff {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) (lam : ℝ) : lam ∈ symmEigenvalues hA ↔
      ∃ i : Fin n, (Matrix.isHermitian_iff_isSymm.mpr hA).eigenvalues i = lam := by rfl

/-- `symmEigenvalues hA` coincides with the real algebra spectrum `spectrum ℝ A`. -/
theorem symmEigenvalues_eq_spectrum {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) :
    symmEigenvalues hA = spectrum ℝ A :=
  (Matrix.isHermitian_iff_isSymm.mpr hA).spectrum_real_eq_range_eigenvalues.symm

section NonemptySymmSpectrum
variable {n : ℕ} [NeZero n]

/-- The minimum eigenvalue `λ_min(A)` of a real symmetric `n × n` matrix (`n ≠ 0`). -/
noncomputable def symmMinEigenvalue {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) : ℝ :=
  (Matrix.isHermitian_iff_isSymm.mpr hA).minEigenvalue
theorem symmMinEigenvalue_def {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) :
    symmMinEigenvalue hA = (Matrix.isHermitian_iff_isSymm.mpr hA).minEigenvalue := by rfl

/-- The maximum eigenvalue `λ_max(A)` of a real symmetric `n × n` matrix (`n ≠ 0`). -/
noncomputable def symmMaxEigenvalue {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) : ℝ :=
  (Matrix.isHermitian_iff_isSymm.mpr hA).maxEigenvalue
theorem symmMaxEigenvalue_def {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) :
    symmMaxEigenvalue hA = (Matrix.isHermitian_iff_isSymm.mpr hA).maxEigenvalue := by rfl

/-- `symmMinEigenvalue hA` is the least element of `symmEigenvalues hA`. -/
theorem isLeast_symmEigenvalues_symmMinEigenvalue {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) :
    IsLeast (symmEigenvalues hA) (symmMinEigenvalue hA) :=
  (Matrix.isHermitian_iff_isSymm.mpr hA).isLeast_range_eigenvalues_minEigenvalue

/-- `symmMaxEigenvalue hA` is the greatest element of `symmEigenvalues hA`. -/
theorem isGreatest_symmEigenvalues_symmMaxEigenvalue {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) : IsGreatest (symmEigenvalues hA) (symmMaxEigenvalue hA) :=
  (Matrix.isHermitian_iff_isSymm.mpr hA).isGreatest_range_eigenvalues_maxEigenvalue

/-- Ordering `λ_min(A) ≤ λ_max(A)` for any real symmetric matrix on a nonempty `Fin n`. -/
theorem symmMinEigenvalue_le_symmMaxEigenvalue {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) :
    symmMinEigenvalue hA ≤ symmMaxEigenvalue hA :=
  (Matrix.isHermitian_iff_isSymm.mpr hA).minEigenvalue_le_maxEigenvalue

/-- Lower Rayleigh quadratic-form bound `λ_min(A) * ‖u‖² ≤ uᵀ A u` for real symmetric `A`. -/
theorem symmMinEigenvalue_mul_norm_sq_le {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm)
    (u : EuclideanSpace ℝ (Fin n)) :
    symmMinEigenvalue hA * ‖u‖ ^ 2 ≤ u.ofLp ⬝ᵥ (A *ᵥ u.ofLp) := by
  have h := (Matrix.isHermitian_iff_isSymm.mpr hA).minEigenvalue_mul_norm_sq_le_re_inner u
  have hinner : ⟪u, A.toEuclideanLin u⟫_ℝ = u.ofLp ⬝ᵥ (A *ᵥ u.ofLp) := by
    simpa only [Matrix.toEuclideanCLM_apply] using Matrix.inner_toEuclideanCLM A u u
  rwa [RCLike.re_to_real, hinner, ← symmMinEigenvalue_def] at h

/-- Upper Rayleigh quadratic-form bound `uᵀ A u ≤ λ_max(A) * ‖u‖²` for real symmetric `A`. -/
theorem dotProduct_mulVec_le_symmMaxEigenvalue_mul_norm_sq {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) (u : EuclideanSpace ℝ (Fin n)) :
    u.ofLp ⬝ᵥ (A *ᵥ u.ofLp) ≤ symmMaxEigenvalue hA * ‖u‖ ^ 2 := by
  have h := (Matrix.isHermitian_iff_isSymm.mpr hA).re_inner_le_maxEigenvalue_mul_norm_sq u
  have hinner : ⟪u, A.toEuclideanLin u⟫_ℝ = u.ofLp ⬝ᵥ (A *ᵥ u.ofLp) := by
    simpa only [Matrix.toEuclideanCLM_apply] using Matrix.inner_toEuclideanCLM A u u
  rwa [RCLike.re_to_real, hinner, ← symmMaxEigenvalue_def] at h

/-- Spectral radius `SR(A) := max |λ_min(A)| |λ_max(A)|` of a real symmetric `n × n` matrix. -/
noncomputable def symmSpectralRadius {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) : ℝ :=
  max |symmMinEigenvalue hA| |symmMaxEigenvalue hA|
theorem symmSpectralRadius_def {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) :
    symmSpectralRadius hA = max |symmMinEigenvalue hA| |symmMaxEigenvalue hA| := by rfl

/-- The Euclidean $\ell_2$ operator norm of a real symmetric matrix equals its spectral radius. -/
theorem norm_eq_symmSpectralRadius {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) :
    ‖A‖ = symmSpectralRadius hA := by
  rw [symmSpectralRadius_def, symmMinEigenvalue_def, symmMaxEigenvalue_def,
    (Matrix.isHermitian_iff_isSymm.mpr hA).l2_opNorm_eq_max_abs_minEigenvalue_maxEigenvalue]

/-- `symmSpectralRadius hA` is the greatest element of `{ |λ| : λ ∈ Σ(A) }`. -/
theorem isGreatest_abs_symmEigenvalues {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) :
    IsGreatest ((fun lam ↦ |lam|) '' symmEigenvalues hA) (symmSpectralRadius hA) := by
  refine ⟨?_, ?_⟩
  · rw [symmSpectralRadius_def]
    rcases max_choice |symmMinEigenvalue hA| |symmMaxEigenvalue hA| with hmin | hmax
    · rw [hmin]; exact ⟨symmMinEigenvalue hA, (isLeast_symmEigenvalues_symmMinEigenvalue hA).1, rfl⟩
    · rw [hmax]
      exact ⟨symmMaxEigenvalue hA, (isGreatest_symmEigenvalues_symmMaxEigenvalue hA).1, rfl⟩
  · rintro _ ⟨lam, hlam, rfl⟩
    have hlow := (isLeast_symmEigenvalues_symmMinEigenvalue hA).2 hlam
    have hhigh := (isGreatest_symmEigenvalues_symmMaxEigenvalue hA).2 hlam
    rw [symmSpectralRadius_def, abs_le]
    exact ⟨by linarith [neg_abs_le (symmMinEigenvalue hA),
        le_max_left |symmMinEigenvalue hA| |symmMaxEigenvalue hA|],
      by linarith [le_abs_self (symmMaxEigenvalue hA),
        le_max_right |symmMinEigenvalue hA| |symmMaxEigenvalue hA|]⟩

/-- Characterization `SR(A) = sSup { |λ| : λ ∈ Σ(A) }` for a real symmetric `n × n` matrix. -/
theorem symmSpectralRadius_eq_sSup {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) :
    symmSpectralRadius hA = sSup ((fun lam ↦ |lam|) '' symmEigenvalues hA) :=
  (isGreatest_abs_symmEigenvalues hA).csSup_eq.symm

/-- Weyl perturbation bound `|λ_min(A) - λ_min(B)| ≤ ‖A - B‖` for real symmetric matrices. -/
theorem abs_symmMinEigenvalue_sub_le {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) (hB : B.IsSymm) :
    |symmMinEigenvalue hA - symmMinEigenvalue hB| ≤ ‖A - B‖ :=
  (Matrix.isHermitian_iff_isSymm.mpr hA).abs_minEigenvalue_sub_le_l2_opNorm
    (Matrix.isHermitian_iff_isSymm.mpr hB)

/-- Weyl perturbation bound `|λ_max(A) - λ_max(B)| ≤ ‖A - B‖` for real symmetric matrices. -/
theorem abs_symmMaxEigenvalue_sub_le {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) (hB : B.IsSymm) :
    |symmMaxEigenvalue hA - symmMaxEigenvalue hB| ≤ ‖A - B‖ :=
  (Matrix.isHermitian_iff_isSymm.mpr hA).abs_maxEigenvalue_sub_le_l2_opNorm
    (Matrix.isHermitian_iff_isSymm.mpr hB)

/-- Reverse-triangle Lipschitz bound `|SR(A) - SR(B)| ≤ ‖A - B‖` for real symmetric matrices. -/
theorem abs_symmSpectralRadius_sub_le {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) (hB : B.IsSymm) :
    |symmSpectralRadius hA - symmSpectralRadius hB| ≤ ‖A - B‖ := by
  rw [← norm_eq_symmSpectralRadius hA, ← norm_eq_symmSpectralRadius hB]
  exact abs_norm_sub_norm_le A B

end NonemptySymmSpectrum

/-- Spectral-radius representation `‖T_g(z¹, …, zⁿ)‖ = √(∑ᵢ SR(∇²g_i(zⁱ))²)` when `g` is $C^2$ at
each `z i`. -/
theorem hessianTupleNorm_eq_sqrt_sum_symmSpectralRadius_sq {n : ℕ} [NeZero n]
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {z : Fin n → EuclideanSpace ℝ (Fin n)} (hg : ∀ i, ContDiffAt ℝ 2 g (z i)) :
    hessianTupleNorm g z =
      Real.sqrt (∑ i : Fin n, symmSpectralRadius (coordHessian_isSymm i (hg i)) ^ 2) := by
  rw [hessianTupleNorm_def]; congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [norm_eq_symmSpectralRadius (coordHessian_isSymm i (hg i))]

end SymmSpectrum

/-! ### 3. Elementary Square Bounds on Intervals and Order of Convergence -/

section IntervalSquareBounds

/-- If `0 ≤ a ≤ b` and `q ∈ [a, b]`, then `a ^ 2 ≤ q ^ 2 ≤ b ^ 2`. -/
theorem sq_bounds_of_nonneg {a b q : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hq : q ∈ Set.Icc a b) :
    a ^ 2 ≤ q ^ 2 ∧ q ^ 2 ≤ b ^ 2 := by
  have hq0 : 0 ≤ q := ha.trans hq.1
  have hb0 : 0 ≤ b := ha.trans hab
  exact ⟨(sq_le_sq₀ ha hq0).mpr hq.1, (sq_le_sq₀ hq0 hb0).mpr hq.2⟩

/-- If `a ≤ b ≤ 0` and `q ∈ [a, b]`, then `b ^ 2 ≤ q ^ 2 ≤ a ^ 2`. -/
theorem sq_bounds_of_nonpos {a b q : ℝ} (hab : a ≤ b) (hb : b ≤ 0) (hq : q ∈ Set.Icc a b) :
    b ^ 2 ≤ q ^ 2 ∧ q ^ 2 ≤ a ^ 2 := by
  have ha0 : 0 ≤ -a := neg_nonneg.mpr (hab.trans hb)
  have hq0 : 0 ≤ -q := neg_nonneg.mpr (hq.2.trans hb)
  have hb0 : 0 ≤ -b := neg_nonneg.mpr hb
  simpa only [neg_sq] using And.intro ((sq_le_sq₀ hb0 hq0).mpr (neg_le_neg hq.2))
    ((sq_le_sq₀ hq0 ha0).mpr (neg_le_neg hq.1))

/-- If `a < 0 < b` and `q ∈ [a, b]`, then `0 ≤ q ^ 2 ≤ (max |a| |b|) ^ 2`. -/
theorem sq_bounds_of_neg_pos {a b q : ℝ} (ha : a < 0) (hb : 0 < b) (hq : q ∈ Set.Icc a b) :
    0 ≤ q ^ 2 ∧ q ^ 2 ≤ (max |a| |b|) ^ 2 := by
  refine ⟨sq_nonneg q, ?_⟩; rw [← sq_abs]
  refine (sq_le_sq₀ (abs_nonneg q) (le_max_of_le_left (abs_nonneg a))).mpr ?_
  rw [abs_le]
  have hna : |a| = -a := abs_of_neg ha
  have hpb : |b| = b := abs_of_pos hb
  exact ⟨by linarith [hq.1, le_max_left |a| |b|], by linarith [hq.2, le_max_right |a| |b|]⟩

end IntervalSquareBounds

section ConvergenceOrder
variable {n : ℕ} (xSeq : ℕ → EuclideanSpace ℝ (Fin n)) (xStar : EuclideanSpace ℝ (Fin n))

/-- Convergence of `xSeq` to `xStar` with order `α > 0` and positive asymptotic error constant
`lam > 0`. -/
def ConvergesWithOrder (α lam : ℝ) : Prop :=
  Filter.Tendsto xSeq Filter.atTop (𝓝 xStar) ∧ (∀ k, xSeq k ≠ xStar) ∧ 0 < α ∧ 0 < lam ∧
    Filter.Tendsto (fun k ↦ ‖xSeq (k + 1) - xStar‖ / ‖xSeq k - xStar‖ ^ α) Filter.atTop (𝓝 lam)
theorem convergesWithOrder_def (α lam : ℝ) : ConvergesWithOrder xSeq xStar α lam =
    (Filter.Tendsto xSeq Filter.atTop (𝓝 xStar) ∧ (∀ k, xSeq k ≠ xStar) ∧ 0 < α ∧ 0 < lam ∧
      Filter.Tendsto (fun k ↦ ‖xSeq (k + 1) - xStar‖ / ‖xSeq k - xStar‖ ^ α)
        Filter.atTop (𝓝 lam)) := by rfl
@[simp, grind =] theorem convergesWithOrder_iff (α lam : ℝ) : ConvergesWithOrder xSeq xStar α lam ↔
    Filter.Tendsto xSeq Filter.atTop (𝓝 xStar) ∧ (∀ k, xSeq k ≠ xStar) ∧ 0 < α ∧ 0 < lam ∧
      Filter.Tendsto (fun k ↦ ‖xSeq (k + 1) - xStar‖ / ‖xSeq k - xStar‖ ^ α)
        Filter.atTop (𝓝 lam) := by rfl

/-- Quadratic convergence (`α = 2`) to `xStar` with positive asymptotic error constant `lam > 0`. -/
def ConvergesQuadraticallyWith (lam : ℝ) : Prop := ConvergesWithOrder xSeq xStar 2 lam
theorem convergesQuadraticallyWith_def (lam : ℝ) :
    ConvergesQuadraticallyWith xSeq xStar lam = ConvergesWithOrder xSeq xStar 2 lam := by rfl
@[simp, grind =] theorem convergesQuadraticallyWith_iff (lam : ℝ) :
    ConvergesQuadraticallyWith xSeq xStar lam ↔
      Filter.Tendsto xSeq Filter.atTop (𝓝 xStar) ∧ (∀ k, xSeq k ≠ xStar) ∧ 0 < lam ∧
        Filter.Tendsto (fun k ↦ ‖xSeq (k + 1) - xStar‖ / ‖xSeq k - xStar‖ ^ 2)
          Filter.atTop (𝓝 lam) := by simp [convergesQuadraticallyWith_def]

/-- Quadratic convergence to `xStar` with finite nonnegative asymptotic error constant `lam ≥ 0`. -/
def HasQuadraticErrorConstant (lam : ℝ) : Prop :=
  Filter.Tendsto xSeq Filter.atTop (𝓝 xStar) ∧ (∀ k, xSeq k ≠ xStar) ∧ 0 ≤ lam ∧
    Filter.Tendsto (fun k ↦ ‖xSeq (k + 1) - xStar‖ / ‖xSeq k - xStar‖ ^ 2) Filter.atTop (𝓝 lam)
theorem hasQuadraticErrorConstant_def (lam : ℝ) : HasQuadraticErrorConstant xSeq xStar lam =
    (Filter.Tendsto xSeq Filter.atTop (𝓝 xStar) ∧ (∀ k, xSeq k ≠ xStar) ∧ 0 ≤ lam ∧
      Filter.Tendsto (fun k ↦ ‖xSeq (k + 1) - xStar‖ / ‖xSeq k - xStar‖ ^ 2)
        Filter.atTop (𝓝 lam)) := by rfl
@[simp, grind =] theorem hasQuadraticErrorConstant_iff (lam : ℝ) :
    HasQuadraticErrorConstant xSeq xStar lam ↔
      Filter.Tendsto xSeq Filter.atTop (𝓝 xStar) ∧ (∀ k, xSeq k ≠ xStar) ∧ 0 ≤ lam ∧
        Filter.Tendsto (fun k ↦ ‖xSeq (k + 1) - xStar‖ / ‖xSeq k - xStar‖ ^ 2)
          Filter.atTop (𝓝 lam) := by rfl

end ConvergenceOrder

/-- Every sequence converging quadratically with `lam > 0` satisfies `HasQuadraticErrorConstant`. -/
theorem ConvergesQuadraticallyWith.hasQuadraticErrorConstant {n : ℕ}
    {xSeq : ℕ → EuclideanSpace ℝ (Fin n)} {xStar : EuclideanSpace ℝ (Fin n)} {lam : ℝ}
    (h : ConvergesQuadraticallyWith xSeq xStar lam) :
    HasQuadraticErrorConstant xSeq xStar lam :=
  let ⟨ht, hne, hlam, hlim⟩ := (convergesQuadraticallyWith_iff xSeq xStar lam).mp h
  ⟨ht, hne, hlam.le, hlim⟩

/-! ### 4. Main Assumptions, Local Bounds, and Iteration Maps -/

section AssumptionDefs

/-- Standing assumption $(H_0)$: `0 < r`, `f xStar = 0`, and `f ∈ C¹(B(xStar, r))`. -/
def AssumptionH0 {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (xStar : EuclideanSpace ℝ (Fin n)) (r : ℝ) : Prop :=
  0 < r ∧ f xStar = 0 ∧ IsC1On f (Metric.ball xStar r)
theorem assumptionH0_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (xStar : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    AssumptionH0 f xStar r = (0 < r ∧ f xStar = 0 ∧ IsC1On f (Metric.ball xStar r)) := by rfl
@[simp, grind =] theorem assumptionH0_iff {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (xStar : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    AssumptionH0 f xStar r ↔ 0 < r ∧ f xStar = 0 ∧ IsC1On f (Metric.ball xStar r) := by rfl

/-- Standing assumption $(H_1)$: `0 < γ₁` and on `B(xStar, r)`, `J_f(x)` is invertible with
`‖(J_f(x))⁻¹‖ ≤ γ₁`. -/
def AssumptionH1 {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (xStar : EuclideanSpace ℝ (Fin n)) (r γ₁ : ℝ) : Prop :=
  0 < γ₁ ∧ ∀ x ∈ Metric.ball xStar r, IsUnit (jacobianMatrix f x) ∧ ‖(jacobianMatrix f x)⁻¹‖ ≤ γ₁
theorem assumptionH1_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (xStar : EuclideanSpace ℝ (Fin n)) (r γ₁ : ℝ) : AssumptionH1 f xStar r γ₁ =
      (0 < γ₁ ∧ ∀ x ∈ Metric.ball xStar r,
        IsUnit (jacobianMatrix f x) ∧ ‖(jacobianMatrix f x)⁻¹‖ ≤ γ₁) := by rfl
@[simp, grind =] theorem assumptionH1_iff {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (xStar : EuclideanSpace ℝ (Fin n)) (r γ₁ : ℝ) : AssumptionH1 f xStar r γ₁ ↔
      0 < γ₁ ∧ ∀ x ∈ Metric.ball xStar r,
        IsUnit (jacobianMatrix f x) ∧ ‖(jacobianMatrix f x)⁻¹‖ ≤ γ₁ := by rfl

/-- Standing assumption $(H_2)$: `0 < γ₂`, `s` is a $C^1$-homeomorphism from `B(xStar, r)` onto
`s '' B(xStar, r)`, and `‖J_s(x)‖ ≤ γ₂` on `B(xStar, r)`. -/
def AssumptionH2 {n : ℕ} (s : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (xStar : EuclideanSpace ℝ (Fin n)) (r γ₂ : ℝ) : Prop :=
  0 < γ₂ ∧ IsC1HomeomorphOn s (Metric.ball xStar r) (s '' Metric.ball xStar r) ∧
    ∀ x ∈ Metric.ball xStar r, ‖jacobianMatrix s x‖ ≤ γ₂
theorem assumptionH2_def {n : ℕ} (s : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (xStar : EuclideanSpace ℝ (Fin n)) (r γ₂ : ℝ) : AssumptionH2 s xStar r γ₂ =
      (0 < γ₂ ∧ IsC1HomeomorphOn s (Metric.ball xStar r) (s '' Metric.ball xStar r) ∧
        ∀ x ∈ Metric.ball xStar r, ‖jacobianMatrix s x‖ ≤ γ₂) := by rfl
@[simp, grind =] theorem assumptionH2_iff {n : ℕ}
    (s : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (xStar : EuclideanSpace ℝ (Fin n)) (r γ₂ : ℝ) : AssumptionH2 s xStar r γ₂ ↔
      0 < γ₂ ∧ IsC1HomeomorphOn s (Metric.ball xStar r) (s '' Metric.ball xStar r) ∧
        ∀ x ∈ Metric.ball xStar r, ‖jacobianMatrix s x‖ ≤ γ₂ := by rfl

section AssumptionH3AndBundle
variable {n : ℕ} (f s : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
  (xStar : EuclideanSpace ℝ (Fin n))

/-- Standing assumption $(H_3)$: `J_f ∈ Lip_{β₁}(B(xStar, r))` and
`J_{s⁻¹} ∈ Lip_{β₂}(s '' B(xStar, r))`. -/
def AssumptionH3 (r β₁ β₂ : ℝ) : Prop :=
  IsLipschitzOn β₁ (jacobianMatrix f) (Metric.ball xStar r) ∧
    IsLipschitzOn β₂ (jacobianMatrix (localInv s (Metric.ball xStar r))) (s '' Metric.ball xStar r)
theorem assumptionH3_def (r β₁ β₂ : ℝ) : AssumptionH3 f s xStar r β₁ β₂ =
    (IsLipschitzOn β₁ (jacobianMatrix f) (Metric.ball xStar r) ∧
      IsLipschitzOn β₂ (jacobianMatrix (localInv s (Metric.ball xStar r)))
        (s '' Metric.ball xStar r)) := by rfl
@[simp, grind =] theorem assumptionH3_iff (r β₁ β₂ : ℝ) : AssumptionH3 f s xStar r β₁ β₂ ↔
    IsLipschitzOn β₁ (jacobianMatrix f) (Metric.ball xStar r) ∧
      IsLipschitzOn β₂ (jacobianMatrix (localInv s (Metric.ball xStar r)))
        (s '' Metric.ball xStar r) := by rfl

/-- Combined standing assumptions $(H_0)$–$(H_3)$ for the generalized multivariable Newton
method. -/
def GenNewtonAssumptions (r γ₁ γ₂ β₁ β₂ : ℝ) : Prop :=
  AssumptionH0 f xStar r ∧ AssumptionH1 f xStar r γ₁ ∧
    AssumptionH2 s xStar r γ₂ ∧ AssumptionH3 f s xStar r β₁ β₂
theorem genNewtonAssumptions_def (r γ₁ γ₂ β₁ β₂ : ℝ) :
    GenNewtonAssumptions f s xStar r γ₁ γ₂ β₁ β₂ =
      (AssumptionH0 f xStar r ∧ AssumptionH1 f xStar r γ₁ ∧
        AssumptionH2 s xStar r γ₂ ∧ AssumptionH3 f s xStar r β₁ β₂) := by rfl
@[simp, grind =] theorem genNewtonAssumptions_iff (r γ₁ γ₂ β₁ β₂ : ℝ) :
    GenNewtonAssumptions f s xStar r γ₁ γ₂ β₁ β₂ ↔
      AssumptionH0 f xStar r ∧ AssumptionH1 f xStar r γ₁ ∧
        AssumptionH2 s xStar r γ₂ ∧ AssumptionH3 f s xStar r β₁ β₂ := by rfl

end AssumptionH3AndBundle
end AssumptionDefs

section AssumptionConsequences

/-- Under `AssumptionH2 s xStar r γ₂`, `s` is `γ₂`-Lipschitz on the convex ball `B(xStar, r)`. -/
theorem AssumptionH2.isLipschitzOn {n : ℕ}
    {s : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {xStar : EuclideanSpace ℝ (Fin n)} {r γ₂ : ℝ} (h2 : AssumptionH2 s xStar r γ₂) :
    IsLipschitzOn γ₂ s (Metric.ball xStar r) := by
  obtain ⟨hγ₂, hsHomeo, hJs_bd⟩ := (assumptionH2_iff _ _ _ _).mp h2
  obtain ⟨_, hsC1, _⟩ := (isC1HomeomorphOn_iff _ _ _).mp hsHomeo
  rw [isLipschitzOn_iff]
  refine ⟨hγ₂, fun x hx x' hx' ↦ ?_⟩
  refine (convex_ball xStar r).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun z hz ↦ (hsC1.differentiableAt hz).hasFDerivAt.hasFDerivWithinAt)
    (fun z hz ↦ ?_) hx' hx
  rw [← norm_jacobianMatrix (hsC1.differentiableAt hz)]; exact hJs_bd z hz

/-- Under `0 < r`, `AssumptionH2`, and `AssumptionH3`, both `‖J_f(x)‖` and
`‖J_{s⁻¹}(s x)‖ = ‖(J_s(x))⁻¹‖` are uniformly bounded by positive constants `M₁, M₂ > 0` on
`B(xStar, r)`. -/
theorem exists_jacobian_norm_bounds_of_h2_h3 {n : ℕ}
    {f s : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {xStar : EuclideanSpace ℝ (Fin n)} {r γ₂ β₁ β₂ : ℝ}
    (hr : 0 < r) (h2 : AssumptionH2 s xStar r γ₂) (h3 : AssumptionH3 f s xStar r β₁ β₂) :
    ∃ M₁ > 0, ∃ M₂ > 0, ∀ x ∈ Metric.ball xStar r,
      ‖jacobianMatrix f x‖ ≤ M₁ ∧
        ‖jacobianMatrix (localInv s (Metric.ball xStar r)) (s x)‖ = ‖(jacobianMatrix s x)⁻¹‖ ∧
        ‖(jacobianMatrix s x)⁻¹‖ ≤ M₂ := by
  let D₁ := Metric.ball xStar r; let sInv := localInv s D₁
  have hx0 : xStar ∈ D₁ := Metric.mem_ball_self hr
  obtain ⟨hγ₂, hsHomeo, _⟩ := (assumptionH2_iff _ _ _ _).mp h2
  obtain ⟨hLip₁, hLip₂⟩ := (assumptionH3_iff _ _ _ _ _ _).mp h3
  obtain ⟨hβ₁, hJf_lip⟩ := (isLipschitzOn_iff _ _ _).mp hLip₁
  obtain ⟨hβ₂, hsInv_lip⟩ := (isLipschitzOn_iff _ _ _).mp hLip₂
  obtain ⟨_, hs_lip⟩ := (isLipschitzOn_iff _ _ _).mp h2.isLipschitzOn
  refine ⟨‖jacobianMatrix f xStar‖ + β₁ * r + 1, by positivity,
    ‖jacobianMatrix sInv (s xStar)‖ + β₂ * (γ₂ * r) + 1, by positivity, fun x hx ↦ ?_⟩
  have hdist : ‖x - xStar‖ < r := by simpa [dist_eq_norm] using Metric.mem_ball.mp hx
  have hf_lip : ‖jacobianMatrix f x - jacobianMatrix f xStar‖ ≤ β₁ * r :=
    (hJf_lip x hx xStar hx0).trans (mul_le_mul_of_nonneg_left hdist.le hβ₁.le)
  have hf_bd : ‖jacobianMatrix f x‖ ≤ ‖jacobianMatrix f xStar‖ + β₁ * r + 1 := by
    linarith [norm_le_norm_sub_add (jacobianMatrix f x) (jacobianMatrix f xStar)]
  have hinv_eq : (jacobianMatrix s x)⁻¹ = jacobianMatrix sInv (s x) :=
    hsHomeo.jacobianMatrix_inv Metric.isOpen_ball hx
  have hs_dist : ‖s x - s xStar‖ ≤ γ₂ * r :=
    (hs_lip x hx xStar hx0).trans (mul_le_mul_of_nonneg_left hdist.le hγ₂.le)
  have hsInv_bd : ‖jacobianMatrix sInv (s x) - jacobianMatrix sInv (s xStar)‖ ≤ β₂ * (γ₂ * r) :=
    (hsInv_lip (s x) (Set.mem_image_of_mem s hx) (s xStar) (Set.mem_image_of_mem s hx0)).trans
      (mul_le_mul_of_nonneg_left hs_dist hβ₂.le)
  refine ⟨hf_bd, congrArg norm hinv_eq.symm, ?_⟩; rw [hinv_eq]
  linarith [norm_le_norm_sub_add (jacobianMatrix sInv (s x)) (jacobianMatrix sInv (s xStar))]

/-- Uniform positive bounds `M₁, M₂ > 0` on `‖jacobianMatrix f x‖` and `‖(jacobianMatrix s x)⁻¹‖`
over `B(xStar, r)` under `GenNewtonAssumptions`. -/
theorem exists_jacobian_norm_bounds {n : ℕ}
    {f s : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {xStar : EuclideanSpace ℝ (Fin n)} {r γ₁ γ₂ β₁ β₂ : ℝ}
    (h : GenNewtonAssumptions f s xStar r γ₁ γ₂ β₁ β₂) :
    ∃ M₁ > 0, ∃ M₂ > 0, ∀ x ∈ Metric.ball xStar r,
      ‖jacobianMatrix f x‖ ≤ M₁ ∧
        ‖jacobianMatrix (localInv s (Metric.ball xStar r)) (s x)‖ = ‖(jacobianMatrix s x)⁻¹‖ ∧
        ‖(jacobianMatrix s x)⁻¹‖ ≤ M₂ :=
  exists_jacobian_norm_bounds_of_h2_h3 h.1.1 h.2.2.1 h.2.2.2

/-- Local bi-Lipschitz estimates for `localInv s (B(xStar, r))` on a ball `B(s xStar, ε)` inside
`s '' B(xStar, r)`, deduced from `0 < r`, `AssumptionH2`, and Lipschitz continuity of `J_{s⁻¹}`. -/
theorem exists_localInv_bilipschitz_ball_of_h2_lip {n : ℕ}
    {s : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {xStar : EuclideanSpace ℝ (Fin n)} {r γ₂ β₂ : ℝ}
    (hr : 0 < r) (h2 : AssumptionH2 s xStar r γ₂)
    (hLip₂ : IsLipschitzOn β₂ (jacobianMatrix (localInv s (Metric.ball xStar r)))
      (s '' Metric.ball xStar r)) :
    ∃ ε > 0, ∃ L₀ > 0, ∃ L₁ > 0,
      Metric.ball (s xStar) ε ⊆ s '' Metric.ball xStar r ∧
      (∀ z ∈ Metric.ball (s xStar) ε, ∀ z' ∈ Metric.ball (s xStar) ε,
        L₁ * ‖z - z'‖ ≤
            ‖localInv s (Metric.ball xStar r) z - localInv s (Metric.ball xStar r) z'‖ ∧
          ‖localInv s (Metric.ball xStar r) z - localInv s (Metric.ball xStar r) z'‖ ≤
            L₀ * ‖z - z'‖) ∧
      (∀ x ∈ Metric.ball xStar r, ∀ x' ∈ Metric.ball xStar r,
        s x ∈ Metric.ball (s xStar) ε → s x' ∈ Metric.ball (s xStar) ε →
          L₁ * ‖s x - s x'‖ ≤ ‖x - x'‖ ∧ ‖x - x'‖ ≤ L₀ * ‖s x - s x'‖) := by
  let D₁ := Metric.ball xStar r; let sInv := localInv s D₁
  have hx0 : xStar ∈ D₁ := Metric.mem_ball_self hr
  have hsx0 : s xStar ∈ s '' D₁ := Set.mem_image_of_mem s hx0
  obtain ⟨hγ₂, hsHomeo, hJs_bd⟩ := (assumptionH2_iff _ _ _ _).mp h2
  obtain ⟨hbij, _, _⟩ := (isC1HomeomorphOn_iff _ _ _).mp hsHomeo
  obtain ⟨hβ₂, hsInv_lip⟩ := (isLipschitzOn_iff _ _ _).mp hLip₂
  obtain ⟨ε₀, hε₀, hball₀⟩ :=
    Metric.isOpen_iff.mp (hsHomeo.isOpen_image Metric.isOpen_ball) (s xStar) hsx0
  let ε := min ε₀ (1 / (2 * β₂ * γ₂))
  have hε : 0 < ε := lt_min hε₀ (by positivity)
  have hsub : Metric.ball (s xStar) ε ⊆ s '' D₁ :=
    (Metric.ball_subset_ball (min_le_left _ _)).trans hball₀
  let A₀ : Matrix (Fin n) (Fin n) ℝ := jacobianMatrix sInv (s xStar)
  let T₀ : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    Matrix.toEuclideanCLM (𝕜 := ℝ) A₀
  let L₁ : ℝ := 1 / (2 * γ₂); let L₀ : ℝ := ‖A₀‖ + L₁
  have hL₁ : 0 < L₁ := by positivity
  have hL₀ : 0 < L₀ := add_pos_of_nonneg_of_pos (norm_nonneg A₀) hL₁
  have hsInvC1 : IsC1On sInv (s '' D₁) := hsHomeo.isC1On_localInv Metric.isOpen_ball
  have hmvi : ∀ z ∈ Metric.ball (s xStar) ε, ∀ z' ∈ Metric.ball (s xStar) ε,
      ‖(sInv z - sInv z') - T₀ (z - z')‖ ≤ L₁ * ‖z - z'‖ := by
    intro z hz z' hz'
    have hdiff : ∀ w ∈ Metric.ball (s xStar) ε,
        HasFDerivWithinAt (fun w ↦ sInv w - T₀ w)
          (Matrix.toEuclideanCLM (𝕜 := ℝ) (jacobianMatrix sInv w - A₀))
          (Metric.ball (s xStar) ε) w := fun w hw ↦ by
      have hd : DifferentiableAt ℝ sInv w := hsInvC1.differentiableAt (hsub hw)
      have hf1 : HasFDerivAt sInv (Matrix.toEuclideanCLM (𝕜 := ℝ) (jacobianMatrix sInv w)) w := by
        rw [toEuclideanCLM_jacobianMatrix hd]; exact hd.hasFDerivAt
      simpa only [map_sub, T₀] using (hf1.fun_sub T₀.hasFDerivAt).hasFDerivWithinAt
    have hnorm : ∀ w ∈ Metric.ball (s xStar) ε,
        ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (jacobianMatrix sInv w - A₀)‖ ≤ L₁ := fun w hw ↦ by
      rw [Matrix.l2_opNorm_toEuclideanCLM]
      have hw_dist : ‖w - s xStar‖ < ε := by simpa [dist_eq_norm] using Metric.mem_ball.mp hw
      calc ‖jacobianMatrix sInv w - A₀‖
          ≤ β₂ * ‖w - s xStar‖ := hsInv_lip w (hsub hw) (s xStar) hsx0
        _ ≤ β₂ * (1 / (2 * β₂ * γ₂)) :=
            mul_le_mul_of_nonneg_left (hw_dist.le.trans (min_le_right _ _)) hβ₂.le
        _ = L₁ := by dsimp [L₁]; field_simp [hβ₂.ne', hγ₂.ne']
    have hconv := (convex_ball (s xStar) ε).norm_image_sub_le_of_norm_hasFDerivWithin_le
      hdiff hnorm hz' hz
    have hsub_eq : (sInv z - T₀ z) - (sInv z' - T₀ z') = (sInv z - sInv z') - T₀ (z - z') := by
      rw [map_sub]; abel
    rwa [hsub_eq] at hconv
  have hbilip : ∀ z ∈ Metric.ball (s xStar) ε, ∀ z' ∈ Metric.ball (s xStar) ε,
      L₁ * ‖z - z'‖ ≤ ‖sInv z - sInv z'‖ ∧ ‖sInv z - sInv z'‖ ≤ L₀ * ‖z - z'‖ := by
    intro z hz z' hz'
    have hdiff_bd := hmvi z hz z' hz'
    have hmul : jacobianMatrix s xStar * A₀ = 1 :=
      hsHomeo.jacobianMatrix_mul_localInv Metric.isOpen_ball hx0
    have hz_id : z - z' =
        Matrix.toEuclideanCLM (𝕜 := ℝ) (jacobianMatrix s xStar) (T₀ (z - z')) := by
      calc z - z'
          = Matrix.toEuclideanCLM (𝕜 := ℝ) (1 : Matrix (Fin n) (Fin n) ℝ) (z - z') := by
              rw [map_one]; rfl
        _ = Matrix.toEuclideanCLM (𝕜 := ℝ) (jacobianMatrix s xStar * A₀) (z - z') := by rw [hmul]
        _ = Matrix.toEuclideanCLM (𝕜 := ℝ) (jacobianMatrix s xStar) (T₀ (z - z')) := by
              rw [map_mul]; rfl
    have hT₀_low : (1 / γ₂) * ‖z - z'‖ ≤ ‖T₀ (z - z')‖ := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hγ₂]
      calc 1 * ‖z - z'‖
          = ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (jacobianMatrix s xStar) (T₀ (z - z'))‖ := by
              rw [one_mul, ← hz_id]
        _ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (jacobianMatrix s xStar)‖ * ‖T₀ (z - z')‖ :=
              (Matrix.toEuclideanCLM (𝕜 := ℝ) (jacobianMatrix s xStar)).le_opNorm _
        _ = ‖jacobianMatrix s xStar‖ * ‖T₀ (z - z')‖ := by rw [Matrix.l2_opNorm_toEuclideanCLM]
        _ ≤ ‖T₀ (z - z')‖ * γ₂ := by
              rw [mul_comm]; exact mul_le_mul_of_nonneg_left (hJs_bd xStar hx0) (norm_nonneg _)
    have htri_low : ‖T₀ (z - z')‖ ≤ ‖sInv z - sInv z'‖ + ‖(sInv z - sInv z') - T₀ (z - z')‖ := by
      simpa only [sub_sub_cancel] using
        norm_sub_le (sInv z - sInv z') ((sInv z - sInv z') - T₀ (z - z'))
    have hhalf : (1 / γ₂) * ‖z - z'‖ - L₁ * ‖z - z'‖ = L₁ * ‖z - z'‖ := by dsimp [L₁]; ring
    have hT₀_up : ‖T₀ (z - z')‖ ≤ ‖A₀‖ * ‖z - z'‖ := by
      simpa only [T₀, Matrix.l2_opNorm_toEuclideanCLM] using T₀.le_opNorm (z - z')
    have htri_up : ‖sInv z - sInv z'‖ ≤ ‖(sInv z - sInv z') - T₀ (z - z')‖ + ‖T₀ (z - z')‖ :=
      norm_le_norm_sub_add (sInv z - sInv z') (T₀ (z - z'))
    refine ⟨by linarith, ?_⟩
    calc ‖sInv z - sInv z'‖
        ≤ ‖(sInv z - sInv z') - T₀ (z - z')‖ + ‖T₀ (z - z')‖ := htri_up
      _ ≤ L₁ * ‖z - z'‖ + ‖A₀‖ * ‖z - z'‖ := add_le_add hdiff_bd hT₀_up
      _ = L₀ * ‖z - z'‖ := by dsimp [L₀]; ring
  refine ⟨ε, hε, L₀, hL₀, L₁, hL₁, hsub, hbilip, fun x hx x' hx' hsx hsx' ↦ ?_⟩
  have h := hbilip (s x) hsx (s x') hsx'; dsimp only [sInv, D₁] at h
  rwa [localInv_apply_image hbij.injOn hx, localInv_apply_image hbij.injOn hx'] at h

/-- Local bi-Lipschitz bounds for `localInv s (B(xStar, r))` and `s` near `s xStar` under
`GenNewtonAssumptions`. -/
theorem exists_localInv_bilipschitz_ball {n : ℕ}
    {f s : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {xStar : EuclideanSpace ℝ (Fin n)} {r γ₁ γ₂ β₁ β₂ : ℝ}
    (h : GenNewtonAssumptions f s xStar r γ₁ γ₂ β₁ β₂) :
    ∃ ε > 0, ∃ L₀ > 0, ∃ L₁ > 0,
      Metric.ball (s xStar) ε ⊆ s '' Metric.ball xStar r ∧
      (∀ z ∈ Metric.ball (s xStar) ε, ∀ z' ∈ Metric.ball (s xStar) ε,
        L₁ * ‖z - z'‖ ≤
            ‖localInv s (Metric.ball xStar r) z - localInv s (Metric.ball xStar r) z'‖ ∧
          ‖localInv s (Metric.ball xStar r) z - localInv s (Metric.ball xStar r) z'‖ ≤
            L₀ * ‖z - z'‖) ∧
      (∀ x ∈ Metric.ball xStar r, ∀ x' ∈ Metric.ball xStar r,
        s x ∈ Metric.ball (s xStar) ε → s x' ∈ Metric.ball (s xStar) ε →
          L₁ * ‖s x - s x'‖ ≤ ‖x - x'‖ ∧ ‖x - x'‖ ≤ L₀ * ‖s x - s x'‖) :=
  exists_localInv_bilipschitz_ball_of_h2_lip h.1.1 h.2.2.1 h.2.2.2.2

/-- Baseline verification: for every `xStar : EuclideanSpace ℝ (Fin n)` and `0 < r`,
`f(x) = x - xStar` with `s = id` satisfies `GenNewtonAssumptions` with constants `1`. -/
theorem genNewtonAssumptions_sub_const_id {n : ℕ} (xStar : EuclideanSpace ℝ (Fin n)) {r : ℝ}
    (hr : 0 < r) : GenNewtonAssumptions (fun x ↦ x - xStar) id xStar r 1 1 1 1 := by
  have hJf : ∀ x, jacobianMatrix (fun y ↦ y - xStar) x = 1 := fun x ↦ by
    refine EquivLike.injective (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)) ?_
    have hd : HasFDerivAt (fun y ↦ y - xStar) (ContinuousLinearMap.id ℝ _) x :=
      (hasFDerivAt_id x).sub_const xStar
    rw [toEuclideanCLM_jacobianMatrix hd.differentiableAt, hd.fderiv, map_one]; rfl
  have hnorm1 : ‖(1 : Matrix (Fin n) (Fin n) ℝ)‖ ≤ 1 := by
    rw [← Matrix.l2_opNorm_toEuclideanCLM, map_one]; exact ContinuousLinearMap.norm_id_le
  have hJsInv : ∀ y ∈ id '' Metric.ball xStar r,
      jacobianMatrix (localInv id (Metric.ball xStar r)) y = 1 := fun y hy ↦ by
    rw [Set.image_id] at hy
    have hev : localInv id (Metric.ball xStar r) =ᶠ[𝓝 y] id := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hy] with z hz
        using localInv_apply_image (Set.injOn_id _) hz
    rw [jacobianMatrix_congr_of_eventuallyEq hev, jacobianMatrix_id]
  refine ⟨⟨hr, sub_self xStar, (isC1On_iff _ _).mpr fun _ _ ↦ contDiffAt_id.sub contDiffAt_const⟩,
    ⟨zero_lt_one, fun x _ ↦ ?_⟩,
    ⟨zero_lt_one, (isC1HomeomorphOn_iff _ _ _).mpr
      ⟨by rw [Set.image_id]; exact Set.bijOn_id _, (isC1On_iff _ _).mpr fun _ _ ↦ contDiffAt_id,
        id, fun _ _ ↦ rfl, fun _ _ ↦ rfl, (isC1On_iff _ _).mpr fun _ _ ↦ contDiffAt_id⟩,
      fun _ _ ↦ ?_⟩,
    ⟨(isLipschitzOn_iff _ _ _).mpr ⟨zero_lt_one, fun x _ x' _ ↦ ?_⟩,
      (isLipschitzOn_iff _ _ _).mpr ⟨zero_lt_one, fun y hy y' hy' ↦ ?_⟩⟩⟩
  · rw [hJf x, inv_one]; exact ⟨isUnit_one, hnorm1⟩
  · rw [jacobianMatrix_id]; exact hnorm1
  · rw [hJf x, hJf x', sub_self, norm_zero]; positivity
  · rw [hJsInv y hy, hJsInv y' hy', sub_self, norm_zero]; positivity

end AssumptionConsequences

section IterDefs

/-- General multivariable fixed-point iteration sequence `x^{k+1} = g(x^k)` starting from `x₀`. -/
def fixedPointSeq {n : ℕ} (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x₀ : EuclideanSpace ℝ (Fin n)) : ℕ → EuclideanSpace ℝ (Fin n)
  | 0 => x₀
  | k + 1 => g (fixedPointSeq g x₀ k)
@[simp, grind =] theorem fixedPointSeq_zero {n : ℕ}
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (x₀ : EuclideanSpace ℝ (Fin n)) :
    fixedPointSeq g x₀ 0 = x₀ := by rfl
@[simp, grind =] theorem fixedPointSeq_succ {n : ℕ}
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    fixedPointSeq g x₀ (k + 1) = g (fixedPointSeq g x₀ k) := by rfl
theorem fixedPointSeq_def {n : ℕ} (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    fixedPointSeq g x₀ = fun k ↦ g^[k] x₀ := by
  funext k; induction k with
  | zero => simp only [fixedPointSeq_zero, Function.iterate_zero_apply]
  | succ k ih => simp only [fixedPointSeq_succ, ih, Function.iterate_succ_apply']

variable {n : ℕ} (f s : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
  (D : Set (EuclideanSpace ℝ (Fin n)))

/-- Single step `g(x) := s⁻¹(s(x) - J_s(x) [J_f(x)]⁻¹ f(x))` of the generalized multivariable
Newton method on `D`. -/
noncomputable def genNewtonStep (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  localInv s D
    (s x - Matrix.toEuclideanCLM (𝕜 := ℝ) (jacobianMatrix s x * (jacobianMatrix f x)⁻¹) (f x))
theorem genNewtonStep_def : genNewtonStep f s D = fun x ↦ localInv s D
    (s x - Matrix.toEuclideanCLM (𝕜 := ℝ) (jacobianMatrix s x * (jacobianMatrix f x)⁻¹) (f x)) := by
  rfl
@[simp, grind =] theorem genNewtonStep_apply (x : EuclideanSpace ℝ (Fin n)) :
    genNewtonStep f s D x = localInv s D
      (s x - Matrix.toEuclideanCLM (𝕜 := ℝ) (jacobianMatrix s x * (jacobianMatrix f x)⁻¹) (f x)) :=
  by rfl

/-- Sequence `(x^k)_{k ∈ ℕ}` generated by `x^{k+1} = genNewtonStep f s D x^k` starting from `x₀`. -/
noncomputable def genNewtonSeq (x₀ : EuclideanSpace ℝ (Fin n)) : ℕ → EuclideanSpace ℝ (Fin n)
  | 0 => x₀
  | k + 1 => genNewtonStep f s D (genNewtonSeq x₀ k)
@[simp, grind =] theorem genNewtonSeq_zero (x₀ : EuclideanSpace ℝ (Fin n)) :
    genNewtonSeq f s D x₀ 0 = x₀ := by rfl
@[simp, grind =] theorem genNewtonSeq_succ (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    genNewtonSeq f s D x₀ (k + 1) = genNewtonStep f s D (genNewtonSeq f s D x₀ k) := by rfl
theorem genNewtonSeq_def (x₀ : EuclideanSpace ℝ (Fin n)) :
    genNewtonSeq f s D x₀ = fun k ↦ (genNewtonStep f s D)^[k] x₀ := by
  funext k; induction k with
  | zero => simp only [genNewtonSeq_zero, Function.iterate_zero_apply]
  | succ k ih => simp only [genNewtonSeq_succ, ih, Function.iterate_succ_apply']

/-- `genNewtonSeq f s D x₀` is the fixed-point iteration `fixedPointSeq (genNewtonStep f s D) x₀`.
-/
theorem genNewtonSeq_eq_fixedPointSeq (x₀ : EuclideanSpace ℝ (Fin n)) :
    genNewtonSeq f s D x₀ = fixedPointSeq (genNewtonStep f s D) x₀ := by
  rw [genNewtonSeq_def, fixedPointSeq_def]

end IterDefs

/-- Any zero `f x = 0` with `x ∈ D` is a fixed point of `genNewtonStep f s D` when `s` is
injective on `D`. -/
theorem genNewtonStep_eq_self_of_eq_zero {n : ℕ}
    {f s : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {D : Set (EuclideanSpace ℝ (Fin n))} (hs : Set.InjOn s D)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ D) (hfx : f x = 0) :
    genNewtonStep f s D x = x := by
  rw [genNewtonStep_apply, hfx, map_zero, sub_zero, localInv_apply_image hs hx]

/-- When `s = id` and `D = Set.univ`, `genNewtonStep` reduces to the classical Newton step
`x - [J_f(x)]⁻¹ f(x)`. -/
theorem genNewtonStep_id {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    genNewtonStep f id Set.univ x =
      x - Matrix.toEuclideanCLM (𝕜 := ℝ) (jacobianMatrix f x)⁻¹ (f x) := by
  rw [genNewtonStep_apply, jacobianMatrix_id, Matrix.one_mul, localInv_id_univ, id_eq]

end Papers.arxiv_2103_14774
