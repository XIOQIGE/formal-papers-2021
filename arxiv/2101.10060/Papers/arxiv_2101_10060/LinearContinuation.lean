module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Denis Nikitin, Carlos Canudas-de-Wit, Paolo
   Frasca, "A Continuation Method for Large-Scale Modeling and Control: from ODEs to PDE, a
   Round Trip", arXiv:2101.10060 (v1), https://arxiv.org/abs/2101.10060. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.Order.Interval.Set.UnorderedInterval
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Continuation and Finite-Difference Discretization for 1D Linear Spatially Invariant Systems

This module formalizes Section II-A through Section II-D of Nikitin, Canudas-de-Wit, and Frasca,
`arXiv:2101.10060v1` (`ODE_to_PDE_paper.tex`, lines 300–528),
under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2101.10060».linearOdeRhs`, `Papers.«arxiv-2101.10060».transportOdeRhs`,
  `Papers.«arxiv-2101.10060».transportPdeRhs`: 1D spatially invariant linear ODE and transport
  operators.
* `Papers.«arxiv-2101.10060».stencilMatrix`, `Papers.«arxiv-2101.10060».discretizeDerivRhs`,
  `Papers.«arxiv-2101.10060».discretizeDerivGains`: transposed Vandermonde stencil matrices,
  finite-difference derivative weights, and Lagrange Taylor remainder bounds.
* `Papers.«arxiv-2101.10060».continuationCoeffs`, `Papers.«arxiv-2101.10060».linearPdeRhs`:
  continuation moment map $c = S_{d+1,N} a$ and $d$-th order linear PDE operator.
* `Papers.«arxiv-2101.10060».IsValidDiscretization`,
  `Papers.«arxiv-2101.10060».IsValidContinuation`,
  `Papers.«arxiv-2101.10060».continuationAccuracyOrder`: validity of discretization and
  continuation, exact criterion $N \le d + 1$, and simultaneous exactness on $d + 1 - N$ extra
  stencil points.

## Source correspondence

* `\label{linear_ODE}`, `\label{Transport_ODE}`, `\label{Transport_PDE}` (`L346–360`):
  `linearOdeRhs`, `transportStencil`, `transportGains`, `transportOdeRhs`, `transportOdeRhs_eq`,
  `transportPdeRhs`.
* `\label{Discretization_FD1}`, `\label{Discretization_FD2}`, `\label{Discretization}`,
  `\label{Discretization_LS}` (`L376–411`): `stencilMatrix`,
  `stencilMatrix_sq_eq_vandermonde_transpose`, `det_stencilMatrix_sq_ne_zero_iff`,
  `isUnit_stencilMatrix_sq_iff`, `discretizeDerivRhs`, `discretizeDerivGains`,
  `stencilMatrix_mulVec_discretizeDerivGains`, `discretizeDerivGains_forward`,
  `forwardDiff_taylor_lagrange`, `forwardDiff_residual_le`, `discretizeDerivGains_central`,
  `centralDiff_quadratic_exact`, `centralDiff_taylor_lagrange`, `centralDiff_residual_le`.
* `\label{linear_combination_continuation}`, `\label{Continuation_matrices}`,
  `\label{Continuation_LS}`, `\label{linear_PDE}` (`L421–445`): `continuationCoeffs`,
  `linearPdeRhs`, `sum_mul_taylor_poly_eq_linearPdeRhs`, `continuationCoeffs_transport_zero`,
  `continuationCoeffs_transport_pos`, `linearPdeRhs_transport`.
* Definitions 1–3 and Theorem 1 (`\label{linear_constraint}`, `L458–527`): `padCoeffs`,
  `discretizePdeGains`, `discretizePdeGains_eq_sum_discretizeDerivGains`,
  `IsValidDiscretization`, `IsValidContinuation`, `continuationAccuracyOrder`,
  `discretizePdeGains_append_extra`, `isValidDiscretization_append_extra`,
  `augmentedStencilMatrix`, `inv_stencilMatrix_mul_augmentedStencilMatrix_ne_one`,
  `isValidContinuation_of_le`, `forall_nonzero_isValidContinuation_iff`,
  `forall_isValidContinuation_iff`, `discretizePdeGains_forward_on_three_point`,
  `not_linearOdeRhs_eq_forward_on_larger_stencil`, `continuationCoeffs_symmetric_eq`,
  `discretizePdeGains_symmetric_on_three_point`.

## Formalization notes

None in Section II-A through Section II-D. Theorem 1 (`L467–493`) characterizes stencil-level
validity across gain vectors $a \in \mathbb{R}^N$ (`L476`: "Since this should be true for any
$a$"); when $d + 1 < N$, every injective $N$-point stencil admits a strictly active vector
$a \in (\mathbb{R} \setminus \{0\})^N$ whose $d$-th order continuation is invalid
(`forall_nonzero_isValidContinuation_iff`).
-/

public section

namespace Papers.arxiv_2101_10060

open scoped Matrix

/-! ### 1D Spatially Invariant Linear ODE and Motivating Transport System -/

/-- Right-hand side $\sum_j a_j \rho_{i + s_j}$ of a 1D spatially invariant linear ODE on `ℤ`. -/
def linearOdeRhs {N : ℕ} (s : Fin N → ℤ) (a : Fin N → ℝ) (ρ : ℤ → ℝ) (i : ℤ) : ℝ :=
  ∑ j : Fin N, a j * ρ (i + s j)
theorem linearOdeRhs_def {N : ℕ} (s : Fin N → ℤ) (a : Fin N → ℝ) :
    linearOdeRhs s a = fun ρ i ↦ ∑ j : Fin N, a j * ρ (i + s j) := by rfl
@[simp] theorem linearOdeRhs_apply {N : ℕ} (s : Fin N → ℤ) (a : Fin N → ℝ) (ρ : ℤ → ℝ) (i : ℤ) :
    linearOdeRhs s a ρ i = ∑ j : Fin N, a j * ρ (i + s j) := by rfl

/-- Zero gains yield the identically zero ODE operator. -/
theorem linearOdeRhs_zero_gains {N : ℕ} (s : Fin N → ℤ) (ρ : ℤ → ℝ) (i : ℤ) :
    linearOdeRhs s 0 ρ i = 0 := by simp

/-- Two-point stencil `(1, 0)` of the motivating transport ODE. -/
def transportStencil : Fin 2 → ℤ := ![1, 0]
theorem transportStencil_def : transportStencil = ![1, 0] := by rfl
@[simp] theorem transportStencil_zero : transportStencil 0 = 1 := by rfl
@[simp] theorem transportStencil_one : transportStencil 1 = 0 := by rfl

/-- Gain vector `(1 / Δx, -1 / Δx)` of the motivating transport ODE with grid spacing `Δx`. -/
noncomputable def transportGains (Δx : ℝ) : Fin 2 → ℝ := ![1 / Δx, -1 / Δx]
theorem transportGains_def (Δx : ℝ) : transportGains Δx = ![1 / Δx, -1 / Δx] := by rfl
@[simp] theorem transportGains_zero (Δx : ℝ) : transportGains Δx 0 = 1 / Δx := by rfl
@[simp] theorem transportGains_one (Δx : ℝ) : transportGains Δx 1 = -1 / Δx := by rfl

/-- Right-hand side of the motivating 1D transport ODE as an instance of `linearOdeRhs`. -/
noncomputable def transportOdeRhs (Δx : ℝ) (ρ : ℤ → ℝ) (i : ℤ) : ℝ :=
  linearOdeRhs transportStencil (transportGains Δx) ρ i
theorem transportOdeRhs_def (Δx : ℝ) :
    transportOdeRhs Δx = linearOdeRhs transportStencil (transportGains Δx) := by rfl
theorem transportOdeRhs_apply (Δx : ℝ) (ρ : ℤ → ℝ) (i : ℤ) :
    transportOdeRhs Δx ρ i = linearOdeRhs transportStencil (transportGains Δx) ρ i := by rfl

/-- Explicit forward-difference form $(\rho_{i+1} - \rho_i) / \Delta x$ of `transportOdeRhs`. -/
@[simp] theorem transportOdeRhs_eq (Δx : ℝ) (ρ : ℤ → ℝ) (i : ℤ) :
    transportOdeRhs Δx ρ i = (ρ (i + 1) - ρ i) / Δx := by
  rw [transportOdeRhs_apply, linearOdeRhs_apply, Fin.sum_univ_two]
  simp only [transportGains_zero, transportStencil_zero, transportGains_one, transportStencil_one,
    add_zero]
  ring

/-- Spatial derivative right-hand side $\partial_x \rho(x)$ of the 1D transport PDE. -/
noncomputable def transportPdeRhs (ρ : ℝ → ℝ) (x : ℝ) : ℝ := deriv ρ x
theorem transportPdeRhs_def : transportPdeRhs = fun ρ x ↦ deriv ρ x := by rfl
@[simp] theorem transportPdeRhs_apply (ρ : ℝ → ℝ) (x : ℝ) : transportPdeRhs ρ x = deriv ρ x := by
  rfl

/-! ### Stencil Vandermonde Matrices and Finite-Difference Discretization -/

/-- Rectangular `rows × N` stencil power matrix $S_{\mathrm{rows}, N}$ with entry $s_j^k$. -/
def stencilMatrix {N : ℕ} (rows : ℕ) (s : Fin N → ℤ) : Matrix (Fin rows) (Fin N) ℝ :=
  Matrix.of fun k j ↦ (s j : ℝ) ^ (k : ℕ)
theorem stencilMatrix_def {N : ℕ} (rows : ℕ) (s : Fin N → ℤ) :
    stencilMatrix rows s = Matrix.of fun (k : Fin rows) j ↦ (s j : ℝ) ^ (k : ℕ) := by rfl
@[simp] theorem stencilMatrix_apply {N rows : ℕ} (s : Fin N → ℤ) (k : Fin rows) (j : Fin N) :
    stencilMatrix rows s k j = (s j : ℝ) ^ (k : ℕ) := by rfl

/-- The square stencil matrix $S_{N,N}$ is the transpose of `Matrix.vandermonde`. -/
theorem stencilMatrix_sq_eq_vandermonde_transpose {N : ℕ} (s : Fin N → ℤ) :
    stencilMatrix N s = (Matrix.vandermonde fun j ↦ (s j : ℝ))ᵀ := by ext k j; simp

/-- Vandermonde product formula for $\det S_{N,N}$. -/
theorem det_stencilMatrix_sq {N : ℕ} (s : Fin N → ℤ) :
    (stencilMatrix N s).det = ∏ i : Fin N, ∏ j ∈ Finset.Ioi i, ((s j : ℝ) - (s i : ℝ)) := by
  rw [stencilMatrix_sq_eq_vandermonde_transpose, Matrix.det_transpose, Matrix.det_vandermonde]

/-- $\det S_{N,N} \ne 0$ if and only if the stencil shifts `s` are pairwise distinct. -/
theorem det_stencilMatrix_sq_ne_zero_iff {N : ℕ} (s : Fin N → ℤ) :
    (stencilMatrix N s).det ≠ 0 ↔ Function.Injective s := by
  rw [stencilMatrix_sq_eq_vandermonde_transpose, Matrix.det_transpose,
    Matrix.det_vandermonde_ne_zero_iff]
  exact ⟨fun h i j hij ↦ h (by simp [hij]), fun h i j hij ↦ h (Int.cast_injective hij)⟩

/-- $S_{N,N}$ is invertible if and only if `s` is injective. -/
theorem isUnit_stencilMatrix_sq_iff {N : ℕ} (s : Fin N → ℤ) :
    IsUnit (stencilMatrix N s) ↔ Function.Injective s := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, det_stencilMatrix_sq_ne_zero_iff]

/-- Right-hand side vector $(0, \dots, m! / \Delta x^m, \dots, 0)$ for $m$-th derivative weights. -/
noncomputable def discretizeDerivRhs (N m : ℕ) (Δx : ℝ) : Fin N → ℝ :=
  fun k ↦ if (k : ℕ) = m then (m.factorial : ℝ) / Δx ^ m else 0
theorem discretizeDerivRhs_def (N m : ℕ) (Δx : ℝ) :
    discretizeDerivRhs N m Δx =
      fun (k : Fin N) ↦ if (k : ℕ) = m then (m.factorial : ℝ) / Δx ^ m else 0 := by rfl
@[simp] theorem discretizeDerivRhs_apply (N m : ℕ) (Δx : ℝ) (k : Fin N) :
    discretizeDerivRhs N m Δx k = if (k : ℕ) = m then (m.factorial : ℝ) / Δx ^ m else 0 := by rfl

/-- Finite-difference gain vector $\hat a = S_{N,N}^{-1} c$ for the $m$-th spatial derivative. -/
noncomputable def discretizeDerivGains {N : ℕ} (s : Fin N → ℤ) (m : ℕ) (Δx : ℝ) : Fin N → ℝ :=
  (stencilMatrix N s)⁻¹.mulVec (discretizeDerivRhs N m Δx)
theorem discretizeDerivGains_def {N : ℕ} (s : Fin N → ℤ) (m : ℕ) (Δx : ℝ) :
    discretizeDerivGains s m Δx = (stencilMatrix N s)⁻¹.mulVec (discretizeDerivRhs N m Δx) := by
  rfl
@[simp] theorem discretizeDerivGains_apply {N : ℕ} (s : Fin N → ℤ) (m : ℕ) (Δx : ℝ) (j : Fin N) :
    discretizeDerivGains s m Δx j =
      ((stencilMatrix N s)⁻¹.mulVec (discretizeDerivRhs N m Δx)) j := by rfl

/-- On an injective stencil `s`, `discretizeDerivGains s m Δx` solves $S_{N,N} \hat a = c$. -/
theorem stencilMatrix_mulVec_discretizeDerivGains {N : ℕ} {s : Fin N → ℤ}
    (hs : Function.Injective s) (m : ℕ) (Δx : ℝ) :
    (stencilMatrix N s).mulVec (discretizeDerivGains s m Δx) = discretizeDerivRhs N m Δx := by
  have hdet := isUnit_iff_ne_zero.mpr ((det_stencilMatrix_sq_ne_zero_iff s).mpr hs)
  rw [discretizeDerivGains_def, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet,
    Matrix.one_mulVec]

/-- Uniqueness characterization of `discretizeDerivGains` via the moment linear system. -/
theorem discretizeDerivGains_eq_iff {N : ℕ} {s : Fin N → ℤ} (hs : Function.Injective s)
    (m : ℕ) (Δx : ℝ) (v : Fin N → ℝ) :
    discretizeDerivGains s m Δx = v ↔
      (stencilMatrix N s).mulVec v = discretizeDerivRhs N m Δx := by
  have hdet := isUnit_iff_ne_zero.mpr ((det_stencilMatrix_sq_ne_zero_iff s).mpr hs)
  refine ⟨fun h ↦ h ▸ stencilMatrix_mulVec_discretizeDerivGains hs m Δx, fun hv ↦ ?_⟩
  rw [discretizeDerivGains_def, ← hv, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet,
    Matrix.one_mulVec]

private lemma injective_pair {α : Type*} {x y : α} (hxy : x ≠ y) : Function.Injective ![x, y] := by
  intro i j hij; fin_cases i <;> fin_cases j <;> simp_all

/-- First-derivative discretization on `(1, 0)` yields the forward-difference gains. -/
theorem discretizeDerivGains_forward (Δx : ℝ) :
    discretizeDerivGains ![1, 0] 1 Δx = ![1 / Δx, -1 / Δx] := by
  rw [discretizeDerivGains_eq_iff (injective_pair (by decide))]
  ext k; fin_cases k
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, stencilMatrix_apply, Fin.isValue,
      pow_zero, Matrix.cons_val_zero, one_mul, Matrix.cons_val_one, discretizeDerivRhs_apply]
    norm_num; ring
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma taylorWithinEval_one_uIcc {ρ : ℝ → ℝ} {x y : ℝ} (hxy : x ≠ y) (hρ : ContDiff ℝ 2 ρ) :
    taylorWithinEval ρ 1 (Set.uIcc x y) x y = ρ x + (y - x) * deriv ρ x := by
  have hd : iteratedDerivWithin 1 ρ (Set.uIcc x y) x = deriv ρ x := by
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hxy)
      (hρ.of_le (by norm_num)).contDiffAt Set.left_mem_uIcc, iteratedDeriv_one]
  simp [taylorWithinEval_succ, taylor_within_zero_eval, hd]

private lemma taylorWithinEval_two_uIcc {ρ : ℝ → ℝ} {x y : ℝ} (hxy : x ≠ y) (hρ : ContDiff ℝ 3 ρ) :
    taylorWithinEval ρ 2 (Set.uIcc x y) x y =
      ρ x + (y - x) * deriv ρ x + (y - x) ^ 2 / 2 * iteratedDeriv 2 ρ x := by
  have h2 : ContDiff ℝ 2 ρ := hρ.of_le (by norm_num)
  have hd2 : iteratedDerivWithin 2 ρ (Set.uIcc x y) x = iteratedDeriv 2 ρ x :=
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hxy) h2.contDiffAt Set.left_mem_uIcc
  rw [show (2 : ℕ) = 1 + 1 from rfl, taylorWithinEval_succ, taylorWithinEval_one_uIcc hxy h2, hd2]
  simp only [Nat.factorial_one, Nat.cast_one, mul_one, smul_eq_mul]; ring

/-- Exact Lagrange Taylor remainder for the forward finite difference of a $C^2$ function. -/
theorem forwardDiff_taylor_lagrange {ρ : ℝ → ℝ} (hρ : ContDiff ℝ 2 ρ) (x : ℝ) {Δx : ℝ}
    (hΔx : Δx ≠ 0) :
    ∃ ξ ∈ Set.uIoo x (x + Δx),
      (ρ (x + Δx) - ρ x) / Δx - deriv ρ x = iteratedDeriv 2 ρ ξ * Δx / 2 := by
  have hne : x ≠ x + Δx := fun h ↦ hΔx (by linarith)
  obtain ⟨ξ, hξ, hrem⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 1) hne hρ.contDiffOn
  refine ⟨ξ, hξ, ?_⟩
  have hf2 : ((2 : ℕ).factorial : ℝ) = 2 := by norm_num [Nat.factorial]
  rw [taylorWithinEval_one_uIcc hne hρ, show (1 + 1 : ℕ) = 2 from rfl, hf2,
    add_sub_cancel_left] at hrem
  field_simp [hΔx]; linarith

/-- First-order $O(|\Delta x|)$ residual bound for the forward difference of a $C^2$ function. -/
theorem forwardDiff_residual_le {ρ : ℝ → ℝ} (hρ : ContDiff ℝ 2 ρ) {M : ℝ}
    (hM : ∀ y, ‖iteratedDeriv 2 ρ y‖ ≤ M) (x : ℝ) {Δx : ℝ} (hΔx : Δx ≠ 0) :
    |(ρ (x + Δx) - ρ x) / Δx - deriv ρ x| ≤ (1 / 2) * M * |Δx| := by
  obtain ⟨ξ, -, hrem⟩ := forwardDiff_taylor_lagrange hρ x hΔx
  have hMξ : |iteratedDeriv 2 ρ ξ| ≤ M := by simpa [Real.norm_eq_abs] using hM ξ
  rw [hrem, abs_div, abs_mul, show |(2 : ℝ)| = 2 by norm_num]
  linarith [mul_le_mul_of_nonneg_right hMξ (abs_nonneg Δx)]

/-- First-derivative discretization on `(-1, 1)` yields the central-difference gains. -/
theorem discretizeDerivGains_central (Δx : ℝ) :
    discretizeDerivGains ![-1, 1] 1 Δx = ![-1 / (2 * Δx), 1 / (2 * Δx)] := by
  rw [discretizeDerivGains_eq_iff (injective_pair (by decide))]
  ext k; fin_cases k
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, stencilMatrix_apply, Fin.isValue,
      pow_zero, Matrix.cons_val_zero, one_mul, Matrix.cons_val_one, discretizeDerivRhs_apply]
    norm_num; ring
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, stencilMatrix_apply, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, pow_one, Int.cast_neg, Int.cast_one,
      discretizeDerivRhs_apply, ↓reduceIte, Nat.factorial_one, Nat.cast_one]
    ring

/-- The central finite difference on `(-1, 1)` is exact on every quadratic polynomial. -/
theorem centralDiff_quadratic_exact (a₀ a₁ a₂ x : ℝ) {Δx : ℝ} (hΔx : Δx ≠ 0) :
    let ρ := fun y : ℝ ↦ a₀ + a₁ * y + a₂ * y ^ 2
    (ρ (x + Δx) - ρ (x - Δx)) / (2 * Δx) = deriv ρ x := by
  intro ρ
  have hd : HasDerivAt ρ (0 + a₁ * 1 + a₂ * (2 * x ^ 1)) x :=
    ((hasDerivAt_const x a₀).add ((hasDerivAt_id x).const_mul a₁)).add
      (by simpa using (hasDerivAt_pow 2 x).const_mul a₂)
  rw [hd.deriv]; dsimp only [ρ]; field_simp [hΔx]; ring

/-- Cubic Taylor remainder formula for the central finite difference of a $C^3$ function. -/
theorem centralDiff_taylor_lagrange {ρ : ℝ → ℝ} (hρ : ContDiff ℝ 3 ρ) (x : ℝ) {Δx : ℝ}
    (hΔx : Δx ≠ 0) :
    ∃ ξ₁ ∈ Set.uIoo x (x + Δx), ∃ ξ₂ ∈ Set.uIoo x (x - Δx),
      (ρ (x + Δx) - ρ (x - Δx)) / (2 * Δx) - deriv ρ x =
        (iteratedDeriv 3 ρ ξ₁ + iteratedDeriv 3 ρ ξ₂) * Δx ^ 2 / 12 := by
  have hne₁ : x ≠ x + Δx := fun h ↦ hΔx (by linarith)
  have hne₂ : x ≠ x - Δx := fun h ↦ hΔx (by linarith)
  obtain ⟨ξ₁, hξ₁, hrem₁⟩ :=
    taylor_mean_remainder_lagrange_iteratedDeriv (n := 2) hne₁ hρ.contDiffOn
  obtain ⟨ξ₂, hξ₂, hrem₂⟩ :=
    taylor_mean_remainder_lagrange_iteratedDeriv (n := 2) hne₂ hρ.contDiffOn
  refine ⟨ξ₁, hξ₁, ξ₂, hξ₂, ?_⟩
  have hf3 : ((3 : ℕ).factorial : ℝ) = 6 := by norm_num [Nat.factorial]
  rw [taylorWithinEval_two_uIcc hne₁ hρ, show (2 + 1 : ℕ) = 3 from rfl, hf3,
    add_sub_cancel_left] at hrem₁
  rw [taylorWithinEval_two_uIcc hne₂ hρ, show (2 + 1 : ℕ) = 3 from rfl, hf3,
    sub_sub_cancel_left] at hrem₂
  have hdiff : ρ (x + Δx) - ρ (x - Δx) - 2 * Δx * deriv ρ x =
      (iteratedDeriv 3 ρ ξ₁ + iteratedDeriv 3 ρ ξ₂) * Δx ^ 3 / 6 := by
    linarith [show (-Δx) ^ 2 = Δx ^ 2 by ring, show (-Δx) ^ 3 = -(Δx ^ 3) by ring]
  field_simp [hΔx]; linarith

/-- Second-order $O(\Delta x^2)$ residual bound for the central difference of a $C^3$ function. -/
theorem centralDiff_residual_le {ρ : ℝ → ℝ} (hρ : ContDiff ℝ 3 ρ) {M : ℝ}
    (hM : ∀ y, ‖iteratedDeriv 3 ρ y‖ ≤ M) (x : ℝ) {Δx : ℝ} (hΔx : Δx ≠ 0) :
    |(ρ (x + Δx) - ρ (x - Δx)) / (2 * Δx) - deriv ρ x| ≤ (1 / 6) * M * Δx ^ 2 := by
  obtain ⟨ξ₁, -, ξ₂, -, hrem⟩ := centralDiff_taylor_lagrange hρ x hΔx
  have hM₁ : |iteratedDeriv 3 ρ ξ₁| ≤ M := by simpa [Real.norm_eq_abs] using hM ξ₁
  have hM₂ : |iteratedDeriv 3 ρ ξ₂| ≤ M := by simpa [Real.norm_eq_abs] using hM ξ₂
  have hsum : |iteratedDeriv 3 ρ ξ₁ + iteratedDeriv 3 ρ ξ₂| ≤ 2 * M := by
    linarith [abs_add_le (iteratedDeriv 3 ρ ξ₁) (iteratedDeriv 3 ρ ξ₂)]
  rw [hrem, abs_div, abs_mul, abs_sq, show |(12 : ℝ)| = 12 by norm_num]
  linarith [mul_le_mul_of_nonneg_right hsum (sq_nonneg Δx)]

/-! ### Linear Continuation -/

/-- Continuation moment vector $c = S_{d+1, N} a \in \mathbb{R}^{d+1}$ of order `d`. -/
def continuationCoeffs {N : ℕ} (d : ℕ) (s : Fin N → ℤ) (a : Fin N → ℝ) : Fin (d + 1) → ℝ :=
  (stencilMatrix (d + 1) s).mulVec a
theorem continuationCoeffs_def {N : ℕ} (d : ℕ) (s : Fin N → ℤ) (a : Fin N → ℝ) :
    continuationCoeffs d s a = (stencilMatrix (d + 1) s).mulVec a := by rfl
@[simp] theorem continuationCoeffs_apply {N d : ℕ} (s : Fin N → ℤ) (a : Fin N → ℝ)
    (k : Fin (d + 1)) :
    continuationCoeffs d s a k = ∑ j : Fin N, a j * (s j : ℝ) ^ (k : ℕ) := by
  simp [continuationCoeffs, Matrix.mulVec, dotProduct, mul_comm]

/-- Right-hand side $\sum_{k=0}^d c_k \frac{\Delta x^k}{k!} \partial_x^k \rho(x)$ of the continued
linear PDE. -/
noncomputable def linearPdeRhs (d : ℕ) (Δx : ℝ) (c : Fin (d + 1) → ℝ) (ρ : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑ k : Fin (d + 1), c k * (Δx ^ (k : ℕ) / (k : ℕ).factorial) * iteratedDeriv (k : ℕ) ρ x
theorem linearPdeRhs_def (d : ℕ) (Δx : ℝ) (c : Fin (d + 1) → ℝ) :
    linearPdeRhs d Δx c = fun ρ x ↦
      ∑ k : Fin (d + 1), c k * (Δx ^ (k : ℕ) / (k : ℕ).factorial) * iteratedDeriv (k : ℕ) ρ x := by
  rfl
@[simp] theorem linearPdeRhs_apply (d : ℕ) (Δx : ℝ) (c : Fin (d + 1) → ℝ) (ρ : ℝ → ℝ) (x : ℝ) :
    linearPdeRhs d Δx c ρ x =
      ∑ k : Fin (d + 1), c k * (Δx ^ (k : ℕ) / (k : ℕ).factorial) * iteratedDeriv (k : ℕ) ρ x := by
  rfl

/-- Weighting the $d$-th degree Taylor polynomials at $x + s_j \Delta x$ by `a j` produces
`linearPdeRhs d Δx (continuationCoeffs d s a) ρ x`. -/
theorem sum_mul_taylor_poly_eq_linearPdeRhs {N : ℕ} (d : ℕ) (s : Fin N → ℤ) (a : Fin N → ℝ)
    (Δx : ℝ) (ρ : ℝ → ℝ) (x : ℝ) :
    (∑ j : Fin N, a j * ∑ k : Fin (d + 1),
      iteratedDeriv (k : ℕ) ρ x * ((s j : ℝ) * Δx) ^ (k : ℕ) / (k : ℕ).factorial) =
      linearPdeRhs d Δx (continuationCoeffs d s a) ρ x := by
  simp_rw [Finset.mul_sum]; rw [Finset.sum_comm, linearPdeRhs_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [continuationCoeffs_apply, Finset.sum_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [mul_pow]; ring

/-- Applying linear continuation to the transport ODE yields $c_0 = 0$. -/
theorem continuationCoeffs_transport_zero (d : ℕ) (Δx : ℝ) :
    continuationCoeffs d transportStencil (transportGains Δx) 0 = 0 := by
  rw [continuationCoeffs_apply, Fin.sum_univ_two]
  simp only [transportGains_zero, transportStencil_zero, Int.cast_one, Fin.val_zero, pow_zero,
    mul_one, transportGains_one, transportStencil_one, Int.cast_zero]
  ring

/-- Applying linear continuation to the transport ODE yields $c_k = 1 / \Delta x$ for $k > 0$. -/
theorem continuationCoeffs_transport_pos {d : ℕ} (Δx : ℝ) {k : Fin (d + 1)} (hk : 0 < (k : ℕ)) :
    continuationCoeffs d transportStencil (transportGains Δx) k = 1 / Δx := by
  rw [continuationCoeffs_apply, Fin.sum_univ_two]; simp [zero_pow hk.ne']

/-- First-order continuation ($d = 1$) of the transport ODE recovers `transportPdeRhs`. -/
theorem linearPdeRhs_transport {Δx : ℝ} (hΔx : Δx ≠ 0) (ρ : ℝ → ℝ) (x : ℝ) :
    linearPdeRhs 1 Δx (continuationCoeffs 1 transportStencil (transportGains Δx)) ρ x =
      transportPdeRhs ρ x := by
  rw [linearPdeRhs_apply, Fin.sum_univ_two, continuationCoeffs_transport_zero,
    continuationCoeffs_transport_pos Δx (k := 1) (by decide)]
  simp [iteratedDeriv_one, hΔx]

/-! ### Accuracy and Validity of Continuation -/

/-- Zero-padding of a coefficient vector `c : Fin (d + 1) → ℝ` to dimension `M`. -/
def padCoeffs {d : ℕ} (M : ℕ) (c : Fin (d + 1) → ℝ) : Fin M → ℝ :=
  fun r ↦ if h : (r : ℕ) < d + 1 then c ⟨r, h⟩ else 0
theorem padCoeffs_def {d : ℕ} (M : ℕ) (c : Fin (d + 1) → ℝ) :
    padCoeffs M c = fun (r : Fin M) ↦ if h : (r : ℕ) < d + 1 then c ⟨r, h⟩ else 0 := by rfl
@[simp] theorem padCoeffs_apply_lt {d M : ℕ} (c : Fin (d + 1) → ℝ) {r : Fin M}
    (h : (r : ℕ) < d + 1) : padCoeffs M c r = c ⟨r, h⟩ := by simp [padCoeffs, h]
@[simp] theorem padCoeffs_apply_ge {d M : ℕ} (c : Fin (d + 1) → ℝ) {r : Fin M}
    (h : d + 1 ≤ (r : ℕ)) : padCoeffs M c r = 0 := by simp [padCoeffs, not_lt.mpr h]
@[simp] theorem padCoeffs_zero {d : ℕ} (M : ℕ) : padCoeffs M (0 : Fin (d + 1) → ℝ) = 0 := by
  ext r; by_cases h : (r : ℕ) < d + 1 <;> simp [padCoeffs, h]
@[simp] theorem padCoeffs_self {d : ℕ} (c : Fin (d + 1) → ℝ) : padCoeffs (d + 1) c = c := by
  ext r; simp [r.isLt]

/-- Finite-difference ODE gain vector $\bar a = S_{M,M}(\bar s)^{-1} \tilde c$ discretizing `c` on
stencil `sBar`. -/
noncomputable def discretizePdeGains {d M : ℕ} (sBar : Fin M → ℤ) (c : Fin (d + 1) → ℝ) :
    Fin M → ℝ :=
  (stencilMatrix M sBar)⁻¹.mulVec (padCoeffs M c)
theorem discretizePdeGains_def {d M : ℕ} (sBar : Fin M → ℤ) (c : Fin (d + 1) → ℝ) :
    discretizePdeGains sBar c = (stencilMatrix M sBar)⁻¹.mulVec (padCoeffs M c) := by rfl
@[simp] theorem discretizePdeGains_apply {d M : ℕ} (sBar : Fin M → ℤ) (c : Fin (d + 1) → ℝ)
    (r : Fin M) :
    discretizePdeGains sBar c r = ((stencilMatrix M sBar)⁻¹.mulVec (padCoeffs M c)) r := by rfl
@[simp] theorem discretizePdeGains_zero {d M : ℕ} (sBar : Fin M → ℤ) :
    discretizePdeGains sBar (0 : Fin (d + 1) → ℝ) = 0 := by ext r; simp

/-- On an injective stencil `sBar`, `discretizePdeGains sBar c` solves $S_{M,M} \bar a = \tilde c$.
-/
theorem stencilMatrix_mulVec_discretizePdeGains {d M : ℕ} {sBar : Fin M → ℤ}
    (hsBar : Function.Injective sBar) (c : Fin (d + 1) → ℝ) :
    (stencilMatrix M sBar).mulVec (discretizePdeGains sBar c) = padCoeffs M c := by
  have hdet := isUnit_iff_ne_zero.mpr ((det_stencilMatrix_sq_ne_zero_iff sBar).mpr hsBar)
  rw [discretizePdeGains_def, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet,
    Matrix.one_mulVec]

/-- Uniqueness characterization of `discretizePdeGains` via the square stencil linear system. -/
theorem discretizePdeGains_eq_iff {d M : ℕ} {sBar : Fin M → ℤ} (hsBar : Function.Injective sBar)
    (c : Fin (d + 1) → ℝ) (v : Fin M → ℝ) :
    discretizePdeGains sBar c = v ↔ (stencilMatrix M sBar).mulVec v = padCoeffs M c := by
  have hdet := isUnit_iff_ne_zero.mpr ((det_stencilMatrix_sq_ne_zero_iff sBar).mpr hsBar)
  refine ⟨fun h ↦ h ▸ stencilMatrix_mulVec_discretizePdeGains hsBar c, fun hv ↦ ?_⟩
  rw [discretizePdeGains_def, ← hv, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet,
    Matrix.one_mulVec]

/-- Term-by-term compatibility between `discretizePdeGains` and single-derivative discretizations
`discretizeDerivGains` for $\Delta x \ne 0$. -/
theorem discretizePdeGains_eq_sum_discretizeDerivGains {d M : ℕ} (sBar : Fin M → ℤ)
    (c : Fin (d + 1) → ℝ) {Δx : ℝ} (hΔx : Δx ≠ 0) :
    discretizePdeGains sBar c =
      ∑ k : Fin (d + 1),
        (c k * (Δx ^ (k : ℕ) / (k : ℕ).factorial)) • discretizeDerivGains sBar (k : ℕ) Δx := by
  have hrhs : (∑ k : Fin (d + 1),
      (c k * (Δx ^ (k : ℕ) / (k : ℕ).factorial)) • discretizeDerivRhs M (k : ℕ) Δx) =
      padCoeffs M c := by
    ext r; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, discretizeDerivRhs_apply]
    by_cases hr : (r : ℕ) < d + 1
    · rw [padCoeffs_apply_lt c hr, Finset.sum_eq_single ⟨r, hr⟩]
      · simp only [↓reduceIte]
        have hfac : ((r : ℕ).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        field_simp [hfac, pow_ne_zero (r : ℕ) hΔx]
      · exact fun k _ hkr ↦ by simp [show (r : ℕ) ≠ (k : ℕ) from fun h ↦ hkr (Fin.ext h.symm)]
      · exact fun hmem ↦ False.elim (hmem (Finset.mem_univ _))
    · rw [padCoeffs_apply_ge c (not_lt.mp hr)]
      exact Finset.sum_eq_zero fun k _ ↦ by
        simp [(lt_of_lt_of_le k.isLt (not_lt.mp hr)).ne']
  rw [discretizePdeGains_def, ← hrhs]; ext r
  simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum, discretizeDerivGains_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Validity of a finite-difference discretization `(sBar, aBar)` of a $d$-th order linear PDE with
moment coefficients `c` and step `Δx`. -/
def IsValidDiscretization {d M : ℕ} (Δx : ℝ) (c : Fin (d + 1) → ℝ) (sBar : Fin M → ℤ)
    (aBar : Fin M → ℝ) : Prop :=
  Δx ≠ 0 ∧ d + 1 ≤ M ∧ Function.Injective sBar ∧ aBar = discretizePdeGains sBar c
@[simp] theorem isValidDiscretization_iff {d M : ℕ} (Δx : ℝ) (c : Fin (d + 1) → ℝ)
    (sBar : Fin M → ℤ) (aBar : Fin M → ℝ) :
    IsValidDiscretization Δx c sBar aBar ↔
      Δx ≠ 0 ∧ d + 1 ≤ M ∧ Function.Injective sBar ∧ aBar = discretizePdeGains sBar c := by rfl

/-- Validity of $d$-th order continuation of `(s, a)`: the continued PDE admits a valid
discretization whose ODE operator equals `linearOdeRhs s a`. -/
def IsValidContinuation {N : ℕ} (Δx : ℝ) (s : Fin N → ℤ) (a : Fin N → ℝ) (d : ℕ) : Prop :=
  ∃ (M : ℕ) (sBar : Fin M → ℤ) (aBar : Fin M → ℝ),
    IsValidDiscretization Δx (continuationCoeffs d s a) sBar aBar ∧
      ∀ (ρ : ℤ → ℝ) (i : ℤ), linearOdeRhs sBar aBar ρ i = linearOdeRhs s a ρ i
theorem isValidContinuation_iff {N : ℕ} (Δx : ℝ) (s : Fin N → ℤ) (a : Fin N → ℝ) (d : ℕ) :
    IsValidContinuation Δx s a d ↔
      ∃ (M : ℕ) (sBar : Fin M → ℤ) (aBar : Fin M → ℝ),
        IsValidDiscretization Δx (continuationCoeffs d s a) sBar aBar ∧
          ∀ (ρ : ℤ → ℝ) (i : ℤ), linearOdeRhs sBar aBar ρ i = linearOdeRhs s a ρ i := by rfl

/-- Evaluating `linearOdeRhs s a` at `0` against a Kronecker delta extracts the fiber gain sum. -/
theorem linearOdeRhs_kronecker {N : ℕ} (s : Fin N → ℤ) (a : Fin N → ℝ) (z : ℤ) :
    linearOdeRhs s a (fun w ↦ if w = z then 1 else 0) 0 = ∑ j with s j = z, a j := by
  rw [linearOdeRhs_apply, Finset.sum_filter]
  exact Finset.sum_congr rfl fun j _ ↦ by by_cases h : s j = z <;> simp [h]

private lemma linearOdeRhs_eq_sum_fiberwise {N : ℕ} (s : Fin N → ℤ) (a : Fin N → ℝ) (S : Finset ℤ)
    (hS : ∀ j : Fin N, s j ∈ S) (ρ : ℤ → ℝ) (i : ℤ) :
    linearOdeRhs s a ρ i = ∑ z ∈ S, (∑ j with s j = z, a j) * ρ (i + z) := by
  rw [linearOdeRhs_apply, ← Finset.sum_fiberwise_of_maps_to (fun j _ ↦ hS j)]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j hj ↦ by rw [(Finset.mem_filter.mp hj).2]

/-- Two 1D spatially invariant linear ODEs agree identically iff they have equal fiber sums at
every shift `z : ℤ`. -/
theorem linearOdeRhs_eq_iff_fiber_sum_eq {M N : ℕ} (sBar : Fin M → ℤ) (aBar : Fin M → ℝ)
    (s : Fin N → ℤ) (a : Fin N → ℝ) :
    (∀ (ρ : ℤ → ℝ) (i : ℤ), linearOdeRhs sBar aBar ρ i = linearOdeRhs s a ρ i) ↔
      ∀ z : ℤ, (∑ r with sBar r = z, aBar r) = ∑ j with s j = z, a j := by
  refine ⟨fun h z ↦ ?_, fun h ρ i ↦ ?_⟩
  · have hz := h (fun w ↦ if w = z then 1 else 0) 0
    rwa [linearOdeRhs_kronecker, linearOdeRhs_kronecker] at hz
  · let S : Finset ℤ := Finset.univ.image sBar ∪ Finset.univ.image s
    rw [linearOdeRhs_eq_sum_fiberwise sBar aBar S
        (fun r ↦ Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))),
      linearOdeRhs_eq_sum_fiberwise s a S
        (fun j ↦ Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))]
    exact Finset.sum_congr rfl fun z _ ↦ by rw [h z]

/-- On an injective stencil `s`, Kronecker delta evaluation at `s j` recovers `a j`. -/
theorem linearOdeRhs_kronecker_of_injective {N : ℕ} {s : Fin N → ℤ} (hs : Function.Injective s)
    (a : Fin N → ℝ) (j : Fin N) :
    linearOdeRhs s a (fun w ↦ if w = s j then 1 else 0) 0 = a j := by
  rw [linearOdeRhs_kronecker, Finset.sum_eq_single j]
  · exact fun j' hj' hne ↦ False.elim (hne (hs (Finset.mem_filter.mp hj').2))
  · exact fun hj ↦ False.elim (hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, rfl⟩))

/-- On an injective stencil `s`, the operator map `a ↦ linearOdeRhs s a` is injective. -/
theorem linearOdeRhs_eq_iff_of_injective {N : ℕ} {s : Fin N → ℤ} (hs : Function.Injective s)
    (a₁ a₂ : Fin N → ℝ) :
    (∀ (ρ : ℤ → ℝ) (i : ℤ), linearOdeRhs s a₁ ρ i = linearOdeRhs s a₂ ρ i) ↔ a₁ = a₂ := by
  refine ⟨fun h ↦ funext fun j ↦ ?_, fun h _ _ ↦ h ▸ rfl⟩
  rw [← linearOdeRhs_kronecker_of_injective hs a₁ j,
    ← linearOdeRhs_kronecker_of_injective hs a₂ j, h]

/-! ### Order of Accuracy and Simultaneous Additional Stencil Points -/

/-- Order of accuracy $d + 1 - N$ of a valid continuation from an $N$-point ODE to a $d$-th order
PDE. -/
def continuationAccuracyOrder (N d : ℕ) : ℕ := d + 1 - N
@[simp] theorem continuationAccuracyOrder_def (N d : ℕ) :
    continuationAccuracyOrder N d = d + 1 - N := by rfl

private lemma injective_append {m n : ℕ} {u : Fin m → ℤ} {v : Fin n → ℤ}
    (hu : Function.Injective u) (hv : Function.Injective v) (hdisj : ∀ j r, u j ≠ v r) :
    Function.Injective (Fin.append u v) := by
  intro p q hpq
  refine Fin.addCases (fun j₁ ↦ Fin.addCases (fun j₂ ↦ ?_) (fun r₂ ↦ ?_) q)
    (fun r₁ ↦ Fin.addCases (fun j₂ ↦ ?_) (fun r₂ ↦ ?_) q) p hpq
  · intro h; simp only [Fin.append_left] at h; exact congrArg (Fin.castAdd n) (hu h)
  · intro h; simp only [Fin.append_left, Fin.append_right] at h; exact False.elim (hdisj j₁ r₂ h)
  · intro h; simp only [Fin.append_left, Fin.append_right] at h
    exact False.elim (hdisj j₂ r₁ h.symm)
  · intro h; simp only [Fin.append_right] at h; exact congrArg (Fin.natAdd m) (hv h)

/-- Discretizing `continuationCoeffs d s a` on `Fin.append s sExtra` when $N \le d + 1$ yields
`Fin.append a 0`, assigning zero gain to all `d + 1 - N` extra stencil points. -/
theorem discretizePdeGains_append_extra {N d : ℕ} (hd : N ≤ d + 1) {s : Fin N → ℤ}
    (hs : Function.Injective s) (a : Fin N → ℝ)
    {sExtra : Fin (continuationAccuracyOrder N d) → ℤ} (hsExtra : Function.Injective sExtra)
    (hdisj : ∀ j r, s j ≠ sExtra r) :
    discretizePdeGains (Fin.append s sExtra) (continuationCoeffs d s a) =
      Fin.append a (0 : Fin (continuationAccuracyOrder N d) → ℝ) := by
  rw [discretizePdeGains_eq_iff (injective_append hs hsExtra hdisj)]; ext k
  have hk : (k : ℕ) < d + 1 := by
    have hlt := k.isLt; have hord := continuationAccuracyOrder_def N d; omega
  rw [padCoeffs_apply_lt _ hk, continuationCoeffs_apply]
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_add, stencilMatrix_apply, Fin.append_left,
    Fin.append_right, Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Appending zero gains on extra stencil points leaves `linearOdeRhs` unchanged. -/
theorem linearOdeRhs_append_zero {N K : ℕ} (s : Fin N → ℤ) (sExtra : Fin K → ℤ) (a : Fin N → ℝ)
    (ρ : ℤ → ℝ) (i : ℤ) :
    linearOdeRhs (Fin.append s sExtra) (Fin.append a (0 : Fin K → ℝ)) ρ i =
      linearOdeRhs s a ρ i := by
  simp [linearOdeRhs_apply, Fin.sum_univ_add]

/-- Simultaneous exactness on any $d + 1 - N$ pairwise distinct extra stencil points disjoint from
`s`. -/
theorem isValidDiscretization_append_extra {N d : ℕ} {Δx : ℝ} (hΔx : Δx ≠ 0) (hd : N ≤ d + 1)
    {s : Fin N → ℤ} (hs : Function.Injective s) (a : Fin N → ℝ)
    {sExtra : Fin (continuationAccuracyOrder N d) → ℤ} (hsExtra : Function.Injective sExtra)
    (hdisj : ∀ j r, s j ≠ sExtra r) :
    IsValidDiscretization Δx (continuationCoeffs d s a) (Fin.append s sExtra)
      (Fin.append a (0 : Fin (continuationAccuracyOrder N d) → ℝ)) ∧
      ∀ (ρ : ℤ → ℝ) (i : ℤ),
        linearOdeRhs (Fin.append s sExtra)
          (Fin.append a (0 : Fin (continuationAccuracyOrder N d) → ℝ)) ρ i =
          linearOdeRhs s a ρ i := by
  refine ⟨⟨hΔx, ?_, injective_append hs hsExtra hdisj,
    (discretizePdeGains_append_extra hd hs a hsExtra hdisj).symm⟩,
    linearOdeRhs_append_zero s sExtra a⟩
  rw [continuationAccuracyOrder_def, Nat.add_sub_of_le hd]

/-! ### Characterization of Valid Continuation ($N \le d + 1$) -/

/-- Row-zero-augmented `N × N` stencil matrix padding $S_{d+1, N}$ with zero rows. -/
def augmentedStencilMatrix {N : ℕ} (d : ℕ) (s : Fin N → ℤ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun r j ↦ if (r : ℕ) < d + 1 then (s j : ℝ) ^ (r : ℕ) else 0
theorem augmentedStencilMatrix_def {N : ℕ} (d : ℕ) (s : Fin N → ℤ) :
    augmentedStencilMatrix d s =
      Matrix.of fun (r : Fin N) j ↦ if (r : ℕ) < d + 1 then (s j : ℝ) ^ (r : ℕ) else 0 := by rfl
@[simp] theorem augmentedStencilMatrix_apply {N : ℕ} (d : ℕ) (s : Fin N → ℤ) (r j : Fin N) :
    augmentedStencilMatrix d s r j = if (r : ℕ) < d + 1 then (s j : ℝ) ^ (r : ℕ) else 0 := by rfl

/-- Matrix-vector product of `augmentedStencilMatrix` equals `padCoeffs` of `continuationCoeffs`. -/
theorem augmentedStencilMatrix_mulVec {N : ℕ} (d : ℕ) (s : Fin N → ℤ) (a : Fin N → ℝ) :
    (augmentedStencilMatrix d s).mulVec a = padCoeffs N (continuationCoeffs d s a) := by
  ext r; by_cases hr : (r : ℕ) < d + 1
  · simp [Matrix.mulVec, dotProduct, hr, mul_comm]
  · simp [Matrix.mulVec, dotProduct, hr, padCoeffs_apply_ge _ (not_lt.mp hr)]

/-- When $d + 1 < N$, `augmentedStencilMatrix d s` has vanishing determinant. -/
theorem det_augmentedStencilMatrix_eq_zero {N d : ℕ} (hd : d + 1 < N) (s : Fin N → ℤ) :
    (augmentedStencilMatrix d s).det = 0 :=
  Matrix.det_eq_zero_of_row_eq_zero ⟨N - 1, by omega⟩ fun _ ↦ by
    simp [show ¬ N - 1 < d + 1 by omega]

/-- When $d + 1 < N$, $S_{N,N}^{-1} \tilde S_{d+1,N}$ cannot equal the identity matrix $I_N$. -/
theorem inv_stencilMatrix_mul_augmentedStencilMatrix_ne_one {N d : ℕ} (hd : d + 1 < N)
    (s : Fin N → ℤ) : (stencilMatrix N s)⁻¹ * augmentedStencilMatrix d s ≠ 1 := fun h ↦ by
  have hdet := congrArg Matrix.det h
  rw [Matrix.det_mul, det_augmentedStencilMatrix_eq_zero hd s, mul_zero, Matrix.det_one] at hdet
  exact zero_ne_one hdet

/-- Sufficiency of $N \le d + 1$ for valid continuation on any injective stencil `s`. -/
theorem isValidContinuation_of_le {N : ℕ} {Δx : ℝ} (hΔx : Δx ≠ 0) {s : Fin N → ℤ}
    (hs : Function.Injective s) (a : Fin N → ℝ) {d : ℕ} (hd : N ≤ d + 1) :
    IsValidContinuation Δx s a d := by
  let B : ℤ := ↑(Finset.univ.sup fun j : Fin N ↦ (s j).natAbs) + 1
  let sExtra : Fin (continuationAccuracyOrder N d) → ℤ := fun r ↦ B + (r : ℕ)
  have hsExtra : Function.Injective sExtra := fun r₁ r₂ hr ↦ by
    dsimp only [sExtra] at hr; exact Fin.ext (by omega)
  have hdisj : ∀ j r, s j ≠ sExtra r := fun j r hjr ↦ by
    have hs_le : s j ≤ ↑(Finset.univ.sup fun j' : Fin N ↦ (s j').natAbs) :=
      le_trans Int.le_natAbs (Int.ofNat_le.mpr
        (Finset.le_sup (f := fun j' : Fin N ↦ (s j').natAbs) (Finset.mem_univ j)))
    dsimp only [sExtra, B] at hjr; omega
  obtain ⟨hdisc, hode⟩ := isValidDiscretization_append_extra hΔx hd hs a hsExtra hdisj
  exact ⟨N + continuationAccuracyOrder N d, Fin.append s sExtra, Fin.append a 0, hdisc, hode⟩

private lemma last_col_inv_stencilMatrix_ne_zero {n : ℕ} {s : Fin (n + 1) → ℤ}
    (hs : Function.Injective s) (j : Fin (n + 1)) :
    (stencilMatrix (n + 1) s)⁻¹ j (Fin.last n) ≠ 0 := by
  let A := stencilMatrix (n + 1) s
  rw [show (stencilMatrix (n + 1) s)⁻¹ j (Fin.last n) = A⁻¹ j (Fin.last n) from rfl,
    Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv', smul_eq_mul]
  refine mul_ne_zero (inv_ne_zero ((det_stencilMatrix_sq_ne_zero_iff s).mpr hs)) ?_
  rw [Matrix.adjugate_apply]
  let B := A.updateRow (Fin.last n) (Pi.single j 1)
  change B.det ≠ 0
  rw [Matrix.det_succ_row B (Fin.last n), Finset.sum_eq_single j]
  · have hsub : B.submatrix (Fin.last n).succAbove j.succAbove =
        stencilMatrix n (s ∘ j.succAbove) := by
      ext p q; simp only [Matrix.submatrix_apply, Fin.succAbove_last, B, A]
      rw [Matrix.updateRow_ne (Fin.castSucc_lt_last p).ne]; simp
    rw [show B (Fin.last n) j = 1 by simp [B], mul_one, hsub]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num))
      ((det_stencilMatrix_sq_ne_zero_iff _).mpr (hs.comp Fin.succAbove_right_injective))
  · exact fun col _ hcol ↦ by simp [B, Pi.single_eq_of_ne hcol]
  · exact fun hj ↦ False.elim (hj (Finset.mem_univ j))

/-- Every strictly active gain vector `a` (`∀ j, a j ≠ 0`) on an injective stencil `s` admits a
valid $d$-th order continuation if and only if $N \le d + 1$. -/
theorem forall_nonzero_isValidContinuation_iff {N : ℕ} {Δx : ℝ} (hΔx : Δx ≠ 0)
    {s : Fin N → ℤ} (hs : Function.Injective s) (d : ℕ) :
    (∀ a : Fin N → ℝ, (∀ j, a j ≠ 0) → IsValidContinuation Δx s a d) ↔ N ≤ d + 1 := by
  refine ⟨fun hall ↦ ?_, fun hd a _ ↦ isValidContinuation_of_le hΔx hs a hd⟩
  by_contra hnot
  have hd : d + 1 < N := not_le.mp hnot
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  let eLast : Fin (n + 1) → ℝ := Pi.single (Fin.last n) 1
  let a : Fin (n + 1) → ℝ := (stencilMatrix (n + 1) s)⁻¹.mulVec eLast
  have ha_ne : ∀ j : Fin (n + 1), a j ≠ 0 := fun j ↦ by
    rw [show a j = (stencilMatrix (n + 1) s)⁻¹ j (Fin.last n) by simp [a, eLast]]
    exact last_col_inv_stencilMatrix_ne_zero hs j
  have hmul : (stencilMatrix (n + 1) s).mulVec a = eLast := by
    have hdet := isUnit_iff_ne_zero.mpr ((det_stencilMatrix_sq_ne_zero_iff s).mpr hs)
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  have hc_zero : continuationCoeffs d s a = 0 := by
    ext k; let k' : Fin (n + 1) := ⟨k, lt_trans k.isLt hd⟩
    have hrow := congrFun hmul k'
    have hk'_ne : k' ≠ Fin.last n := fun heq ↦ by have : (k : ℕ) = n := congrArg Fin.val heq; omega
    simp only [Matrix.mulVec, dotProduct, stencilMatrix_apply, eLast,
      Pi.single_eq_of_ne hk'_ne] at hrow
    rw [continuationCoeffs_apply]; simpa [k', mul_comm] using hrow
  obtain ⟨M, sBar, aBar, hdisc, hode⟩ := hall a ha_ne
  have hkr := hode (fun w ↦ if w = s 0 then 1 else 0) 0
  rw [hdisc.2.2.2, hc_zero, discretizePdeGains_zero, linearOdeRhs_zero_gains,
    linearOdeRhs_kronecker_of_injective hs a 0] at hkr
  exact ha_ne 0 hkr.symm

/-- Necessary and sufficient stencil-order condition: on an injective $N$-point stencil `s` with
$\Delta x \ne 0$, $d$-th order continuation is valid for all `a` if and only if $N \le d + 1$. -/
theorem forall_isValidContinuation_iff {N : ℕ} {Δx : ℝ} (hΔx : Δx ≠ 0) {s : Fin N → ℤ}
    (hs : Function.Injective s) (d : ℕ) :
    (∀ a : Fin N → ℝ, IsValidContinuation Δx s a d) ↔ N ≤ d + 1 :=
  ⟨fun h ↦ (forall_nonzero_isValidContinuation_iff hΔx hs d).mp (fun a _ ↦ h a),
    fun hd a ↦ isValidContinuation_of_le hΔx hs a hd⟩

/-! ### Worked Accuracy-Order Examples -/

private lemma injective_three_point : Function.Injective ![-1, 0, (1 : ℤ)] := by
  intro i j hij; fin_cases i <;> fin_cases j <;> simp_all

/-- First-order continuation ($d = 1$) of the two-point forward difference has accuracy order 0. -/
theorem continuationAccuracyOrder_transport : continuationAccuracyOrder 2 1 = 0 := by simp

/-- Discretizing the $d = 1$ continuation of $\rho_{i+1} - \rho_i$ on `(-1, 0, 1)` produces
central-difference weights `(-1 / 2, 0, 1 / 2)` rather than `(0, -1, 1)`. -/
theorem discretizePdeGains_forward_on_three_point :
    discretizePdeGains ![-1, 0, 1] (continuationCoeffs 1 ![1, 0] ![1, -1]) =
      ![-1 / 2, 0, 1 / 2] := by
  rw [discretizePdeGains_eq_iff injective_three_point]; ext r
  fin_cases r <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.sum_univ_two]
  all_goals norm_num

/-- No valid discretization of the $d = 1$ continuation of $\rho_{i+1} - \rho_i$ on any stencil of
size $M \ge 3$ can reproduce the original forward-difference ODE. -/
theorem not_linearOdeRhs_eq_forward_on_larger_stencil {M : ℕ} (hM : 3 ≤ M) {Δx : ℝ}
    {sBar : Fin M → ℤ} {aBar : Fin M → ℝ}
    (hdisc : IsValidDiscretization Δx (continuationCoeffs 1 ![1, 0] ![1, -1]) sBar aBar) :
    ¬ ∀ (ρ : ℤ → ℝ) (i : ℤ),
      linearOdeRhs sBar aBar ρ i = linearOdeRhs ![1, 0] ![1, -1] ρ i := by
  intro hode
  have hmul := stencilMatrix_mulVec_discretizePdeGains hdisc.2.2.1
    (continuationCoeffs 1 ![1, 0] ![1, -1])
  rw [← hdisc.2.2.2] at hmul
  have hrow2 := congrFun hmul ⟨2, by omega⟩
  simp only [Matrix.mulVec, dotProduct, stencilMatrix_apply,
    padCoeffs_apply_ge _ (show 1 + 1 ≤ (⟨2, by omega⟩ : Fin M).1 by simp)] at hrow2
  have hquad := hode (fun z : ℤ ↦ (z : ℝ) ^ 2) 0
  simp only [linearOdeRhs_apply, zero_add] at hquad
  have hquad_rhs : (∑ j : Fin 2, (![1, -1] : Fin 2 → ℝ) j * ((![1, 0] : Fin 2 → ℤ) j : ℝ) ^ 2) =
      1 := by simp [Fin.sum_univ_two]
  have hquad_lhs : (∑ r : Fin M, aBar r * (sBar r : ℝ) ^ 2) = 0 := by simpa [mul_comm] using hrow2
  linarith

/-- Second-order continuation ($d = 2$) of $\rho_{i+1} - \rho_{i-1}$ on `(1, -1)` has moments
`(0, 2, 0)`. -/
theorem continuationCoeffs_symmetric_eq :
    continuationCoeffs 2 ![1, -1] ![1, -1] = ![0, 2, 0] := by
  ext k; fin_cases k <;> simp [Fin.sum_univ_two]; norm_num

/-- Vanishing of the $k = 2$ moment of $\rho_{i+1} - \rho_{i-1}$. -/
theorem continuationCoeffs_symmetric_two :
    continuationCoeffs 2 ![1, -1] ![1, -1] 2 = 0 := by rw [continuationCoeffs_symmetric_eq]; rfl

/-- Second-order continuation ($d = 2$) of the two-point symmetric difference has accuracy order 1.
-/
theorem continuationAccuracyOrder_symmetric : continuationAccuracyOrder 2 2 = 1 := by simp

/-- Discretizing the $d = 2$ continuation of $\rho_{i+1} - \rho_{i-1}$ on `(-1, 0, 1)` yields
`(-1, 0, 1)` and reproduces the exact original ODE. -/
theorem discretizePdeGains_symmetric_on_three_point :
    discretizePdeGains ![-1, 0, 1] (continuationCoeffs 2 ![1, -1] ![1, -1]) = ![-1, 0, 1] ∧
      ∀ (ρ : ℤ → ℝ) (i : ℤ),
        linearOdeRhs ![-1, 0, 1]
          (discretizePdeGains ![-1, 0, 1] (continuationCoeffs 2 ![1, -1] ![1, -1])) ρ i =
          linearOdeRhs ![1, -1] ![1, -1] ρ i := by
  have hgains :
      discretizePdeGains ![-1, 0, 1] (continuationCoeffs 2 ![1, -1] ![1, -1]) = ![-1, 0, 1] := by
    rw [continuationCoeffs_symmetric_eq, discretizePdeGains_eq_iff injective_three_point]; ext r
    fin_cases r <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]; norm_num
  refine ⟨hgains, fun ρ i ↦ ?_⟩
  rw [hgains, linearOdeRhs_apply, linearOdeRhs_apply, Fin.sum_univ_three, Fin.sum_univ_two]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring_nf

end Papers.arxiv_2101_10060
