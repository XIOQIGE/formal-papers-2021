module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tung T. Nguyen, Roberto C. Budzinski,
   Jacqueline Doan, Federico W. Pasini, Jan Minac, Lyle E. Muller, "Equilibria in Kuramoto
   oscillator networks: An algebraic approach", arXiv:2111.02568,
   https://arxiv.org/abs/2111.02568, DOI: https://doi.org/10.1137/21m1457321. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Combinatorics.BinomialRandomGraph.Basic
public import Papers.arxiv_2111_02568.Multilayer

import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Equilibrium Design for Spectrally Modified and Random Kuramoto Networks

This module formalizes Section 7 of `arXiv:2111.02568`
(`main_arXiv.tex`), establishing algebraic equilibrium design via
real-eigenvalue `cos`/`sin` planes, orthogonal `U * Matrix.diagonal d * Uᵀ` spectral synthesis,
canonical rank-$2$ twisted-plane projection, and Erdős--Rényi random-network benchmarks under
standard Lean axioms:

1. **Shared real-eigenvalue `cos`/`sin` design criterion**: exact equivalence between `phaseVec θ₀`
   being a right eigenvector of `A'.map Complex.ofReal` at real eigenvalue `μ : ℝ` and both
   `cos ∘ θ₀` and `sin ∘ θ₀` being right eigenvectors of `A'` at `μ`, yielding analytical and
   classical Kuramoto equilibria.
2. **Orthogonal `U * Matrix.diagonal d * Uᵀ` spectral synthesis**: symmetry and exact column
   eigenvector action when `Uᵀ * U = 1`, a `4 × 4` counterexample refuting naïve column
   replacement without orthogonalizing remaining columns, and existence of an orthogonal matrix
   `U` (`Uᵀ * U = 1` and `U * Uᵀ = 1`) realizing `cos ∘ twistedState n j` and
   `sin ∘ twistedState n j` at any distinct column positions `r₁ ≠ r₂` whenever
   `(2 * j : Fin n) ≠ 0`.
3. **Canonical twisted-plane projector modification**: discrete trigonometric orthogonality and
   half-norm identities (`∑ cos * sin = 0`, `∑ cos² = n / 2`, `∑ sin² = n / 2`) whenever
   `(2 * j : Fin n) ≠ 0`, the rank-$2$ orthogonal projector `twistedPlaneProj n j`, and the
   basis-independent spectral modification `spectrallyModifiedMatrix A j μ`.
4. **Erdős--Rényi random-network benchmark**: probability-measure realization on
   `SimpleGraph.binomialRandomMeasure (Fin 100) ⟨1 / 4, _⟩` with wave-state order parameter
   `R = 0` versus synchronized `R = 1`, plus a concrete positive-mass graph in `G(Fin 5, 1 / 4)`
   gaining `twistedState 5 1` as an equilibrium upon spectral modification.

## Main declarations

All declarations below reside in `namespace Papers.arxiv_2111_02568`:

- `map_ofReal_mulVec_phaseVec_eq_smul_iff`,
  `hasEigenvector_phaseVec_of_mulVec_cos_of_mulVec_sin`,
  `isAnalyticalEquilibrium_of_mulVec_cos_of_mulVec_sin`,
  `isEquilibriumPoint_kuramotoField_of_mulVec_cos_of_mulVec_sin`: shared real-eigenvalue
  `cos`/`sin` design criterion and Kuramoto equilibrium consequences.
- `isSymm_mul_diagonal_mul_transpose`, `mul_diagonal_mul_transpose_mulVec_col`,
  `spectral_design_mul_diagonal_mul_transpose`, `naive_unorthogonalized_vdvt_counterexample`,
  `exists_orthogonal_matrix_twistedState`: orthogonal `U * Matrix.diagonal d * Uᵀ` synthesis,
  unorthogonalized sharpness counterexample, and twisted-state orthogonal basis extension.
- `sum_cos_mul_sin_twistedState_eq_zero`, `sum_cos_sq_twistedState`, `sum_sin_sq_twistedState`,
  `twistedPlaneProj`, `isSymm_twistedPlaneProj`, `twistedPlaneProj_mulVec_cos`,
  `twistedPlaneProj_mulVec_sin`, `twistedPlaneProj_mul_self`, `spectrallyModifiedMatrix`,
  `isSymm_spectrallyModifiedMatrix`, `spectrallyModifiedMatrix_mulVec_cos`,
  `spectrallyModifiedMatrix_mulVec_sin`, `spectrallyModifiedMatrix_mulVec_of_dotProduct_eq_zero`,
  `isAnalyticalEquilibrium_spectrallyModifiedMatrix_twistedState`,
  `isEquilibriumPoint_kuramotoField_spectrallyModifiedMatrix_twistedState`: twisted-plane
  projector and canonical spectral modification.
- `erdosRenyi_random_network_design_witness`: Erdős--Rényi random-network benchmark on
  `SimpleGraph.binomialRandomMeasure`.

## Source correspondence

Corresponds to Section 7 (`\label{sec:eq_points_random_networks}`, lines 744--756) of
`arXiv:2111.02568` (`main_arXiv.tex`):
- Shared real-eigenvalue `cos`/`sin` argument and `V D Vᵀ` modification (line 746):
  `map_ofReal_mulVec_phaseVec_eq_smul_iff`,
  `hasEigenvector_phaseVec_of_mulVec_cos_of_mulVec_sin`,
  `isAnalyticalEquilibrium_of_mulVec_cos_of_mulVec_sin`,
  `isEquilibriumPoint_kuramotoField_of_mulVec_cos_of_mulVec_sin`,
  `spectral_design_mul_diagonal_mul_transpose`, `naive_unorthogonalized_vdvt_counterexample`,
  `exists_orthogonal_matrix_twistedState`, `twistedPlaneProj`, `spectrallyModifiedMatrix`,
  `isAnalyticalEquilibrium_spectrallyModifiedMatrix_twistedState`,
  `isEquilibriumPoint_kuramotoField_spectrallyModifiedMatrix_twistedState`.
- Erdős--Rényi `G(100, 0.25)` realization and Kuramoto order parameter `R = 0` versus `R = 1`
  (lines 746--756): `kuramotoOrderParam_twistedState_eq_zero` (from `Multilayer.lean`) and
  `erdosRenyi_random_network_design_witness`.

## Formalization Notes

1. **Orthonormal columns in Section 7 `V D Vᵀ` synthesis (`main_arXiv.tex`, line 746)**: replacing
   two columns of $V$ by $\cos(\theta_0)$ and $\sin(\theta_0)$ without orthogonalizing remaining
   columns fails in general (`naive_unorthogonalized_vdvt_counterexample`); orthonormal synthesis
   `spectral_design_mul_diagonal_mul_transpose` (realized for every `(2 * j : Fin n) ≠ 0` by
   `exists_orthogonal_matrix_twistedState`) and `spectrallyModifiedMatrix` yield exact analytical
   and classical Kuramoto equilibria.
-/

public section

namespace Papers.arxiv_2111_02568

open Dynamics
open scoped BigOperators Matrix

/-! ### 1. Shared Real-Eigenvalue `cos`/`sin` Design Criterion -/

section SharedRealEigenvalueDesign

/-- For a real square matrix `A'` and real scalar `μ`, `phaseVec θ₀` is a right eigenvector of
`A'.map Complex.ofReal` with eigenvalue `μ` if and only if both `fun i ↦ cos (θ₀ i)` and
`fun i ↦ sin (θ₀ i)` are right eigenvectors of `A'` with eigenvalue `μ`. -/
theorem map_ofReal_mulVec_phaseVec_eq_smul_iff {V : Type*} [Fintype V]
    {A' : Matrix V V ℝ} {θ₀ : V → ℝ} {μ : ℝ} :
    (A'.map Complex.ofReal) *ᵥ phaseVec θ₀ = (μ : ℂ) • phaseVec θ₀ ↔
      A' *ᵥ (fun i ↦ Real.cos (θ₀ i)) = μ • (fun i ↦ Real.cos (θ₀ i)) ∧
        A' *ᵥ (fun i ↦ Real.sin (θ₀ i)) = μ • (fun i ↦ Real.sin (θ₀ i)) := by
  have hVec : phaseVec θ₀ = fun j ↦ (Real.cos (θ₀ j) : ℂ) + Complex.I * (Real.sin (θ₀ j) : ℂ) :=
    funext (phaseVec_eq_cos_add_I_mul_sin θ₀)
  have hLHS (i : V) :
      ((A'.map Complex.ofReal) *ᵥ phaseVec θ₀) i =
        (((A' *ᵥ fun j ↦ Real.cos (θ₀ j)) i : ℝ) : ℂ) +
          Complex.I * (((A' *ᵥ fun j ↦ Real.sin (θ₀ j)) i : ℝ) : ℂ) := by
    rw [hVec]
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.ofReal_sum,
      Complex.ofReal_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hRHS (i : V) :
      (((μ : ℂ) • phaseVec θ₀) i) =
        ((μ * Real.cos (θ₀ i) : ℝ) : ℂ) + Complex.I * ((μ * Real.sin (θ₀ i) : ℝ) : ℂ) := by
    rw [Pi.smul_apply, smul_eq_mul, phaseVec_eq_cos_add_I_mul_sin, Complex.ofReal_mul,
      Complex.ofReal_mul]; ring
  rw [funext_iff, funext_iff, funext_iff, ← forall_and]
  refine forall_congr' fun i ↦ ?_
  rw [hLHS i, hRHS i, Complex.ext_iff]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, mul_zero, sub_zero,
    add_zero, zero_add, Pi.smul_apply, smul_eq_mul]

/-- On nonempty finite `V`, if `cos ∘ θ₀` and `sin ∘ θ₀` are right eigenvectors of `A'` sharing
real eigenvalue `μ`, then `phaseVec θ₀` satisfies `Module.End.HasEigenvector` at `(μ : ℂ)`. -/
theorem hasEigenvector_phaseVec_of_mulVec_cos_of_mulVec_sin {V : Type*} [Fintype V] [Nonempty V]
    {A' : Matrix V V ℝ} {θ₀ : V → ℝ} {μ : ℝ}
    (hcos : A' *ᵥ (fun i ↦ Real.cos (θ₀ i)) = μ • (fun i ↦ Real.cos (θ₀ i)))
    (hsin : A' *ᵥ (fun i ↦ Real.sin (θ₀ i)) = μ • (fun i ↦ Real.sin (θ₀ i))) :
    Module.End.HasEigenvector (A'.map Complex.ofReal).mulVecLin (μ : ℂ) (phaseVec θ₀) := by
  rw [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff]
  refine ⟨by simpa only [Matrix.mulVecLin_apply] using
    map_ofReal_mulVec_phaseVec_eq_smul_iff.mpr ⟨hcos, hsin⟩, ?_⟩
  obtain ⟨i⟩ := ‹Nonempty V›
  exact fun hzero ↦ phaseVec_ne_zero θ₀ i (congrFun hzero i)

/-- If `cos ∘ θ₀` and `sin ∘ θ₀` are right eigenvectors of `A'` with shared real eigenvalue `μ`,
then `θ₀` is an analytical equilibrium of `A'` for every coupling `ε : ℝ`. -/
theorem isAnalyticalEquilibrium_of_mulVec_cos_of_mulVec_sin {V : Type*} [Fintype V]
    [DecidableEq V] {A' : Matrix V V ℝ} {θ₀ : V → ℝ} {μ : ℝ}
    (hcos : A' *ᵥ (fun i ↦ Real.cos (θ₀ i)) = μ • (fun i ↦ Real.cos (θ₀ i)))
    (hsin : A' *ᵥ (fun i ↦ Real.sin (θ₀ i)) = μ • (fun i ↦ Real.sin (θ₀ i))) (ε : ℝ) :
    IsAnalyticalEquilibrium A' ε θ₀ :=
  isAnalyticalEquilibrium_of_mulVec_phaseVec
    (map_ofReal_mulVec_phaseVec_eq_smul_iff.mpr ⟨hcos, hsin⟩) ε

/-- If `cos ∘ θ₀` and `sin ∘ θ₀` are right eigenvectors of `A'` with shared real eigenvalue `μ`,
then `θ₀` is an equilibrium point of `kuramotoField A' ε` for every `ε : ℝ`. -/
theorem isEquilibriumPoint_kuramotoField_of_mulVec_cos_of_mulVec_sin {V : Type*} [Fintype V]
    {A' : Matrix V V ℝ} {θ₀ : V → ℝ} {μ : ℝ}
    (hcos : A' *ᵥ (fun i ↦ Real.cos (θ₀ i)) = μ • (fun i ↦ Real.cos (θ₀ i)))
    (hsin : A' *ᵥ (fun i ↦ Real.sin (θ₀ i)) = μ • (fun i ↦ Real.sin (θ₀ i))) (ε : ℝ) :
    IsEquilibriumPoint (kuramotoField A' ε) θ₀ :=
  isEquilibriumPoint_kuramotoField_of_mulVec_phaseVec
    (map_ofReal_mulVec_phaseVec_eq_smul_iff.mpr ⟨hcos, hsin⟩) ε

end SharedRealEigenvalueDesign

/-! ### 2. Discrete Trigonometric Orthogonality on Twisted States -/

section TwistedPlaneTrig

private lemma phaseVec_twistedState_two_mul_eq_sq {n : ℕ} [NeZero n] (j k : Fin n) :
    phaseVec (twistedState n (2 * j)) k = (phaseVec (twistedState n j) k) ^ 2 := by
  have hn : n ≠ 0 := NeZero.ne n
  rw [phaseVec_twistedState_apply, phaseVec_twistedState_apply]
  have h2j : omegaRoot n ^ ((2 * j : Fin n) : ℕ) = omegaRoot n ^ (2 * (j : ℕ)) := by
    have hval : ((2 * j : Fin n) : ℕ) = (2 * (j : ℕ)) % n := by
      rw [Fin.val_mul, show ((2 : Fin n) : ℕ) = 2 % n from rfl, Nat.mod_mul_mod]
    rw [hval]; conv_rhs => rw [← Nat.div_add_mod (2 * (j : ℕ)) n]
    rw [pow_add, pow_mul, omegaRoot_pow_eq_one hn, one_pow, one_mul]
  rw [h2j, ← pow_mul, ← pow_mul, ← pow_mul]; congr 1; ring

private lemma sum_sq_phaseVec_twistedState_eq_zero {n : ℕ} [NeZero n] {j : Fin n}
    (hj2 : (2 * j : Fin n) ≠ 0) : ∑ k : Fin n, (phaseVec (twistedState n j) k) ^ 2 = 0 := by
  simp_rw [← phaseVec_twistedState_two_mul_eq_sq]; exact sum_phaseVec_twistedState_eq_zero hj2

private lemma sq_phaseVec_eq_sub_add_I_mul {V : Type*} (θ : V → ℝ) (k : V) :
    (phaseVec θ k) ^ 2 = ((Real.cos (θ k) ^ 2 - Real.sin (θ k) ^ 2 : ℝ) : ℂ) +
      Complex.I * ((2 * (Real.cos (θ k) * Real.sin (θ k)) : ℝ) : ℂ) := by
  rw [phaseVec_eq_cos_add_I_mul_sin]
  simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_ofNat]
  linear_combination (Real.sin (θ k) : ℂ) ^ 2 * Complex.I_sq

/-- Whenever `(2 * j : Fin n) ≠ 0`, `cos ∘ twistedState n j` and `sin ∘ twistedState n j` are
orthogonal in `ℝⁿ`. -/
theorem sum_cos_mul_sin_twistedState_eq_zero {n : ℕ} [NeZero n] {j : Fin n}
    (hj2 : (2 * j : Fin n) ≠ 0) :
    ∑ k : Fin n, Real.cos (twistedState n j k) * Real.sin (twistedState n j k) = 0 := by
  have him := congrArg Complex.im (sum_sq_phaseVec_twistedState_eq_zero hj2)
  simp_rw [sq_phaseVec_eq_sub_add_I_mul] at him
  simp only [Complex.im_sum, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
    Complex.I_im, Complex.ofReal_re, zero_mul, one_mul, zero_add, Complex.zero_im,
    ← Finset.mul_sum] at him; linarith

private lemma sum_cos_sq_sub_sin_sq_twistedState {n : ℕ} [NeZero n] {j : Fin n}
    (hj2 : (2 * j : Fin n) ≠ 0) :
    (∑ k : Fin n, Real.cos (twistedState n j k) ^ 2) -
      (∑ k : Fin n, Real.sin (twistedState n j k) ^ 2) = 0 := by
  have hre := congrArg Complex.re (sum_sq_phaseVec_twistedState_eq_zero hj2)
  simp_rw [sq_phaseVec_eq_sub_add_I_mul] at hre
  simpa only [Complex.re_sum, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
    Complex.I_im, Complex.ofReal_im, zero_mul, mul_zero, sub_zero, add_zero, Complex.zero_re,
    Finset.sum_sub_distrib] using hre

/-- Whenever `(2 * j : Fin n) ≠ 0`, the squared cosines of `twistedState n j` sum to `n / 2`. -/
theorem sum_cos_sq_twistedState {n : ℕ} [NeZero n] {j : Fin n} (hj2 : (2 * j : Fin n) ≠ 0) :
    ∑ k : Fin n, Real.cos (twistedState n j k) ^ 2 = (n : ℝ) / 2 := by
  have hdiff := sum_cos_sq_sub_sin_sq_twistedState hj2
  have hsum : (∑ k : Fin n, Real.cos (twistedState n j k) ^ 2) +
      (∑ k : Fin n, Real.sin (twistedState n j k) ^ 2) = (n : ℝ) := by
    rw [← Finset.sum_add_distrib]; simp [Real.cos_sq_add_sin_sq]
  linarith

/-- Whenever `(2 * j : Fin n) ≠ 0`, the squared sines of `twistedState n j` sum to `n / 2`. -/
theorem sum_sin_sq_twistedState {n : ℕ} [NeZero n] {j : Fin n} (hj2 : (2 * j : Fin n) ≠ 0) :
    ∑ k : Fin n, Real.sin (twistedState n j k) ^ 2 = (n : ℝ) / 2 := by
  linarith [sum_cos_sq_sub_sin_sq_twistedState hj2, sum_cos_sq_twistedState hj2]

end TwistedPlaneTrig

/-! ### 3. Orthogonal `U * diagonal d * Uᵀ` Spectral Synthesis -/

section OrthogonalSynthesis

/-- Any matrix of the form `U * Matrix.diagonal d * Uᵀ` is symmetric. -/
theorem isSymm_mul_diagonal_mul_transpose {V : Type*} [Fintype V] [DecidableEq V]
    (U : Matrix V V ℝ) (d : V → ℝ) : (U * Matrix.diagonal d * Uᵀ).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.diagonal_transpose, Matrix.mul_assoc]

/-- If `U` has orthonormal columns (`Uᵀ * U = 1`), then column `r` of `U` satisfies
`(U * Matrix.diagonal d * Uᵀ) *ᵥ (fun i ↦ U i r) = d r • (fun i ↦ U i r)`. -/
theorem mul_diagonal_mul_transpose_mulVec_col {V : Type*} [Fintype V] [DecidableEq V]
    {U : Matrix V V ℝ} (hU : Uᵀ * U = 1) (d : V → ℝ) (r : V) :
    (U * Matrix.diagonal d * Uᵀ) *ᵥ (fun i ↦ U i r) = d r • (fun i ↦ U i r) := by
  have hcol : (fun i ↦ U i r) = U *ᵥ Pi.single r 1 := by ext i; simp
  have hdiag : Matrix.diagonal d *ᵥ Pi.single r (1 : ℝ) = d r • Pi.single r 1 := by
    rw [Matrix.diagonal_mulVec_single, mul_one]; ext i; by_cases hir : i = r <;> simp [hir]
  rw [hcol, Matrix.mulVec_mulVec, Matrix.mul_assoc (U * Matrix.diagonal d) Uᵀ U, hU,
    Matrix.mul_one, ← Matrix.mulVec_mulVec, hdiag, Matrix.mulVec_smul]

/-- Spectral synthesis via `U * Matrix.diagonal d * Uᵀ`: if `Uᵀ * U = 1`, `d r₁ = μ`, `d r₂ = μ`,
and `cos ∘ θ₀` and `sin ∘ θ₀` are scalar multiples of columns `r₁` and `r₂` of `U`, then
`A' := U * Matrix.diagonal d * Uᵀ` is symmetric, has `cos ∘ θ₀` and `sin ∘ θ₀` as right
eigenvectors at `μ`, and makes `θ₀` both an analytical and classical Kuramoto equilibrium. -/
theorem spectral_design_mul_diagonal_mul_transpose {V : Type*} [Fintype V] [DecidableEq V]
    {U : Matrix V V ℝ} (hU : Uᵀ * U = 1) (d : V → ℝ) {r₁ r₂ : V} {μ a₁ a₂ : ℝ} {θ₀ : V → ℝ}
    (hd₁ : d r₁ = μ) (hd₂ : d r₂ = μ)
    (hcos : (fun i ↦ Real.cos (θ₀ i)) = a₁ • (fun i ↦ U i r₁))
    (hsin : (fun i ↦ Real.sin (θ₀ i)) = a₂ • (fun i ↦ U i r₂)) :
    let A' : Matrix V V ℝ := U * Matrix.diagonal d * Uᵀ
    A'.IsSymm ∧
      A' *ᵥ (fun i ↦ Real.cos (θ₀ i)) = μ • (fun i ↦ Real.cos (θ₀ i)) ∧
      A' *ᵥ (fun i ↦ Real.sin (θ₀ i)) = μ • (fun i ↦ Real.sin (θ₀ i)) ∧
      (∀ ε : ℝ, IsAnalyticalEquilibrium A' ε θ₀) ∧
      (∀ ε : ℝ, IsEquilibriumPoint (kuramotoField A' ε) θ₀) := by
  intro A'
  have hA_cos : A' *ᵥ (fun i ↦ Real.cos (θ₀ i)) = μ • (fun i ↦ Real.cos (θ₀ i)) := by
    rw [hcos, Matrix.mulVec_smul, mul_diagonal_mul_transpose_mulVec_col hU d r₁, hd₁, smul_comm]
  have hA_sin : A' *ᵥ (fun i ↦ Real.sin (θ₀ i)) = μ • (fun i ↦ Real.sin (θ₀ i)) := by
    rw [hsin, Matrix.mulVec_smul, mul_diagonal_mul_transpose_mulVec_col hU d r₂, hd₂, smul_comm]
  exact ⟨isSymm_mul_diagonal_mul_transpose U d, hA_cos, hA_sin,
    isAnalyticalEquilibrium_of_mulVec_cos_of_mulVec_sin hA_cos hA_sin,
    isEquilibriumPoint_kuramotoField_of_mulVec_cos_of_mulVec_sin hA_cos hA_sin⟩

/-- For every `n : ℕ` (`[NeZero n]`), twisted-state mode `j : Fin n` with `(2 * j : Fin n) ≠ 0`,
and distinct column indices `r₁ ≠ r₂`, there exists an orthogonal matrix
`U : Matrix (Fin n) (Fin n) ℝ` (`Uᵀ * U = 1` and `U * Uᵀ = 1`) whose `r₁`-th and `r₂`-th columns
are normalized `cos` and `sin` vectors of `twistedState n j`, so `U * Matrix.diagonal d * Uᵀ`
realizes `twistedState n j` as both an analytical and classical Kuramoto equilibrium whenever
`d r₁ = μ` and `d r₂ = μ`. -/
theorem exists_orthogonal_matrix_twistedState {n : ℕ} [NeZero n] {j : Fin n}
    (hj2 : (2 * j : Fin n) ≠ 0) {r₁ r₂ : Fin n} (hr : r₁ ≠ r₂) :
    ∃ U : Matrix (Fin n) (Fin n) ℝ,
      Uᵀ * U = 1 ∧ U * Uᵀ = 1 ∧
      (fun i ↦ Real.cos (twistedState n j i)) =
        Real.sqrt ((n : ℝ) / 2) • (fun i ↦ U i r₁) ∧
      (fun i ↦ Real.sin (twistedState n j i)) =
        Real.sqrt ((n : ℝ) / 2) • (fun i ↦ U i r₂) ∧
      ∀ (d : Fin n → ℝ) (μ : ℝ), d r₁ = μ → d r₂ = μ →
        let A' : Matrix (Fin n) (Fin n) ℝ := U * Matrix.diagonal d * Uᵀ
        A'.IsSymm ∧
          (∀ ε : ℝ, IsAnalyticalEquilibrium A' ε (twistedState n j)) ∧
          (∀ ε : ℝ, IsEquilibriumPoint (kuramotoField A' ε) (twistedState n j)) := by
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  let c : ℝ := Real.sqrt (2 / (n : ℝ))
  have hc_sq : c ^ 2 = 2 / (n : ℝ) := Real.sq_sqrt (by positivity)
  let u₁ : EuclideanSpace ℝ (Fin n) :=
    WithLp.toLp 2 (fun k ↦ c * Real.cos (twistedState n j k))
  let u₂ : EuclideanSpace ℝ (Fin n) :=
    WithLp.toLp 2 (fun k ↦ c * Real.sin (twistedState n j k))
  have hu₁₁ : inner ℝ u₁ u₁ = 1 := by
    rw [PiLp.inner_apply]
    have hsum : (∑ k : Fin n, (c * Real.cos (twistedState n j k)) *
        (c * Real.cos (twistedState n j k))) =
        c ^ 2 * ∑ k : Fin n, Real.cos (twistedState n j k) ^ 2 := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
    change ∑ k : Fin n, (c * Real.cos (twistedState n j k)) *
      (c * Real.cos (twistedState n j k)) = 1
    rw [hsum, sum_cos_sq_twistedState hj2, hc_sq]
    field_simp [hn_ne]
  have hu₂₂ : inner ℝ u₂ u₂ = 1 := by
    rw [PiLp.inner_apply]
    have hsum : (∑ k : Fin n, (c * Real.sin (twistedState n j k)) *
        (c * Real.sin (twistedState n j k))) =
        c ^ 2 * ∑ k : Fin n, Real.sin (twistedState n j k) ^ 2 := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
    change ∑ k : Fin n, (c * Real.sin (twistedState n j k)) *
      (c * Real.sin (twistedState n j k)) = 1
    rw [hsum, sum_sin_sq_twistedState hj2, hc_sq]
    field_simp [hn_ne]
  have hu₁₂ : inner ℝ u₁ u₂ = 0 := by
    rw [PiLp.inner_apply]
    have hsum : (∑ k : Fin n, (c * Real.sin (twistedState n j k)) *
        (c * Real.cos (twistedState n j k))) =
        c ^ 2 * ∑ k : Fin n, Real.cos (twistedState n j k) * Real.sin (twistedState n j k) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
    change ∑ k : Fin n, (c * Real.sin (twistedState n j k)) *
      (c * Real.cos (twistedState n j k)) = 0
    rw [hsum, sum_cos_mul_sin_twistedState_eq_zero hj2, mul_zero]
  have hu₂₁ : inner ℝ u₂ u₁ = 0 := by rw [real_inner_comm, hu₁₂]
  let s : Set (Fin n) := {r₁, r₂}
  let v : Fin n → EuclideanSpace ℝ (Fin n) := fun r ↦ if r = r₁ then u₁ else u₂
  have hv_on : Orthonormal ℝ (s.domRestrict v) := by
    rw [orthonormal_iff_ite]
    intro ⟨a, ha⟩ ⟨b, hb⟩
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · simp only [Set.domRestrict, v, ↓reduceIte, hu₁₁]
    · have hne : (⟨a, Or.inl rfl⟩ : s) ≠ ⟨b, Or.inr rfl⟩ := fun h ↦ hr (congrArg Subtype.val h)
      simp only [Set.domRestrict, v, hne, ↓reduceIte, hr.symm, hu₁₂]
    · have hne : (⟨a, Or.inr rfl⟩ : s) ≠ ⟨b, Or.inl rfl⟩ :=
        fun h ↦ hr.symm (congrArg Subtype.val h)
      simp only [Set.domRestrict, v, hne, ↓reduceIte, hr.symm, hu₂₁]
    · simp only [Set.domRestrict, v, hr.symm, ↓reduceIte, hu₂₂]
  have hfinrank : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = Fintype.card (Fin n) := by
    rw [finrank_euclideanSpace_fin, Fintype.card_fin]
  obtain ⟨b, hb⟩ := hv_on.exists_orthonormalBasis_extension_of_card_eq hfinrank
  have hb₁ : b r₁ = u₁ := by
    simpa [v] using hb r₁ (Set.mem_insert r₁ {r₂})
  have hb₂ : b r₂ = u₂ := by
    simpa [v, hr.symm] using hb r₂ (Set.mem_insert_of_mem r₁ (Set.mem_singleton r₂))
  let U : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i r ↦ (b r).ofLp i
  have hUtU : Uᵀ * U = 1 := by
    ext r q
    have horth := orthonormal_iff_ite.mp b.orthonormal q r
    rw [PiLp.inner_apply] at horth
    simpa [U, Matrix.mul_apply, Matrix.one_apply, eq_comm] using horth
  have hUUt : U * Uᵀ = 1 := mul_eq_one_comm.mp hUtU
  have hscale : Real.sqrt ((n : ℝ) / 2) * c = 1 := by
    dsimp only [c]
    rw [← Real.sqrt_mul (by positivity)]
    have hmul : ((n : ℝ) / 2) * (2 / (n : ℝ)) = 1 := by field_simp [hn_ne]
    rw [hmul, Real.sqrt_one]
  have hcos : (fun i ↦ Real.cos (twistedState n j i)) =
      Real.sqrt ((n : ℝ) / 2) • (fun i ↦ U i r₁) := by
    ext i
    simp only [Pi.smul_apply, smul_eq_mul, U, Matrix.of_apply, hb₁, u₁, WithLp.ofLp_toLp,
      ← mul_assoc, hscale, one_mul]
  have hsin : (fun i ↦ Real.sin (twistedState n j i)) =
      Real.sqrt ((n : ℝ) / 2) • (fun i ↦ U i r₂) := by
    ext i
    simp only [Pi.smul_apply, smul_eq_mul, U, Matrix.of_apply, hb₂, u₂, WithLp.ofLp_toLp,
      ← mul_assoc, hscale, one_mul]
  refine ⟨U, hUtU, hUUt, hcos, hsin, fun d μ hd₁ hd₂ ↦ ?_⟩
  obtain ⟨hSymm, _, _, hAna, hKur⟩ :=
    spectral_design_mul_diagonal_mul_transpose hUtU d hd₁ hd₂ hcos hsin
  exact ⟨hSymm, hAna, hKur⟩

/-- Sharpness of column orthogonality in `U * Matrix.diagonal d * Uᵀ`: replacing columns `0` and
`1` on `Fin 4` by `cos (twistedState 4 1)` and `sin (twistedState 4 1)` with `d 0 = d 1 = 1` while
leaving column `2` unorthogonalized (`![1, 1, 0, 0]`) gives `Uᵀ * U ≠ 1`, `cos (twistedState 4 1)`
is not an eigenvector of `U * Matrix.diagonal d * Uᵀ`, and `twistedState 4 1` is not a Kuramoto
equilibrium at `ε = 1`. -/
theorem naive_unorthogonalized_vdvt_counterexample :
    let θ₀ : Fin 4 → ℝ := twistedState 4 1
    let U : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i r ↦
      if r = 0 then Real.cos (θ₀ i) else if r = 1 then Real.sin (θ₀ i)
      else if r = 2 then (![1, 1, 0, 0] : Fin 4 → ℝ) i else (![0, 0, 0, 1] : Fin 4 → ℝ) i
    let d : Fin 4 → ℝ := ![1, 1, 2, 0]
    (fun i ↦ U i 0) = (fun i ↦ Real.cos (θ₀ i)) ∧
      (fun i ↦ U i 1) = (fun i ↦ Real.sin (θ₀ i)) ∧ d 0 = 1 ∧ d 1 = 1 ∧ Uᵀ * U ≠ 1 ∧
      (¬ ∃ c : ℝ, (U * Matrix.diagonal d * Uᵀ) *ᵥ (fun i ↦ Real.cos (θ₀ i)) =
        c • (fun i ↦ Real.cos (θ₀ i))) ∧
      ¬ IsEquilibriumPoint (kuramotoField (U * Matrix.diagonal d * Uᵀ) 1) θ₀ := by
  intro θ₀ U d
  have hp0 : θ₀ 0 = 0 := by simp [θ₀]
  have hp1 : θ₀ 1 = Real.pi / 2 := by simp [θ₀]; ring
  have hp2 : θ₀ 2 = Real.pi := by simp [θ₀]; ring
  have hp3 : θ₀ 3 = Real.pi / 2 + Real.pi := by simp [θ₀]; ring
  have hcos_vec : (fun i ↦ Real.cos (θ₀ i)) = ![1, 0, -1, 0] := by
    ext i; fin_cases i
    · change Real.cos (θ₀ 0) = 1; rw [hp0]; simp
    · change Real.cos (θ₀ 1) = 0; rw [hp1]; simp
    · change Real.cos (θ₀ 2) = -1; rw [hp2]; simp
    · change Real.cos (θ₀ 3) = 0; rw [hp3, Real.cos_add_pi]; simp
  have hsin_vec : (fun i ↦ Real.sin (θ₀ i)) = ![0, 1, 0, -1] := by
    ext i; fin_cases i
    · change Real.sin (θ₀ 0) = 0; rw [hp0]; simp
    · change Real.sin (θ₀ 1) = 1; rw [hp1]; simp
    · change Real.sin (θ₀ 2) = 0; rw [hp2]; simp
    · change Real.sin (θ₀ 3) = -1; rw [hp3, Real.sin_add_pi]; simp
  let U₀ : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i r ↦
    if r = 0 then (![1, 0, -1, 0] : Fin 4 → ℝ) i else if r = 1 then (![0, 1, 0, -1] : Fin 4 → ℝ) i
    else if r = 2 then (![1, 1, 0, 0] : Fin 4 → ℝ) i else (![0, 0, 0, 1] : Fin 4 → ℝ) i
  have hU_eq : U = U₀ := by
    ext i r; change (if r = 0 then (fun k ↦ Real.cos (θ₀ k)) i
      else if r = 1 then (fun k ↦ Real.sin (θ₀ k)) i else if r = 2 then ![1, 1, 0, 0] i
      else ![0, 0, 0, 1] i) = U₀ i r; rw [hcos_vec, hsin_vec]; rfl
  refine ⟨by ext i; simp [U], by ext i; simp [U], rfl, rfl, ?_, ?_, ?_⟩
  · intro hU; rw [hU_eq] at hU; have h02 := congrArg (fun M ↦ M 0 2) hU
    simp [Matrix.mul_apply, Fin.sum_univ_four, U₀] at h02
  · rintro ⟨c, hc⟩; rw [hU_eq, hcos_vec] at hc; have hc0 := congrFun hc 0; have hc2 := congrFun hc 2
    simp [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.diagonal_apply,
      Fin.sum_univ_four, U₀, d] at hc0 hc2; linarith
  · intro heq; rw [isEquilibriumPoint_iff, hU_eq] at heq
    have h0 := congrFun heq 0
    rw [kuramotoField_apply, Pi.zero_apply, one_mul, Fin.sum_univ_four] at h0
    have hsin_at (j : Fin 4) : Real.sin (θ₀ j - θ₀ 0) = (![0, 1, 0, -1] : Fin 4 → ℝ) j := by
      rw [hp0, sub_zero]; exact congrFun hsin_vec j
    simp only [hsin_at] at h0
    simp [Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_four, U₀, d] at h0

end OrthogonalSynthesis

/-! ### 4. Twisted-Plane Projector and Basis-Independent Spectral Modification -/

section ProjectorModification

/-- The canonical rank-$2$ matrix `(2 / n) * cos (twistedState n j a - twistedState n j b)`
projecting orthogonally onto `span {cos (twistedState n j), sin (twistedState n j)}` when
`(2 * j : Fin n) ≠ 0`. -/
noncomputable def twistedPlaneProj (n : ℕ) (j : Fin n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun a b ↦ (2 / (n : ℝ)) * Real.cos (twistedState n j a - twistedState n j b)

theorem twistedPlaneProj_def (n : ℕ) (j : Fin n) :
    twistedPlaneProj n j =
      Matrix.of fun a b ↦
        (2 / (n : ℝ)) * Real.cos (twistedState n j a - twistedState n j b) := by rfl

@[simp, grind =]
theorem twistedPlaneProj_apply (n : ℕ) (j a b : Fin n) :
    twistedPlaneProj n j a b =
      (2 / (n : ℝ)) * Real.cos (twistedState n j a - twistedState n j b) := by rfl

/-- Canonical spectral modification `(1 - P) * A * (1 - P) + μ • P` of an `n × n` real matrix `A`,
assigning eigenvalue `μ` on the `j`-th twisted plane and preserving orthogonal eigenspaces. -/
noncomputable def spectrallyModifiedMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (j : Fin n)
    (μ : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (1 - twistedPlaneProj n j) * A * (1 - twistedPlaneProj n j) + μ • twistedPlaneProj n j

theorem spectrallyModifiedMatrix_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (j : Fin n) (μ : ℝ) :
    spectrallyModifiedMatrix A j μ =
      (1 - twistedPlaneProj n j) * A * (1 - twistedPlaneProj n j) + μ • twistedPlaneProj n j := by
  rfl

theorem spectrallyModifiedMatrix_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (j : Fin n)
    (μ : ℝ) (a b : Fin n) :
    spectrallyModifiedMatrix A j μ a b =
      ((1 - twistedPlaneProj n j) * A * (1 - twistedPlaneProj n j)) a b +
        μ * twistedPlaneProj n j a b := by rfl

private lemma twistedPlaneProj_mulVec (n : ℕ) (j : Fin n) (v : Fin n → ℝ) :
    twistedPlaneProj n j *ᵥ v =
      ((2 / (n : ℝ)) * dotProduct (fun b ↦ Real.cos (twistedState n j b)) v) •
          (fun a ↦ Real.cos (twistedState n j a)) +
        ((2 / (n : ℝ)) * dotProduct (fun b ↦ Real.sin (twistedState n j b)) v) •
          (fun a ↦ Real.sin (twistedState n j a)) := by
  ext a
  simp only [Matrix.mulVec, dotProduct, twistedPlaneProj_apply, Real.cos_sub, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun b _ ↦ by ring

/-- `twistedPlaneProj n j` is symmetric for every `n : ℕ` and `j : Fin n`. -/
theorem isSymm_twistedPlaneProj (n : ℕ) (j : Fin n) : (twistedPlaneProj n j).IsSymm := by
  ext a b; simp only [Matrix.transpose_apply, twistedPlaneProj_apply]
  rw [← Real.cos_neg (twistedState n j b - twistedState n j a), neg_sub]

/-- Whenever `(2 * j : Fin n) ≠ 0`, `twistedPlaneProj n j` fixes `cos ∘ twistedState n j`. -/
theorem twistedPlaneProj_mulVec_cos {n : ℕ} [NeZero n] {j : Fin n} (hj2 : (2 * j : Fin n) ≠ 0) :
    twistedPlaneProj n j *ᵥ (fun k ↦ Real.cos (twistedState n j k)) =
      fun k ↦ Real.cos (twistedState n j k) := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  rw [twistedPlaneProj_mulVec]
  have hcc : dotProduct (fun b ↦ Real.cos (twistedState n j b))
      (fun k ↦ Real.cos (twistedState n j k)) = (n : ℝ) / 2 := by
    simpa only [dotProduct, sq] using sum_cos_sq_twistedState hj2
  have hsc : dotProduct (fun b ↦ Real.sin (twistedState n j b))
      (fun k ↦ Real.cos (twistedState n j k)) = 0 := by
    simp only [dotProduct, mul_comm (Real.sin _)]; exact sum_cos_mul_sin_twistedState_eq_zero hj2
  rw [hcc, hsc, mul_zero, zero_smul, add_zero, div_mul_div_cancel₀ hn, div_self two_ne_zero,
    one_smul]

/-- Whenever `(2 * j : Fin n) ≠ 0`, `twistedPlaneProj n j` fixes `sin ∘ twistedState n j`. -/
theorem twistedPlaneProj_mulVec_sin {n : ℕ} [NeZero n] {j : Fin n} (hj2 : (2 * j : Fin n) ≠ 0) :
    twistedPlaneProj n j *ᵥ (fun k ↦ Real.sin (twistedState n j k)) =
      fun k ↦ Real.sin (twistedState n j k) := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  rw [twistedPlaneProj_mulVec]
  have hcs : dotProduct (fun b ↦ Real.cos (twistedState n j b))
      (fun k ↦ Real.sin (twistedState n j k)) = 0 := sum_cos_mul_sin_twistedState_eq_zero hj2
  have hss : dotProduct (fun b ↦ Real.sin (twistedState n j b))
      (fun k ↦ Real.sin (twistedState n j k)) = (n : ℝ) / 2 := by
    simpa only [dotProduct, sq] using sum_sin_sq_twistedState hj2
  rw [hcs, hss, mul_zero, zero_smul, zero_add, div_mul_div_cancel₀ hn, div_self two_ne_zero,
    one_smul]

/-- Whenever `(2 * j : Fin n) ≠ 0`, `twistedPlaneProj n j` is idempotent (`P * P = P`). -/
theorem twistedPlaneProj_mul_self {n : ℕ} [NeZero n] {j : Fin n} (hj2 : (2 * j : Fin n) ≠ 0) :
    twistedPlaneProj n j * twistedPlaneProj n j = twistedPlaneProj n j := by
  have hact (v : Fin n → ℝ) :
      (twistedPlaneProj n j * twistedPlaneProj n j) *ᵥ v = twistedPlaneProj n j *ᵥ v := by
    rw [← Matrix.mulVec_mulVec, twistedPlaneProj_mulVec n j v, Matrix.mulVec_add,
      Matrix.mulVec_smul, Matrix.mulVec_smul, twistedPlaneProj_mulVec_cos hj2,
      twistedPlaneProj_mulVec_sin hj2]
  ext a b; simpa using congrFun (hact (Pi.single b 1)) a

/-- If `A` is symmetric, then `spectrallyModifiedMatrix A j μ` is symmetric for every `j` and `μ`.
-/
theorem isSymm_spectrallyModifiedMatrix {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm)
    (j : Fin n) (μ : ℝ) : (spectrallyModifiedMatrix A j μ).IsSymm := by
  have hP : (1 - twistedPlaneProj n j)ᵀ = 1 - twistedPlaneProj n j := by
    rw [Matrix.transpose_sub, Matrix.transpose_one, (isSymm_twistedPlaneProj n j).eq]
  rw [Matrix.IsSymm, spectrallyModifiedMatrix_def, Matrix.transpose_add, Matrix.transpose_smul,
    Matrix.transpose_mul, Matrix.transpose_mul, hP, hA.eq, (isSymm_twistedPlaneProj n j).eq,
    Matrix.mul_assoc]

/-- Whenever `(2 * j : Fin n) ≠ 0`, `cos ∘ twistedState n j` is a right eigenvector of
`spectrallyModifiedMatrix A j μ` with eigenvalue `μ` for every `A`. -/
theorem spectrallyModifiedMatrix_mulVec_cos {n : ℕ} [NeZero n] (A : Matrix (Fin n) (Fin n) ℝ)
    {j : Fin n} (hj2 : (2 * j : Fin n) ≠ 0) (μ : ℝ) :
    spectrallyModifiedMatrix A j μ *ᵥ (fun k ↦ Real.cos (twistedState n j k)) =
      μ • (fun k ↦ Real.cos (twistedState n j k)) := by
  have hker : (1 - twistedPlaneProj n j) *ᵥ (fun k ↦ Real.cos (twistedState n j k)) = 0 := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, twistedPlaneProj_mulVec_cos hj2, sub_self]
  rw [spectrallyModifiedMatrix_def, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, hker,
    Matrix.mulVec_zero, zero_add, Matrix.smul_mulVec, twistedPlaneProj_mulVec_cos hj2]

/-- Whenever `(2 * j : Fin n) ≠ 0`, `sin ∘ twistedState n j` is a right eigenvector of
`spectrallyModifiedMatrix A j μ` with eigenvalue `μ` for every `A`. -/
theorem spectrallyModifiedMatrix_mulVec_sin {n : ℕ} [NeZero n] (A : Matrix (Fin n) (Fin n) ℝ)
    {j : Fin n} (hj2 : (2 * j : Fin n) ≠ 0) (μ : ℝ) :
    spectrallyModifiedMatrix A j μ *ᵥ (fun k ↦ Real.sin (twistedState n j k)) =
      μ • (fun k ↦ Real.sin (twistedState n j k)) := by
  have hker : (1 - twistedPlaneProj n j) *ᵥ (fun k ↦ Real.sin (twistedState n j k)) = 0 := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, twistedPlaneProj_mulVec_sin hj2, sub_self]
  rw [spectrallyModifiedMatrix_def, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, hker,
    Matrix.mulVec_zero, zero_add, Matrix.smul_mulVec, twistedPlaneProj_mulVec_sin hj2]

/-- Any right eigenvector `A *ᵥ v = ν • v` orthogonal to `cos ∘ twistedState n j` and
`sin ∘ twistedState n j` remains a right eigenvector of `spectrallyModifiedMatrix A j μ` at `ν`. -/
theorem spectrallyModifiedMatrix_mulVec_of_dotProduct_eq_zero {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {j : Fin n} {μ ν : ℝ} {v : Fin n → ℝ} (hAv : A *ᵥ v = ν • v)
    (hcos : dotProduct (fun k ↦ Real.cos (twistedState n j k)) v = 0)
    (hsin : dotProduct (fun k ↦ Real.sin (twistedState n j k)) v = 0) :
    spectrallyModifiedMatrix A j μ *ᵥ v = ν • v := by
  have hPv : twistedPlaneProj n j *ᵥ v = 0 := by rw [twistedPlaneProj_mulVec, hcos, hsin]; simp
  have hQ : (1 - twistedPlaneProj n j) *ᵥ v = v := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, hPv, sub_zero]
  rw [spectrallyModifiedMatrix_def, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, hQ,
    ← Matrix.mulVec_mulVec, hAv, Matrix.mulVec_smul, hQ, Matrix.smul_mulVec, hPv, smul_zero,
    add_zero]

/-- Whenever `(2 * j : Fin n) ≠ 0`, `twistedState n j` is an analytical equilibrium of
`spectrallyModifiedMatrix A j μ` for every `A`, `μ : ℝ`, and `ε : ℝ`. -/
theorem isAnalyticalEquilibrium_spectrallyModifiedMatrix_twistedState {n : ℕ} [NeZero n]
    (A : Matrix (Fin n) (Fin n) ℝ) {j : Fin n} (hj2 : (2 * j : Fin n) ≠ 0) (μ ε : ℝ) :
    IsAnalyticalEquilibrium (spectrallyModifiedMatrix A j μ) ε (twistedState n j) :=
  isAnalyticalEquilibrium_of_mulVec_cos_of_mulVec_sin (spectrallyModifiedMatrix_mulVec_cos A hj2 μ)
    (spectrallyModifiedMatrix_mulVec_sin A hj2 μ) ε

/-- Whenever `(2 * j : Fin n) ≠ 0`, `twistedState n j` is an equilibrium point of
`kuramotoField (spectrallyModifiedMatrix A j μ) ε` for every `A`, `μ : ℝ`, and `ε : ℝ`. -/
theorem isEquilibriumPoint_kuramotoField_spectrallyModifiedMatrix_twistedState {n : ℕ} [NeZero n]
    (A : Matrix (Fin n) (Fin n) ℝ) {j : Fin n} (hj2 : (2 * j : Fin n) ≠ 0) (μ ε : ℝ) :
    IsEquilibriumPoint (kuramotoField (spectrallyModifiedMatrix A j μ) ε) (twistedState n j) :=
  isEquilibriumPoint_kuramotoField_of_mulVec_cos_of_mulVec_sin
    (spectrallyModifiedMatrix_mulVec_cos A hj2 μ) (spectrallyModifiedMatrix_mulVec_sin A hj2 μ) ε

end ProjectorModification

/-! ### 5. Erdős--Rényi Random-Network Design Benchmark -/

section RandomNetworkBenchmark

/-- Joint non-vacuity benchmark on Erdős--Rényi random networks at `p = 1 / 4`:
`SimpleGraph.binomialRandomMeasure (Fin 100) ⟨1 / 4, _⟩` is a probability measure whose
realizations all admit symmetric `spectrallyModifiedMatrix (G.adjMatrix ℝ) 1 μ` with `R = 0`
equilibrium `twistedState 100 1` (versus `R = 1` on `fun _ ↦ 0`), orthogonal `U * diagonal d * Uᵀ`
synthesis holds at columns `98` and `97` of `Fin 100`, and on `Fin 5` the single-edge graph `G₀`
on `{0, 1}` has positive singleton mass in `G(Fin 5, 1 / 4)` and gains `twistedState 5 1` as an
equilibrium only after spectral modification. -/
theorem erdosRenyi_random_network_design_witness :
    let p : unitInterval := ⟨1 / 4, by norm_num⟩
    let G₀ : SimpleGraph (Fin 5) :=
      { Adj := fun a b ↦ (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0)
        symm := ⟨by rintro a b (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp⟩
        loopless := ⟨by rintro a (⟨rfl, h⟩ | ⟨rfl, h⟩) <;> exact absurd h (by decide)⟩ }
    MeasureTheory.IsProbabilityMeasure (SimpleGraph.binomialRandomMeasure (Fin 100) p) ∧
      (∃ U : Matrix (Fin 100) (Fin 100) ℝ,
        Uᵀ * U = 1 ∧ U * Uᵀ = 1 ∧
        ∀ (d : Fin 100 → ℝ) (μ : ℝ), d 98 = μ → d 97 = μ →
          let A' := U * Matrix.diagonal d * Uᵀ
          A'.IsSymm ∧
            (∀ ε : ℝ, IsAnalyticalEquilibrium A' ε (twistedState 100 1)) ∧
            (∀ ε : ℝ, IsEquilibriumPoint (kuramotoField A' ε) (twistedState 100 1))) ∧
      (∀ (G : SimpleGraph (Fin 100)) [DecidableRel G.Adj] (μ ε : ℝ),
        (spectrallyModifiedMatrix (G.adjMatrix ℝ) 1 μ).IsSymm ∧
          IsAnalyticalEquilibrium (spectrallyModifiedMatrix (G.adjMatrix ℝ) 1 μ) ε
            (twistedState 100 1) ∧
          IsEquilibriumPoint (kuramotoField (spectrallyModifiedMatrix (G.adjMatrix ℝ) 1 μ) ε)
            (twistedState 100 1)) ∧
      kuramotoOrderParam 100 (twistedState 100 1) = 0 ∧
      kuramotoOrderParam 100 (fun _ ↦ 0) = 1 ∧
      SimpleGraph.binomialRandomMeasure (Fin 5) p {G₀} ≠ 0 ∧
      ¬ IsEquilibriumPoint (kuramotoField (G₀.adjMatrix ℝ) 1) (twistedState 5 1) ∧
      (∀ μ : ℝ, (spectrallyModifiedMatrix (G₀.adjMatrix ℝ) 1 μ).IsSymm ∧
        IsAnalyticalEquilibrium (spectrallyModifiedMatrix (G₀.adjMatrix ℝ) 1 μ) 1
          (twistedState 5 1) ∧
        IsEquilibriumPoint (kuramotoField (spectrallyModifiedMatrix (G₀.adjMatrix ℝ) 1 μ) 1)
          (twistedState 5 1)) ∧
      kuramotoOrderParam 5 (twistedState 5 1) = 0 := by
  intro p G₀
  have hj100 : (2 * (1 : Fin 100) : Fin 100) ≠ 0 := by decide
  have hj5 : (2 * (1 : Fin 5) : Fin 5) ≠ 0 := by decide
  obtain ⟨U, hUtU, hUUt, _, _, hUspec⟩ :=
    exists_orthogonal_matrix_twistedState (n := 100) hj100 (r₁ := 98) (r₂ := 97) (by decide)
  refine ⟨inferInstance, ⟨U, hUtU, hUUt, hUspec⟩,
    fun G _ μ ε ↦ ⟨isSymm_spectrallyModifiedMatrix G.isSymm_adjMatrix 1 μ,
      isAnalyticalEquilibrium_spectrallyModifiedMatrix_twistedState (G.adjMatrix ℝ) hj100 μ ε,
      isEquilibriumPoint_kuramotoField_spectrallyModifiedMatrix_twistedState (G.adjMatrix ℝ) hj100
        μ ε⟩,
    kuramotoOrderParam_twistedState_eq_zero (by decide), kuramotoOrderParam_const (by norm_num) 0,
    ?_, ?_, fun μ ↦ ⟨isSymm_spectrallyModifiedMatrix G₀.isSymm_adjMatrix 1 μ,
      isAnalyticalEquilibrium_spectrallyModifiedMatrix_twistedState (G₀.adjMatrix ℝ) hj5 μ 1,
      isEquilibriumPoint_kuramotoField_spectrallyModifiedMatrix_twistedState (G₀.adjMatrix ℝ) hj5 μ
        1⟩,
    kuramotoOrderParam_twistedState_eq_zero (by decide)⟩
  · rw [SimpleGraph.binomialRandomMeasure_eq_binomialRandom, SimpleGraph.binomialRandom_singleton]
    have hp0 : (ENNReal.ofNNReal (unitInterval.toNNReal p)) ≠ 0 := by
      rw [ENNReal.coe_ne_zero, ← NNReal.coe_ne_zero, unitInterval.coe_toNNReal]
      change (1 / 4 : ℝ) ≠ 0; norm_num
    have hq0 : (ENNReal.ofNNReal (unitInterval.toNNReal (unitInterval.symm p))) ≠ 0 := by
      rw [ENNReal.coe_ne_zero, ← NNReal.coe_ne_zero, unitInterval.coe_toNNReal,
        unitInterval.coe_symm_eq]
      change (1 : ℝ) - 1 / 4 ≠ 0; norm_num
    exact mul_ne_zero (pow_ne_zero _ hp0) (pow_ne_zero _ hq0)
  · intro heq; rw [isEquilibriumPoint_iff] at heq
    have h0 := congrFun heq 0
    rw [kuramotoField_apply, Pi.zero_apply, one_mul, Fin.sum_univ_five] at h0
    have hsin0 : Real.sin (2 * Real.pi / 5) = 0 := by
      simpa [G₀, SimpleGraph.adjMatrix_apply, twistedState_apply] using h0
    exact (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])).ne' hsin0

end RandomNetworkBenchmark

end Papers.arxiv_2111_02568
