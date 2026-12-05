/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Constantin P. Niculescu, "A new look at the
   Hardy-Littlewood-Pólya inequality of majorization", arXiv:2104.11605 (arXiv:2104.11605v1),
   https://arxiv.org/abs/2104.11605, DOI: https://doi.org/10.1016/j.jmaa.2021.125211. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.SpectralFunction
public import Papers.arxiv_2104_11605.StrongSmoothness

import Mathlib.Analysis.Convex.Deriv
import TauCeti.Analysis.InnerProductSpace.CourantFischer
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.Continuous
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Symmetric Matrix Trace Functions, Klein Convexity, and Operator-Monotone Differentials

This module formalizes the general trace-function theory of Section 6, Example 5
(`\label{ex_trace}`, `main.tex:1374–1394`) of `main.tex`
(`arXiv:2104.11605v1`); Examples 5(a) and 5(b) (negative von Neumann entropy and matrix
log-sum-exp) are formalized in `Papers.arxiv_2104_11605.MatrixEntropy`:

1. **Ordered Frobenius Hilbert space `selfAdjoint (Matrix (Fin N) (Fin N) ℝ)`**:
   scoped `InnerProductSpace ℝ`, `IsOrderedModule ℝ`, and `FiniteDimensional ℝ` instances
   combining the Frobenius inner product and the Loewner positive-semidefinite partial order,
   quadratic-form and positive-trace-pairing characterizations of the Loewner order, and Frobenius
   norm trace/eigenvalue identities.
2. **Matrix trace functions (`traceFun`)**:
   Fréchet and Gâteaux derivatives `X ↦ (cfc (deriv f) A * X).trace`, Klein's convexity and
   `α`-strong convexity on spectral intervals, Weyl's Loewner monotonicity principle, equivalence
   between `IsIsotoneDerivOn (traceFun f)` and matrix monotonicity of `deriv f`, and an explicit
   `2 × 2` quartic counterexample (`t ↦ (1 / 4) * t ^ 4`).

## Main declarations

* `instInnerProductSpaceSelfAdjointMatrix`, `instIsOrderedModuleSelfAdjointMatrix`,
  `instFiniteDimensionalSelfAdjointMatrix`, `inner_selfAdjoint_eq_trace`,
  `inner_selfAdjoint_eq_trace_transpose_mul`, `norm_sq_selfAdjoint_eq_trace_transpose_mul`,
  `norm_sq_selfAdjoint_eq_trace_sq`, `norm_sq_selfAdjoint_eq_sum_sq_eigenvalues`,
  `selfAdjoint_le_iff_posSemidef`, `selfAdjoint_le_iff_dotProduct_mulVec`,
  `selfAdjoint_le_iff_inner_toEuclideanLin`
* `spectralSubset`, `mem_spectralSubset_iff_eigenvalues`, `isOpen_spectralSubset`,
  `convex_spectralSubset`, `traceFun`, `hasFDerivAt_traceFun_of_contDiffOn`,
  `hasFDerivAt_traceFun`, `gateauxDeriv_traceFun_apply_of_contDiffOn`,
  `gateauxDeriv_traceFun_apply`, `gateauxDifferentiableOn_traceFun_of_contDiffOn`,
  `convexOn_traceFun_spectralSubset`, `convexOn_traceFun`,
  `strongConvexOn_traceFun_spectralSubset`, `strongConvexOn_traceFun`,
  `monotoneOn_traceFun_spectralSubset`, `monotone_traceFun`,
  `IsMatrixMonotoneOn`, `IsOperatorMonotoneOn`,
  `posSemidef_iff_forall_posSemidef_trace_mul_nonneg`,
  `isIsotoneDerivOn_traceFun_iff_isMatrixMonotoneOn_deriv`,
  `not_isIsotoneDerivOn_traceFun_quartic`

## Source correspondence

Read against `main.tex` (`arXiv:2104.11605v1`, `main.tex:1374–1394`):

* `\label{ex_trace}` (`main.tex:1375–1394`): ordered Frobenius Hilbert space `Sym(N, ℝ)`,
  `traceFun`, Klein convexity/strong convexity, Weyl monotonicity, operator-monotonicity
  characterization of `IsIsotoneDerivOn`, and `2 × 2` quartic counterexample.

## Formalization notes

* **Example 5 (`\label{ex_trace}`, `main.tex:1389–1391`)**: scalar monotonicity of `f'` (`f`
  convex) does not imply Loewner isotonicity of `dΦ(A)(X) = Tr(f'(A) X)` for `N ≥ 2`; this holds if
  and only if `f'` is `N × N` matrix-monotone
  (`isIsotoneDerivOn_traceFun_iff_isMatrixMonotoneOn_deriv`), and fails for `f(t) = t^4 / 4` on
  `2 × 2` symmetric matrices (`not_isIsotoneDerivOn_traceFun_quartic`).
-/

public section

namespace Papers.arxiv_2104_11605

open Filter Finset Function Set
open scoped Topology ContDiff Matrix MatrixOrder Matrix.Norms.Frobenius InnerProductSpace

/-! ### 1. Ordered Frobenius Hilbert space of real symmetric matrices -/

section OrderedHilbertSpace

/-- Frobenius `ℝ`-inner product space structure on `selfAdjoint (Matrix ι ι ℝ)` induced by the
ambient Frobenius inner product `⟪A, B⟫_ℝ = (Aᵀ * B).trace`. -/
noncomputable scoped instance instInnerProductSpaceSelfAdjointMatrix {ι : Type*} [Fintype ι] :
    InnerProductSpace ℝ (selfAdjoint (Matrix ι ι ℝ)) where
  inner A B := ⟪(A : Matrix ι ι ℝ), (B : Matrix ι ι ℝ)⟫_ℝ
  norm_sq_eq_re_inner A := by
    change ‖(A : Matrix ι ι ℝ)‖ ^ 2 = RCLike.re ⟪(A : Matrix ι ι ℝ), (A : Matrix ι ι ℝ)⟫_ℝ
    exact norm_sq_eq_re_inner (A : Matrix ι ι ℝ)
  conj_inner_symm A B := inner_conj_symm (A : Matrix ι ι ℝ) (B : Matrix ι ι ℝ)
  add_left A B C := inner_add_left (A : Matrix ι ι ℝ) (B : Matrix ι ι ℝ) (C : Matrix ι ι ℝ)
  smul_left A B r := by
    have hcoe : ((r • A : selfAdjoint (Matrix ι ι ℝ)) : Matrix ι ι ℝ) =
        r • (A : Matrix ι ι ℝ) := rfl
    rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
      Matrix.frobenius_inner_eq_trace_conjTranspose_mul, hcoe, Matrix.conjTranspose_smul,
      star_trivial, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, starRingEnd_apply,
      star_trivial]

/-- Loewner ordered `ℝ`-module structure on `selfAdjoint (Matrix ι ι ℝ)`. -/
scoped instance instIsOrderedModuleSelfAdjointMatrix {ι : Type*} :
    IsOrderedModule ℝ (selfAdjoint (Matrix ι ι ℝ)) where
  smul_le_smul_of_nonneg_left c hc A B hAB := by
    change (c • (B : Matrix ι ι ℝ) - c • (A : Matrix ι ι ℝ)).PosSemidef
    rw [← smul_sub]
    exact Matrix.PosSemidef.smul hAB hc
  smul_le_smul_of_nonneg_right A hA c₁ c₂ hc := by
    have hA_psd : (A : Matrix ι ι ℝ).PosSemidef := by
      change ((A : Matrix ι ι ℝ) - 0).PosSemidef at hA
      rwa [sub_zero] at hA
    change (c₂ • (A : Matrix ι ι ℝ) - c₁ • (A : Matrix ι ι ℝ)).PosSemidef
    rw [← sub_smul]
    exact hA_psd.smul (sub_nonneg.mpr hc)

/-- Finite-dimensionality of the real vector space `selfAdjoint (Matrix ι ι ℝ)`. -/
scoped instance instFiniteDimensionalSelfAdjointMatrix {ι : Type*} [Finite ι] :
    FiniteDimensional ℝ (selfAdjoint (Matrix ι ι ℝ)) := by
  cases nonempty_fintype ι
  let e : selfAdjoint (Matrix ι ι ℝ) ≃ₗ[ℝ] selfAdjoint.submodule ℝ (Matrix ι ι ℝ) :=
    { toFun := fun A ↦ ⟨A.1, A.2⟩
      invFun := fun A ↦ ⟨A.1, A.2⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  exact Module.Finite.equiv e.symm

@[simp, grind =]
theorem inner_selfAdjoint_eq_trace {ι : Type*} [Fintype ι]
    (A B : selfAdjoint (Matrix ι ι ℝ)) :
    ⟪A, B⟫_ℝ = ((A : Matrix ι ι ℝ) * (B : Matrix ι ι ℝ)).trace := by
  change ⟪(A : Matrix ι ι ℝ), (B : Matrix ι ι ℝ)⟫_ℝ = _
  rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.isHermitian_iff_isSelfAdjoint.mpr A.2]

/-- Frobenius inner product of real symmetric matrices as `Tr(Aᵀ B)`. -/
theorem inner_selfAdjoint_eq_trace_transpose_mul {ι : Type*} [Fintype ι]
    (A B : selfAdjoint (Matrix ι ι ℝ)) :
    ⟪A, B⟫_ℝ = ((A : Matrix ι ι ℝ)ᵀ * (B : Matrix ι ι ℝ)).trace := by
  have hA : (A : Matrix ι ι ℝ)ᵀ = (A : Matrix ι ι ℝ) := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.isHermitian_iff_isSelfAdjoint.mpr A.2).eq
  rw [inner_selfAdjoint_eq_trace, hA]

/-- Squared Frobenius norm of a real symmetric matrix as `Tr(Aᵀ A)`. -/
theorem norm_sq_selfAdjoint_eq_trace_transpose_mul {ι : Type*} [Fintype ι]
    (A : selfAdjoint (Matrix ι ι ℝ)) :
    ‖A‖ ^ 2 = ((A : Matrix ι ι ℝ)ᵀ * (A : Matrix ι ι ℝ)).trace := by
  rw [← real_inner_self_eq_norm_sq, inner_selfAdjoint_eq_trace_transpose_mul]

/-- Squared Frobenius norm of a real symmetric matrix as `Tr(A ^ 2)`. -/
theorem norm_sq_selfAdjoint_eq_trace_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : selfAdjoint (Matrix ι ι ℝ)) :
    ‖A‖ ^ 2 = ((A : Matrix ι ι ℝ) ^ 2).trace := by
  rw [← real_inner_self_eq_norm_sq, inner_selfAdjoint_eq_trace, sq]

/-- Squared Frobenius norm of a real symmetric matrix as the sum of squares of its eigenvalues. -/
theorem norm_sq_selfAdjoint_eq_sum_sq_eigenvalues {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : selfAdjoint (Matrix ι ι ℝ)) :
    ‖A‖ ^ 2 = ∑ i : ι, ((Matrix.isHermitian_iff_isSelfAdjoint.mpr A.2).eigenvalues i) ^ 2 := by
  rw [norm_sq_selfAdjoint_eq_trace_sq]
  simpa using (Matrix.isHermitian_iff_isSelfAdjoint.mpr A.2).trace_pow_eq_sum_eigenvalues_pow 2

/-- Loewner order on `selfAdjoint (Matrix (Fin N) (Fin N) ℝ)` via positive semidefiniteness of
`B - A`. -/
theorem selfAdjoint_le_iff_posSemidef {N : ℕ}
    {A B : selfAdjoint (Matrix (Fin N) (Fin N) ℝ)} :
    A ≤ B ↔ ((B : Matrix (Fin N) (Fin N) ℝ) - (A : Matrix (Fin N) (Fin N) ℝ)).PosSemidef :=
  Matrix.le_iff

/-- Quadratic-form characterization of the Loewner order via `dotProduct` on `Fin N → ℝ`. -/
theorem selfAdjoint_le_iff_dotProduct_mulVec {N : ℕ}
    {A B : selfAdjoint (Matrix (Fin N) (Fin N) ℝ)} :
    A ≤ B ↔ ∀ x : Fin N → ℝ,
      x ⬝ᵥ ((A : Matrix (Fin N) (Fin N) ℝ) *ᵥ x) ≤
        x ⬝ᵥ ((B : Matrix (Fin N) (Fin N) ℝ) *ᵥ x) := by
  have hH : ((B : Matrix (Fin N) (Fin N) ℝ) - (A : Matrix (Fin N) (Fin N) ℝ)).IsHermitian :=
    (Matrix.isHermitian_iff_isSelfAdjoint.mpr B.2).sub
      (Matrix.isHermitian_iff_isSelfAdjoint.mpr A.2)
  rw [selfAdjoint_le_iff_posSemidef, Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨fun ⟨_, h⟩ x ↦ ?_, fun h ↦ ⟨hH, fun x ↦ ?_⟩⟩
  · have hx := h x
    rwa [star_trivial, Matrix.sub_mulVec, dotProduct_sub, sub_nonneg] at hx
  · rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub, sub_nonneg]
    exact h x

/-- Euclidean inner-product characterization of the Loewner order on `Sym(N, ℝ)`:
`A ≤ B` if and only if `⟪A x, x⟫ ≤ ⟪B x, x⟫` for every `x : EuclideanSpace ℝ (Fin N)`. -/
theorem selfAdjoint_le_iff_inner_toEuclideanLin {N : ℕ}
    {A B : selfAdjoint (Matrix (Fin N) (Fin N) ℝ)} :
    A ≤ B ↔ ∀ x : EuclideanSpace ℝ (Fin N),
      ⟪Matrix.toEuclideanLin (A : Matrix (Fin N) (Fin N) ℝ) x, x⟫_ℝ ≤
        ⟪Matrix.toEuclideanLin (B : Matrix (Fin N) (Fin N) ℝ) x, x⟫_ℝ := by
  have hquad : ∀ (M : Matrix (Fin N) (Fin N) ℝ) (x : EuclideanSpace ℝ (Fin N)),
      ⟪Matrix.toEuclideanLin M x, x⟫_ℝ = x.ofLp ⬝ᵥ (M *ᵥ x.ofLp) := fun M x ↦ by
    rw [real_inner_comm, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
    rfl
  rw [selfAdjoint_le_iff_dotProduct_mulVec]
  exact ⟨fun h x ↦ by rw [hquad, hquad]; exact h x.ofLp,
    fun h v ↦ by simpa only [hquad] using h (WithLp.toLp 2 v)⟩

end OrderedHilbertSpace

/-! ### 2. Matrix trace functions, Klein convexity, Weyl monotonicity, and quartic counterexample -/

section TraceFunctions

/-- Subset of `N × N` real symmetric matrices whose real spectrum is contained in `s ⊆ ℝ`. -/
def spectralSubset (N : ℕ) (s : Set ℝ) : Set (selfAdjoint (Matrix (Fin N) (Fin N) ℝ)) :=
  {A | spectrum ℝ (A : Matrix (Fin N) (Fin N) ℝ) ⊆ s}

theorem spectralSubset_def (N : ℕ) (s : Set ℝ) :
    spectralSubset N s =
      {A : selfAdjoint (Matrix (Fin N) (Fin N) ℝ) |
        spectrum ℝ (A : Matrix (Fin N) (Fin N) ℝ) ⊆ s} := by
  rw [spectralSubset]

@[simp, grind =]
theorem mem_spectralSubset_iff {N : ℕ} {s : Set ℝ}
    {A : selfAdjoint (Matrix (Fin N) (Fin N) ℝ)} :
    A ∈ spectralSubset N s ↔ spectrum ℝ (A : Matrix (Fin N) (Fin N) ℝ) ⊆ s := by
  rw [spectralSubset_def]; rfl

@[simp]
theorem spectralSubset_univ (N : ℕ) : spectralSubset N Set.univ = Set.univ :=
  Set.eq_univ_of_forall fun _ ↦ by rw [mem_spectralSubset_iff]; exact fun _ _ ↦ trivial

/-- Membership in `spectralSubset N s` is equivalent to every eigenvalue lying in `s`. -/
theorem mem_spectralSubset_iff_eigenvalues {N : ℕ} {s : Set ℝ}
    {A : selfAdjoint (Matrix (Fin N) (Fin N) ℝ)} :
    A ∈ spectralSubset N s ↔
      ∀ i : Fin N, (Matrix.isHermitian_iff_isSelfAdjoint.mpr A.2).eigenvalues i ∈ s := by
  let hA := Matrix.isHermitian_iff_isSelfAdjoint.mpr A.2
  rw [mem_spectralSubset_iff, hA.spectrum_real_eq_range_eigenvalues, Set.range_subset_iff]

/-- If `s ⊆ ℝ` is open, then `spectralSubset N s` is open in `Sym(N, ℝ)`. -/
theorem isOpen_spectralSubset {N : ℕ} {s : Set ℝ} (hs : IsOpen s) :
    IsOpen (spectralSubset N s) := by
  let toHerm : selfAdjoint (Matrix (Fin N) (Fin N) ℝ) →
      {M : Matrix (Fin N) (Fin N) ℝ // M.IsHermitian} :=
    fun A ↦ ⟨A.1, Matrix.isHermitian_iff_isSelfAdjoint.mpr A.2⟩
  have hcont : Continuous toHerm := Continuous.subtype_mk continuous_subtype_val _
  have heq : spectralSubset N s =
      ⋂ i : Fin N, (fun A ↦ (toHerm A).2.eigenvalues i) ⁻¹' s := by
    ext A
    rw [mem_spectralSubset_iff_eigenvalues]
    simp [toHerm]
  rw [heq]
  exact isOpen_iInter_of_finite fun i ↦
    hs.preimage ((continuous_apply i).comp (Matrix.continuous_eigenvalues.comp hcont))

private lemma rayleigh_eq_sum_eigenvalues {N : ℕ} (A : selfAdjoint (Matrix (Fin N) (Fin N) ℝ))
    (u : EuclideanSpace ℝ (Fin N)) :
    let hA := Matrix.isHermitian_iff_isSelfAdjoint.mpr A.2
    ⟪Matrix.toEuclideanLin (A : Matrix (Fin N) (Fin N) ℝ) u, u⟫_ℝ =
      ∑ i : Fin N, ‖(hA.eigenvectorBasis.repr u) i‖ ^ 2 * hA.eigenvalues i := by
  intro hA
  conv_lhs => rw [← hA.eigenvectorBasis.sum_repr u]
  rw [real_inner_comm]
  have h := hA.inner_toEuclideanLin_sum_smul_eigenvectorBasis
    (fun i ↦ (hA.eigenvectorBasis.repr u) i)
  rw [h]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [RCLike.ofReal_real_eq_id, id_eq, mul_comm]

private lemma rayleigh_eigenvectorBasis {N : ℕ} (C : selfAdjoint (Matrix (Fin N) (Fin N) ℝ))
    (k : Fin N) :
    let hC := Matrix.isHermitian_iff_isSelfAdjoint.mpr C.2
    ⟪Matrix.toEuclideanLin (C : Matrix (Fin N) (Fin N) ℝ) (hC.eigenvectorBasis k),
        hC.eigenvectorBasis k⟫_ℝ = hC.eigenvalues k := by
  intro hC
  have hu : ‖hC.eigenvectorBasis k‖ = 1 := hC.eigenvectorBasis.orthonormal.1 k
  rw [hC.toEuclideanLin_eigenvectorBasis k, real_inner_smul_left,
    real_inner_self_eq_norm_sq, hu, one_pow, mul_one, RCLike.ofReal_real_eq_id, id_eq]

private lemma rayleigh_linear_comb {N : ℕ} (A B : selfAdjoint (Matrix (Fin N) (Fin N) ℝ))
    (a b : ℝ) (u : EuclideanSpace ℝ (Fin N)) :
    ⟪Matrix.toEuclideanLin ((a • A + b • B : selfAdjoint (Matrix (Fin N) (Fin N) ℝ)) :
        Matrix (Fin N) (Fin N) ℝ) u, u⟫_ℝ =
      a * ⟪Matrix.toEuclideanLin (A : Matrix (Fin N) (Fin N) ℝ) u, u⟫_ℝ +
        b * ⟪Matrix.toEuclideanLin (B : Matrix (Fin N) (Fin N) ℝ) u, u⟫_ℝ := by
  have hcoe : (((a • A + b • B : selfAdjoint (Matrix (Fin N) (Fin N) ℝ)) :
      Matrix (Fin N) (Fin N) ℝ)) =
      a • (A : Matrix (Fin N) (Fin N) ℝ) + b • (B : Matrix (Fin N) (Fin N) ℝ) := rfl
  rw [hcoe, Matrix.toEuclideanLin.map_add, Matrix.toEuclideanLin.map_smul,
    Matrix.toEuclideanLin.map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.smul_apply, inner_add_left, real_inner_smul_left, real_inner_smul_left]

private lemma sum_repr_sq_eq_one {N : ℕ} (b : OrthonormalBasis (Fin N) ℝ (EuclideanSpace ℝ (Fin N)))
    (u : EuclideanSpace ℝ (Fin N)) (hu : ‖u‖ = 1) :
    ∑ i : Fin N, ‖(b.repr u) i‖ ^ 2 = 1 := by
  rw [← EuclideanSpace.norm_sq_eq, LinearIsometryEquiv.norm_map, hu, one_pow]

/-- If `s ⊆ ℝ` is convex, then `spectralSubset N s` is convex in `Sym(N, ℝ)`. -/
theorem convex_spectralSubset {N : ℕ} {s : Set ℝ} (hs : Convex ℝ s) :
    Convex ℝ (spectralSubset N s) := by
  intro A hA_mem B hB_mem a b ha hb hab
  rw [mem_spectralSubset_iff_eigenvalues] at hA_mem hB_mem ⊢
  intro k
  let hA := Matrix.isHermitian_iff_isSelfAdjoint.mpr A.2
  let hB := Matrix.isHermitian_iff_isSelfAdjoint.mpr B.2
  let C := a • A + b • B
  let hC := Matrix.isHermitian_iff_isSelfAdjoint.mpr C.2
  let u := hC.eigenvectorBasis k
  have hu : ‖u‖ = 1 := hC.eigenvectorBasis.orthonormal.1 k
  have heig : hC.eigenvalues k =
      a * ⟪Matrix.toEuclideanLin (A : Matrix (Fin N) (Fin N) ℝ) u, u⟫_ℝ +
        b * ⟪Matrix.toEuclideanLin (B : Matrix (Fin N) (Fin N) ℝ) u, u⟫_ℝ := by
    rw [← rayleigh_eigenvectorBasis C k, rayleigh_linear_comb A B a b u]
  have hAu_mem : ⟪Matrix.toEuclideanLin (A : Matrix (Fin N) (Fin N) ℝ) u, u⟫_ℝ ∈ s := by
    rw [rayleigh_eq_sum_eigenvalues A u]
    exact hs.sum_mem (fun i _ ↦ sq_nonneg _) (sum_repr_sq_eq_one hA.eigenvectorBasis u hu)
      fun i _ ↦ hA_mem i
  have hBu_mem : ⟪Matrix.toEuclideanLin (B : Matrix (Fin N) (Fin N) ℝ) u, u⟫_ℝ ∈ s := by
    rw [rayleigh_eq_sum_eigenvalues B u]
    exact hs.sum_mem (fun i _ ↦ sq_nonneg _) (sum_repr_sq_eq_one hB.eigenvectorBasis u hu)
      fun i _ ↦ hB_mem i
  change hC.eigenvalues k ∈ s
  rw [heig]
  exact hs hAu_mem hBu_mem ha hb hab

/-- The real matrix trace function `Φ_f(A) = Tr(f(A))` on `selfAdjoint (Matrix (Fin N) (Fin N) ℝ)`.
-/
noncomputable def traceFun {N : ℕ} (f : ℝ → ℝ)
    (A : selfAdjoint (Matrix (Fin N) (Fin N) ℝ)) : ℝ :=
  Matrix.traceSpectralFun f A

theorem traceFun_def {N : ℕ} (f : ℝ → ℝ) (A : selfAdjoint (Matrix (Fin N) (Fin N) ℝ)) :
    traceFun f A = Matrix.traceSpectralFun f A := by rw [traceFun]

@[simp, grind =]
theorem traceFun_apply {N : ℕ} (f : ℝ → ℝ) (A : selfAdjoint (Matrix (Fin N) (Fin N) ℝ)) :
    traceFun f A = (cfc f (A : Matrix (Fin N) (Fin N) ℝ)).trace := by
  rw [traceFun_def, Matrix.traceSpectralFun_def]

/-- Spectral sum formula `Tr(f(A)) = ∑ i, f(λ_i(A))`. -/
theorem traceFun_eq_sum_eigenvalues {N : ℕ} (f : ℝ → ℝ)
    (A : selfAdjoint (Matrix (Fin N) (Fin N) ℝ)) :
    traceFun f A =
      ∑ i : Fin N, f ((Matrix.isHermitian_iff_isSelfAdjoint.mpr A.2).eigenvalues i) :=
  Matrix.traceSpectralFun_eq_sum_eigenvalues f A

/-- Local `C¹` Fréchet derivative of `traceFun f` on an open convex spectral interval `s`:
`d(traceFun f)(A)(X) = Tr(f'(A) X)`. -/
theorem hasFDerivAt_traceFun_of_contDiffOn {N : ℕ} {f : ℝ → ℝ} {s : Set ℝ}
    (hs_open : IsOpen s) (hs_conv : Convex ℝ s) (hf : ContDiffOn ℝ 1 f s)
    {A : selfAdjoint (Matrix (Fin N) (Fin N) ℝ)} (hA : A ∈ spectralSubset N s) :
    HasFDerivAt (traceFun f) (Matrix.traceSpectralGradCLM f A) A := by
  rw [funext (traceFun_def f)]
  exact Matrix.hasFDerivAt_traceSpectralFun_of_contDiffOn hs_open hs_conv hf hA

/-- Global `C¹` Fréchet derivative of `traceFun f`: `d(traceFun f)(A)(X) = Tr(f'(A) X)`. -/
theorem hasFDerivAt_traceFun {N : ℕ} {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    (A : selfAdjoint (Matrix (Fin N) (Fin N) ℝ)) :
    HasFDerivAt (traceFun f) (Matrix.traceSpectralGradCLM f A) A := by
  rw [funext (traceFun_def f)]
  exact Matrix.hasFDerivAt_traceSpectralFun hf A

/-- Local `C¹` Gâteaux derivative evaluation:
`_root_.gateauxDeriv ℝ (traceFun f) A X = Tr(f'(A) X)`. -/
theorem gateauxDeriv_traceFun_apply_of_contDiffOn {N : ℕ} {f : ℝ → ℝ} {s : Set ℝ}
    (hs_open : IsOpen s) (hs_conv : Convex ℝ s) (hf : ContDiffOn ℝ 1 f s)
    {A : selfAdjoint (Matrix (Fin N) (Fin N) ℝ)} (hA : A ∈ spectralSubset N s)
    (X : selfAdjoint (Matrix (Fin N) (Fin N) ℝ)) :
    _root_.gateauxDeriv ℝ (traceFun f) A X =
      (cfc (deriv f) (A : Matrix (Fin N) (Fin N) ℝ) * (X : Matrix (Fin N) (Fin N) ℝ)).trace := by
  have hfd : HasFDerivAt (traceFun f) (Matrix.traceSpectralGradCLM f A) A :=
    hasFDerivAt_traceFun_of_contDiffOn hs_open hs_conv hf hA
  calc _root_.gateauxDeriv ℝ (traceFun f) A X
      = Matrix.traceSpectralGradCLM f A X :=
        DFunLike.congr_fun hfd.hasGateauxDerivAt.gateauxDeriv X
    _ = (cfc (deriv f) (A : Matrix (Fin N) (Fin N) ℝ) *
          (X : Matrix (Fin N) (Fin N) ℝ)).trace :=
        Matrix.traceSpectralGradCLM_apply f A X

/-- Global `C¹` Gâteaux derivative evaluation:
`_root_.gateauxDeriv ℝ (traceFun f) A X = Tr(f'(A) X)`. -/
theorem gateauxDeriv_traceFun_apply {N : ℕ} {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    (A X : selfAdjoint (Matrix (Fin N) (Fin N) ℝ)) :
    _root_.gateauxDeriv ℝ (traceFun f) A X =
      (cfc (deriv f) (A : Matrix (Fin N) (Fin N) ℝ) * (X : Matrix (Fin N) (Fin N) ℝ)).trace := by
  have hfd : HasFDerivAt (traceFun f) (Matrix.traceSpectralGradCLM f A) A :=
    hasFDerivAt_traceFun hf A
  calc _root_.gateauxDeriv ℝ (traceFun f) A X
      = Matrix.traceSpectralGradCLM f A X :=
        DFunLike.congr_fun hfd.hasGateauxDerivAt.gateauxDeriv X
    _ = (cfc (deriv f) (A : Matrix (Fin N) (Fin N) ℝ) *
          (X : Matrix (Fin N) (Fin N) ℝ)).trace :=
        Matrix.traceSpectralGradCLM_apply f A X

/-- `traceFun f` is Gâteaux differentiable on `spectralSubset N s` when `f` is `C¹` on open convex
`s`. -/
theorem gateauxDifferentiableOn_traceFun_of_contDiffOn {N : ℕ} {f : ℝ → ℝ} {s : Set ℝ}
    (hs_open : IsOpen s) (hs_conv : Convex ℝ s) (hf : ContDiffOn ℝ 1 f s) :
    GateauxDifferentiableOn (traceFun (N := N) f) (spectralSubset N s) :=
  gateauxDifferentiableOn_def _ _ |>.mpr fun _ hA ↦
    (hasFDerivAt_traceFun_of_contDiffOn hs_open hs_conv
      hf hA).hasGateauxDerivAt.gateauxDifferentiableAt

/-- Klein's convexity theorem on spectral subsets: if `f : ℝ → ℝ` is convex on a convex set `s`,
then `traceFun f` is convex on `spectralSubset N s`. -/
theorem convexOn_traceFun_spectralSubset {N : ℕ} {s : Set ℝ} {f : ℝ → ℝ}
    (hf : ConvexOn ℝ s f) : ConvexOn ℝ (spectralSubset N s) (traceFun (N := N) f) := by
  refine ⟨convex_spectralSubset hf.1, fun A hA_mem B hB_mem a b ha hb hab ↦ ?_⟩
  let hA := Matrix.isHermitian_iff_isSelfAdjoint.mpr A.2
  let hB := Matrix.isHermitian_iff_isSelfAdjoint.mpr B.2
  let C := a • A + b • B
  let hC := Matrix.isHermitian_iff_isSelfAdjoint.mpr C.2
  rw [mem_spectralSubset_iff_eigenvalues] at hA_mem hB_mem
  rw [traceFun_eq_sum_eigenvalues f C, traceFun_eq_sum_eigenvalues f A,
    traceFun_eq_sum_eigenvalues f B]
  let p : Fin N → Fin N → ℝ := fun k i ↦ ‖(hA.eigenvectorBasis.repr (hC.eigenvectorBasis k)) i‖ ^ 2
  let q : Fin N → Fin N → ℝ := fun k j ↦ ‖(hB.eigenvectorBasis.repr (hC.eigenvectorBasis k)) j‖ ^ 2
  have hp_row : ∀ k, ∑ i, p k i = 1 := fun k ↦
    sum_repr_sq_eq_one hA.eigenvectorBasis _ (hC.eigenvectorBasis.orthonormal.1 k)
  have hq_row : ∀ k, ∑ j, q k j = 1 := fun k ↦
    sum_repr_sq_eq_one hB.eigenvectorBasis _ (hC.eigenvectorBasis.orthonormal.1 k)
  have hp_col : ∀ i, ∑ k, p k i = 1 := fun i ↦ by
    have hsymm : ∀ k, p k i =
        ‖(hC.eigenvectorBasis.repr (hA.eigenvectorBasis i)) k‖ ^ 2 := fun k ↦ by
      simp only [p, OrthonormalBasis.repr_apply_apply, real_inner_comm]
    simp_rw [hsymm]
    exact sum_repr_sq_eq_one hC.eigenvectorBasis _ (hA.eigenvectorBasis.orthonormal.1 i)
  have hq_col : ∀ j, ∑ k, q k j = 1 := fun j ↦ by
    have hsymm : ∀ k, q k j =
        ‖(hC.eigenvectorBasis.repr (hB.eigenvectorBasis j)) k‖ ^ 2 := fun k ↦ by
      simp only [q, OrthonormalBasis.repr_apply_apply, real_inner_comm]
    simp_rw [hsymm]
    exact sum_repr_sq_eq_one hC.eigenvectorBasis _ (hB.eigenvectorBasis.orthonormal.1 j)
  have hterm : ∀ k : Fin N,
      f (hC.eigenvalues k) ≤
        a * (∑ i, p k i * f (hA.eigenvalues i)) + b * (∑ j, q k j * f (hB.eigenvalues j)) := by
    intro k
    let u := hC.eigenvectorBasis k
    have heig : hC.eigenvalues k =
        a * (∑ i, p k i * hA.eigenvalues i) + b * (∑ j, q k j * hB.eigenvalues j) := by
      rw [← rayleigh_eigenvectorBasis C k, rayleigh_linear_comb A B a b u,
        rayleigh_eq_sum_eigenvalues A u, rayleigh_eq_sum_eigenvalues B u]
    have hA_comb_mem : ∑ i, p k i * hA.eigenvalues i ∈ s :=
      hf.1.sum_mem (fun _ _ ↦ sq_nonneg _) (hp_row k) fun i _ ↦ hA_mem i
    have hB_comb_mem : ∑ j, q k j * hB.eigenvalues j ∈ s :=
      hf.1.sum_mem (fun _ _ ↦ sq_nonneg _) (hq_row k) fun j _ ↦ hB_mem j
    have h1 := hf.2 hA_comb_mem hB_comb_mem ha hb hab
    simp only [smul_eq_mul] at h1
    have hA_jensen : f (∑ i, p k i * hA.eigenvalues i) ≤ ∑ i, p k i * f (hA.eigenvalues i) := by
      simpa only [smul_eq_mul] using
        hf.map_sum_le (fun _ _ ↦ sq_nonneg _) (hp_row k) fun i _ ↦ hA_mem i
    have hB_jensen : f (∑ j, q k j * hB.eigenvalues j) ≤ ∑ j, q k j * f (hB.eigenvalues j) := by
      simpa only [smul_eq_mul] using
        hf.map_sum_le (fun _ _ ↦ sq_nonneg _) (hq_row k) fun j _ ↦ hB_mem j
    rw [heig]
    exact h1.trans (add_le_add (mul_le_mul_of_nonneg_left hA_jensen ha)
      (mul_le_mul_of_nonneg_left hB_jensen hb))
  calc ∑ k, f (hC.eigenvalues k)
      ≤ ∑ k, (a * ∑ i, p k i * f (hA.eigenvalues i) + b * ∑ j, q k j * f (hB.eigenvalues j)) :=
        Finset.sum_le_sum fun k _ ↦ hterm k
    _ = a * ∑ i, (∑ k, p k i) * f (hA.eigenvalues i) +
          b * ∑ j, (∑ k, q k j) * f (hB.eigenvalues j) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        congr 2
        · simp_rw [Finset.sum_mul]; exact Finset.sum_comm
        · simp_rw [Finset.sum_mul]; exact Finset.sum_comm
    _ = a • ∑ i, f (hA.eigenvalues i) + b • ∑ j, f (hB.eigenvalues j) := by
        simp_rw [hp_col, hq_col, one_mul, smul_eq_mul]

/-- Global Klein convexity: if `f : ℝ → ℝ` is convex on `ℝ`, then `traceFun f` is convex on
`Sym(N, ℝ)`. -/
theorem convexOn_traceFun {N : ℕ} {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f) :
    ConvexOn ℝ Set.univ (traceFun (N := N) f) := by
  simpa only [spectralSubset_univ] using convexOn_traceFun_spectralSubset (N := N) hf

/-- `α`-strong convexity of `traceFun f` on `spectralSubset N s` in the Frobenius norm whenever
`f` is `α`-strongly convex on `s`. -/
theorem strongConvexOn_traceFun_spectralSubset {N : ℕ} {s : Set ℝ} {α : ℝ} {f : ℝ → ℝ}
    (hf : StrongConvexOn s α f) : StrongConvexOn (spectralSubset N s) α (traceFun (N := N) f) := by
  rw [strongConvexOn_iff_convex] at hf ⊢
  refine (convexOn_traceFun_spectralSubset (N := N) hf).congr fun A _ ↦ ?_
  rw [traceFun_eq_sum_eigenvalues, traceFun_eq_sum_eigenvalues,
    norm_sq_selfAdjoint_eq_sum_sq_eigenvalues, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs]

/-- Global `α`-strong convexity of `traceFun f` on `Sym(N, ℝ)` in the Frobenius norm whenever `f`
is `α`-strongly convex on `ℝ`. -/
theorem strongConvexOn_traceFun {N : ℕ} {α : ℝ} {f : ℝ → ℝ}
    (hf : StrongConvexOn Set.univ α f) : StrongConvexOn Set.univ α (traceFun (N := N) f) := by
  simpa only [spectralSubset_univ] using strongConvexOn_traceFun_spectralSubset (N := N) hf

/-- Weyl's monotonicity principle on spectral subsets: if `f` is monotone on `s`, then `traceFun f`
is Loewner-monotone on `spectralSubset N s`. -/
theorem monotoneOn_traceFun_spectralSubset {N : ℕ} {s : Set ℝ} {f : ℝ → ℝ}
    (hf : MonotoneOn f s) : MonotoneOn (traceFun (N := N) f) (spectralSubset N s) := by
  intro A hA_mem B hB_mem hAB
  let hA := Matrix.isHermitian_iff_isSelfAdjoint.mpr A.2
  let hB := Matrix.isHermitian_iff_isSelfAdjoint.mpr B.2
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin N)))
  have hfinrank : Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) = Fintype.card (Fin N) :=
    finrank_euclideanSpace
  have hquad : ∀ x : EuclideanSpace ℝ (Fin N),
      RCLike.re ⟪Matrix.toEuclideanLin (A : Matrix (Fin N) (Fin N) ℝ) x, x⟫_ℝ ≤
        RCLike.re ⟪Matrix.toEuclideanLin (B : Matrix (Fin N) (Fin N) ℝ) x, x⟫_ℝ :=
    selfAdjoint_le_iff_inner_toEuclideanLin.mp hAB
  have heig_le : ∀ k : Fin (Fintype.card (Fin N)), hA.eigenvalues₀ k ≤ hB.eigenvalues₀ k :=
    LinearMap.IsSymmetric.eigenvalue_mono
      (Matrix.isSymmetric_toEuclideanLin_iff.mpr hA)
      (Matrix.isSymmetric_toEuclideanLin_iff.mpr hB)
      hfinrank hquad
  rw [traceFun_eq_sum_eigenvalues, traceFun_eq_sum_eigenvalues,
    ← Equiv.sum_comp e (fun i ↦ f (hA.eigenvalues i)),
    ← Equiv.sum_comp e (fun i ↦ f (hB.eigenvalues i))]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have hkA_eq : hA.eigenvalues (e k) = hA.eigenvalues₀ k := hA.eigenvalues_apply_equivOfCardEq k
  have hkB_eq : hB.eigenvalues (e k) = hB.eigenvalues₀ k := hB.eigenvalues_apply_equivOfCardEq k
  rw [hkA_eq, hkB_eq]
  have hkA : hA.eigenvalues₀ k ∈ s := hkA_eq ▸ (mem_spectralSubset_iff_eigenvalues.mp hA_mem) (e k)
  have hkB : hB.eigenvalues₀ k ∈ s := hkB_eq ▸ (mem_spectralSubset_iff_eigenvalues.mp hB_mem) (e k)
  exact hf hkA hkB (heig_le k)

/-- Global Weyl monotonicity principle: if `f : ℝ → ℝ` is monotone, then `traceFun f` is monotone
with respect to the Loewner order on `Sym(N, ℝ)`. -/
theorem monotone_traceFun {N : ℕ} {f : ℝ → ℝ} (hf : Monotone f) :
    Monotone (traceFun (N := N) f) := fun _ _ hAB ↦
  monotoneOn_traceFun_spectralSubset (s := Set.univ) (hf.monotoneOn Set.univ)
    (fun _ _ ↦ trivial) (fun _ _ ↦ trivial) hAB

/-- Matrix monotonicity of `g : ℝ → ℝ` at fixed matrix order `N` on `s ⊆ ℝ`: for all symmetric
`A ≤ B` with spectra in `s`, `cfc g A ≤ cfc g B` in the Loewner order. -/
def IsMatrixMonotoneOn (N : ℕ) (s : Set ℝ) (g : ℝ → ℝ) : Prop :=
  ∀ ⦃A : selfAdjoint (Matrix (Fin N) (Fin N) ℝ)⦄, A ∈ spectralSubset N s →
    ∀ ⦃B : selfAdjoint (Matrix (Fin N) (Fin N) ℝ)⦄, B ∈ spectralSubset N s →
      A ≤ B → cfc g (A : Matrix (Fin N) (Fin N) ℝ) ≤ cfc g (B : Matrix (Fin N) (Fin N) ℝ)

theorem isMatrixMonotoneOn_def (N : ℕ) (s : Set ℝ) (g : ℝ → ℝ) :
    IsMatrixMonotoneOn N s g ↔
      ∀ ⦃A : selfAdjoint (Matrix (Fin N) (Fin N) ℝ)⦄, A ∈ spectralSubset N s →
        ∀ ⦃B : selfAdjoint (Matrix (Fin N) (Fin N) ℝ)⦄, B ∈ spectralSubset N s →
          A ≤ B → cfc g (A : Matrix (Fin N) (Fin N) ℝ) ≤ cfc g (B : Matrix (Fin N) (Fin N) ℝ) := by
  rw [IsMatrixMonotoneOn]

@[simp, grind =]
theorem isMatrixMonotoneOn_iff {N : ℕ} {s : Set ℝ} {g : ℝ → ℝ} :
    IsMatrixMonotoneOn N s g ↔
      ∀ ⦃A : selfAdjoint (Matrix (Fin N) (Fin N) ℝ)⦄, A ∈ spectralSubset N s →
        ∀ ⦃B : selfAdjoint (Matrix (Fin N) (Fin N) ℝ)⦄, B ∈ spectralSubset N s →
          A ≤ B → cfc g (A : Matrix (Fin N) (Fin N) ℝ) ≤ cfc g (B : Matrix (Fin N) (Fin N) ℝ) :=
  isMatrixMonotoneOn_def N s g

/-- Dimension-free operator monotonicity of `g : ℝ → ℝ` on `s ⊆ ℝ`: `g` is `N × N` matrix-monotone
on `s` for every `N : ℕ`. -/
def IsOperatorMonotoneOn (s : Set ℝ) (g : ℝ → ℝ) : Prop :=
  ∀ N : ℕ, IsMatrixMonotoneOn N s g

theorem isOperatorMonotoneOn_def (s : Set ℝ) (g : ℝ → ℝ) :
    IsOperatorMonotoneOn s g ↔ ∀ N : ℕ, IsMatrixMonotoneOn N s g := by rw [IsOperatorMonotoneOn]

@[simp, grind =]
theorem isOperatorMonotoneOn_iff {s : Set ℝ} {g : ℝ → ℝ} :
    IsOperatorMonotoneOn s g ↔ ∀ N : ℕ, IsMatrixMonotoneOn N s g :=
  isOperatorMonotoneOn_def s g

/-- Fejér's self-duality characterization of the positive semidefinite cone on `Sym(N, ℝ)`:
a real symmetric matrix `M` is positive semidefinite if and only if `0 ≤ Tr(M X)` for all positive
semidefinite `X`. -/
theorem posSemidef_iff_forall_posSemidef_trace_mul_nonneg {N : ℕ}
    {M : Matrix (Fin N) (Fin N) ℝ} (hM : M.IsHermitian) :
    M.PosSemidef ↔ ∀ X : selfAdjoint (Matrix (Fin N) (Fin N) ℝ),
      0 ≤ X → 0 ≤ (M * (X : Matrix (Fin N) (Fin N) ℝ)).trace := by
  refine ⟨fun hM_psd X hX ↦ ?_, fun h ↦ ?_⟩
  · let Xm : Matrix (Fin N) (Fin N) ℝ := X.1
    have hX_psd : Xm.PosSemidef := by
      change (Xm - 0).PosSemidef at hX
      rwa [sub_zero] at hX
    change 0 ≤ (M * Xm).trace
    rw [← hX_psd.trace_sqrt_mul_mul_sqrt M]
    let S : Matrix (Fin N) (Fin N) ℝ := CFC.sqrt Xm
    have hS_herm : Sᴴ = S :=
      (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg Xm)).isHermitian.eq
    have hsand : (S * M * S).PosSemidef := by
      have hconj := hM_psd.mul_mul_conjTranspose_same S
      rwa [hS_herm] at hconj
    exact Finset.sum_nonneg fun i _ ↦ hsand.diag_nonneg
  · rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hM, fun v ↦ ?_⟩
    let P : Matrix (Fin N) (Fin N) ℝ := Matrix.vecMulVec v v
    have hP_sa : IsSelfAdjoint P := by
      rw [← Matrix.isHermitian_iff_isSelfAdjoint]
      ext i j; simp [P, Matrix.vecMulVec_apply, mul_comm]
    have hP_psd : (0 : selfAdjoint (Matrix (Fin N) (Fin N) ℝ)) ≤ ⟨P, hP_sa⟩ := by
      change (P - 0).PosSemidef
      rw [sub_zero, Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨Matrix.isHermitian_iff_isSelfAdjoint.mpr hP_sa, fun w ↦ ?_⟩
      have hquad : star w ⬝ᵥ (P *ᵥ w) = (w ⬝ᵥ v) ^ 2 := by
        simp only [P, star_trivial, dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, sq,
          Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hquad]
      exact sq_nonneg _
    have htr : (M * P).trace = star v ⬝ᵥ (M *ᵥ v) := by
      simp only [P, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
        star_trivial, dotProduct, Matrix.mulVec, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      have hM_symm : M j i = M i j := by
        have h := congr_fun (congr_fun hM.eq i) j
        simpa [Matrix.conjTranspose_apply] using h
      rw [hM_symm]
      ring
    rw [← htr]
    exact h ⟨P, hP_sa⟩ hP_psd

/-- For a `C¹` function `f` on an open convex set `s ⊆ ℝ`, `traceFun f` has an isotone differential
on `spectralSubset N s` if and only if `deriv f` is `N × N` matrix-monotone on `s`. -/
theorem isIsotoneDerivOn_traceFun_iff_isMatrixMonotoneOn_deriv {N : ℕ} {s : Set ℝ} {f : ℝ → ℝ}
    (hs_open : IsOpen s) (hs_conv : Convex ℝ s) (hf : ContDiffOn ℝ 1 f s) :
    IsIsotoneDerivOn (traceFun (N := N) f) (spectralSubset N s) ↔
      IsMatrixMonotoneOn N s (deriv f) := by
  rw [isIsotoneDerivOn_def, isMatrixMonotoneOn_def]
  refine ⟨fun hiso A hA B hB hAB ↦ ?_, fun hmono A hA B hB hAB ↦ ?_⟩
  · rw [Matrix.le_iff]
    have hM_herm : (cfc (deriv f) (B : Matrix (Fin N) (Fin N) ℝ) -
        cfc (deriv f) (A : Matrix (Fin N) (Fin N) ℝ)).IsHermitian :=
      (Matrix.isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate _ _)).sub
        (Matrix.isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate _ _))
    refine (posSemidef_iff_forall_posSemidef_trace_mul_nonneg hM_herm).mpr fun X hX ↦ ?_
    have hle := operatorConeLe_def _ _ |>.mp (hiso hA hB hAB) hX
    rw [gateauxDeriv_traceFun_apply_of_contDiffOn hs_open hs_conv hf hA X,
      gateauxDeriv_traceFun_apply_of_contDiffOn hs_open hs_conv hf hB X] at hle
    rw [sub_mul, Matrix.trace_sub]
    linarith
  · refine (operatorConeLe_def _ _).mpr fun X hX ↦ ?_
    rw [gateauxDeriv_traceFun_apply_of_contDiffOn hs_open hs_conv hf hA X,
      gateauxDeriv_traceFun_apply_of_contDiffOn hs_open hs_conv hf hB X]
    have hpsd : (cfc (deriv f) (B : Matrix (Fin N) (Fin N) ℝ) -
        cfc (deriv f) (A : Matrix (Fin N) (Fin N) ℝ)).PosSemidef :=
      Matrix.le_iff.mp (hmono hA hB hAB)
    have hnn := (posSemidef_iff_forall_posSemidef_trace_mul_nonneg hpsd.isHermitian).mp hpsd X hX
    rw [sub_mul, Matrix.trace_sub] at hnn
    linarith

/-- Explicit `2 × 2` counterexample: `f(t) = (1 / 4) * t ^ 4` is smooth and convex on `ℝ`, yet
`traceFun f` on `Sym(2, ℝ)` does not have an isotone differential. -/
theorem not_isIsotoneDerivOn_traceFun_quartic :
    ContDiff ℝ ∞ (fun t : ℝ ↦ (1 / 4 : ℝ) * t ^ 4) ∧
      ConvexOn ℝ Set.univ (fun t : ℝ ↦ (1 / 4 : ℝ) * t ^ 4) ∧
      ¬ IsIsotoneDerivOn (traceFun (N := 2) (fun t : ℝ ↦ (1 / 4 : ℝ) * t ^ 4)) Set.univ := by
  let f : ℝ → ℝ := fun t ↦ (1 / 4 : ℝ) * t ^ 4
  have hf_cd : ContDiff ℝ ∞ f := contDiff_const.mul (contDiff_id.pow 4)
  have hf_deriv : deriv f = fun t : ℝ ↦ t ^ 3 := by
    ext t
    have hd : HasDerivAt f ((1 / 4 : ℝ) * (4 * t ^ (4 - 1))) t :=
      (hasDerivAt_pow 4 t).const_mul (1 / 4 : ℝ)
    rw [hd.deriv]; ring
  have hf_mono_deriv : Monotone (deriv f) := by
    rw [hf_deriv]
    exact (Odd.strictMono_pow (by decide : Odd 3)).monotone
  have hf_conv : ConvexOn ℝ Set.univ f :=
    hf_mono_deriv.convexOn_univ_of_deriv (hf_cd.differentiable (by simp))
  refine ⟨hf_cd, hf_conv, fun hiso ↦ ?_⟩
  let Amat : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![1, 1]]
  let Bmat : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 1], ![1, 1]]
  let Xmat : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, -3], ![-3, 9]]
  have hA_sa : IsSelfAdjoint Amat := by
    rw [← Matrix.isHermitian_iff_isSelfAdjoint]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Amat]
  have hB_sa : IsSelfAdjoint Bmat := by
    rw [← Matrix.isHermitian_iff_isSelfAdjoint]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Bmat]
  have hX_sa : IsSelfAdjoint Xmat := by
    rw [← Matrix.isHermitian_iff_isSelfAdjoint]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Xmat]
  let A : selfAdjoint (Matrix (Fin 2) (Fin 2) ℝ) := ⟨Amat, hA_sa⟩
  let B : selfAdjoint (Matrix (Fin 2) (Fin 2) ℝ) := ⟨Bmat, hB_sa⟩
  let X : selfAdjoint (Matrix (Fin 2) (Fin 2) ℝ) := ⟨Xmat, hX_sa⟩
  have hAB : A ≤ B := by
    rw [selfAdjoint_le_iff_dotProduct_mulVec]
    intro v
    simp only [A, B, Amat, Bmat, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    nlinarith [sq_nonneg (v 0)]
  have hX0 : 0 ≤ X := by
    change (Xmat - 0).PosSemidef
    rw [sub_zero, Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨Matrix.isHermitian_iff_isSelfAdjoint.mpr hX_sa, fun v ↦ ?_⟩
    simp only [Xmat, star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    have hsq : 0 ≤ (v 0 - 3 * v 1) ^ 2 := sq_nonneg _
    nlinarith
  have hle := operatorConeLe_def _ _ |>.mp
    (isIsotoneDerivOn_def _ _ |>.mp hiso (Set.mem_univ A) (Set.mem_univ B) hAB) hX0
  have hf_c1 : ContDiff ℝ 1 f := hf_cd.of_le (by simp)
  rw [gateauxDeriv_traceFun_apply hf_c1 A X, gateauxDeriv_traceFun_apply hf_c1 B X, hf_deriv,
    cfc_pow_id (R := ℝ) Amat 3 hA_sa, cfc_pow_id (R := ℝ) Bmat 3 hB_sa] at hle
  change (Amat ^ 3 * Xmat).trace ≤ (Bmat ^ 3 * Xmat).trace at hle
  have htrA : (Amat ^ 3 * Xmat).trace = 16 := by
    simp [Amat, Xmat, pow_three, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two]
    norm_num
  have htrB : (Bmat ^ 3 * Xmat).trace = 10 := by
    simp [Bmat, Xmat, pow_three, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two]
    norm_num
  linarith

end TraceFunctions

end Papers.arxiv_2104_11605
