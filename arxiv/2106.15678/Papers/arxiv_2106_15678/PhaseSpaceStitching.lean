module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sai Pushpak Nandanoori, Subhrajit Sinha,
   Enoch Yeung, "Data-Driven Operator Theoretic Methods for Phase Space Learning and Analysis",
   arXiv:2106.15678v1, https://arxiv.org/abs/2106.15678v1. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.Diagonalizable
public import Mathlib.GroupTheory.GroupAction.DomAct.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Papers.arxiv_2106_15678.Defs

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Papers.arxiv_2106_15678.PhaseSpaceDiscovery
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.LinearAlgebra.Matrix.Block

/-!
# Phase Space Stitching and Global Koopman Operators for Equivariant Dynamical Systems

This module formalizes Subsections 4.3 (*Coupling Distinct Phase Representations Assuming
Approximate Koopman Operators*) and 4.4 (*Global Koopman Operator for Equivariant Dynamical
Systems*) of Sai Pushpak Nandanoori, Subhrajit Sinha, and Enoch Yeung, *Data-Driven Operator
Theoretic Methods for Phase Space Learning and Analysis* (`arXiv:2106.15678v1`), under standard
Lean axioms.

## Main declarations

- `Papers.arxiv_2106_15678.isKoopmanInvariantOn_stitched`,
  `Papers.arxiv_2106_15678.koopmanPredErrorENNReal_stitched`,
  `Papers.arxiv_2106_15678.koopmanPredError_stitched_le`,
  `Papers.arxiv_2106_15678.blockDiagonal'_comp_equiv`
- `Papers.arxiv_2106_15678.charpoly_blockDiagonal'`,
  `Papers.arxiv_2106_15678.rootMultiplicity_charpoly_blockDiagonal'`,
  `Papers.arxiv_2106_15678.eigenspace_blockDiagonal'_linearEquiv`,
  `Papers.arxiv_2106_15678.finrank_eigenspace_blockDiagonal'`
- `Papers.arxiv_2106_15678.isKoopmanInvariantOn_inv_mul_conj_of_equivariant`,
  `Papers.arxiv_2106_15678.eq_inv_mul_conj_of_equivariant`,
  `Papers.arxiv_2106_15678.eq_mul_inv_conj_of_equivariant_involution`,
  `Papers.arxiv_2106_15678.edmdSnapshotOperator_equivariant_conj`,
  `Papers.arxiv_2106_15678.equivariantStitchedKoopman`,
  `Papers.arxiv_2106_15678.isKoopmanInvariantOn_equivariantStitchedKoopman`
- `Papers.arxiv_2106_15678.theorem10_counterexample_nonEquivariant_dictionary`,
  `Papers.arxiv_2106_15678.theorem10_counterexample_conjugation_order`,
  `Papers.arxiv_2106_15678.equivariantStitchedKoopman_three_orbit_witness`

## Source correspondence

- `Sections/global_phase_space.tex:230-275` (`\label{eq:stitched_Koopman}`,
  `\label{eq:stitched_observables}`, Remark 9): `Matrix.blockDiagonal'`,
  `Matrix.blockDiagonal'_pow`, `Matrix.isDiagonalizable_blockDiagonal'_iff`,
  `stitchedObservable_apply_of_mem_of_pairwise_disjoint`,
  `isKoopmanInvariantOn_stitched`, `koopmanPredErrorENNReal_stitched`,
  `koopmanPredError_stitched_le`, `koopmanPredError_stitched_eq_zero`,
  `koopmanPredErrorENNReal_stitched_eq_zero`, `blockDiagonal'_comp_equiv`,
  `stitchedObservable_comp_equiv`, `charpoly_blockDiagonal'`,
  `rootMultiplicity_charpoly_blockDiagonal'`,
  `eigenspace_blockDiagonal'_linearEquiv`,
  `finrank_eigenspace_blockDiagonal'`.
- `Sections/global_phase_space.tex:301-365` (Definition 10, Theorem 11 `\label{K_i_K_j_theorem}`,
  Algorithm 1 `\label{alg}`): `MulAction.IsEquivariant`, `equivariant_iterate`,
  `isPositivelyInvariant_smul_of_equivariant`, `eq_of_isKoopmanInvariantOn_of_span_eq_top`,
  `isKoopmanInvariantOn_inv_mul_conj_of_equivariant`, `eq_inv_mul_conj_of_equivariant`,
  `eq_mul_inv_conj_symm_of_equivariant`, `eq_mul_inv_conj_of_equivariant_involution`,
  `edmdSnapshotOperator_equivariant_conj`, `edmdSnapshotOperator_equivariant_conj_real`,
  `equivariantStitchedKoopman`, `isKoopmanInvariantOn_equivariantStitchedKoopman`,
  `koopmanPredError_equivariantStitchedKoopman_eq_zero`,
  `equivariantStitchedKoopman_three_orbit_witness`.

## Formalization Notes

- `Sections/global_phase_space.tex:310-314` (Theorem 11, `\label{K_i_K_j_theorem}`):
  relating `K_p` on `M_p` and `K_q` on `M_q` (`g · M_p ⊆ M_q`) via `Γ(g) = γ` requires
  `Γ`-equivariance of the dictionary `Ψ(g · x) = γ Ψ(x)` (and observable spanning for matrix
  uniqueness, or unitary EDMD data transformation) and yields `K_p = γ⁻¹ K_q γ` (`K_q = γ K_p γ⁻¹`),
  which coincides with `γ K_q γ⁻¹` when `γ² = I` as in Section 6. See
  `theorem10_counterexample_nonEquivariant_dictionary`,
  `theorem10_counterexample_conjugation_order`, and `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2106_15678

open Function Matrix Set
open scoped InnerProductSpace Matrix Polynomial

/-! ### 1. Phase Space Stitching (`Sections/global_phase_space.tex`, Subsection 4.3) -/

section PhaseSpaceStitching

/-- Block localization of `stitchedObservable M Ψ x` at `x ∈ M i₀` for pairwise disjoint `M`. -/
theorem stitchedObservable_apply_of_mem_of_pairwise_disjoint {X 𝕜 ι : Type*} {n : ι → Type*}
    [Zero 𝕜] {M : ι → Set X} (Ψ : ∀ i : ι, X → n i → 𝕜) (hdisj : Pairwise (Disjoint on M))
    {i₀ : ι} {x : X} (hx : x ∈ M i₀) :
    (∀ j : n i₀, stitchedObservable M Ψ x ⟨i₀, j⟩ = Ψ i₀ x j) ∧
      ∀ ⦃i : ι⦄, i ≠ i₀ → ∀ j : n i, stitchedObservable M Ψ x ⟨i, j⟩ = 0 :=
  ⟨fun _ ↦ by rw [stitchedObservable_apply, Set.indicator_of_mem hx], fun _ hne _ ↦ by
    rw [stitchedObservable_apply, Set.indicator_of_notMem (Set.disjoint_right.mp (hdisj hne) hx)]⟩

private lemma blockDiagonal'_mulVec_apply {𝕜 ι : Type*} {n : ι → Type*} [Semiring 𝕜]
    [DecidableEq ι] [Fintype ι] [∀ i, Fintype (n i)] (K : ∀ i : ι, Matrix (n i) (n i) 𝕜)
    (v : (Σ i, n i) → 𝕜) (i : ι) (j : n i) :
    (Matrix.blockDiagonal' K *ᵥ v) ⟨i, j⟩ = (K i *ᵥ fun j' ↦ v ⟨i, j'⟩) j := by
  simp only [mulVec, dotProduct, Fintype.sum_sigma]
  rw [Finset.sum_eq_single i]
  · exact Finset.sum_congr rfl fun j' _ ↦ by rw [Matrix.blockDiagonal'_apply_eq]
  · exact fun i' _ hi' ↦ Finset.sum_eq_zero fun j' _ ↦ by
      rw [Matrix.blockDiagonal'_apply_ne K j j' hi'.symm, zero_mul]
  · exact fun hi ↦ absurd (Finset.mem_univ i) hi

/-- Phase space stitching of exact local Koopman operators across pairwise disjoint subsets. -/
theorem isKoopmanInvariantOn_stitched {X 𝕜 ι : Type*} {n : ι → Type*} [Semiring 𝕜]
    [DecidableEq ι] [Fintype ι] [∀ i, Fintype (n i)] {T : X → X} {M : ι → Set X}
    {Ψ : ∀ i : ι, X → n i → 𝕜} {K : ∀ i : ι, Matrix (n i) (n i) 𝕜}
    (hdisj : Pairwise (Disjoint on M)) (hloc : ∀ i : ι, IsKoopmanInvariantOn T (M i) (Ψ i) (K i)) :
    IsKoopmanInvariantOn T (⋃ i : ι, M i) (stitchedObservable M Ψ) (Matrix.blockDiagonal' K) := by
  refine isKoopmanInvariantOn_iff.mpr
    ⟨IsPositivelyInvariant.iUnion fun i ↦ (isKoopmanInvariantOn_iff.mp (hloc i)).1, fun x hx ↦ ?_⟩
  obtain ⟨i₀, hx₀⟩ := Set.mem_iUnion.mp hx
  obtain ⟨hinv₀, hmap₀⟩ := isKoopmanInvariantOn_iff.mp (hloc i₀)
  obtain ⟨hmem_x, hzero_x⟩ := stitchedObservable_apply_of_mem_of_pairwise_disjoint Ψ hdisj hx₀
  obtain ⟨hmem_Tx, hzero_Tx⟩ :=
    stitchedObservable_apply_of_mem_of_pairwise_disjoint Ψ hdisj (hinv₀.apply_mem hx₀)
  funext ⟨i, j⟩; rw [blockDiagonal'_mulVec_apply]
  by_cases hi : i = i₀
  · subst hi; rw [hmem_Tx j, show (fun j' ↦ stitchedObservable M Ψ x ⟨i, j'⟩) = Ψ i x from
      funext hmem_x, hmap₀ x hx₀]
  · rw [hzero_Tx hi j, show (fun j' ↦ stitchedObservable M Ψ x ⟨i, j'⟩) = 0 from
      funext (hzero_x hi), mulVec_zero, Pi.zero_apply]

section ApproximateStitchingError
variable {X 𝕜 ι : Type*} {n : ι → Type*} [RCLike 𝕜] [DecidableEq ι] [Fintype ι]
  [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)] {T : X → X} {M : ι → Set X}
  {Ψ : ∀ i : ι, X → n i → 𝕜} {K : ∀ i : ι, Matrix (n i) (n i) 𝕜}
private lemma stitched_pred_residual_nnnorm (hdisj : Pairwise (Disjoint on M))
    (hinv : ∀ i : ι, IsPositivelyInvariant T (M i)) (k : ℕ) {i₀ : ι} {x₀ : X} (hx₀ : x₀ ∈ M i₀) :
    ‖WithLp.toLp 2 (stitchedObservable M Ψ (T^[k] x₀) -
        (Matrix.blockDiagonal' K ^ k) *ᵥ stitchedObservable M Ψ x₀)‖₊ =
      ‖WithLp.toLp 2 (Ψ i₀ (T^[k] x₀) - (K i₀ ^ k) *ᵥ Ψ i₀ x₀)‖₊ := by
  obtain ⟨hmem_x, hzero_x⟩ := stitchedObservable_apply_of_mem_of_pairwise_disjoint Ψ hdisj hx₀
  obtain ⟨hmem_Tk, hzero_Tk⟩ := stitchedObservable_apply_of_mem_of_pairwise_disjoint Ψ hdisj
    ((hinv i₀).mapsTo.iterate k hx₀)
  rw [← Matrix.blockDiagonal'_pow, PiLp.nnNorm_eq_of_L2, PiLp.nnNorm_eq_of_L2, Fintype.sum_sigma]
  congr 1; rw [Finset.sum_eq_single i₀]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [WithLp.ofLp_toLp, WithLp.ofLp_toLp, Pi.sub_apply, Pi.sub_apply, hmem_Tk j,
      blockDiagonal'_mulVec_apply, Pi.pow_apply,
      show (fun j' ↦ stitchedObservable M Ψ x₀ ⟨i₀, j'⟩) = Ψ i₀ x₀ from funext hmem_x]
  · intro i _ hi; refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [WithLp.ofLp_toLp, Pi.sub_apply, hzero_Tk hi j, blockDiagonal'_mulVec_apply,
      show (fun j' ↦ stitchedObservable M Ψ x₀ ⟨i, j'⟩) = 0 from funext (hzero_x hi),
      mulVec_zero, Pi.zero_apply, sub_zero, nnNorm_zero, sq, zero_mul]
  · exact fun hi ↦ absurd (Finset.mem_univ i₀) hi

/-- Global `ℝ≥0∞` multi-step prediction error of `Matrix.blockDiagonal' K` on pairwise disjoint
positively `T`-invariant subsets equals the supremum of the local prediction errors. -/
theorem koopmanPredErrorENNReal_stitched (hdisj : Pairwise (Disjoint on M))
    (hinv : ∀ i : ι, IsPositivelyInvariant T (M i)) (k : ℕ) :
    koopmanPredErrorENNReal T (⋃ i : ι, M i) (stitchedObservable M Ψ)
        (Matrix.blockDiagonal' K) k =
      ⨆ i : ι, koopmanPredErrorENNReal T (M i) (Ψ i) (K i) k := by
  rw [koopmanPredErrorENNReal_def]
  refine le_antisymm (iSup₂_le fun x₀ hx₀ ↦ ?_) (iSup_le fun i ↦ ?_)
  · obtain ⟨i₀, hx₀⟩ := Set.mem_iUnion.mp hx₀; rw [stitched_pred_residual_nnnorm hdisj hinv k hx₀]
    refine le_iSup_of_le i₀ ?_; rw [koopmanPredErrorENNReal_def]
    exact le_iSup₂ (f := fun x (_ : x ∈ M i₀) ↦
      (‖WithLp.toLp 2 (Ψ i₀ (T^[k] x) - (K i₀ ^ k) *ᵥ Ψ i₀ x)‖₊ : ENNReal)) x₀ hx₀
  · rw [koopmanPredErrorENNReal_def]; refine iSup₂_le fun x₀ hx₀ ↦ ?_
    rw [← stitched_pred_residual_nnnorm hdisj hinv k hx₀]
    exact le_iSup₂ (f := fun x (_ : x ∈ ⋃ j, M j) ↦
      (‖WithLp.toLp 2 (stitchedObservable M Ψ (T^[k] x) -
        (Matrix.blockDiagonal' K ^ k) *ᵥ stitchedObservable M Ψ x)‖₊ : ENNReal)) x₀
      (Set.mem_iUnion.mpr ⟨i, hx₀⟩)

/-- Uniform real prediction-error bound for stitched approximate local Koopman operators. -/
theorem koopmanPredError_stitched_le {k : ℕ} {ε : ℝ} (hdisj : Pairwise (Disjoint on M))
    (hinv : ∀ i : ι, IsPositivelyInvariant T (M i)) (hε : 0 ≤ ε)
    (hbdd : ∀ i : ι, BddAbove ((fun x₀ ↦
      ‖WithLp.toLp 2 (Ψ i (T^[k] x₀) - (K i ^ k) *ᵥ Ψ i x₀)‖) '' M i))
    (hloc : ∀ i : ι, koopmanPredError T (M i) (Ψ i) (K i) k ≤ ε) :
    koopmanPredError T (⋃ i : ι, M i) (stitchedObservable M Ψ) (Matrix.blockDiagonal' K) k ≤ ε := by
  rw [koopmanPredError_def]
  rcases (⋃ i : ι, M i).eq_empty_or_nonempty with hemp | hne
  · rw [hemp, Set.image_empty, Real.sSup_empty]; exact hε
  · refine csSup_le (hne.image _) ?_; rintro _ ⟨x₀, hx₀, rfl⟩; dsimp only
    obtain ⟨i₀, hx₀⟩ := Set.mem_iUnion.mp hx₀
    rw [show ‖WithLp.toLp 2 (stitchedObservable M Ψ (T^[k] x₀) -
        (Matrix.blockDiagonal' K ^ k) *ᵥ stitchedObservable M Ψ x₀)‖ =
        ‖WithLp.toLp 2 (Ψ i₀ (T^[k] x₀) - (K i₀ ^ k) *ᵥ Ψ i₀ x₀)‖ from
      congr_arg NNReal.toReal (stitched_pred_residual_nnnorm hdisj hinv k hx₀)]
    exact (le_csSup (hbdd i₀) ⟨x₀, hx₀, rfl⟩).trans (by rw [← koopmanPredError_def]; exact hloc i₀)

/-- Zero global multi-step real prediction error of `Matrix.blockDiagonal' K` on `⋃ i, M i`. -/
theorem koopmanPredError_stitched_eq_zero (hdisj : Pairwise (Disjoint on M))
    (hloc : ∀ i : ι, IsKoopmanInvariantOn T (M i) (Ψ i) (K i)) (k : ℕ) :
    koopmanPredError T (⋃ i : ι, M i) (stitchedObservable M Ψ) (Matrix.blockDiagonal' K) k = 0 :=
  (isKoopmanInvariantOn_stitched hdisj hloc).koopmanPredError_eq_zero k

/-- Zero global multi-step `ℝ≥0∞` prediction error of `Matrix.blockDiagonal' K` on `⋃ i, M i`. -/
theorem koopmanPredErrorENNReal_stitched_eq_zero (hdisj : Pairwise (Disjoint on M))
    (hloc : ∀ i : ι, IsKoopmanInvariantOn T (M i) (Ψ i) (K i)) (k : ℕ) :
    koopmanPredErrorENNReal T (⋃ i : ι, M i) (stitchedObservable M Ψ)
      (Matrix.blockDiagonal' K) k = 0 :=
  (isKoopmanInvariantOn_stitched hdisj hloc).koopmanPredErrorENNReal_eq_zero k
end ApproximateStitchingError

/-! ### 2. Reindexing Order Independence and Spectral Decomposition of Stitched Operators -/

/-- Order independence of `Matrix.blockDiagonal'` under block reindexing `e : ι' ≃ ι`. -/
theorem blockDiagonal'_comp_equiv {𝕜 ι ι' : Type*} {n : ι → Type*} [Zero 𝕜]
    [DecidableEq ι] [DecidableEq ι'] (e : ι' ≃ ι) (K : ∀ i : ι, Matrix (n i) (n i) 𝕜) :
    Matrix.blockDiagonal' (fun i' : ι' ↦ K (e i')) =
      Matrix.reindex (Equiv.sigmaCongrLeft e).symm (Equiv.sigmaCongrLeft e).symm
        (Matrix.blockDiagonal' K) := by
  ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
  simp only [Matrix.reindex_apply, Equiv.symm_symm,
    Matrix.submatrix_apply, Equiv.sigmaCongrLeft_apply]
  by_cases hi : i₁ = i₂
  · subst hi; simp [Matrix.blockDiagonal'_apply_eq]
  · rw [Matrix.blockDiagonal'_apply_ne (fun i' : ι' ↦ K (e i')) j₁ j₂ hi,
      Matrix.blockDiagonal'_apply_ne K j₁ j₂ (fun h ↦ hi (e.injective h))]

/-- Order independence of `stitchedObservable` under block reindexing `e : ι' ≃ ι`. -/
theorem stitchedObservable_comp_equiv {X 𝕜 ι ι' : Type*} {n : ι → Type*} [Zero 𝕜]
    (e : ι' ≃ ι) (M : ι → Set X) (Ψ : ∀ i : ι, X → n i → 𝕜) (x : X) :
    stitchedObservable (M ∘ e) (fun i' : ι' ↦ Ψ (e i')) x =
      stitchedObservable M Ψ x ∘ Equiv.sigmaCongrLeft e := by
  funext ⟨i', j⟩; simp [stitchedObservable_apply]

section SpectralDecomposition
variable {𝕜 ι : Type*} {n : ι → Type*} [DecidableEq ι] [Fintype ι] [∀ i, Fintype (n i)]
  [∀ i, DecidableEq (n i)]
private lemma charmatrix_blockDiagonal' [CommRing 𝕜] (K : ∀ i : ι, Matrix (n i) (n i) 𝕜) :
    (Matrix.blockDiagonal' K).charmatrix = Matrix.blockDiagonal' (fun i ↦ (K i).charmatrix) := by
  ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ : 1; by_cases hi : i₁ = i₂
  · subst hi; by_cases hj : j₁ = j₂
    · subst hj; rw [Matrix.charmatrix_apply_eq, Matrix.blockDiagonal'_apply_eq,
        Matrix.blockDiagonal'_apply_eq, Matrix.charmatrix_apply_eq]
    · rw [Matrix.charmatrix_apply_ne _ _ _ (fun h ↦ hj (eq_of_heq (Sigma.mk.inj_iff.mp h).2)),
        Matrix.blockDiagonal'_apply_eq, Matrix.blockDiagonal'_apply_eq,
        Matrix.charmatrix_apply_ne _ _ _ hj]
  · rw [Matrix.charmatrix_apply_ne _ _ _ (fun h ↦ hi (Sigma.mk.inj_iff.mp h).1),
      Matrix.blockDiagonal'_apply_ne K j₁ j₂ hi, Matrix.blockDiagonal'_apply_ne _ j₁ j₂ hi,
      map_zero, neg_zero]

/-- Characteristic polynomial factorization of `Matrix.blockDiagonal'`. -/
theorem charpoly_blockDiagonal' [CommRing 𝕜] (K : ∀ i : ι, Matrix (n i) (n i) 𝕜) :
    (Matrix.blockDiagonal' K).charpoly = ∏ i : ι, (K i).charpoly := by
  rw [Matrix.charpoly, charmatrix_blockDiagonal', Matrix.det_blockDiagonal']; rfl

/-- Algebraic multiplicity additivity for `Matrix.blockDiagonal'` over a field. -/
theorem rootMultiplicity_charpoly_blockDiagonal' [Field 𝕜]
    (K : ∀ i : ι, Matrix (n i) (n i) 𝕜) (μ : 𝕜) :
    Polynomial.rootMultiplicity μ (Matrix.blockDiagonal' K).charpoly =
      ∑ i : ι, Polynomial.rootMultiplicity μ (K i).charpoly := by
  classical
  rw [charpoly_blockDiagonal']
  refine Finset.cons_induction (by simp) (fun a s _ ih ↦ ?_) Finset.univ
  rw [Finset.prod_cons, Finset.sum_cons, Polynomial.rootMultiplicity_mul
    (((K a).charpoly_monic.mul (Polynomial.monic_prod_of_monic s _ fun i _ ↦
      (K i).charpoly_monic)).ne_zero), ih]

/-- Linear equivalence decomposing the `μ`-eigenspace of `(Matrix.blockDiagonal' K).toLin'`. -/
def eigenspace_blockDiagonal'_linearEquiv [CommRing 𝕜]
    (K : ∀ i : ι, Matrix (n i) (n i) 𝕜) (μ : 𝕜) :
    Module.End.eigenspace (Matrix.blockDiagonal' K).toLin' μ ≃ₗ[𝕜]
      (∀ i : ι, Module.End.eigenspace (K i).toLin' μ) where
  toFun v i := ⟨fun j ↦ v.1 ⟨i, j⟩, by
    rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply]
    have hv := Module.End.mem_eigenspace_iff.mp v.2; rw [Matrix.toLin'_apply] at hv
    funext j; have hvj := congr_fun hv ⟨i, j⟩; rwa [blockDiagonal'_mulVec_apply] at hvj⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun w := ⟨fun p ↦ (w p.1).1 p.2, by
    rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply]; funext ⟨i, j⟩
    rw [blockDiagonal'_mulVec_apply]
    have hw := Module.End.mem_eigenspace_iff.mp (w i).2; rw [Matrix.toLin'_apply] at hw
    exact congr_fun hw j⟩
  left_inv v := by ext ⟨i, j⟩; rfl
  right_inv w := by ext i j; rfl

/-- Geometric multiplicity additivity for `Matrix.blockDiagonal'` over a field. -/
theorem finrank_eigenspace_blockDiagonal' [Field 𝕜]
    (K : ∀ i : ι, Matrix (n i) (n i) 𝕜) (μ : 𝕜) :
    Module.finrank 𝕜 (Module.End.eigenspace (Matrix.blockDiagonal' K).toLin' μ) =
      ∑ i : ι, Module.finrank 𝕜 (Module.End.eigenspace (K i).toLin' μ) :=
  (eigenspace_blockDiagonal'_linearEquiv K μ).finrank_eq.trans (Module.finrank_pi_fintype 𝕜)
end SpectralDecomposition
end PhaseSpaceStitching

/-! ### 3. Equivariant Dynamical Systems, Theorem 11, and Algorithm 1 (`Subsection 4.4`) -/

section EquivariantSystems

/-- Every forward iterate `T^[k]` of a `G`-equivariant dynamical system `T` is `G`-equivariant. -/
theorem equivariant_iterate {G X : Type*} [SMul G X] {T : X → X}
    (hT : MulAction.IsEquivariant G T) (k : ℕ) (g : G) (x : X) : T^[k] (g • x) = g • T^[k] x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, hT, Function.iterate_succ_apply']

/-- In a `G`-equivariant system `T`, `(g • ·) '' Mp` is positively `T`-invariant when `Mp` is. -/
theorem isPositivelyInvariant_smul_of_equivariant {G X : Type*} [SMul G X] {T : X → X}
    {Mp : Set X} (hT : MulAction.IsEquivariant G T) (hMp : IsPositivelyInvariant T Mp) (g : G) :
    IsPositivelyInvariant T ((g • ·) '' Mp) := by
  rw [isPositivelyInvariant_iff_mapsTo]
  rintro _ ⟨x, hx, rfl⟩; rw [hT g x]; exact ⟨T x, hMp.apply_mem hx, rfl⟩

/-- Uniqueness of the local Koopman matrix on a spanning observable dictionary. -/
theorem eq_of_isKoopmanInvariantOn_of_span_eq_top {X 𝕜 n : Type*} [CommRing 𝕜] [Fintype n]
    {T : X → X} {M : Set X} {Ψ : X → n → 𝕜} {K₁ K₂ : Matrix n n 𝕜}
    (h₁ : IsKoopmanInvariantOn T M Ψ K₁) (h₂ : IsKoopmanInvariantOn T M Ψ K₂)
    (hspan : Submodule.span 𝕜 (Ψ '' M) = ⊤) : K₁ = K₂ := by
  classical
  apply Matrix.toLin'.injective
  have hle : (⊤ : Submodule 𝕜 (n → 𝕜)) ≤ LinearMap.eqLocus K₁.toLin' K₂.toLin' := by
    rw [← hspan, Submodule.span_le]; rintro _ ⟨x, hx, rfl⟩; change K₁.toLin' (Ψ x) = K₂.toLin' (Ψ x)
    rw [Matrix.toLin'_apply, Matrix.toLin'_apply, ← (isKoopmanInvariantOn_iff.mp h₁).2 x hx,
      ← (isKoopmanInvariantOn_iff.mp h₂).2 x hx]
  exact LinearMap.ext fun _ ↦ hle Submodule.mem_top

section EquivariantSimilarity
variable {G X 𝕜 n : Type*} [SMul G X] [CommRing 𝕜] [Fintype n] [DecidableEq n]
  {T : X → X} {Mp Mq : Set X} {Ψ : X → n → 𝕜} {Kp Kq : Matrix n n 𝕜} {g : G} {γ : (Matrix n n 𝕜)ˣ}

/-- Pullback of exact Koopman invariance across `g • Mp ⊆ Mq` under `Ψ (g • x) = γ *ᵥ Ψ x`. -/
theorem isKoopmanInvariantOn_inv_mul_conj_of_equivariant (hT : MulAction.IsEquivariant G T)
    (hMp : IsPositivelyInvariant T Mp) (hg : MapsTo (g • ·) Mp Mq)
    (hKq : IsKoopmanInvariantOn T Mq Ψ Kq)
    (hΨ : ∀ x ∈ Mp, Ψ (g • x) = (γ : Matrix n n 𝕜) *ᵥ Ψ x) :
    IsKoopmanInvariantOn T Mp Ψ ((↑γ⁻¹ : Matrix n n 𝕜) * Kq * (γ : Matrix n n 𝕜)) := by
  refine isKoopmanInvariantOn_iff.mpr ⟨hMp, fun x hx ↦ ?_⟩
  have hstep : (γ : Matrix n n 𝕜) *ᵥ Ψ (T x) = Kq *ᵥ ((γ : Matrix n n 𝕜) *ᵥ Ψ x) := by
    rw [← hΨ (T x) (hMp.apply_mem hx), ← hT g x,
      (isKoopmanInvariantOn_iff.mp hKq).2 (g • x) (hg hx), hΨ x hx]
  simpa [mulVec_mulVec, Matrix.mul_assoc, ← Matrix.mul_assoc (↑γ⁻¹ : Matrix n n 𝕜)] using
    congr_arg ((↑γ⁻¹ : Matrix n n 𝕜) *ᵥ ·) hstep

/-- Exact similarity relation `Kp = γ⁻¹ * Kq * γ` on symmetry-related subsets. -/
theorem eq_inv_mul_conj_of_equivariant (hT : MulAction.IsEquivariant G T)
    (hg : MapsTo (g • ·) Mp Mq) (hKp : IsKoopmanInvariantOn T Mp Ψ Kp)
    (hKq : IsKoopmanInvariantOn T Mq Ψ Kq)
    (hΨ : ∀ x ∈ Mp, Ψ (g • x) = (γ : Matrix n n 𝕜) *ᵥ Ψ x)
    (hspan : Submodule.span 𝕜 (Ψ '' Mp) = ⊤) :
    Kp = (↑γ⁻¹ : Matrix n n 𝕜) * Kq * (γ : Matrix n n 𝕜) :=
  eq_of_isKoopmanInvariantOn_of_span_eq_top hKp
    (isKoopmanInvariantOn_inv_mul_conj_of_equivariant hT (isKoopmanInvariantOn_iff.mp hKp).1
      hg hKq hΨ) hspan

/-- Solved-for-target similarity relation `Kq = γ * Kp * γ⁻¹`. -/
theorem eq_mul_inv_conj_symm_of_equivariant (hT : MulAction.IsEquivariant G T)
    (hg : MapsTo (g • ·) Mp Mq) (hKp : IsKoopmanInvariantOn T Mp Ψ Kp)
    (hKq : IsKoopmanInvariantOn T Mq Ψ Kq)
    (hΨ : ∀ x ∈ Mp, Ψ (g • x) = (γ : Matrix n n 𝕜) *ᵥ Ψ x)
    (hspan : Submodule.span 𝕜 (Ψ '' Mp) = ⊤) :
    Kq = (γ : Matrix n n 𝕜) * Kp * (↑γ⁻¹ : Matrix n n 𝕜) := by
  rw [eq_inv_mul_conj_of_equivariant hT hg hKp hKq hΨ hspan]
  simp [Matrix.mul_assoc, ← Matrix.mul_assoc (γ : Matrix n n 𝕜)]

/-- Reflective-involution specialization: when `γ ^ 2 = 1`, `γ⁻¹ = γ` and `Kp = γ * Kq * γ⁻¹`. -/
theorem eq_mul_inv_conj_of_equivariant_involution (hT : MulAction.IsEquivariant G T)
    (hg : MapsTo (g • ·) Mp Mq) (hKp : IsKoopmanInvariantOn T Mp Ψ Kp)
    (hKq : IsKoopmanInvariantOn T Mq Ψ Kq)
    (hΨ : ∀ x ∈ Mp, Ψ (g • x) = (γ : Matrix n n 𝕜) *ᵥ Ψ x)
    (hspan : Submodule.span 𝕜 (Ψ '' Mp) = ⊤) (hinv : (γ : Matrix n n 𝕜) ^ 2 = 1) :
    Kp = (γ : Matrix n n 𝕜) * Kq * (↑γ⁻¹ : Matrix n n 𝕜) := by
  have hγ : (↑γ⁻¹ : Matrix n n 𝕜) = (γ : Matrix n n 𝕜) := by
    simpa [sq, Matrix.mul_assoc, ← Matrix.mul_assoc (↑γ⁻¹ : Matrix n n 𝕜)] using
      congr_arg ((↑γ⁻¹ : Matrix n n 𝕜) * ·) hinv.symm
  rw [eq_inv_mul_conj_of_equivariant hT hg hKp hKq hΨ hspan, hγ]
end EquivariantSimilarity

section DataDrivenEDMDConjugation
variable {X 𝕜 m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- Right-multiplication of `Y` by `W` with `W * Wᴴ = 1` gives `(Y * W)† = Wᴴ * Y†`. -/
theorem matrixMoorePenrose_mul_of_mul_conjTranspose_eq_one [RCLike 𝕜] (Y : Matrix m n 𝕜)
    {W : Matrix n n 𝕜} (hW : W * Wᴴ = 1) :
    matrixMoorePenrose (Y * W) = Wᴴ * matrixMoorePenrose Y := by
  have hYW : Y * W * (Wᴴ * matrixMoorePenrose Y) = Y * matrixMoorePenrose Y := by
    rw [Matrix.mul_assoc Y W, ← Matrix.mul_assoc W, hW, Matrix.one_mul]
  symm; rw [eq_matrixMoorePenrose_iff]
  refine ⟨by rw [hYW, ← Matrix.mul_assoc, mul_matrixMoorePenrose_mul],
    (by simp [Matrix.mul_assoc] : _ =
      Wᴴ * (matrixMoorePenrose Y * Y * (W * Wᴴ) * matrixMoorePenrose Y)).trans
      (by rw [hW, Matrix.mul_one, matrixMoorePenrose_mul_self]),
    hYW ▸ isHermitian_mul_matrixMoorePenrose Y, ?_⟩
  rw [Matrix.IsHermitian]
  exact (by simp [Matrix.conjTranspose_mul, Matrix.mul_assoc] : _ =
    Wᴴ * (matrixMoorePenrose Y * Y)ᴴ * W).trans
    (by rw [isHermitian_matrixMoorePenrose_mul Y]; simp [Matrix.mul_assoc])

/-- Unitary right-transformation of snapshot matrices conjugates `edmdOperator`. -/
theorem edmdOperator_mul_of_mul_conjTranspose_eq_one [RCLike 𝕜] (YPr YFw : Matrix m n 𝕜)
    {W : Matrix n n 𝕜} (hW : W * Wᴴ = 1) :
    edmdOperator (YPr * W) (YFw * W) = Wᴴ * edmdOperator YPr YFw * W := by
  rw [edmdOperator_def, edmdOperator_def,
    matrixMoorePenrose_mul_of_mul_conjTranspose_eq_one YPr hW]; simp [Matrix.mul_assoc]

/-- Data-driven EDMD conjugation across unitary dictionary-transformed snapshot pairs. -/
theorem edmdSnapshotOperator_equivariant_conj [RCLike 𝕜] {xPr xFw yPr yFw : m → X}
    {Ψ : X → n → 𝕜} {γ : Matrix n n 𝕜} (hγ : γᴴ * γ = 1)
    (hPr : ∀ i : m, Ψ (yPr i) = γ *ᵥ Ψ (xPr i)) (hFw : ∀ i : m, Ψ (yFw i) = γ *ᵥ Ψ (xFw i)) :
    edmdSnapshotOperator yPr yFw Ψ = (γᵀ)ᴴ * edmdSnapshotOperator xPr xFw Ψ * γᵀ ∧
      edmdSnapshotOperator xPr xFw Ψ = γᵀ * edmdSnapshotOperator yPr yFw Ψ * (γᵀ)ᴴ := by
  have hsnap {y x : m → X} (h : ∀ i : m, Ψ (y i) = γ *ᵥ Ψ (x i)) :
      snapshotMatrix y Ψ = snapshotMatrix x Ψ * γᵀ := by
    ext i j; simp [snapshotMatrix_apply, h i, mulVec, dotProduct, Matrix.mul_apply, mul_comm]
  have hW : γᵀ * (γᵀ)ᴴ = 1 := by
    rw [← show (γᴴ * γ)ᵀ = γᵀ * (γᵀ)ᴴ by ext i j; simp [Matrix.mul_apply, mul_comm], hγ,
      Matrix.transpose_one]
  have hconj : edmdSnapshotOperator yPr yFw Ψ = (γᵀ)ᴴ * edmdSnapshotOperator xPr xFw Ψ * γᵀ := by
    rw [edmdSnapshotOperator_def, edmdSnapshotOperator_def, hsnap hPr, hsnap hFw]
    exact edmdOperator_mul_of_mul_conjTranspose_eq_one _ _ hW
  refine ⟨hconj, ?_⟩; rw [hconj]
  rw [← Matrix.mul_assoc γᵀ, Matrix.mul_assoc _ γᵀ (γᵀ)ᴴ, ← Matrix.mul_assoc γᵀ (γᵀ)ᴴ, hW,
    Matrix.one_mul, Matrix.mul_one]

/-- Real orthogonal specialization of `edmdSnapshotOperator_equivariant_conj`. -/
theorem edmdSnapshotOperator_equivariant_conj_real {xPr xFw yPr yFw : m → X} {Ψ : X → n → ℝ}
    {γ : Matrix n n ℝ} (hγ : γᵀ * γ = 1)
    (hPr : ∀ i : m, Ψ (yPr i) = γ *ᵥ Ψ (xPr i)) (hFw : ∀ i : m, Ψ (yFw i) = γ *ᵥ Ψ (xFw i)) :
    edmdSnapshotOperator xPr xFw Ψ = γᵀ * edmdSnapshotOperator yPr yFw Ψ * γ := by
  have hγ' : γᴴ * γ = 1 := by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hγ
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    (edmdSnapshotOperator_equivariant_conj hγ' hPr hFw).2
end DataDrivenEDMDConjugation

section EquivariantStitching
variable {G X 𝕜 ι n : Type*} [Group G] [MulAction G X] [DecidableEq ι] [Fintype n] [DecidableEq n]

/-- Pushforward of exact Koopman invariance along `g : G`. -/
theorem isKoopmanInvariantOn_mul_conj_inv_smul [Semiring 𝕜] {T : X → X} {M₀ : Set X}
    {Ψ : X → n → 𝕜} {K₀ : Matrix n n 𝕜} (Γ : G →* (Matrix n n 𝕜)ˣ) (g : G)
    (hT : MulAction.IsEquivariant G T)
    (hΨ : ∀ (h : G) (x : X), Ψ (h • x) = (Γ h : Matrix n n 𝕜) *ᵥ Ψ x)
    (hK₀ : IsKoopmanInvariantOn T M₀ Ψ K₀) :
    IsKoopmanInvariantOn T ((g • ·) '' M₀) Ψ
      ((Γ g : Matrix n n 𝕜) * K₀ * (↑(Γ g)⁻¹ : Matrix n n 𝕜)) := by
  obtain ⟨hinv₀, hmap₀⟩ := isKoopmanInvariantOn_iff.mp hK₀
  refine isKoopmanInvariantOn_iff.mpr ⟨isPositivelyInvariant_smul_of_equivariant hT hinv₀ g, ?_⟩
  rintro _ ⟨x, hx, rfl⟩; rw [hT g x, hΨ g (T x), hmap₀ x hx, hΨ g x]
  simp [mulVec_mulVec, Matrix.mul_assoc]

/-- Symmetry-stitched global Koopman matrix `diag_i (Γ(g_i) * K₀ * Γ(g_i)⁻¹)`. -/
def equivariantStitchedKoopman [Semiring 𝕜] (Γ : G →* (Matrix n n 𝕜)ˣ) (g : ι → G)
    (K₀ : Matrix n n 𝕜) : Matrix (Σ _ : ι, n) (Σ _ : ι, n) 𝕜 :=
  Matrix.blockDiagonal' fun i ↦ (Γ (g i) : Matrix n n 𝕜) * K₀ * (↑(Γ (g i))⁻¹ : Matrix n n 𝕜)

/-- Definitional expansion of `equivariantStitchedKoopman`. -/
lemma equivariantStitchedKoopman_def [Semiring 𝕜] (Γ : G →* (Matrix n n 𝕜)ˣ) (g : ι → G)
    (K₀ : Matrix n n 𝕜) : equivariantStitchedKoopman Γ g K₀ = Matrix.blockDiagonal' fun i ↦
      (Γ (g i) : Matrix n n 𝕜) * K₀ * (↑(Γ (g i))⁻¹ : Matrix n n 𝕜) := by rfl

/-- Entrywise evaluation of `equivariantStitchedKoopman`. -/
@[simp]
lemma equivariantStitchedKoopman_apply [Semiring 𝕜] (Γ : G →* (Matrix n n 𝕜)ˣ) (g : ι → G)
    (K₀ : Matrix n n 𝕜) (p q : Σ _ : ι, n) : equivariantStitchedKoopman Γ g K₀ p q =
      Matrix.blockDiagonal'
        (fun i ↦ (Γ (g i) : Matrix n n 𝕜) * K₀ * (↑(Γ (g i))⁻¹ : Matrix n n 𝕜)) p q := by rfl
private lemma nnnorm_toLp_mulVec_of_conjTranspose_mul_eq_one [RCLike 𝕜] {U : Matrix n n 𝕜}
    (hU : Uᴴ * U = 1) (w : n → 𝕜) : ‖WithLp.toLp 2 (U *ᵥ w)‖₊ = ‖WithLp.toLp 2 w‖₊ := by
  let x : EuclideanSpace 𝕜 n := WithLp.toLp 2 w
  have hinner : ⟪U.toEuclideanLin x, U.toEuclideanLin x⟫_𝕜 = ⟪x, x⟫_𝕜 := by
    simpa [hU] using Matrix.inner_toEuclideanLin_toEuclideanLin U (1 : Matrix n n 𝕜) x
  have hsq : ‖U.toEuclideanLin x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [@norm_sq_eq_re_inner 𝕜, @norm_sq_eq_re_inner 𝕜, hinner]
  exact NNReal.eq ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq)
private lemma conj_units_pow [Semiring 𝕜] (u : (Matrix n n 𝕜)ˣ) (K : Matrix n n 𝕜) (k : ℕ) :
    ((u : Matrix n n 𝕜) * K * (↑u⁻¹ : Matrix n n 𝕜)) ^ k =
      (u : Matrix n n 𝕜) * K ^ k * (↑u⁻¹ : Matrix n n 𝕜) := by
  induction k with
  | zero => simp
  | succ k ih =>
    exact (by rw [pow_succ, ih]; simp [Matrix.mul_assoc] : _ =
      (u : Matrix n n 𝕜) * K ^ k * ((↑u⁻¹ : Matrix n n 𝕜) * (u : Matrix n n 𝕜)) *
        K * (↑u⁻¹ : Matrix n n 𝕜)).trans
      (by rw [Units.inv_mul, Matrix.mul_one, Matrix.mul_assoc _ (K ^ k) K, ← pow_succ])

section EquivariantStitchingTheorems
variable [Fintype ι] {T : X → X} {M₀ : Set X} {M : ι → Set X} {Ψ : X → n → 𝕜} {K₀ : Matrix n n 𝕜}

/-- Global `ℝ≥0∞` multi-step prediction error of `equivariantStitchedKoopman` for an approximate
reference Koopman matrix `K₀` under unitary representation matrices `Γ (g i)`. -/
theorem koopmanPredErrorENNReal_equivariantStitchedKoopman [RCLike 𝕜]
    (Γ : G →* (Matrix n n 𝕜)ˣ) (g : ι → G) (hdisj : Pairwise (Disjoint on M))
    (hM : ∀ i : ι, M i = (g i • ·) '' M₀) (hT : MulAction.IsEquivariant G T)
    (hM₀ : IsPositivelyInvariant T M₀)
    (hΨ : ∀ (h : G) (x : X), Ψ (h • x) = (Γ h : Matrix n n 𝕜) *ᵥ Ψ x)
    (hU : ∀ i : ι, (Γ (g i) : Matrix n n 𝕜)ᴴ * (Γ (g i) : Matrix n n 𝕜) = 1) (k : ℕ) :
    koopmanPredErrorENNReal T (⋃ i : ι, M i) (stitchedObservable M (fun _ ↦ Ψ))
      (equivariantStitchedKoopman Γ g K₀) k = ⨆ _ : ι, koopmanPredErrorENNReal T M₀ Ψ K₀ k := by
  have hinv : ∀ i : ι, IsPositivelyInvariant T (M i) := fun i ↦
    hM i ▸ isPositivelyInvariant_smul_of_equivariant hT hM₀ (g i)
  rw [equivariantStitchedKoopman_def, koopmanPredErrorENNReal_stitched hdisj hinv k]
  refine iSup_congr fun i ↦ ?_
  rw [hM i, koopmanPredErrorENNReal_def, koopmanPredErrorENNReal_def, conj_units_pow]
  have hres (x₀ : X) : (‖WithLp.toLp 2 (Ψ (T^[k] (g i • x₀)) -
      ((Γ (g i) : Matrix n n 𝕜) * K₀ ^ k * (↑(Γ (g i))⁻¹ : Matrix n n 𝕜)) *ᵥ
        Ψ (g i • x₀))‖₊ : ENNReal) =
      (‖WithLp.toLp 2 (Ψ (T^[k] x₀) - (K₀ ^ k) *ᵥ Ψ x₀)‖₊ : ENNReal) := by
    rw [equivariant_iterate hT k (g i) x₀, hΨ (g i) (T^[k] x₀), hΨ (g i) x₀, show
      (Γ (g i) : Matrix n n 𝕜) *ᵥ Ψ (T^[k] x₀) -
        ((Γ (g i) : Matrix n n 𝕜) * K₀ ^ k * (↑(Γ (g i))⁻¹ : Matrix n n 𝕜)) *ᵥ
          ((Γ (g i) : Matrix n n 𝕜) *ᵥ Ψ x₀) =
        (Γ (g i) : Matrix n n 𝕜) *ᵥ (Ψ (T^[k] x₀) - (K₀ ^ k) *ᵥ Ψ x₀) by
      simp [mulVec_sub, mulVec_mulVec, Matrix.mul_assoc],
      nnnorm_toLp_mulVec_of_conjTranspose_mul_eq_one (hU i)]
  refine le_antisymm (iSup₂_le ?_) (iSup₂_le fun x₀ hx₀ ↦ ?_)
  · rintro _ ⟨x₀, hx₀, rfl⟩; rw [hres x₀]
    exact le_iSup₂ (f := fun x (_ : x ∈ M₀) ↦
      (‖WithLp.toLp 2 (Ψ (T^[k] x) - (K₀ ^ k) *ᵥ Ψ x)‖₊ : ENNReal)) x₀ hx₀
  · rw [← hres x₀]
    exact le_iSup₂ (f := fun y (_ : y ∈ (g i • ·) '' M₀) ↦ (‖WithLp.toLp 2 (Ψ (T^[k] y) -
      ((Γ (g i) : Matrix n n 𝕜) * K₀ ^ k * (↑(Γ (g i))⁻¹ : Matrix n n 𝕜)) *ᵥ Ψ y)‖₊ : ENNReal))
      (g i • x₀) ⟨x₀, hx₀, rfl⟩

/-- Global Koopman invariance of `equivariantStitchedKoopman` on `⋃ i, M i`. -/
theorem isKoopmanInvariantOn_equivariantStitchedKoopman [Semiring 𝕜]
    (Γ : G →* (Matrix n n 𝕜)ˣ) (g : ι → G) (hdisj : Pairwise (Disjoint on M))
    (hM : ∀ i : ι, M i = (g i • ·) '' M₀) (hT : MulAction.IsEquivariant G T)
    (hΨ : ∀ (h : G) (x : X), Ψ (h • x) = (Γ h : Matrix n n 𝕜) *ᵥ Ψ x)
    (hK₀ : IsKoopmanInvariantOn T M₀ Ψ K₀) :
    IsKoopmanInvariantOn T (⋃ i : ι, M i) (stitchedObservable M (fun _ ↦ Ψ))
      (equivariantStitchedKoopman Γ g K₀) :=
  equivariantStitchedKoopman_def Γ g K₀ ▸ isKoopmanInvariantOn_stitched hdisj fun i ↦
    hM i ▸ isKoopmanInvariantOn_mul_conj_inv_smul Γ (g i) hT hΨ hK₀

/-- Zero global multi-step real prediction error of `equivariantStitchedKoopman` on `⋃ i, M i`. -/
theorem koopmanPredError_equivariantStitchedKoopman_eq_zero [RCLike 𝕜]
    (Γ : G →* (Matrix n n 𝕜)ˣ) (g : ι → G) (hdisj : Pairwise (Disjoint on M))
    (hM : ∀ i : ι, M i = (g i • ·) '' M₀) (hT : MulAction.IsEquivariant G T)
    (hΨ : ∀ (h : G) (x : X), Ψ (h • x) = (Γ h : Matrix n n 𝕜) *ᵥ Ψ x)
    (hK₀ : IsKoopmanInvariantOn T M₀ Ψ K₀) (k : ℕ) :
    koopmanPredError T (⋃ i : ι, M i) (stitchedObservable M (fun _ ↦ Ψ))
      (equivariantStitchedKoopman Γ g K₀) k = 0 :=
  (isKoopmanInvariantOn_equivariantStitchedKoopman Γ g hdisj hM hT hΨ
    hK₀).koopmanPredError_eq_zero k

/-- Zero global multi-step `ℝ≥0∞` prediction error of `equivariantStitchedKoopman` on `⋃ i, M i`. -/
theorem koopmanPredErrorENNReal_equivariantStitchedKoopman_eq_zero [RCLike 𝕜]
    (Γ : G →* (Matrix n n 𝕜)ˣ) (g : ι → G) (hdisj : Pairwise (Disjoint on M))
    (hM : ∀ i : ι, M i = (g i • ·) '' M₀) (hT : MulAction.IsEquivariant G T)
    (hΨ : ∀ (h : G) (x : X), Ψ (h • x) = (Γ h : Matrix n n 𝕜) *ᵥ Ψ x)
    (hK₀ : IsKoopmanInvariantOn T M₀ Ψ K₀) (k : ℕ) :
    koopmanPredErrorENNReal T (⋃ i : ι, M i) (stitchedObservable M (fun _ ↦ Ψ))
      (equivariantStitchedKoopman Γ g K₀) k = 0 :=
  (isKoopmanInvariantOn_equivariantStitchedKoopman Γ g hdisj hM hT hΨ
    hK₀).koopmanPredErrorENNReal_eq_zero k
end EquivariantStitchingTheorems
end EquivariantStitching
end EquivariantSystems

/-! ### 4. Symmetry Similarity Counterexamples and Multi-Orbit Witness -/

section CounterexamplesAndWitnesses

/-- Canonical permutation-matrix representation `(Equiv.Perm n)ᵈᵐᵃ →* (Matrix n n 𝕜)ˣ`. -/
def domMulActPermRep (n 𝕜 : Type*) [Fintype n] [DecidableEq n] [CommRing 𝕜] :
    (Equiv.Perm n)ᵈᵐᵃ →* (Matrix n n 𝕜)ˣ where
  toFun g := ⟨(DomMulAct.mk.symm g).permMatrix 𝕜, ((DomMulAct.mk.symm g)⁻¹).permMatrix 𝕜,
    by rw [← Matrix.permMatrix_mul, inv_mul_cancel, Matrix.permMatrix_one],
    by rw [← Matrix.permMatrix_mul, mul_inv_cancel, Matrix.permMatrix_one]⟩
  map_one' := Units.ext Matrix.permMatrix_one
  map_mul' g₁ g₂ := Units.ext <| by
    have hsymm : DomMulAct.mk.symm (g₁ * g₂) = DomMulAct.mk.symm g₂ * DomMulAct.mk.symm g₁ :=
      DomMulAct.mk.injective (by simp [DomMulAct.mk_mul])
    change (DomMulAct.mk.symm (g₁ * g₂)).permMatrix 𝕜 =
      (DomMulAct.mk.symm g₁).permMatrix 𝕜 * (DomMulAct.mk.symm g₂).permMatrix 𝕜
    rw [hsymm, Matrix.permMatrix_mul]

/-- `domMulActPermRep` intertwines the coordinate-permutation action `g • v` on `n → 𝕜`. -/
@[simp]
theorem domMulActPermRep_mulVec {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [CommRing 𝕜]
    (g : (Equiv.Perm n)ᵈᵐᵃ) (v : n → 𝕜) :
    (domMulActPermRep n 𝕜 g : Matrix n n 𝕜) *ᵥ v = g • v := by
  rw [domMulActPermRep, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.permMatrix_mulVec]; rfl
private lemma span_fin1_eq_top_of_mem {X : Type*} {M : Set X} {Ψ : X → Fin 1 → ℝ} {x₀ : X}
    (hx₀ : x₀ ∈ M) (hΨ : Ψ x₀ 0 = 1) : Submodule.span ℝ (Ψ '' M) = ⊤ := by
  rw [eq_top_iff]; intro v _; rw [show v = v 0 • Ψ x₀ by funext i; fin_cases i; simp [hΨ]]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨x₀, hx₀, rfl⟩)

/-- Compact-phase-space polynomial counterexample showing that without dictionary equivariance,
local Koopman matrices on symmetry-related Koopman-invariant subsets need not be similar. -/
theorem theorem10_counterexample_nonEquivariant_dictionary :
    let T : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun x ↦ (1 / 2 : ℝ) • x
    let MAmb : Set (Fin 2 → ℝ) := Set.pi Set.univ (fun _ ↦ Set.Icc (-1 : ℝ) 1)
    let Mp : Set (Fin 2 → ℝ) := {x | x 0 ∈ Set.Icc (-1 : ℝ) 1 ∧ x 1 = 0}
    let Mq : Set (Fin 2 → ℝ) := {x | x 0 = 0 ∧ x 1 ∈ Set.Icc (-1 : ℝ) 1}
    let g := DomMulAct.mk (Equiv.swap 0 1 : Equiv.Perm (Fin 2))
    let Ψ : (Fin 2 → ℝ) → Fin 1 → ℝ := fun x _ ↦ x 0 + x 1 ^ 2
    let Kp := Matrix.of fun _ _ : Fin 1 ↦ (1 / 2 : ℝ)
    let Kq := Matrix.of fun _ _ : Fin 1 ↦ (1 / 4 : ℝ)
    IsCompact MAmb ∧ IsPositivelyInvariant T MAmb ∧ Continuous T ∧ Continuous Ψ ∧
      MulAction.IsEquivariant (Equiv.Perm (Fin 2))ᵈᵐᵃ T ∧ Mp ⊆ MAmb ∧ Mq ⊆ MAmb ∧
      IsCompact Mp ∧ IsCompact Mq ∧ (g • ·) '' Mp = Mq ∧
      IsKoopmanInvariantOn T Mp Ψ Kp ∧ IsKoopmanInvariantOn T Mq Ψ Kq ∧
      Submodule.span ℝ (Ψ '' Mp) = ⊤ ∧ Submodule.span ℝ (Ψ '' Mq) = ⊤ ∧
      (∀ K', IsKoopmanInvariantOn T Mp Ψ K' → K' = Kp) ∧
      (∀ K', IsKoopmanInvariantOn T Mq Ψ K' → K' = Kq) ∧
      ∀ γ : (Matrix (Fin 1) (Fin 1) ℝ)ˣ,
        Kp ≠ (γ : Matrix (Fin 1) (Fin 1) ℝ) * Kq * (↑γ⁻¹ : Matrix (Fin 1) (Fin 1) ℝ) ∧
          Kp ≠ (↑γ⁻¹ : Matrix (Fin 1) (Fin 1) ℝ) * Kq * (γ : Matrix (Fin 1) (Fin 1) ℝ) := by
  intro T MAmb Mp Mq g Ψ Kp Kq
  have hMAmb_compact : IsCompact MAmb := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hMAmb_inv : IsPositivelyInvariant T MAmb := isPositivelyInvariant_iff_mapsTo.mpr fun x hx
    i _ ↦ ⟨by dsimp [T]; linarith [(hx i trivial).1], by dsimp [T]; linarith [(hx i trivial).2]⟩
  have hT_equiv : MulAction.IsEquivariant (Equiv.Perm (Fin 2))ᵈᵐᵃ T := fun _ _ ↦ rfl
  have hMp_sub : Mp ⊆ MAmb := by rintro x ⟨hx0, hx1⟩ i _; fin_cases i <;> simp [hx0, hx1]
  have hMq_sub : Mq ⊆ MAmb := by rintro x ⟨hx0, hx1⟩ i _; fin_cases i <;> simp [hx0, hx1]
  have h0_cont : Continuous (fun _ : Fin 2 → ℝ ↦ (0 : ℝ)) := continuous_const
  have hg_img : (g • ·) '' Mp = Mq := by
    ext y; refine ⟨fun ⟨x, ⟨hx0, hx1⟩, hy⟩ ↦ hy ▸ ⟨by simpa [g, DomMulAct.smul_apply] using hx1,
      by simpa [g, DomMulAct.smul_apply] using hx0⟩, fun ⟨hy0, hy1⟩ ↦ ⟨g • y,
        ⟨by simpa [g, DomMulAct.smul_apply] using hy1,
          by simpa [g, DomMulAct.smul_apply] using hy0⟩,
        by funext i; fin_cases i <;> simp [g, DomMulAct.smul_apply]⟩⟩
  have hMp_inv : IsPositivelyInvariant T Mp := isPositivelyInvariant_iff_mapsTo.mpr fun x hx ↦
    ⟨⟨by dsimp [T]; linarith [hx.1.1], by dsimp [T]; linarith [hx.1.2]⟩, by simp [T, hx.2]⟩
  have hKp : IsKoopmanInvariantOn T Mp Ψ Kp := isKoopmanInvariantOn_iff.mpr ⟨hMp_inv, fun x hx ↦ by
    funext i; fin_cases i; simp [T, Ψ, Kp, mulVec, dotProduct, hx.2]⟩
  have hKq : IsKoopmanInvariantOn T Mq Ψ Kq := isKoopmanInvariantOn_iff.mpr
    ⟨hg_img ▸ isPositivelyInvariant_smul_of_equivariant hT_equiv hMp_inv g, fun x hx ↦ by
      funext i; fin_cases i; simp only [T, Ψ, Kq, mulVec, dotProduct, Fin.sum_univ_one,
        Fin.isValue, of_apply, Pi.smul_apply, smul_eq_mul, hx.1, mul_zero, zero_add]; ring⟩
  have hspan_p := span_fin1_eq_top_of_mem (M := Mp) (Ψ := Ψ) (x₀ := ![1, 0]) ⟨by norm_num, rfl⟩
    (by simp [Ψ])
  have hspan_q := span_fin1_eq_top_of_mem (M := Mq) (Ψ := Ψ) (x₀ := ![0, 1]) ⟨rfl, by norm_num⟩
    (by simp [Ψ])
  refine ⟨hMAmb_compact, hMAmb_inv, continuous_id.const_smul (1 / 2 : ℝ),
    continuous_pi fun _ ↦ (continuous_apply 0).add ((continuous_apply 1).pow 2), hT_equiv, hMp_sub,
    hMq_sub, hMAmb_compact.of_isClosed_subset ((isClosed_Icc.preimage (continuous_apply 0)).inter
      (isClosed_eq (continuous_apply 1) h0_cont)) hMp_sub,
    hMAmb_compact.of_isClosed_subset ((isClosed_eq (continuous_apply 0) h0_cont).inter
      (isClosed_Icc.preimage (continuous_apply 1))) hMq_sub,
    hg_img, hKp, hKq, hspan_p, hspan_q,
    fun _ hK' ↦ eq_of_isKoopmanInvariantOn_of_span_eq_top hK' hKp hspan_p,
    fun _ hK' ↦ eq_of_isKoopmanInvariantOn_of_span_eq_top hK' hKq hspan_q, fun γ ↦ ?_⟩
  have hu1 : (γ : Matrix (Fin 1) (Fin 1) ℝ) 0 0 * (↑γ⁻¹ : Matrix (Fin 1) (Fin 1) ℝ) 0 0 = 1 := by
    simpa [Matrix.mul_apply] using congr_fun (congr_fun (Units.mul_inv γ) 0) 0
  have hu2 : (↑γ⁻¹ : Matrix (Fin 1) (Fin 1) ℝ) 0 0 * (γ : Matrix (Fin 1) (Fin 1) ℝ) 0 0 = 1 := by
    simpa [Matrix.mul_apply] using congr_fun (congr_fun (Units.inv_mul γ) 0) 0
  refine ⟨fun hEq ↦ ?_, fun hEq ↦ ?_⟩ <;> {
    have h00 := congr_fun (congr_fun hEq 0) 0
    simp only [Kp, Kq, Matrix.mul_apply, Fin.sum_univ_one, Fin.isValue, of_apply] at h00
    nlinarith }
private lemma sq_le_one_of_sum_sq_eq_one {n : Type*} [Fintype n] {z : n → ℝ}
    (hz : ∑ j : n, z j ^ 2 = 1) (i : n) : z i ^ 2 ≤ 1 := by
  have hle := Finset.single_le_sum (fun j _ ↦ sq_nonneg (z j)) (Finset.mem_univ i); rwa [hz] at hle

/-- Compact-manifold polynomial counterexample showing that for an order-`3` symmetry `g` with a
`Γ`-equivariant spanning dictionary `Ψ(z, x) = x` on `S² × [-1, 1]³`, the unique local Koopman
matrices on `Mp` and `Mq = g • Mp` satisfy `Kp = γ⁻¹ * Kq * γ` while `Kp ≠ γ * Kq * γ⁻¹`. -/
theorem theorem10_counterexample_conjugation_order :
    let Γ := domMulActPermRep (Fin 3) ℝ
    let g := DomMulAct.mk (Equiv.swap 0 1 * Equiv.swap 1 2 : Equiv.Perm (Fin 3))
    let γ : (Matrix (Fin 3) (Fin 3) ℝ)ˣ := Γ g; let z₀ : Fin 3 → ℝ := ![2 / 3, 1 / 3, 2 / 3]
    let T : (Fin 3 → ℝ) × (Fin 3 → ℝ) → (Fin 3 → ℝ) × (Fin 3 → ℝ) :=
      fun p ↦ (p.1, fun i ↦ (1 / 2 : ℝ) * p.1 i ^ 2 * p.2 i)
    let MAmb : Set ((Fin 3 → ℝ) × (Fin 3 → ℝ)) :=
      {p | (∑ i : Fin 3, p.1 i ^ 2 = 1) ∧ ∀ i : Fin 3, p.2 i ∈ Set.Icc (-1 : ℝ) 1}
    let Mp : Set ((Fin 3 → ℝ) × (Fin 3 → ℝ)) :=
      ({z₀} : Set (Fin 3 → ℝ)) ×ˢ Set.pi Set.univ (fun _ ↦ Set.Icc (-1 : ℝ) 1)
    let Mq := (g • ·) '' Mp; let Ψ : (Fin 3 → ℝ) × (Fin 3 → ℝ) → Fin 3 → ℝ := Prod.snd
    let Kp := Matrix.diagonal (fun i : Fin 3 ↦ (1 / 2 : ℝ) * z₀ i ^ 2)
    let Kq := (γ : Matrix (Fin 3) (Fin 3) ℝ) * Kp * (↑γ⁻¹ : Matrix (Fin 3) (Fin 3) ℝ)
    IsCompact MAmb ∧ IsPositivelyInvariant T MAmb ∧ Continuous T ∧ Continuous Ψ ∧
      MulAction.IsEquivariant (Equiv.Perm (Fin 3))ᵈᵐᵃ T ∧
      (∀ (h : (Equiv.Perm (Fin 3))ᵈᵐᵃ) (p : (Fin 3 → ℝ) × (Fin 3 → ℝ)),
        Ψ (h • p) = (Γ h : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ Ψ p) ∧
      Mp ⊆ MAmb ∧ Mq ⊆ MAmb ∧ IsCompact Mp ∧ IsCompact Mq ∧
      IsKoopmanInvariantOn T Mp Ψ Kp ∧ IsKoopmanInvariantOn T Mq Ψ Kq ∧
      Submodule.span ℝ (Ψ '' Mp) = ⊤ ∧ Submodule.span ℝ (Ψ '' Mq) = ⊤ ∧
      (∀ K', IsKoopmanInvariantOn T Mp Ψ K' → K' = Kp) ∧
      (∀ K', IsKoopmanInvariantOn T Mq Ψ K' → K' = Kq) ∧
      Kp = (↑γ⁻¹ : Matrix (Fin 3) (Fin 3) ℝ) * Kq * (γ : Matrix (Fin 3) (Fin 3) ℝ) ∧
      Kp ≠ (γ : Matrix (Fin 3) (Fin 3) ℝ) * Kq * (↑γ⁻¹ : Matrix (Fin 3) (Fin 3) ℝ) := by
  intro Γ g γ z₀ T MAmb Mp Mq Ψ Kp Kq
  have hz₀ : ∑ i : Fin 3, z₀ i ^ 2 = 1 := by rw [Fin.sum_univ_three]; norm_num [z₀]
  have hCube : IsCompact (Set.pi Set.univ (fun _ : Fin 3 ↦ Set.Icc (-1 : ℝ) 1)) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hMAmb_compact : IsCompact MAmb := by
    refine (hCube.prod hCube).of_isClosed_subset ?_ fun ⟨z, x⟩ ⟨hz, hx⟩ ↦
      ⟨fun i _ ↦ ⟨by nlinarith [sq_le_one_of_sum_sq_eq_one hz i, sq_nonneg (z i + 1)],
        by nlinarith [sq_le_one_of_sum_sq_eq_one hz i, sq_nonneg (z i - 1)]⟩, fun i _ ↦ hx i⟩
    change IsClosed ({p : (Fin 3 → ℝ) × (Fin 3 → ℝ) | ∑ i : Fin 3, p.1 i ^ 2 = 1} ∩
      {p | ∀ i : Fin 3, p.2 i ∈ Set.Icc (-1) 1})
    refine (isClosed_eq ?_ continuous_const).inter ?_
    · rw [show (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ ∑ i : Fin 3, p.1 i ^ 2) =
        fun p ↦ p.1 0 ^ 2 + p.1 1 ^ 2 + p.1 2 ^ 2 from funext fun _ ↦ Fin.sum_univ_three _]
      exact ((((continuous_apply 0).comp continuous_fst).pow 2).add
        (((continuous_apply 1).comp continuous_fst).pow 2)).add
        (((continuous_apply 2).comp continuous_fst).pow 2)
    · rw [show {p : (Fin 3 → ℝ) × (Fin 3 → ℝ) | ∀ i : Fin 3, p.2 i ∈ Set.Icc (-1 : ℝ) 1} =
        ⋂ i : Fin 3, {p | p.2 i ∈ Set.Icc (-1 : ℝ) 1} by ext; simp]
      exact isClosed_iInter fun i ↦ isClosed_Icc.preimage ((continuous_apply i).comp continuous_snd)
  have hMAmb_inv : IsPositivelyInvariant T MAmb := isPositivelyInvariant_iff_mapsTo.mpr <| by
    rintro ⟨z, x⟩ ⟨hz, hx⟩; refine ⟨hz, fun i ↦ ?_⟩; obtain ⟨hxlo, hxhi⟩ := hx i
    have hle := sq_le_one_of_sum_sq_eq_one hz i; have hnn := sq_nonneg (z i)
    exact ⟨by dsimp [T]; nlinarith, by dsimp [T]; nlinarith⟩
  have hT_equiv : MulAction.IsEquivariant (Equiv.Perm (Fin 3))ᵈᵐᵃ T :=
    fun _ _ ↦ Prod.ext rfl rfl
  have hΨ_equiv : ∀ (h : (Equiv.Perm (Fin 3))ᵈᵐᵃ) (p : (Fin 3 → ℝ) × (Fin 3 → ℝ)),
      Ψ (h • p) = (Γ h : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ Ψ p :=
    fun h p ↦ (domMulActPermRep_mulVec h p.2).symm
  have hMp_sub : Mp ⊆ MAmb := by
    rintro ⟨z, x⟩ ⟨hz, hx⟩; rw [Set.mem_singleton_iff] at hz; subst hz
    exact ⟨hz₀, fun i ↦ hx i trivial⟩
  have hMq_sub : Mq ⊆ MAmb := by
    rintro _ ⟨⟨z, x⟩, hzx, rfl⟩; obtain ⟨hz, hx⟩ := hMp_sub hzx
    exact ⟨by simpa [DomMulAct.smul_apply] using
      (Equiv.sum_comp (DomMulAct.mk.symm g) (fun i : Fin 3 ↦ z i ^ 2)).trans hz,
      fun i ↦ hx (DomMulAct.mk.symm g i)⟩
  have hMp_compact : IsCompact Mp := isCompact_singleton.prod hCube
  have hKp : IsKoopmanInvariantOn T Mp Ψ Kp := by
    refine isKoopmanInvariantOn_iff.mpr ⟨isPositivelyInvariant_iff_mapsTo.mpr ?_, ?_⟩
    · rintro ⟨z, x⟩ ⟨hz, hx⟩; rw [Set.mem_singleton_iff] at hz; subst hz
      exact ⟨rfl, fun i _ ↦ (hMAmb_inv.apply_mem ⟨hz₀, fun j ↦ hx j trivial⟩).2 i⟩
    · rintro ⟨z, x⟩ ⟨hz, _⟩; rw [Set.mem_singleton_iff] at hz; subst hz
      funext i; simp [T, Ψ, Kp, Matrix.mulVec_diagonal]
  have hKq := isKoopmanInvariantOn_mul_conj_inv_smul Γ g hT_equiv hΨ_equiv hKp
  have hspan_p : Submodule.span ℝ (Ψ '' Mp) = ⊤ :=
    (Submodule.eq_top_iff_forall_basis_mem (Pi.basisFun ℝ (Fin 3))).mpr fun i ↦
      Submodule.subset_span ⟨(z₀, Pi.basisFun ℝ (Fin 3) i),
        ⟨rfl, fun j _ ↦ by rcases eq_or_ne j i with h | h <;> simp [Pi.basisFun_apply, h]⟩, rfl⟩
  have hspan_q : Submodule.span ℝ (Ψ '' Mq) = ⊤ :=
    (Submodule.eq_top_iff_forall_basis_mem (Pi.basisFun ℝ (Fin 3))).mpr fun i ↦ by
      have hp : (z₀, g⁻¹ • Pi.basisFun ℝ (Fin 3) i) ∈ Mp := ⟨rfl, fun j _ ↦ by
        let k : Fin 3 := DomMulAct.mk.symm g⁻¹ j
        change Pi.basisFun ℝ (Fin 3) i k ∈ Set.Icc (-1 : ℝ) 1
        rcases eq_or_ne k i with h | h <;> simp [Pi.basisFun_apply, h]⟩
      exact Submodule.subset_span ⟨g • (z₀, g⁻¹ • Pi.basisFun ℝ (Fin 3) i), ⟨_, hp, rfl⟩,
        by simp [Ψ]⟩
  refine ⟨hMAmb_compact, hMAmb_inv, continuous_fst.prodMk <| continuous_pi fun i ↦
    (continuous_const.mul (((continuous_apply i).comp continuous_fst).pow 2)).mul
      ((continuous_apply i).comp continuous_snd), continuous_snd, hT_equiv, hΨ_equiv, hMp_sub,
    hMq_sub, hMp_compact, hMp_compact.image <|
      (continuous_pi fun i ↦ (continuous_apply (DomMulAct.mk.symm g i)).comp continuous_fst).prodMk
      (continuous_pi fun i ↦ (continuous_apply (DomMulAct.mk.symm g i)).comp continuous_snd),
    hKp, hKq, hspan_p, hspan_q,
    fun _ hK' ↦ eq_of_isKoopmanInvariantOn_of_span_eq_top hK' hKp hspan_p,
    fun _ hK' ↦ eq_of_isKoopmanInvariantOn_of_span_eq_top hK' hKq hspan_q,
    eq_inv_mul_conj_of_equivariant hT_equiv (mapsTo_image (g • ·) Mp)
      hKp hKq (fun p _ ↦ hΨ_equiv g p) hspan_p, fun hbad ↦ ?_⟩
  let oneVec : Fin 3 → ℝ := fun _ ↦ 1
  have hγinv_one : (↑γ⁻¹ : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ oneVec = oneVec := by
    rw [show (↑γ⁻¹ : Matrix (Fin 3) (Fin 3) ℝ) = (Γ g⁻¹ : Matrix (Fin 3) (Fin 3) ℝ) from
      congr_arg Units.val (map_inv Γ g).symm, domMulActPermRep_mulVec]; rfl
  have hKq_one : Kq *ᵥ oneVec = g • (Kp *ᵥ oneVec) := by
    change ((Γ g : Matrix (Fin 3) (Fin 3) ℝ) * Kp * (↑γ⁻¹ : Matrix (Fin 3) (Fin 3) ℝ)) *ᵥ oneVec = _
    rw [← mulVec_mulVec, ← mulVec_mulVec, hγinv_one, domMulActPermRep_mulVec]
  have hKp_one : Kp *ᵥ oneVec = g • (g • (Kp *ᵥ oneVec)) := by
    conv_lhs => rw [hbad]
    change ((Γ g : Matrix (Fin 3) (Fin 3) ℝ) * Kq * (↑γ⁻¹ : Matrix (Fin 3) (Fin 3) ℝ)) *ᵥ oneVec = _
    rw [← mulVec_mulVec, ← mulVec_mulVec, hγinv_one, hKq_one, domMulActPermRep_mulVec]
  have h1 := congr_fun hKp_one 1
  simp only [Kp, oneVec, Matrix.mulVec_diagonal, DomMulAct.smul_apply, g,
    Equiv.symm_apply_apply, z₀] at h1
  norm_num [Equiv.swap_apply_def] at h1

/-- Concrete three-component symmetry-orbit instantiation of `equivariantStitchedKoopman`. -/
theorem equivariantStitchedKoopman_three_orbit_witness :
    let Γ := domMulActPermRep (Fin 3) ℝ
    let g₀ := DomMulAct.mk (Equiv.swap 0 1 * Equiv.swap 1 2 : Equiv.Perm (Fin 3))
    let g : Fin 3 → (Equiv.Perm (Fin 3))ᵈᵐᵃ := fun i ↦ g₀ ^ (i : ℕ)
    let z₀ : Fin 3 → ℝ := ![2 / 3, 1 / 3, 2 / 3]; let Ψ := Prod.snd
    let T : (Fin 3 → ℝ) × (Fin 3 → ℝ) → (Fin 3 → ℝ) × (Fin 3 → ℝ) :=
      fun p ↦ (p.1, fun i ↦ (1 / 2 : ℝ) * p.1 i ^ 2 * p.2 i)
    let M₀ : Set ((Fin 3 → ℝ) × (Fin 3 → ℝ)) :=
      ({z₀} : Set (Fin 3 → ℝ)) ×ˢ Set.pi Set.univ (fun _ ↦ Set.Icc (-1 : ℝ) 1)
    let M : Fin 3 → Set ((Fin 3 → ℝ) × (Fin 3 → ℝ)) := fun i ↦ (g i • ·) '' M₀
    let K₀ := Matrix.diagonal (fun i : Fin 3 ↦ (1 / 2 : ℝ) * z₀ i ^ 2)
    (∀ i : Fin 3, (M i).Nonempty) ∧ Pairwise (Disjoint on M) ∧
      IsKoopmanInvariantOn T (⋃ i : Fin 3, M i) (stitchedObservable M (fun _ ↦ Ψ))
        (equivariantStitchedKoopman Γ g K₀) ∧
      ∀ k : ℕ, koopmanPredError T (⋃ i : Fin 3, M i) (stitchedObservable M (fun _ ↦ Ψ))
        (equivariantStitchedKoopman Γ g K₀) k = 0 := by
  intro Γ g₀ g z₀ Ψ T M₀ M K₀; have hce := theorem10_counterexample_conjugation_order
  have hdisj : Pairwise (Disjoint on M) := by
    intro i j hij; rw [Function.onFun, Set.disjoint_left]
    rintro _ ⟨⟨_, _⟩, ⟨rfl, _⟩, rfl⟩ ⟨⟨_, _⟩, ⟨rfl, _⟩, heq⟩
    have hz : g i • z₀ = g j • z₀ := congr_arg Prod.fst heq.symm
    have hpair : (g i • z₀) 0 = (g j • z₀) 0 ∧ (g i • z₀) 1 = (g j • z₀) 1 :=
      ⟨congr_fun hz 0, congr_fun hz 1⟩
    fin_cases i <;> fin_cases j <;> (first | exact hij rfl |
      norm_num [g, g₀, z₀, sq, DomMulAct.mk_mul, DomMulAct.smul_apply, Equiv.swap_apply_def]
        at hpair)
  exact ⟨fun i ↦ ⟨g i • (z₀, 0), (z₀, 0), ⟨rfl, fun _ _ ↦ by norm_num⟩, rfl⟩, hdisj,
    isKoopmanInvariantOn_equivariantStitchedKoopman Γ g hdisj (fun _ ↦ rfl) hce.2.2.2.2.1
      hce.2.2.2.2.2.1 hce.2.2.2.2.2.2.2.2.2.2.1,
    koopmanPredError_equivariantStitchedKoopman_eq_zero Γ g hdisj (fun _ ↦ rfl) hce.2.2.2.2.1
      hce.2.2.2.2.2.1 hce.2.2.2.2.2.2.2.2.2.2.1⟩
end CounterexamplesAndWitnesses
end Papers.arxiv_2106_15678
