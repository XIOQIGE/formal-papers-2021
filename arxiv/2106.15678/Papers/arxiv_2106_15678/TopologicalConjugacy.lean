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

public import PaperLib.Topology.Homeomorph.Conjugacy
public import Mathlib.Algebra.Module.Equiv.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Papers.arxiv_2106_15678.Defs

import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Topology.Algebra.ConstMulAction

/-!
# Topologically Conjugate Dynamical Systems and Koopman Operator Theory

This module formalizes Section 5 (*Topologically Conjugate Dynamical Systems*) of
Sai Pushpak Nandanoori, Subhrajit Sinha, and Enoch Yeung, *Data-Driven Operator Theoretic
Methods for Phase Space Learning and Analysis* (`arXiv:2106.15678v1`), under standard Lean
axioms:

1. **Topological conjugacy and invariant phase-space transport** (`Sections/TC_systems.tex`,
   Definition 12 and lines 4, 185–186): composition characterization `T₁ = h ∘ T₂ ∘ h⁻¹`,
   iterate intertwining, order isomorphism of positively invariant subsets, transport of discrete
   `ω`-limit attractor sets, fixed points, and periodic orbits, and topological conjugacy of
   symmetry-related invariant subsets in `G`-equivariant systems.
2. **Observable pullbacks, Koopman intertwining, basis matrix equality, and EDMD invariance**
   (`Sections/TC_systems.tex`, Theorem 13, `\label{thm:observable_functions_TC}`, and Figure 4):
   linear and continuous-algebra pullbacks `LinearEquiv.funCongrLeft 𝕜 E h.toEquiv` and
   `pullbackContinuousAlgEquiv`, operator intertwining for
   `Dynamics.Semigroup.discreteKoopmanLinearMap` and `ContinuousMap.compRightAlgHom`, exact matrix
   representation equality `U_Ψ = U_Θ`
   (`toMatrix_discreteKoopmanLinearMap_restrict_eq_pullbackBasis`), preservation of
   `IsKoopmanInvariantOn` and `koopmanPredError`, and invariance of `edmdSnapshotOperator`.
3. **Bijection of Koopman eigenvalues, eigenfunctions, and geometric multiplicities**
   (`Sections/TC_systems.tex`, Proposition 14, `\label{prop:eigenfunctions_TC}`): eigenspace
   linear equivalences `eigenspaceEquivOfTopologicalConjugacy` and
   `continuousEigenspaceEquivOfTopologicalConjugacy`, eigenvector and eigenvalue bijections, and
   equality of geometric multiplicities (`Module.rank` and `Module.finrank`).
4. **Preservation and uniqueness of Koopman modes** (`Sections/TC_systems.tex`, Proposition 15,
   `\label{prop:Koopman_modes_TC}`): equivalence of `IsKoopmanModeExpansion` with identical mode
   vectors `ϑ`, conjugate trajectory expansion, linear-independence preservation, and uniqueness
   `ϑ₁ = ϑ₂` for linearly independent eigenfunction dictionaries.

## Main declarations

- `Papers.arxiv_2106_15678.isTopologicalConjugacy_paper_iff`,
  `Papers.arxiv_2106_15678.positivelyInvariantOrderIso`,
  `Papers.arxiv_2106_15678.isTopologicalConjugacy_equivariantInvariantSubspace`
- `Papers.arxiv_2106_15678.pullbackContinuousAlgEquiv`,
  `Papers.arxiv_2106_15678.pullbackBasis`,
  `Papers.arxiv_2106_15678.toMatrix_discreteKoopmanLinearMap_restrict_eq_pullbackBasis`,
  `Papers.arxiv_2106_15678.isKoopmanInvariantOn_conjugacy_iff`,
  `Papers.arxiv_2106_15678.edmdSnapshotOperator_comp_homeomorph`
- `Papers.arxiv_2106_15678.eigenspaceEquivOfTopologicalConjugacy`,
  `Papers.arxiv_2106_15678.continuousEigenspaceEquivOfTopologicalConjugacy`,
  `Papers.arxiv_2106_15678.hasEigenvector_discreteKoopmanLinearMap_conjugacy_iff`,
  `Papers.arxiv_2106_15678.hasEigenvalue_discreteKoopmanLinearMap_conjugacy_iff`,
  `Papers.arxiv_2106_15678.rank_eigenspace_discreteKoopmanLinearMap_eq`
- `Papers.arxiv_2106_15678.isKoopmanModeExpansion_conjugacy_iff`,
  `Papers.arxiv_2106_15678.iterate_koopmanModeExpansion_conjugacy`,
  `Papers.arxiv_2106_15678.koopmanModes_unique_of_linearIndependent`

## Source correspondence

- `Sections/TC_systems.tex:7-9` (Definition 12): `isTopologicalConjugacy_paper_iff`,
  `isTopologicallyConjugate_paper_iff`, `isTopologicalConjugacy_apply_eq`,
  `isTopologicalConjugacy_iterate_apply`.
- `Sections/TC_systems.tex:4, 185-186` (invariant subsets, attractors, equivariant subspaces):
  `isPositivelyInvariant_preimage_conjugacy_iff`, `positivelyInvariantOrderIso`,
  `discreteOmegaLimit_conjugacy_eq`, `fixedPoints_conjugacy_eq`, `periodicPts_conjugacy_eq`,
  `IsPositivelyInvariant.smul_image_of_equivariant`, `equivariantInvariantSubspaceHomeomorph`,
  `isTopologicalConjugacy_equivariantInvariantSubspace`.
- `Sections/TC_systems.tex:31-62` (Theorem 13, `\label{thm:observable_functions_TC}`, Figure 4):
  `LinearEquiv.funCongrLeft`, `pullbackContinuousAlgEquiv`,
  `discreteKoopmanLinearMap_comp_homeomorph_apply`,
  `funCongrLeft_comp_discreteKoopmanLinearMap`, `funCongrLeft_symm_conj_discreteKoopmanLinearMap`,
  `pullbackContinuousAlgEquiv_comp_compRightAlgHom`,
  `compRightAlgHom_comp_homeomorph_apply`, `pullbackBasis`,
  `toMatrix_discreteKoopmanLinearMap_restrict_eq_pullbackBasis`,
  `isKoopmanInvariantOn_conjugacy_iff`,
  `koopmanPredError_conjugacy_eq`, `edmdSnapshotOperator_comp_homeomorph`,
  `edmdSnapshotOperator_trajectory_conjugacy_eq`.
- `Sections/TC_systems.tex:69-98` (Proposition 14, `\label{prop:eigenfunctions_TC}`):
  `mem_eigenspace_discreteKoopmanLinearMap_conjugacy_iff`, `eigenspaceEquivOfTopologicalConjugacy`,
  `continuousEigenspaceEquivOfTopologicalConjugacy`,
  `hasEigenvector_discreteKoopmanLinearMap_conjugacy_iff`,
  `hasEigenvector_compRightAlgHom_conjugacy_iff`,
  `hasEigenvalue_discreteKoopmanLinearMap_conjugacy_iff`,
  `eigenvaluesEquivOfTopologicalConjugacy`,
  `lift_rank_eigenspace_discreteKoopmanLinearMap_eq`, `rank_eigenspace_discreteKoopmanLinearMap_eq`,
  `finrank_eigenspace_discreteKoopmanLinearMap_eq`,
  `hasEigenvalue_compRightAlgHom_conjugacy_iff`.
- `Sections/TC_systems.tex:109-135` (Proposition 15, `\label{prop:Koopman_modes_TC}`):
  `isKoopmanModeExpansion_conjugacy_iff`, `iterate_koopmanModeExpansion_conjugacy`,
  `koopmanModeExpansion_finset_iterate_conjugacy`, `linearIndependent_comp_homeomorph_iff`,
  `koopmanModes_unique_of_linearIndependent_pi`, `koopmanModes_unique_of_linearIndependent`.

## Formalization Notes

None in Section 5.
-/

public section

namespace Papers.arxiv_2106_15678

open Dynamics.Semigroup Function Matrix Set

/-! ### 1. Topological Conjugacy & Invariant Phase-Space Structure (`Definition 12`) -/

section TopologicalConjugacyAndInvariants

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]

/-- Characterization of a topological conjugacy `h : N ≃ₜ M` from `T₂ : N → N` to `T₁ : M → M`
via the composition identity `T₁ = ⇑h ∘ T₂ ∘ ⇑h.symm`. -/
theorem isTopologicalConjugacy_paper_iff {T₁ : M → M} {T₂ : N → N} (h : N ≃ₜ M) :
    h.IsTopologicalConjugacy T₂ T₁ ↔ T₁ = ⇑h ∘ T₂ ∘ ⇑h.symm :=
  Homeomorph.isTopologicalConjugacy_iff_comp_symm

/-- Two discrete-time dynamical systems `T₁ : M → M` and `T₂ : N → N` are topologically conjugate
if and only if there exists a homeomorphism `h : N ≃ₜ M` satisfying `T₁ = ⇑h ∘ T₂ ∘ ⇑h.symm`. -/
theorem isTopologicallyConjugate_paper_iff {T₁ : M → M} {T₂ : N → N} :
    Dynamics.IsTopologicallyConjugate T₁ T₂ ↔ ∃ h : N ≃ₜ M, T₁ = ⇑h ∘ T₂ ∘ ⇑h.symm :=
  ⟨fun ⟨k, hk⟩ ↦ ⟨k.symm, Homeomorph.isTopologicalConjugacy_iff_comp_symm.mp hk.symm⟩,
   fun ⟨h, hh⟩ ↦ ⟨h.symm, (Homeomorph.isTopologicalConjugacy_iff_comp_symm.mpr hh).symm⟩⟩

/-- Pointwise intertwining `T₁ (h y) = h (T₂ y)` along a topological conjugacy `h : N ≃ₜ M`. -/
theorem isTopologicalConjugacy_apply_eq {T₁ : M → M} {T₂ : N → N} {h : N ≃ₜ M}
    (hh : h.IsTopologicalConjugacy T₂ T₁) (y : N) : T₁ (h y) = h (T₂ y) :=
  (hh.eq y).symm

/-- Multi-step trajectory intertwining `T₁^[t] (h y) = h (T₂^[t] y)` along forward iterates. -/
theorem isTopologicalConjugacy_iterate_apply {T₁ : M → M} {T₂ : N → N} {h : N ≃ₜ M}
    (hh : h.IsTopologicalConjugacy T₂ T₁) (t : ℕ) (y : N) : T₁^[t] (h y) = h (T₂^[t] y) :=
  ((hh.iterate t).eq y).symm

/-- Equivalence of positive invariance of `Q ⊆ M` under `T₁` and of `h ⁻¹' Q ⊆ N` under `T₂`. -/
theorem isPositivelyInvariant_preimage_conjugacy_iff {T₁ : M → M} {T₂ : N → N} {h : N ≃ₜ M}
    (hh : h.IsTopologicalConjugacy T₂ T₁) (Q : Set M) :
    IsPositivelyInvariant T₁ Q ↔ IsPositivelyInvariant T₂ (h ⁻¹' Q) := by
  rw [isPositivelyInvariant_iff_mapsTo, isPositivelyInvariant_iff_mapsTo]
  refine ⟨fun hQ y hy ↦ ?_, fun hQ x hx ↦ ?_⟩
  · change h (T₂ y) ∈ Q; rw [hh.eq y]; exact hQ hy
  · simpa [hh.eq (h.symm x)] using hQ (show h.symm x ∈ h ⁻¹' Q by simp [hx])

/-- Equivalence of positive invariance of `R ⊆ N` under `T₂` and of `h '' R ⊆ M` under `T₁`. -/
theorem isPositivelyInvariant_image_conjugacy_iff {T₁ : M → M} {T₂ : N → N} {h : N ≃ₜ M}
    (hh : h.IsTopologicalConjugacy T₂ T₁) (R : Set N) :
    IsPositivelyInvariant T₂ R ↔ IsPositivelyInvariant T₁ (h '' R) := by
  rw [isPositivelyInvariant_preimage_conjugacy_iff hh (h '' R), h.injective.preimage_image]

/-- Order isomorphism between the lattices of positively invariant subsets of `T₁` on `M` and of
`T₂` on `N` induced by preimage and image along a topological conjugacy `h : N ≃ₜ M`. -/
def positivelyInvariantOrderIso {T₁ : M → M} {T₂ : N → N} {h : N ≃ₜ M}
    (hh : h.IsTopologicalConjugacy T₂ T₁) :
    {Q : Set M // IsPositivelyInvariant T₁ Q} ≃o {R : Set N // IsPositivelyInvariant T₂ R} where
  toFun Q := ⟨h ⁻¹' Q.1, (isPositivelyInvariant_preimage_conjugacy_iff hh Q.1).mp Q.2⟩
  invFun R := ⟨h '' R.1, (isPositivelyInvariant_image_conjugacy_iff hh R.1).mp R.2⟩
  left_inv Q := Subtype.ext (h.surjective.image_preimage Q.1)
  right_inv R := Subtype.ext (h.injective.preimage_image R.1)
  map_rel_iff' := h.surjective.preimage_subset_preimage_iff

/-- Underlying subset of `positivelyInvariantOrderIso hh Q`. -/
@[simp] lemma coe_positivelyInvariantOrderIso_apply {T₁ : M → M} {T₂ : N → N} {h : N ≃ₜ M}
    (hh : h.IsTopologicalConjugacy T₂ T₁) (Q : {Q : Set M // IsPositivelyInvariant T₁ Q}) :
    (positivelyInvariantOrderIso hh Q : Set N) = h ⁻¹' (Q : Set M) := by rfl

/-- Underlying subset of `(positivelyInvariantOrderIso hh).symm R`. -/
@[simp] lemma coe_positivelyInvariantOrderIso_symm_apply {T₁ : M → M} {T₂ : N → N} {h : N ≃ₜ M}
    (hh : h.IsTopologicalConjugacy T₂ T₁) (R : {R : Set N // IsPositivelyInvariant T₂ R}) :
    ((positivelyInvariantOrderIso hh).symm R : Set M) = h '' (R : Set N) := by rfl

/-- Exact transport of discrete `ω`-limit attractor sets `ω_{T₁}(h(y)) = h(ω_{T₂}(y))`. -/
theorem discreteOmegaLimit_conjugacy_eq {T₁ : M → M} {T₂ : N → N} {h : N ≃ₜ M}
    (hh : h.IsTopologicalConjugacy T₂ T₁) (y : N) :
    Dynamics.discreteOmegaLimit T₁ (h y) = h '' Dynamics.discreteOmegaLimit T₂ y :=
  (hh.image_discreteOmegaLimit y).symm

/-- Exact transport of fixed-point sets `Fix(T₁) = h(Fix(T₂))` under topological conjugacy. -/
theorem fixedPoints_conjugacy_eq {T₁ : M → M} {T₂ : N → N} {h : N ≃ₜ M}
    (hh : h.IsTopologicalConjugacy T₂ T₁) : fixedPoints T₁ = h '' fixedPoints T₂ :=
  hh.image_fixedPoints.symm

/-- Exact transport of periodic-point sets `Per(T₁) = h(Per(T₂))` under topological conjugacy. -/
theorem periodicPts_conjugacy_eq {T₁ : M → M} {T₂ : N → N} {h : N ≃ₜ M}
    (hh : h.IsTopologicalConjugacy T₂ T₁) : periodicPts T₁ = h '' periodicPts T₂ :=
  hh.image_periodicPts.symm

/-- In a `G`-equivariant system `T : X → X`, every group translate `(g • ·) '' Q` of a positively
invariant subset `Q` is positively invariant. -/
theorem IsPositivelyInvariant.smul_image_of_equivariant {G X : Type*} [Group G] [MulAction G X]
    {T : X → X} {Q : Set X} (hQ : IsPositivelyInvariant T Q) (hT : MulAction.IsEquivariant G T)
    (g : G) : IsPositivelyInvariant T ((g • ·) '' Q) := by
  rw [isPositivelyInvariant_iff_mapsTo]
  rintro _ ⟨x, hx, rfl⟩
  exact hT g x ▸ ⟨T x, hQ.apply_mem hx, rfl⟩

/-- Subspace homeomorphism `Q ≃ₜ (g • ·) '' Q` induced by a continuous group action element `g`. -/
def equivariantInvariantSubspaceHomeomorph {G X : Type*} [Group G] [TopologicalSpace X]
    [MulAction G X] [ContinuousConstSMul G X] (Q : Set X) (g : G) : Q ≃ₜ ((g • ·) '' Q) :=
  (Homeomorph.smul g).image Q

/-- Underlying point of `equivariantInvariantSubspaceHomeomorph Q g x`. -/
@[simp] lemma coe_equivariantInvariantSubspaceHomeomorph_apply {G X : Type*} [Group G]
    [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X] (Q : Set X) (g : G) (x : Q) :
    (equivariantInvariantSubspaceHomeomorph Q g x : X) = g • (x : X) := by rfl

/-- In a `G`-equivariant system with continuous `G`-action, the restricted dynamical systems on
any positively invariant subset `Q` and `(g • ·) '' Q` are topologically conjugate. -/
theorem isTopologicalConjugacy_equivariantInvariantSubspace {G X : Type*} [Group G]
    [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X] {T : X → X} {Q : Set X}
    (hQ : IsPositivelyInvariant T Q) (hT : MulAction.IsEquivariant G T) (g : G) :
    (equivariantInvariantSubspaceHomeomorph Q g).IsTopologicalConjugacy
      hQ.restrictMap (hQ.smul_image_of_equivariant hT g).restrictMap := by
  intro x; ext; simp [hT g (x : X)]

end TopologicalConjugacyAndInvariants

/-! ### 2. Observable Pullback, Koopman Intertwining, Basis Matrix Equality & EDMD (`Theorem 13`) -/

section ObservableIntertwiningAndMatrixEquality

/-- Algebra isomorphism `C(M, 𝕜) ≃ₐ[𝕜] C(N, 𝕜)` pulling continuous observables back along `h`. -/
def pullbackContinuousAlgEquiv (𝕜 : Type*) [CommSemiring 𝕜] [TopologicalSpace 𝕜]
    [IsTopologicalSemiring 𝕜] {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    (h : N ≃ₜ M) : C(M, 𝕜) ≃ₐ[𝕜] C(N, 𝕜) where
  toFun ψ := ψ.comp (h : C(N, M))
  invFun θ := θ.comp (h.symm : C(M, N))
  left_inv ψ := by ext x; simp
  right_inv θ := by ext y; simp
  map_mul' _ _ := by ext y; rfl
  map_add' _ _ := by ext y; rfl
  commutes' _ := by ext y; rfl

/-- Pointwise evaluation of `pullbackContinuousAlgEquiv`. -/
@[simp] lemma pullbackContinuousAlgEquiv_apply (𝕜 : Type*) [CommSemiring 𝕜] [TopologicalSpace 𝕜]
    [IsTopologicalSemiring 𝕜] {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    (h : N ≃ₜ M) (ψ : C(M, 𝕜)) (y : N) : pullbackContinuousAlgEquiv 𝕜 h ψ y = ψ (h y) := by rfl

/-- Pointwise evaluation of `(pullbackContinuousAlgEquiv 𝕜 h).symm`. -/
@[simp] lemma pullbackContinuousAlgEquiv_symm_apply (𝕜 : Type*) [CommSemiring 𝕜]
    [TopologicalSpace 𝕜] [IsTopologicalSemiring 𝕜] {M N : Type*} [TopologicalSpace M]
    [TopologicalSpace N] (h : N ≃ₜ M) (θ : C(N, 𝕜)) (x : M) :
    (pullbackContinuousAlgEquiv 𝕜 h).symm θ x = θ (h.symm x) := by rfl

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]

/-- Pointwise Koopman intertwining `(U_{T₁} ψ)(h(y)) = (U_{T₂} (ψ ∘ h))(y)`. -/
theorem discreteKoopmanLinearMap_comp_homeomorph_apply (𝕜 : Type*) {E : Type*} [Semiring 𝕜]
    [AddCommMonoid E] [Module 𝕜 E] {T₁ : M → M} {T₂ : N → N} {h : N ≃ₜ M}
    (hh : h.IsTopologicalConjugacy T₂ T₁) (ψ : M → E) (y : N) :
    discreteKoopmanLinearMap 𝕜 T₁ ψ (h y) = discreteKoopmanLinearMap 𝕜 T₂ (ψ ∘ h) y := by
  rw [discreteKoopmanLinearMap_apply, discreteKoopmanLinearMap_apply, Function.comp_apply, hh.eq y]

/-- Multi-step Koopman intertwining `((U_{T₁}^t) ψ)(h(y)) = ((U_{T₂}^t) (ψ ∘ h))(y)`. -/
theorem discreteKoopmanLinearMap_pow_comp_homeomorph_apply (𝕜 : Type*) {E : Type*} [Semiring 𝕜]
    [AddCommMonoid E] [Module 𝕜 E] {T₁ : M → M} {T₂ : N → N} {h : N ≃ₜ M}
    (hh : h.IsTopologicalConjugacy T₂ T₁) (t : ℕ) (ψ : M → E) (y : N) :
    ((discreteKoopmanLinearMap 𝕜 T₁ ^ t) ψ) (h y) =
      ((discreteKoopmanLinearMap 𝕜 T₂ ^ t) (ψ ∘ h)) y := by
  rw [discreteKoopmanLinearMap_pow_apply, discreteKoopmanLinearMap_pow_apply,
    Function.comp_apply, (hh.iterate t).eq y]

/-- Operator intertwining between `discreteKoopmanLinearMap 𝕜 T₁` and
`discreteKoopmanLinearMap 𝕜 T₂` via `LinearEquiv.funCongrLeft`. -/
theorem funCongrLeft_comp_discreteKoopmanLinearMap (𝕜 E : Type*) [Semiring 𝕜] [AddCommMonoid E]
    [Module 𝕜 E] {T₁ : M → M} {T₂ : N → N} {h : N ≃ₜ M} (hh : h.IsTopologicalConjugacy T₂ T₁) :
    (LinearEquiv.funCongrLeft 𝕜 E h.toEquiv).toLinearMap ∘ₗ
        (discreteKoopmanLinearMap 𝕜 T₁ : (M → E) →ₗ[𝕜] (M → E)) =
      (discreteKoopmanLinearMap 𝕜 T₂ : (N → E) →ₗ[𝕜] (N → E)) ∘ₗ
        (LinearEquiv.funCongrLeft 𝕜 E h.toEquiv).toLinearMap := by
  ext ψ y; exact discreteKoopmanLinearMap_comp_homeomorph_apply 𝕜 hh ψ y

/-- Conjugation of `discreteKoopmanLinearMap 𝕜 T₁` by `LinearEquiv.funCongrLeft 𝕜 E h.toEquiv`
yields `discreteKoopmanLinearMap 𝕜 T₂`. -/
theorem funCongrLeft_conj_discreteKoopmanLinearMap (𝕜 E : Type*) [CommSemiring 𝕜] [AddCommMonoid E]
    [Module 𝕜 E] {T₁ : M → M} {T₂ : N → N} {h : N ≃ₜ M} (hh : h.IsTopologicalConjugacy T₂ T₁) :
    (LinearEquiv.funCongrLeft 𝕜 E h.toEquiv).conj
        (discreteKoopmanLinearMap 𝕜 T₁ : (M → E) →ₗ[𝕜] (M → E)) =
      discreteKoopmanLinearMap 𝕜 T₂ := by
  ext θ y
  change θ (h.symm (T₁ (h y))) = θ (T₂ y)
  rw [← hh.eq y, h.symm_apply_apply]

/-- Inverse conjugation of `discreteKoopmanLinearMap 𝕜 T₂` by
`(LinearEquiv.funCongrLeft 𝕜 E h.toEquiv).symm` recovers `discreteKoopmanLinearMap 𝕜 T₁`. -/
theorem funCongrLeft_symm_conj_discreteKoopmanLinearMap (𝕜 E : Type*) [CommSemiring 𝕜]
    [AddCommMonoid E] [Module 𝕜 E] {T₁ : M → M} {T₂ : N → N} {h : N ≃ₜ M}
    (hh : h.IsTopologicalConjugacy T₂ T₁) :
    (LinearEquiv.funCongrLeft 𝕜 E h.toEquiv).symm.conj
        (discreteKoopmanLinearMap 𝕜 T₂ : (N → E) →ₗ[𝕜] (N → E)) =
      discreteKoopmanLinearMap 𝕜 T₁ := by
  ext ψ x
  change ψ (h (T₂ (h.symm x))) = ψ (T₁ x)
  rw [hh.eq (h.symm x), h.apply_symm_apply]

/-- Intertwining of continuous Koopman algebra endomorphisms along `pullbackContinuousAlgEquiv`. -/
theorem pullbackContinuousAlgEquiv_comp_compRightAlgHom (𝕜 : Type*) [CommSemiring 𝕜]
    [TopologicalSpace 𝕜] [IsTopologicalSemiring 𝕜] {T₁ : C(M, M)} {T₂ : C(N, N)} {h : N ≃ₜ M}
    (hh : h.IsTopologicalConjugacy T₂ T₁) :
    (pullbackContinuousAlgEquiv 𝕜 h).toAlgHom.comp (ContinuousMap.compRightAlgHom 𝕜 𝕜 T₁) =
      (ContinuousMap.compRightAlgHom 𝕜 𝕜 T₂).comp (pullbackContinuousAlgEquiv 𝕜 h).toAlgHom := by
  ext ψ y; change ψ (T₁ (h y)) = ψ (h (T₂ y)); rw [hh.eq y]

/-- Pointwise continuous Koopman intertwining on `C(M, 𝕜)` and `C(N, 𝕜)`. -/
theorem compRightAlgHom_comp_homeomorph_apply (𝕜 : Type*) [CommSemiring 𝕜]
    [TopologicalSpace 𝕜] [IsTopologicalSemiring 𝕜] {T₁ : C(M, M)} {T₂ : C(N, N)} {h : N ≃ₜ M}
    (hh : h.IsTopologicalConjugacy T₂ T₁) (ψ : C(M, 𝕜)) (y : N) :
    ContinuousMap.compRightAlgHom 𝕜 𝕜 T₁ ψ (h y) =
      ContinuousMap.compRightAlgHom 𝕜 𝕜 T₂ (pullbackContinuousAlgEquiv 𝕜 h ψ) y := by
  change ψ (T₁ (h y)) = ψ (h (T₂ y)); rw [hh.eq y]

/-- Pullback of a `discreteKoopmanLinearMap 𝕜 T₁`-invariant subspace `W` is
`discreteKoopmanLinearMap 𝕜 T₂`-invariant. -/
theorem discreteKoopmanLinearMap_mem_map_funCongrLeft {𝕜 E : Type*} [Semiring 𝕜] [AddCommMonoid E]
    [Module 𝕜 E] {T₁ : M → M} {T₂ : N → N} {h : N ≃ₜ M} (hh : h.IsTopologicalConjugacy T₂ T₁)
    {W : Submodule 𝕜 (M → E)} (hW : ∀ ψ ∈ W, discreteKoopmanLinearMap 𝕜 T₁ ψ ∈ W) :
    ∀ θ ∈ W.map (LinearEquiv.funCongrLeft 𝕜 E h.toEquiv).toLinearMap,
      discreteKoopmanLinearMap 𝕜 T₂ θ ∈
        W.map (LinearEquiv.funCongrLeft 𝕜 E h.toEquiv).toLinearMap := by
  rintro _ ⟨ψ, hψ, rfl⟩
  refine ⟨discreteKoopmanLinearMap 𝕜 T₁ ψ, hW ψ hψ, ?_⟩
  ext y; exact discreteKoopmanLinearMap_comp_homeomorph_apply 𝕜 hh ψ y

/-- The pulled-back observable basis `Θ_i = Ψ_i ∘ h` on
`W.map (LinearEquiv.funCongrLeft 𝕜 E h.toEquiv)`. -/
noncomputable def pullbackBasis {𝕜 E ι : Type*} [Semiring 𝕜] [AddCommMonoid E] [Module 𝕜 E]
    (h : N ≃ₜ M) {W : Submodule 𝕜 (M → E)} (bΨ : Module.Basis ι 𝕜 W) :
    Module.Basis ι 𝕜 (W.map (LinearEquiv.funCongrLeft 𝕜 E h.toEquiv).toLinearMap) :=
  bΨ.map ((LinearEquiv.funCongrLeft 𝕜 E h.toEquiv).submoduleMap W)

/-- Underlying observable of the `i`-th pulled-back basis element `pullbackBasis h bΨ i`. -/
@[simp] lemma coe_pullbackBasis_apply {𝕜 E ι : Type*} [Semiring 𝕜] [AddCommMonoid E] [Module 𝕜 E]
    (h : N ≃ₜ M) {W : Submodule 𝕜 (M → E)} (bΨ : Module.Basis ι 𝕜 W) (i : ι) :
    ((pullbackBasis h bΨ i :
        W.map (LinearEquiv.funCongrLeft 𝕜 E h.toEquiv).toLinearMap) : N → E) =
      ((bΨ i : W) : M → E) ∘ h := by rfl

/-- Exact equality `U_Ψ = U_Θ` of the Koopman operator matrix representations on a
Koopman-invariant subspace `W` with respect to `bΨ` on `M` and `pullbackBasis h bΨ` on `N`. -/
theorem toMatrix_discreteKoopmanLinearMap_restrict_eq_pullbackBasis {𝕜 E ι : Type*}
    [CommSemiring 𝕜] [AddCommMonoid E] [Module 𝕜 E] [Fintype ι] [DecidableEq ι] {T₁ : M → M}
    {T₂ : N → N} {h : N ≃ₜ M} (hh : h.IsTopologicalConjugacy T₂ T₁) {W : Submodule 𝕜 (M → E)}
    (hW : ∀ ψ ∈ W, discreteKoopmanLinearMap 𝕜 T₁ ψ ∈ W) (bΨ : Module.Basis ι 𝕜 W) :
    LinearMap.toMatrix bΨ bΨ ((discreteKoopmanLinearMap 𝕜 T₁).restrict hW) =
      LinearMap.toMatrix (pullbackBasis h bΨ) (pullbackBasis h bΨ)
        ((discreteKoopmanLinearMap 𝕜 T₂).restrict
          (discreteKoopmanLinearMap_mem_map_funCongrLeft hh hW)) := by
  let eW := (LinearEquiv.funCongrLeft 𝕜 E h.toEquiv).submoduleMap W
  have hintertwine (w : W) :
      ((discreteKoopmanLinearMap 𝕜 T₂).restrict
        (discreteKoopmanLinearMap_mem_map_funCongrLeft hh hW)) (eW w) =
        eW (((discreteKoopmanLinearMap 𝕜 T₁).restrict hW) w) := by
    ext y; exact (discreteKoopmanLinearMap_comp_homeomorph_apply 𝕜 hh (w : M → E) y).symm
  ext i j; apply Eq.symm
  rw [LinearMap.toMatrix_apply, LinearMap.toMatrix_apply]
  change ((bΨ.map eW).repr
      (((discreteKoopmanLinearMap 𝕜 T₂).restrict
        (discreteKoopmanLinearMap_mem_map_funCongrLeft hh hW)) ((bΨ.map eW) j))) i = _
  rw [Module.Basis.map_apply, hintertwine, Module.Basis.map_repr, LinearEquiv.trans_apply,
    LinearEquiv.symm_apply_apply]

/-- Equivalence of exact local Koopman-invariant dictionaries `IsKoopmanInvariantOn` with the
same matrix `K` under pullback along a topological conjugacy `h : N ≃ₜ M`. -/
theorem isKoopmanInvariantOn_conjugacy_iff {𝕜 n : Type*} [Semiring 𝕜] [Fintype n]
    {T₁ : M → M} {T₂ : N → N} {h : N ≃ₜ M} (hh : h.IsTopologicalConjugacy T₂ T₁)
    (Q : Set M) (Ψ : M → n → 𝕜) (K : Matrix n n 𝕜) :
    IsKoopmanInvariantOn T₁ Q Ψ K ↔ IsKoopmanInvariantOn T₂ (h ⁻¹' Q) (Ψ ∘ h) K := by
  rw [isKoopmanInvariantOn_iff, isKoopmanInvariantOn_iff,
    isPositivelyInvariant_preimage_conjugacy_iff hh Q]
  refine and_congr_right fun _ ↦ ⟨fun hmap y hy ↦ ?_, fun hmap x hx ↦ ?_⟩
  · simpa [Function.comp_apply, hh.eq y] using hmap (h y) hy
  · simpa [Function.comp_apply, hh.eq (h.symm x)] using
      hmap (h.symm x) (show h.symm x ∈ h ⁻¹' Q by simp [hx])

/-- Equality of multi-step local Koopman prediction errors on `Q` and `h ⁻¹' Q` under pullback. -/
theorem koopmanPredError_conjugacy_eq {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {T₁ : M → M} {T₂ : N → N} {h : N ≃ₜ M} (hh : h.IsTopologicalConjugacy T₂ T₁)
    (Q : Set M) (Ψ : M → n → 𝕜) (K : Matrix n n 𝕜) (k : ℕ) :
    koopmanPredError T₁ Q Ψ K k = koopmanPredError T₂ (h ⁻¹' Q) (Ψ ∘ h) K k := by
  rw [koopmanPredError_def, koopmanPredError_def]
  congr 1; ext r
  exact ⟨fun ⟨x₀, hx₀, hr⟩ ↦ ⟨h.symm x₀, by simp [hx₀],
      by simpa [(hh.iterate k).eq (h.symm x₀)] using hr⟩,
    fun ⟨y₀, hy₀, hr⟩ ↦ ⟨h y₀, hy₀, by simpa [(hh.iterate k).eq y₀] using hr⟩⟩

/-- Snapshot observable matrices for `h ∘ y` with `Ψ` equal those for `y` with `Ψ ∘ h`. -/
theorem snapshotMatrix_comp_homeomorph {𝕜 m n : Type*} (h : N ≃ₜ M) (y : m → N)
    (Ψ : M → n → 𝕜) : snapshotMatrix (h ∘ y) Ψ = snapshotMatrix y (Ψ ∘ h) := by
  ext i j; simp [snapshotMatrix_apply]

/-- Equality of `edmdSnapshotOperator` on mapped snapshot pairs `(h ∘ yPr, h ∘ yFw)` with `Ψ`
and on `(yPr, yFw)` with `Ψ ∘ h`. -/
theorem edmdSnapshotOperator_comp_homeomorph {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m]
    [DecidableEq m] [Fintype n] [DecidableEq n] (h : N ≃ₜ M) (yPr yFw : m → N)
    (Ψ : M → n → 𝕜) :
    edmdSnapshotOperator (h ∘ yPr) (h ∘ yFw) Ψ = edmdSnapshotOperator yPr yFw (Ψ ∘ h) := by
  rw [edmdSnapshotOperator_def, edmdSnapshotOperator_def, snapshotMatrix_comp_homeomorph,
    snapshotMatrix_comp_homeomorph]

/-- One-step trajectory EDMD invariance along a topological conjugacy `h : N ≃ₜ M`. -/
theorem edmdSnapshotOperator_trajectory_conjugacy_eq {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m]
    [DecidableEq m] [Fintype n] [DecidableEq n] {T₁ : M → M} {T₂ : N → N} {h : N ≃ₜ M}
    (hh : h.IsTopologicalConjugacy T₂ T₁) (yPr : m → N) (Ψ : M → n → 𝕜) :
    edmdSnapshotOperator (h ∘ yPr) (T₁ ∘ h ∘ yPr) Ψ =
      edmdSnapshotOperator yPr (T₂ ∘ yPr) (Ψ ∘ h) := by
  have htraj : T₁ ∘ h ∘ yPr = h ∘ (T₂ ∘ yPr) := funext fun i ↦ (hh.eq (yPr i)).symm
  rw [htraj, edmdSnapshotOperator_comp_homeomorph]

end ObservableIntertwiningAndMatrixEquality

/-! ### 3. Bijection of Koopman Eigenvalues & Eigenfunctions (`Proposition 14`) -/

section EigenvaluesAndEigenfunctions

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]

/-- Membership of `φ` in the `μ`-eigenspace of `discreteKoopmanLinearMap 𝕜 T₁` is equivalent to
membership of `φ ∘ h` in the `μ`-eigenspace of `discreteKoopmanLinearMap 𝕜 T₂`. -/
theorem mem_eigenspace_discreteKoopmanLinearMap_conjugacy_iff {𝕜 : Type*} [CommRing 𝕜]
    {T₁ : M → M} {T₂ : N → N} {h : N ≃ₜ M} (hh : h.IsTopologicalConjugacy T₂ T₁)
    (μ : 𝕜) (φ : M → 𝕜) :
    φ ∈ Module.End.eigenspace (discreteKoopmanLinearMap 𝕜 T₁) μ ↔
      φ ∘ h ∈ Module.End.eigenspace (discreteKoopmanLinearMap 𝕜 T₂) μ := by
  rw [Module.End.mem_eigenspace_iff, Module.End.mem_eigenspace_iff]
  refine ⟨fun hφ ↦ funext fun y ↦ ?_, fun hφh ↦ funext fun x ↦ ?_⟩
  · simpa [hh.eq y] using congrFun hφ (h y)
  · simpa [hh.eq (h.symm x)] using congrFun hφh (h.symm x)

/-- Explicit `𝕜`-linear equivalence between the `μ`-eigenspaces of `discreteKoopmanLinearMap 𝕜 T₁`
and `discreteKoopmanLinearMap 𝕜 T₂` induced by pullback `φ ↦ φ ∘ h` along a topological conjugacy
`h : N ≃ₜ M`. -/
def eigenspaceEquivOfTopologicalConjugacy (𝕜 : Type*) [CommRing 𝕜]
    {T₁ : M → M} {T₂ : N → N} {h : N ≃ₜ M} (hh : h.IsTopologicalConjugacy T₂ T₁) (μ : 𝕜) :
    Module.End.eigenspace (discreteKoopmanLinearMap 𝕜 T₁ : (M → 𝕜) →ₗ[𝕜] (M → 𝕜)) μ ≃ₗ[𝕜]
      Module.End.eigenspace (discreteKoopmanLinearMap 𝕜 T₂ : (N → 𝕜) →ₗ[𝕜] (N → 𝕜)) μ where
  toFun φ := ⟨(φ : M → 𝕜) ∘ h,
    (mem_eigenspace_discreteKoopmanLinearMap_conjugacy_iff hh μ φ.1).mp φ.2⟩
  invFun θ := ⟨(θ : N → 𝕜) ∘ h.symm,
    (mem_eigenspace_discreteKoopmanLinearMap_conjugacy_iff hh.symm μ θ.1).mp θ.2⟩
  left_inv φ := by ext x; simp
  right_inv θ := by ext y; simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Underlying function of `eigenspaceEquivOfTopologicalConjugacy 𝕜 hh μ φ`. -/
@[simp] lemma coe_eigenspaceEquivOfTopologicalConjugacy_apply (𝕜 : Type*) [CommRing 𝕜]
    {T₁ : M → M} {T₂ : N → N} {h : N ≃ₜ M} (hh : h.IsTopologicalConjugacy T₂ T₁) (μ : 𝕜)
    (φ : Module.End.eigenspace (discreteKoopmanLinearMap 𝕜 T₁ : (M → 𝕜) →ₗ[𝕜] (M → 𝕜)) μ) :
    (eigenspaceEquivOfTopologicalConjugacy 𝕜 hh μ φ : N → 𝕜) = (φ : M → 𝕜) ∘ h := by rfl

/-- Underlying function of `(eigenspaceEquivOfTopologicalConjugacy 𝕜 hh μ).symm θ`. -/
@[simp] lemma coe_eigenspaceEquivOfTopologicalConjugacy_symm_apply (𝕜 : Type*) [CommRing 𝕜]
    {T₁ : M → M} {T₂ : N → N} {h : N ≃ₜ M} (hh : h.IsTopologicalConjugacy T₂ T₁) (μ : 𝕜)
    (θ : Module.End.eigenspace (discreteKoopmanLinearMap 𝕜 T₂ : (N → 𝕜) →ₗ[𝕜] (N → 𝕜)) μ) :
    ((eigenspaceEquivOfTopologicalConjugacy 𝕜 hh μ).symm θ : M → 𝕜) =
      (θ : N → 𝕜) ∘ h.symm := by rfl

/-- Explicit `𝕜`-linear equivalence between the continuous Koopman `μ`-eigenspaces of
`ContinuousMap.compRightAlgHom 𝕜 𝕜 T₁` on `C(M, 𝕜)` and
`ContinuousMap.compRightAlgHom 𝕜 𝕜 T₂` on `C(N, 𝕜)`. -/
def continuousEigenspaceEquivOfTopologicalConjugacy (𝕜 : Type*) [CommRing 𝕜]
    [TopologicalSpace 𝕜] [IsTopologicalRing 𝕜] {T₁ : C(M, M)} {T₂ : C(N, N)} {h : N ≃ₜ M}
    (hh : h.IsTopologicalConjugacy T₂ T₁) (μ : 𝕜) :
    Module.End.eigenspace (ContinuousMap.compRightAlgHom 𝕜 𝕜 T₁).toLinearMap μ ≃ₗ[𝕜]
      Module.End.eigenspace (ContinuousMap.compRightAlgHom 𝕜 𝕜 T₂).toLinearMap μ where
  toFun φ := ⟨pullbackContinuousAlgEquiv 𝕜 h φ.1, by
    rw [Module.End.mem_eigenspace_iff]; ext y
    change φ.1 (h (T₂ y)) = μ * φ.1 (h y)
    rw [hh.eq y]
    exact ContinuousMap.congr_fun (Module.End.mem_eigenspace_iff.mp φ.2) (h y)⟩
  invFun θ := ⟨(pullbackContinuousAlgEquiv 𝕜 h).symm θ.1, by
    rw [Module.End.mem_eigenspace_iff]; ext x
    change θ.1 (h.symm (T₁ x)) = μ * θ.1 (h.symm x)
    rw [hh.symm.eq x]
    exact ContinuousMap.congr_fun (Module.End.mem_eigenspace_iff.mp θ.2) (h.symm x)⟩
  left_inv φ := by ext x; simp
  right_inv θ := by ext y; simp
  map_add' _ _ := by ext y; rfl
  map_smul' _ _ := by ext y; rfl

/-- Pointwise evaluation of `continuousEigenspaceEquivOfTopologicalConjugacy`. -/
@[simp] lemma continuousEigenspaceEquivOfTopologicalConjugacy_apply (𝕜 : Type*) [CommRing 𝕜]
    [TopologicalSpace 𝕜] [IsTopologicalRing 𝕜] {T₁ : C(M, M)} {T₂ : C(N, N)} {h : N ≃ₜ M}
    (hh : h.IsTopologicalConjugacy T₂ T₁) (μ : 𝕜)
    (φ : Module.End.eigenspace (ContinuousMap.compRightAlgHom 𝕜 𝕜 T₁).toLinearMap μ) (y : N) :
    (continuousEigenspaceEquivOfTopologicalConjugacy 𝕜 hh μ φ : C(N, 𝕜)) y =
      (φ : C(M, 𝕜)) (h y) := by rfl

/-- Pointwise evaluation of `(continuousEigenspaceEquivOfTopologicalConjugacy 𝕜 hh μ).symm`. -/
@[simp] lemma continuousEigenspaceEquivOfTopologicalConjugacy_symm_apply (𝕜 : Type*) [CommRing 𝕜]
    [TopologicalSpace 𝕜] [IsTopologicalRing 𝕜] {T₁ : C(M, M)} {T₂ : C(N, N)} {h : N ≃ₜ M}
    (hh : h.IsTopologicalConjugacy T₂ T₁) (μ : 𝕜)
    (θ : Module.End.eigenspace (ContinuousMap.compRightAlgHom 𝕜 𝕜 T₂).toLinearMap μ) (x : M) :
    ((continuousEigenspaceEquivOfTopologicalConjugacy 𝕜 hh μ).symm θ : C(M, 𝕜)) x =
      (θ : C(N, 𝕜)) (h.symm x) := by rfl

/-- One-to-one eigenfunction correspondence: `φ : M → 𝕜` is a Koopman eigenfunction of `T₁` with
eigenvalue `μ` if and only if `φ ∘ h : N → 𝕜` is a Koopman eigenfunction of `T₂` with `μ`. -/
theorem hasEigenvector_discreteKoopmanLinearMap_conjugacy_iff {𝕜 : Type*} [CommRing 𝕜]
    {T₁ : M → M} {T₂ : N → N} {h : N ≃ₜ M} (hh : h.IsTopologicalConjugacy T₂ T₁)
    {μ : 𝕜} {φ : M → 𝕜} :
    Module.End.HasEigenvector (discreteKoopmanLinearMap 𝕜 T₁) μ φ ↔
      Module.End.HasEigenvector (discreteKoopmanLinearMap 𝕜 T₂) μ (φ ∘ h) := by
  rw [Module.End.hasEigenvector_iff, Module.End.hasEigenvector_iff,
    mem_eigenspace_discreteKoopmanLinearMap_conjugacy_iff hh μ φ]
  refine and_congr_right fun _ ↦ not_iff_not.mpr ?_
  change φ = 0 ↔ LinearEquiv.funCongrLeft 𝕜 𝕜 h.toEquiv φ = 0
  exact (map_eq_zero_iff (LinearEquiv.funCongrLeft 𝕜 𝕜 h.toEquiv)
    (LinearEquiv.funCongrLeft 𝕜 𝕜 h.toEquiv).injective).symm

/-- Continuous Koopman eigenfunction correspondence along `pullbackContinuousAlgEquiv`. -/
theorem hasEigenvector_compRightAlgHom_conjugacy_iff {𝕜 : Type*} [CommRing 𝕜]
    [TopologicalSpace 𝕜] [IsTopologicalRing 𝕜] {T₁ : C(M, M)} {T₂ : C(N, N)} {h : N ≃ₜ M}
    (hh : h.IsTopologicalConjugacy T₂ T₁) {μ : 𝕜} {φ : C(M, 𝕜)} :
    Module.End.HasEigenvector (ContinuousMap.compRightAlgHom 𝕜 𝕜 T₁).toLinearMap μ φ ↔
      Module.End.HasEigenvector (ContinuousMap.compRightAlgHom 𝕜 𝕜 T₂).toLinearMap μ
        (pullbackContinuousAlgEquiv 𝕜 h φ) := by
  rw [Module.End.hasEigenvector_iff, Module.End.hasEigenvector_iff,
    Module.End.mem_eigenspace_iff, Module.End.mem_eigenspace_iff]
  refine and_congr ?_ (not_iff_not.mpr (map_eq_zero_iff (pullbackContinuousAlgEquiv 𝕜 h)
    (pullbackContinuousAlgEquiv 𝕜 h).injective).symm)
  refine ⟨fun hφ ↦ ?_, fun hφh ↦ ?_⟩
  · ext y; change φ (h (T₂ y)) = μ * φ (h y); rw [hh.eq y]
    exact ContinuousMap.congr_fun hφ (h y)
  · ext x; change φ (T₁ x) = μ * φ x
    have hx := ContinuousMap.congr_fun hφh (h.symm x)
    change φ (h (T₂ (h.symm x))) = μ * φ (h (h.symm x)) at hx
    simpa [hh.eq (h.symm x)] using hx

/-- Equality of Koopman eigenvalues: `μ` is an eigenvalue of `discreteKoopmanLinearMap 𝕜 T₁` if and
only if `μ` is an eigenvalue of `discreteKoopmanLinearMap 𝕜 T₂`. -/
theorem hasEigenvalue_discreteKoopmanLinearMap_conjugacy_iff {𝕜 : Type*} [CommRing 𝕜]
    {T₁ : M → M} {T₂ : N → N} {h : N ≃ₜ M} (hh : h.IsTopologicalConjugacy T₂ T₁) {μ : 𝕜} :
    Module.End.HasEigenvalue (discreteKoopmanLinearMap 𝕜 T₁ : (M → 𝕜) →ₗ[𝕜] (M → 𝕜)) μ ↔
      Module.End.HasEigenvalue (discreteKoopmanLinearMap 𝕜 T₂ : (N → 𝕜) →ₗ[𝕜] (N → 𝕜)) μ :=
  ⟨fun hμ ↦ let ⟨_, hφ⟩ := hμ.exists_hasEigenvector
    Module.End.hasEigenvalue_of_hasEigenvector
      ((hasEigenvector_discreteKoopmanLinearMap_conjugacy_iff hh).mp hφ),
   fun hμ ↦ let ⟨_, hθ⟩ := hμ.exists_hasEigenvector
    Module.End.hasEigenvalue_of_hasEigenvector
      ((hasEigenvector_discreteKoopmanLinearMap_conjugacy_iff hh.symm).mp hθ)⟩

/-- Canonical value-preserving bijection between
`Module.End.Eigenvalues (discreteKoopmanLinearMap 𝕜 T₁)` and
`Module.End.Eigenvalues (discreteKoopmanLinearMap 𝕜 T₂)`. -/
def eigenvaluesEquivOfTopologicalConjugacy (𝕜 : Type*) [CommRing 𝕜]
    {T₁ : M → M} {T₂ : N → N} {h : N ≃ₜ M} (hh : h.IsTopologicalConjugacy T₂ T₁) :
    Module.End.Eigenvalues (discreteKoopmanLinearMap 𝕜 T₁ : (M → 𝕜) →ₗ[𝕜] (M → 𝕜)) ≃
      Module.End.Eigenvalues (discreteKoopmanLinearMap 𝕜 T₂ : (N → 𝕜) →ₗ[𝕜] (N → 𝕜)) where
  toFun μ := ⟨μ.val, (hasEigenvalue_discreteKoopmanLinearMap_conjugacy_iff hh).mp μ.property⟩
  invFun μ := ⟨μ.val, (hasEigenvalue_discreteKoopmanLinearMap_conjugacy_iff hh).mpr μ.property⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl

/-- Universe-polymorphic equality of lifted geometric multiplicities (`Module.rank`) of every
Koopman eigenspace across topologically conjugate systems. -/
theorem lift_rank_eigenspace_discreteKoopmanLinearMap_eq.{u₁, u₂, u₃} {M' : Type u₁}
    {N' : Type u₂} [TopologicalSpace M'] [TopologicalSpace N'] (𝕜 : Type u₃) [CommRing 𝕜]
    {T₁ : M' → M'} {T₂ : N' → N'} {h : N' ≃ₜ M'} (hh : h.IsTopologicalConjugacy T₂ T₁) (μ : 𝕜) :
    Cardinal.lift.{max u₂ u₃}
        (Module.rank 𝕜
          (Module.End.eigenspace (discreteKoopmanLinearMap 𝕜 T₁ : (M' → 𝕜) →ₗ[𝕜] (M' → 𝕜)) μ)) =
      Cardinal.lift.{max u₁ u₃}
        (Module.rank 𝕜
          (Module.End.eigenspace (discreteKoopmanLinearMap 𝕜 T₂ : (N' → 𝕜) →ₗ[𝕜] (N' → 𝕜)) μ)) :=
  (eigenspaceEquivOfTopologicalConjugacy 𝕜 hh μ).lift_rank_eq

/-- Equality of geometric multiplicities (`Module.rank`) of every Koopman eigenspace across
topologically conjugate systems on state spaces in the same universe. -/
theorem rank_eigenspace_discreteKoopmanLinearMap_eq.{u} {M' N' : Type u} [TopologicalSpace M']
    [TopologicalSpace N'] (𝕜 : Type*) [CommRing 𝕜] {T₁ : M' → M'} {T₂ : N' → N'} {h : N' ≃ₜ M'}
    (hh : h.IsTopologicalConjugacy T₂ T₁) (μ : 𝕜) :
    Module.rank 𝕜
        (Module.End.eigenspace (discreteKoopmanLinearMap 𝕜 T₁ : (M' → 𝕜) →ₗ[𝕜] (M' → 𝕜)) μ) =
      Module.rank 𝕜
        (Module.End.eigenspace (discreteKoopmanLinearMap 𝕜 T₂ : (N' → 𝕜) →ₗ[𝕜] (N' → 𝕜)) μ) :=
  (eigenspaceEquivOfTopologicalConjugacy 𝕜 hh μ).rank_eq

/-- Equality of finite geometric multiplicities (`Module.finrank`) of every Koopman eigenspace
across topologically conjugate systems. -/
theorem finrank_eigenspace_discreteKoopmanLinearMap_eq (𝕜 : Type*) [CommRing 𝕜]
    {T₁ : M → M} {T₂ : N → N} {h : N ≃ₜ M} (hh : h.IsTopologicalConjugacy T₂ T₁) (μ : 𝕜) :
    Module.finrank 𝕜
        (Module.End.eigenspace (discreteKoopmanLinearMap 𝕜 T₁ : (M → 𝕜) →ₗ[𝕜] (M → 𝕜)) μ) =
      Module.finrank 𝕜
        (Module.End.eigenspace (discreteKoopmanLinearMap 𝕜 T₂ : (N → 𝕜) →ₗ[𝕜] (N → 𝕜)) μ) :=
  (eigenspaceEquivOfTopologicalConjugacy 𝕜 hh μ).finrank_eq

/-- Continuous Koopman eigenvalue invariance between `C(M, 𝕜)` and `C(N, 𝕜)`. -/
theorem hasEigenvalue_compRightAlgHom_conjugacy_iff {𝕜 : Type*} [CommRing 𝕜]
    [TopologicalSpace 𝕜] [IsTopologicalRing 𝕜] {T₁ : C(M, M)} {T₂ : C(N, N)} {h : N ≃ₜ M}
    (hh : h.IsTopologicalConjugacy T₂ T₁) {μ : 𝕜} :
    Module.End.HasEigenvalue (ContinuousMap.compRightAlgHom 𝕜 𝕜 T₁).toLinearMap μ ↔
      Module.End.HasEigenvalue (ContinuousMap.compRightAlgHom 𝕜 𝕜 T₂).toLinearMap μ :=
  ⟨fun hμ ↦ let ⟨_, hφ⟩ := hμ.exists_hasEigenvector
    Module.End.hasEigenvalue_of_hasEigenvector
      ((hasEigenvector_compRightAlgHom_conjugacy_iff hh).mp hφ),
   fun hμ ↦ let ⟨_, hθ⟩ := hμ.exists_hasEigenvector
    Module.End.hasEigenvalue_of_hasEigenvector
      ((hasEigenvector_compRightAlgHom_conjugacy_iff hh.symm).mp hθ)⟩

end EigenvaluesAndEigenfunctions

/-! ### 4. Preservation & Uniqueness of Koopman Modes (`Proposition 15`) -/

section KoopmanModes

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]

/-- Infinite-series Koopman mode decomposition invariance: `(μ, φ, ϑ)` is a Koopman mode
expansion of `f : M → E` for `T₁` if and only if `(μ, fun j ↦ φ j ∘ h, ϑ)` — with the exact same
Koopman mode family `ϑ` — is a Koopman mode expansion of `f ∘ h : N → E` for `T₂`. -/
theorem isKoopmanModeExpansion_conjugacy_iff {𝕜 E ι : Type*} [CommSemiring 𝕜]
    [AddCommMonoid E] [TopologicalSpace E] [Module 𝕜 E] {T₁ : M → M} {T₂ : N → N} {h : N ≃ₜ M}
    (hh : h.IsTopologicalConjugacy T₂ T₁) {f : M → E} {μ : ι → 𝕜} {φ : ι → M → 𝕜} {ϑ : ι → E} :
    IsKoopmanModeExpansion T₁ f μ φ ϑ ↔
      IsKoopmanModeExpansion T₂ (f ∘ h) μ (fun j ↦ φ j ∘ h) ϑ := by
  refine ⟨fun hkmd ↦ ⟨fun j ↦ funext fun y ↦ ?_, fun y ↦ hkmd.summable_modes (h y),
      fun y ↦ hkmd.eq_tsum (h y)⟩,
    fun hkmd ↦ ⟨fun j ↦ funext fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_⟩⟩
  · simpa [hh.eq y] using congrFun (hkmd.koopman_eigen j) (h y)
  · simpa [hh.eq (h.symm x)] using congrFun (hkmd.koopman_eigen j) (h.symm x)
  · simpa [Function.comp_apply] using hkmd.summable_modes (h.symm x)
  · simpa [Function.comp_apply] using hkmd.eq_tsum (h.symm x)

/-- Spatio-temporal Koopman mode expansion along forward trajectories of the conjugate system:
`(f ∘ h) (T₂^[t] y₀) = ∑' j, (μ j ^ t * (φ j ∘ h) y₀) • ϑ j` with unchanged modes `ϑ`. -/
theorem iterate_koopmanModeExpansion_conjugacy {𝕜 E ι : Type*} [CommSemiring 𝕜]
    [AddCommMonoid E] [TopologicalSpace E] [Module 𝕜 E] {T₁ : M → M} {T₂ : N → N} {h : N ≃ₜ M}
    (hh : h.IsTopologicalConjugacy T₂ T₁) {f : M → E} {μ : ι → 𝕜} {φ : ι → M → 𝕜}
    {ϑ : ι → E} (hkmd : IsKoopmanModeExpansion T₁ f μ φ ϑ) (t : ℕ) (y₀ : N) :
    (f ∘ h) (T₂^[t] y₀) = ∑' j : ι, (μ j ^ t * (φ j ∘ h) y₀) • ϑ j :=
  ((isKoopmanModeExpansion_conjugacy_iff hh).mp hkmd).iterate_eq_tsum t y₀

/-- Finite-sum spatio-temporal Koopman mode evolution transported to the conjugate system `T₂`. -/
theorem koopmanModeExpansion_finset_iterate_conjugacy {𝕜 E ι : Type*} [CommSemiring 𝕜]
    [AddCommMonoid E] [Module 𝕜 E] {T₁ : M → M} {T₂ : N → N} {h : N ≃ₜ M}
    (hh : h.IsTopologicalConjugacy T₂ T₁) {s : Finset ι} {f : M → E} {μ : ι → 𝕜}
    {φ : ι → M → 𝕜} {ϑ : ι → E} (hf : ∀ x : M, f x = ∑ i ∈ s, φ i x • ϑ i)
    (heig : ∀ i ∈ s, discreteKoopmanLinearMap 𝕜 T₁ (φ i) = μ i • φ i) (t : ℕ) (y₀ : N) :
    (f ∘ h) (T₂^[t] y₀) = ∑ i ∈ s, (μ i ^ t * (φ i ∘ h) y₀) • ϑ i := by
  simpa [Function.comp_apply, (hh.iterate t).eq y₀] using
    koopmanModeExpansion_finset_iterate hf heig t (h y₀)

/-- Pulling an observable family `φ : ι → M → E` back along `h : N ≃ₜ M` preserves `𝕜`-linear
independence. -/
theorem linearIndependent_comp_homeomorph_iff {𝕜 E ι : Type*} [Semiring 𝕜] [AddCommMonoid E]
    [Module 𝕜 E] (h : N ≃ₜ M) {φ : ι → M → E} :
    LinearIndependent 𝕜 (fun i ↦ φ i ∘ h) ↔ LinearIndependent 𝕜 φ := by
  rw [linearIndependent_iff'ₛ, linearIndependent_iff'ₛ]
  refine forall_congr' fun s ↦ forall_congr' fun c₁ ↦ forall_congr' fun c₂ ↦ imp_congr_left ?_
  have hmap (c : ι → 𝕜) :
      (∑ i ∈ s, c i • (φ i ∘ h)) = LinearEquiv.funCongrLeft 𝕜 E h.toEquiv (∑ i ∈ s, c i • φ i) := by
    rw [map_sum]; rfl
  rw [hmap c₁, hmap c₂]; exact (LinearEquiv.funCongrLeft 𝕜 E h.toEquiv).injective.eq_iff

/-- Uniqueness and equality of Koopman mode vectors for `m`-component vector-valued observables
`f : M → m → 𝕜` over any commutative semiring `𝕜`. -/
theorem koopmanModes_unique_of_linearIndependent_pi {𝕜 m ι : Type*} [CommSemiring 𝕜] [Fintype ι]
    (h : N ≃ₜ M) {f : M → m → 𝕜} {φ : ι → M → 𝕜} {ϑ₁ ϑ₂ : ι → m → 𝕜}
    (hφ : LinearIndependent 𝕜 φ) (hf₁ : ∀ x : M, f x = ∑ i : ι, φ i x • ϑ₁ i)
    (hf₂ : ∀ y : N, (f ∘ h) y = ∑ i : ι, (φ i ∘ h) y • ϑ₂ i) :
    LinearIndependent 𝕜 (fun i ↦ φ i ∘ h) ∧ ϑ₁ = ϑ₂ := by
  refine ⟨(linearIndependent_comp_homeomorph_iff h).mpr hφ, ?_⟩
  ext i k; refine Fintype.linearIndependent_iffₛ.mp hφ (fun j ↦ ϑ₁ j k) (fun j ↦ ϑ₂ j k) ?_ i
  ext x
  have h₁ := congrFun (hf₁ x) k; have h₂ := congrFun (hf₂ (h.symm x)) k
  simp only [Function.comp_apply, Homeomorph.apply_symm_apply, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul] at h₁ h₂ ⊢
  simpa [mul_comm] using h₁.symm.trans h₂

/-- Uniqueness and equality of Koopman mode vectors in any `𝕜`-vector space `E` over a field `𝕜`
when `φ : ι → M → 𝕜` is `𝕜`-linearly independent. -/
theorem koopmanModes_unique_of_linearIndependent {𝕜 E ι : Type*} [Field 𝕜] [AddCommGroup E]
    [Module 𝕜 E] [Fintype ι] (h : N ≃ₜ M) {f : M → E} {φ : ι → M → 𝕜} {ϑ₁ ϑ₂ : ι → E}
    (hφ : LinearIndependent 𝕜 φ) (hf₁ : ∀ x : M, f x = ∑ i : ι, φ i x • ϑ₁ i)
    (hf₂ : ∀ y : N, (f ∘ h) y = ∑ i : ι, (φ i ∘ h) y • ϑ₂ i) :
    LinearIndependent 𝕜 (fun i ↦ φ i ∘ h) ∧ ϑ₁ = ϑ₂ := by
  refine ⟨(linearIndependent_comp_homeomorph_iff h).mpr hφ, ?_⟩
  let bE := Module.Basis.ofVectorSpace 𝕜 E
  ext i; apply bE.repr.injective; ext k
  refine Fintype.linearIndependent_iffₛ.mp hφ
    (fun j ↦ bE.repr (ϑ₁ j) k) (fun j ↦ bE.repr (ϑ₂ j) k) ?_ i
  ext x
  have h₂ : f x = ∑ j : ι, φ j x • ϑ₂ j := by simpa [Function.comp_apply] using hf₂ (h.symm x)
  have hrepr := congrArg (fun v : E ↦ bE.repr v k) ((hf₁ x).symm.trans h₂)
  simpa [map_sum, map_smul, Finsupp.sum_fintype, mul_comm] using hrepr

end KoopmanModes

end Papers.arxiv_2106_15678
