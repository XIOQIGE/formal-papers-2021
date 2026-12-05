module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patricia Mariela Morillas, "Expressions and
   characterizations for the Moore--Penrose inverse", arXiv:2112.10856,
   https://arxiv.org/abs/2112.10856, DOI: https://doi.org/10.13001/ela.2023.7315. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.MoorePenrose
public import PaperLib.Analysis.InnerProductSpace.OrthogonalSum
public import PaperLib.Analysis.InnerProductSpace.OuterInverse

import Mathlib.Tactic.TFAE

/-!
# Core Operator Theory for the Moore--Penrose Inverse and Sums of Operators

Formalization of Section 1 (definitions, characterizations, and adjoint expressions for the
Moore--Penrose inverse and `{1, 3, 4}`-inverses) and the core sum theorem and corollary of
Section 2 from Patricia Mariela Morillas, "Expressions and characterizations for the
Moore--Penrose inverse" (`arXiv:2112.10856`, `main.tex`,
lines 129--445). All theorems hold under standard Lean axioms.

## Main declarations

* `IsOneThreeFourInverse`, `isOneThreeFourInverse_def`, `isOneThreeFourInverse_iff`,
  `isOneThreeFourInverse_moorePenrose`: Penrose `{1, 3, 4}`-inverse predicate (`D MPI`).
* `isClosed_range_iff_exists_moorePenrose`, `moorePenrose_eq_inverse_of_isInvertible`:
  closed-range existence criterion and invertible specialization.
* `eq_moorePenrose_iff_comp_eq_starProjection_range_and_ker_adjoint` through
  `eq_moorePenrose_iff_comp_eq_starProjection_range_and_self` and `tfae_eq_moorePenrose`:
  characterizations (i)--(vi) of the Moore--Penrose inverse (`T MPI caracterizacion`).
* `isClosed_range_normalGram`, `isClosed_range_self_comp_adjoint`,
  `moorePenrose_eq_moorePenrose_adjoint_comp_self_comp_adjoint`,
  `moorePenrose_eq_adjoint_comp_moorePenrose_self_comp_adjoint`,
  `isInvertible_adjoint_comp_self_and_moorePenrose_of_ker_eq_bot`,
  `isInvertible_self_comp_adjoint_and_moorePenrose_of_range_eq_top`: expressions via the adjoint
  (`P MPI usando adjunta`).
* `range_sum_eq_iSup`, `isClosed_range_sum`, `ker_sum_eq_iInf`,
  `moorePenrose_sum_eq_sum_moorePenrose`, `isOneThreeFourInverse_moorePenrose_sum`:
  Moore--Penrose inverse of a sum of mutually range-kernel-orthogonal operators
  (`T MPI expression sum`, `C 134 inverse`).
-/

public section

namespace Papers.arxiv_2112_10856

open scoped InnerProduct InnerProductSpace

section Helpers

private lemma starProjection_congr {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] {U V : Submodule 𝕜 H}
    [U.HasOrthogonalProjection] [V.HasOrthogonalProjection] (h : U = V) :
    U.starProjection = V.starProjection := by subst h; rfl

private lemma moorePenrose_congr {𝕜 H₁ H₂ : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂] [CompleteSpace H₂]
    {T₁ T₂ : H₁ →L[𝕜] H₂} (h : T₁ = T₂)
    (h1 : IsClosed (T₁.range : Set H₂)) (h2 : IsClosed (T₂.range : Set H₂)) :
    T₁.moorePenrose h1 = T₂.moorePenrose h2 := by subst h; rfl

private lemma clm_sum_comp {𝕜 E F G ι : Type*} [Semiring 𝕜]
    [TopologicalSpace E] [AddCommMonoid E] [Module 𝕜 E]
    [TopologicalSpace F] [AddCommMonoid F] [Module 𝕜 F]
    [TopologicalSpace G] [AddCommMonoid G] [Module 𝕜 G] [ContinuousAdd G]
    (s : Finset ι) (f : ι → F →L[𝕜] G) (g : E →L[𝕜] F) :
    (∑ i ∈ s, f i) ∘L g = ∑ i ∈ s, f i ∘L g := by ext x; simp [sum_apply]

private lemma clm_comp_sum {𝕜 E F G ι : Type*} [Semiring 𝕜]
    [TopologicalSpace E] [AddCommMonoid E] [Module 𝕜 E]
    [TopologicalSpace F] [AddCommMonoid F] [Module 𝕜 F] [ContinuousAdd F]
    [TopologicalSpace G] [AddCommMonoid G] [Module 𝕜 G] [ContinuousAdd G]
    (s : Finset ι) (g : F →L[𝕜] G) (f : ι → E →L[𝕜] F) :
    g ∘L (∑ i ∈ s, f i) = ∑ i ∈ s, g ∘L f i := by ext x; simp [sum_apply, map_sum]

private lemma sum_comp_sum_diag {𝕜 E F G ι : Type*} [Semiring 𝕜]
    [TopologicalSpace E] [AddCommMonoid E] [Module 𝕜 E]
    [TopologicalSpace F] [AddCommMonoid F] [Module 𝕜 F] [ContinuousAdd F]
    [TopologicalSpace G] [AddCommMonoid G] [Module 𝕜 G] [ContinuousAdd G]
    [Fintype ι] (f : ι → F →L[𝕜] G) (g : ι → E →L[𝕜] F)
    (hcross : ∀ k k', k ≠ k' → f k ∘L g k' = 0) :
    (∑ k : ι, f k) ∘L (∑ k : ι, g k) = ∑ k : ι, f k ∘L g k := by
  classical
  rw [clm_sum_comp]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [clm_comp_sum]
  exact Finset.sum_eq_single k (fun k' _ hk' ↦ hcross k k' hk'.symm)
    (fun h ↦ absurd (Finset.mem_univ k) h)

end Helpers

section Preliminaries

variable {𝕜 H₁ H₂ : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂] [CompleteSpace H₂]

/-- Orthogonal direct-sum decomposition `H₁ = N(A) ⊕ R(A*)` for a closed-range operator `A`. -/
theorem ker_sup_range_adjoint_eq_top (A : H₁ →L[𝕜] H₂) (hA : IsClosed (A.range : Set H₂)) :
    A.ker ⊔ A.adjoint.range = ⊤ ∧ A.ker.IsOrtho A.adjoint.range := by
  have : CompleteSpace A.ker := (isClosed_singleton.preimage A.continuous).completeSpace_coe
  rw [A.range_adjoint_eq_orthogonal_ker_of_isClosed_range hA]
  exact ⟨A.ker.isCompl_orthogonal.codisjoint.eq_top, Submodule.isOrtho_orthogonal_right A.ker⟩

/-- Orthogonal direct-sum decomposition `H₂ = R(A) ⊕ N(A*)` for a closed-range operator `A`. -/
theorem range_sup_ker_adjoint_eq_top (A : H₁ →L[𝕜] H₂) (hA : IsClosed (A.range : Set H₂)) :
    A.range ⊔ A.adjoint.ker = ⊤ ∧ A.range.IsOrtho A.adjoint.ker := by
  have : CompleteSpace A.range := hA.completeSpace_coe
  rw [← A.orthogonal_range]
  exact ⟨A.range.isCompl_orthogonal.codisjoint.eq_top, Submodule.isOrtho_orthogonal_right A.range⟩

/-- Equational characterization of `LinearMap.IsMoorePenroseInverse` via bounded composition and
adjoints (`(1)`--`(4)` in `D MPI`). -/
theorem isMoorePenroseInverse_iff_penrose (A : H₁ →L[𝕜] H₂) (X : H₂ →L[𝕜] H₁) :
    LinearMap.IsMoorePenroseInverse (A : H₁ →ₗ[𝕜] H₂) (X : H₂ →ₗ[𝕜] H₁) ↔
      A ∘L X ∘L A = A ∧ X ∘L A ∘L X = X ∧
        (A ∘L X).adjoint = A ∘L X ∧ (X ∘L A).adjoint = X ∘L A := by
  refine ⟨fun h ↦ ⟨ContinuousLinearMap.coe_injective h.comp_comp_self,
    ContinuousLinearMap.coe_injective h.comp_comp_self',
    ((ContinuousLinearMap.eq_adjoint_iff (A ∘L X) (A ∘L X)).mpr
      fun x y ↦ h.isSymmetric_comp x y).symm,
    ((ContinuousLinearMap.eq_adjoint_iff (X ∘L A) (X ∘L A)).mpr
      fun x y ↦ h.isSymmetric_comp' x y).symm⟩, ?_⟩
  rintro ⟨h1, h2, h3, h4⟩
  exact ⟨congrArg ContinuousLinearMap.toLinearMap h1,
    congrArg ContinuousLinearMap.toLinearMap h2,
    IsSelfAdjoint.isSymmetric h3, IsSelfAdjoint.isSymmetric h4⟩

/-- `X = A.moorePenrose hA` if and only if `X` satisfies the four bounded Penrose equations. -/
theorem eq_moorePenrose_iff_penrose (A : H₁ →L[𝕜] H₂)
    (hA : IsClosed (A.range : Set H₂)) (X : H₂ →L[𝕜] H₁) :
    X = A.moorePenrose hA ↔
      A ∘L X ∘L A = A ∧ X ∘L A ∘L X = X ∧
        (A ∘L X).adjoint = A ∘L X ∧ (X ∘L A).adjoint = X ∘L A :=
  (A.eq_moorePenrose_iff_isMoorePenroseInverse hA X).symm.trans
    (isMoorePenroseInverse_iff_penrose A X)

/-- A bounded operator `X : H₂ →L[𝕜] H₁` is a **`{1, 3, 4}`-inverse** of `A : H₁ →L[𝕜] H₂` if
`A ∘L X ∘L A = A`, `(A ∘L X).adjoint = A ∘L X`, and `(X ∘L A).adjoint = X ∘L A`. -/
def IsOneThreeFourInverse (A : H₁ →L[𝕜] H₂) (X : H₂ →L[𝕜] H₁) : Prop :=
  A ∘L X ∘L A = A ∧ (A ∘L X).adjoint = A ∘L X ∧ (X ∘L A).adjoint = X ∘L A

/-- Definitional unfolding of `IsOneThreeFourInverse`. -/
theorem isOneThreeFourInverse_def (A : H₁ →L[𝕜] H₂) (X : H₂ →L[𝕜] H₁) :
    IsOneThreeFourInverse A X ↔
      A ∘L X ∘L A = A ∧ (A ∘L X).adjoint = A ∘L X ∧ (X ∘L A).adjoint = X ∘L A := Iff.rfl

/-- Equational characterization of `IsOneThreeFourInverse`. -/
@[simp]
theorem isOneThreeFourInverse_iff (A : H₁ →L[𝕜] H₂) (X : H₂ →L[𝕜] H₁) :
    IsOneThreeFourInverse A X ↔
      A ∘L X ∘L A = A ∧ (A ∘L X).adjoint = A ∘L X ∧ (X ∘L A).adjoint = X ∘L A := Iff.rfl

/-- The Moore--Penrose inverse of a closed-range operator is a `{1, 3, 4}`-inverse. -/
theorem isOneThreeFourInverse_moorePenrose (A : H₁ →L[𝕜] H₂)
    (hA : IsClosed (A.range : Set H₂)) : IsOneThreeFourInverse A (A.moorePenrose hA) := by
  have h := (eq_moorePenrose_iff_penrose A hA (A.moorePenrose hA)).mp rfl
  exact ⟨h.1, h.2.2.1, h.2.2.2⟩

/-- `A` admits a bounded Moore--Penrose inverse if and only if `A.range` is closed. -/
theorem isClosed_range_iff_exists_moorePenrose (A : H₁ →L[𝕜] H₂) :
    IsClosed (A.range : Set H₂) ↔
      ∃ B : H₂ →L[𝕜] H₁, LinearMap.IsMoorePenroseInverse (A : H₁ →ₗ[𝕜] H₂) (B : H₂ →ₗ[𝕜] H₁) := by
  refine ⟨fun hA ↦ ⟨A.moorePenrose hA, A.isMoorePenroseInverse_moorePenrose hA⟩, ?_⟩
  rintro ⟨B, hB⟩
  have hABA : A ∘L B ∘L A = A := ContinuousLinearMap.coe_injective hB.comp_comp_self
  have hrange : (A.range : Set H₂) = ((ContinuousLinearMap.id 𝕜 H₂ - A ∘L B).ker : Set H₂) := by
    ext y
    simp only [SetLike.mem_coe, LinearMap.mem_range, LinearMap.mem_ker,
      ContinuousLinearMap.coe_coe, sub_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.comp_apply, sub_eq_zero]
    exact ⟨fun ⟨x, hx⟩ ↦ hx ▸ (DFunLike.congr_fun hABA x).symm, fun hy ↦ ⟨B y, hy.symm⟩⟩
  exact hrange ▸ isClosed_singleton.preimage (ContinuousLinearMap.id 𝕜 H₂ - A ∘L B).continuous

omit [CompleteSpace H₁] [CompleteSpace H₂] in
/-- An invertible bounded linear operator has closed range (`⊤`). -/
theorem isClosed_range_of_isInvertible {A : H₁ →L[𝕜] H₂} (hinv : A.IsInvertible) :
    IsClosed (A.range : Set H₂) := by
  have htop : (A.range : Set H₂) = Set.univ := by
    ext y; simpa only [SetLike.mem_coe, LinearMap.mem_range, ContinuousLinearMap.coe_coe,
      Set.mem_univ, iff_true] using hinv.surjective y
  exact htop ▸ isClosed_univ

/-- For an invertible bounded operator `A`, `A.moorePenrose hA = A.inverse`. -/
theorem moorePenrose_eq_inverse_of_isInvertible (A : H₁ →L[𝕜] H₂)
    (hA : IsClosed (A.range : Set H₂)) (hinv : A.IsInvertible) :
    A.moorePenrose hA = A.inverse := by
  have hmp : LinearMap.IsMoorePenroseInverse (A : H₁ →ₗ[𝕜] H₂) (A.inverse : H₂ →ₗ[𝕜] H₁) :=
    LinearMap.IsMoorePenroseInverse.of_comp_eq_id
      (congrArg ContinuousLinearMap.toLinearMap hinv.inverse_comp_self)
      (congrArg ContinuousLinearMap.toLinearMap hinv.self_comp_inverse)
  exact ((A.eq_moorePenrose_iff_isMoorePenroseInverse hA A.inverse).mp hmp).symm

end Preliminaries

section Characterization

variable {𝕜 H₁ H₂ : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂] [CompleteSpace H₂]

private lemma comp_eq_starProjection_range_adjoint_of_fix
    (A : H₁ →L[𝕜] H₂) (hA : IsClosed (A.range : Set H₂))
    [A.adjoint.range.HasOrthogonalProjection] {X : H₂ →L[𝕜] H₁}
    (hfix : ∀ u ∈ A.adjoint.range, (X ∘L A) u = u) :
    X ∘L A = A.adjoint.range.starProjection := by
  have : CompleteSpace A.ker := (isClosed_singleton.preimage A.continuous).completeSpace_coe
  have hAdjRange := A.range_adjoint_eq_orthogonal_ker_of_isClosed_range hA
  ext x
  have hx : x = A.kerᗮ.starProjection x + A.ker.starProjection x :=
    (A.ker.starProjection_add_starProjection_orthogonal x).symm.trans (add_comm _ _)
  have hker0 : A (A.ker.starProjection x) = 0 := by
    simpa only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] using
      A.ker.starProjection_apply_mem x
  have hu := hfix (A.kerᗮ.starProjection x)
    (by rw [hAdjRange]; exact A.kerᗮ.starProjection_apply_mem x)
  rw [ContinuousLinearMap.comp_apply]
  conv_lhs => rw [hx, map_add, hker0, add_zero]
  rw [← ContinuousLinearMap.comp_apply X A, hu, starProjection_congr hAdjRange.symm]

private lemma ker_eq_ker_adjoint_of_comp_eq_starProjection_range_adjoint
    (A : H₁ →L[𝕜] H₂) (hA : IsClosed (A.range : Set H₂))
    [A.adjoint.range.HasOrthogonalProjection] {X : H₂ →L[𝕜] H₁}
    (hXA : X ∘L A = A.adjoint.range.starProjection)
    (hVanish : ∀ y : H₂, X (A.rangeᗮ.starProjection y) = 0)
    (hIncl : A.adjoint.ker ≤ X.ker) : X.ker = A.adjoint.ker := by
  have : CompleteSpace A.range := hA.completeSpace_coe
  have hAdjRange := A.range_adjoint_eq_orthogonal_ker_of_isClosed_range hA
  refine le_antisymm (fun y hy ↦ ?_) hIncl
  have hy_mem : X y = 0 := by simpa only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] using hy
  have hXrange : X (A.range.starProjection y) = 0 := by
    have hsum : X (A.range.starProjection y) + X (A.rangeᗮ.starProjection y) = 0 := by
      rw [← map_add, A.range.starProjection_add_starProjection_orthogonal y, hy_mem]
    rwa [hVanish y, add_zero] at hsum
  have hx' := A.apply_moorePenrose_eq_starProjection hA y
  have hmp_mem : A.moorePenrose hA y ∈ A.adjoint.range :=
    hAdjRange ▸ A.moorePenrose_apply_mem_ker_orthogonal hA y
  have hmp_zero : A.moorePenrose hA y = 0 := by
    rw [← Submodule.starProjection_eq_self_iff.mpr hmp_mem, ← hXA,
      ContinuousLinearMap.comp_apply, hx', hXrange]
  have hrange_zero : A.range.starProjection y = 0 := by rw [← hx', hmp_zero, map_zero]
  rw [← A.orthogonal_range]
  exact (Submodule.starProjection_apply_eq_zero_iff (K := A.range)).mp hrange_zero

/-- Characterization (i) of `T MPI caracterizacion`: `X = A†` iff `A ∘L X = P_{R(A)}` and
`N(X*) = N(A)`. -/
theorem eq_moorePenrose_iff_comp_eq_starProjection_range_and_ker_adjoint
    (A : H₁ →L[𝕜] H₂) (hA : IsClosed (A.range : Set H₂))
    [A.range.HasOrthogonalProjection] (X : H₂ →L[𝕜] H₁) :
    X = A.moorePenrose hA ↔ A ∘L X = A.range.starProjection ∧ X.adjoint.ker = A.ker := by
  have : CompleteSpace A.ker := (isClosed_singleton.preimage A.continuous).completeSpace_coe
  constructor
  · rintro rfl
    refine ⟨A.comp_moorePenrose_eq_starProjection_range hA, ?_⟩
    rw [← (A.moorePenrose hA).orthogonal_range, A.range_moorePenrose hA,
      Submodule.orthogonal_orthogonal]
  · rintro ⟨hAX, hker⟩
    ext y
    have hXmem : X y ∈ A.kerᗮ := by
      have h2 : X.range ≤ X.rangeᗮᗮ := Submodule.le_orthogonal_orthogonal _
      rw [X.orthogonal_range, hker] at h2
      exact h2 (LinearMap.mem_range_self _ y)
    have hdiff_ker : X y - A.moorePenrose hA y ∈ A.ker := by
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, map_sub,
        ← ContinuousLinearMap.comp_apply A X, hAX, A.apply_moorePenrose_eq_starProjection hA y,
        sub_self]
    exact sub_eq_zero.mp (Submodule.disjoint_def.mp A.ker.orthogonal_disjoint _ hdiff_ker
      (A.kerᗮ.sub_mem hXmem (A.moorePenrose_apply_mem_ker_orthogonal hA y)))

/-- Characterization (ii) of `T MPI caracterizacion`: `X = A†` iff `A ∘L X = P_{R(A)}`,
`X ∘L A = P_{R(A*)}`, and `X ∘L A ∘L X = X`. -/
theorem eq_moorePenrose_iff_comp_eq_starProjection_and_outer
    (A : H₁ →L[𝕜] H₂) (hA : IsClosed (A.range : Set H₂))
    [A.range.HasOrthogonalProjection] [A.adjoint.range.HasOrthogonalProjection]
    (X : H₂ →L[𝕜] H₁) :
    X = A.moorePenrose hA ↔
      A ∘L X = A.range.starProjection ∧
        X ∘L A = A.adjoint.range.starProjection ∧ X ∘L A ∘L X = X := by
  have hAdjRange := A.range_adjoint_eq_orthogonal_ker_of_isClosed_range hA
  constructor
  · rintro rfl
    exact ⟨A.comp_moorePenrose_eq_starProjection_range hA,
      (A.moorePenrose_comp_eq_starProjection_ker_orthogonal hA).trans
        (starProjection_congr hAdjRange.symm),
      ((eq_moorePenrose_iff_penrose A hA (A.moorePenrose hA)).mp rfl).2.1⟩
  · rintro ⟨hAX, hXA, hXAX⟩
    rw [eq_moorePenrose_iff_penrose A hA X]
    refine ⟨?_, hXAX, hAX ▸ (isSelfAdjoint_starProjection A.range).adjoint_eq,
      hXA ▸ (isSelfAdjoint_starProjection A.adjoint.range).adjoint_eq⟩
    ext x; change (A ∘L X) (A x) = A x
    rw [hAX]; exact Submodule.starProjection_eq_self_iff.mpr ⟨x, rfl⟩

/-- Characterization (v) of `T MPI caracterizacion`: `X = A†` iff `X ∘L A = P_{R(A*)}` and
`N(X) = N(A*)`. -/
theorem eq_moorePenrose_iff_comp_adjoint_eq_starProjection_and_ker
    (A : H₁ →L[𝕜] H₂) (hA : IsClosed (A.range : Set H₂))
    [A.adjoint.range.HasOrthogonalProjection] (X : H₂ →L[𝕜] H₁) :
    X = A.moorePenrose hA ↔
      X ∘L A = A.adjoint.range.starProjection ∧ X.ker = A.adjoint.ker := by
  have hAdjRange := A.range_adjoint_eq_orthogonal_ker_of_isClosed_range hA
  have : CompleteSpace A.range := hA.completeSpace_coe
  constructor
  · rintro rfl
    exact ⟨(A.moorePenrose_comp_eq_starProjection_ker_orthogonal hA).trans
      (starProjection_congr hAdjRange.symm), A.ker_moorePenrose hA ▸ A.orthogonal_range⟩
  · rintro ⟨hXA, hker⟩
    ext y
    have hy : y = A (A.moorePenrose hA y) + A.rangeᗮ.starProjection y := by
      rw [A.apply_moorePenrose_eq_starProjection hA y,
        A.range.starProjection_add_starProjection_orthogonal y]
    have hXorth : X (A.rangeᗮ.starProjection y) = 0 := by
      have hm : A.rangeᗮ.starProjection y ∈ X.ker := by
        rw [hker, ← A.orthogonal_range]; exact A.rangeᗮ.starProjection_apply_mem y
      simpa only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] using hm
    have hXrange : X (A (A.moorePenrose hA y)) = A.moorePenrose hA y := by
      change (X ∘L A) (A.moorePenrose hA y) = A.moorePenrose hA y
      rw [hXA]
      exact Submodule.starProjection_eq_self_iff.mpr
        (hAdjRange ▸ A.moorePenrose_apply_mem_ker_orthogonal hA y)
    conv_lhs => rw [hy, map_add, hXrange, hXorth, add_zero]

/-- Characterization (iii) of `T MPI caracterizacion`: `X = A†` iff `X ∘L A ∘L A* = A*` and
`X ∘L X* ∘L A* = X`. -/
theorem eq_moorePenrose_iff_comp_self_adjoint_eq_adjoint
    (A : H₁ →L[𝕜] H₂) (hA : IsClosed (A.range : Set H₂)) (X : H₂ →L[𝕜] H₁) :
    X = A.moorePenrose hA ↔
      X ∘L A ∘L A.adjoint = A.adjoint ∧ X ∘L X.adjoint ∘L A.adjoint = X := by
  have : CompleteSpace A.adjoint.range :=
    (A.isClosed_range_adjoint_of_isClosed_range hA).completeSpace_coe
  have : CompleteSpace A.range := hA.completeSpace_coe
  constructor
  · rintro rfl
    refine ⟨?_, ?_⟩
    · ext y; change (A.moorePenrose hA ∘L A) (A.adjoint y) = A.adjoint y
      rw [A.moorePenrose_comp_eq_starProjection_ker_orthogonal hA]
      exact Submodule.starProjection_eq_self_iff.mpr (A.adjoint_apply_mem_orthogonal_ker y)
    · rw [← ContinuousLinearMap.adjoint_comp, A.comp_moorePenrose_eq_starProjection_range hA,
        (isSelfAdjoint_starProjection A.range).adjoint_eq,
        ← A.comp_moorePenrose_eq_starProjection_range hA, ← ContinuousLinearMap.comp_assoc]
      exact ((eq_moorePenrose_iff_penrose A hA (A.moorePenrose hA)).mp rfl).2.1
  · rintro ⟨h1, h2⟩
    rw [eq_moorePenrose_iff_comp_adjoint_eq_starProjection_and_ker A hA X]
    have hXA := comp_eq_starProjection_range_adjoint_of_fix A hA (X := X) <| by
      rintro _ ⟨y, rfl⟩; change (X ∘L A ∘L A.adjoint) y = A.adjoint y; rw [h1]
    refine ⟨hXA, ker_eq_ker_adjoint_of_comp_eq_starProjection_range_adjoint A hA hXA ?_ ?_⟩
    · intro y
      have hm : A.rangeᗮ.starProjection y ∈ A.adjoint.ker :=
        A.orthogonal_range ▸ A.rangeᗮ.starProjection_apply_mem y
      have horth0 : A.adjoint (A.rangeᗮ.starProjection y) = 0 := by
        simpa only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] using hm
      conv_lhs =>
        rw [← h2, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
          horth0, map_zero, map_zero]
    · intro y hy
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hy ⊢
      conv_lhs =>
        rw [← h2, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
          hy, map_zero, map_zero]

/-- Characterization (iv) of `T MPI caracterizacion`: `X = A†` iff
`(X ∘L A) ∘L P_{R(A*)} = P_{R(A*)}` and `X ∘L P_{N(A*)} = 0`. -/
theorem eq_moorePenrose_iff_comp_starProjection_range_adjoint
    (A : H₁ →L[𝕜] H₂) (hA : IsClosed (A.range : Set H₂))
    [A.adjoint.range.HasOrthogonalProjection] [A.adjoint.ker.HasOrthogonalProjection]
    (X : H₂ →L[𝕜] H₁) :
    X = A.moorePenrose hA ↔
      (X ∘L A) ∘L A.adjoint.range.starProjection = A.adjoint.range.starProjection ∧
        X ∘L A.adjoint.ker.starProjection = 0 := by
  have hAdjRange := A.range_adjoint_eq_orthogonal_ker_of_isClosed_range hA
  have : CompleteSpace A.range := hA.completeSpace_coe
  constructor
  · rintro rfl
    refine ⟨?_, ?_⟩
    · rw [(A.moorePenrose_comp_eq_starProjection_ker_orthogonal hA).trans
        (starProjection_congr hAdjRange.symm)]
      ext x
      exact Submodule.starProjection_eq_self_iff.mpr (A.adjoint.range.starProjection_apply_mem x)
    · ext y; rw [ContinuousLinearMap.comp_apply, zero_apply]
      apply A.moorePenrose_apply_of_mem_orthogonal_range hA
      rw [A.orthogonal_range]; exact A.adjoint.ker.starProjection_apply_mem y
  · rintro ⟨h1, h2⟩
    rw [eq_moorePenrose_iff_comp_adjoint_eq_starProjection_and_ker A hA X]
    have hXA := comp_eq_starProjection_range_adjoint_of_fix A hA (X := X) fun u hu ↦ by
      rw [← Submodule.starProjection_eq_self_iff.mpr hu,
        ← ContinuousLinearMap.comp_apply (X ∘L A) A.adjoint.range.starProjection, h1]
    refine ⟨hXA, ker_eq_ker_adjoint_of_comp_eq_starProjection_range_adjoint A hA hXA ?_ ?_⟩
    · exact fun y ↦ by rw [starProjection_congr A.orthogonal_range]; exact DFunLike.congr_fun h2 y
    · intro y hy
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
        ← Submodule.starProjection_eq_self_iff.mpr hy,
        ← ContinuousLinearMap.comp_apply X A.adjoint.ker.starProjection, h2, zero_apply]

/-- Characterization (vi) of `T MPI caracterizacion`: `X = A†` iff `A ∘L X = P_{R(A)}` and
`X ∘L A = P_{R(X)}` (with `R(X)` admitting an orthogonal projection). -/
theorem eq_moorePenrose_iff_comp_eq_starProjection_range_and_self
    (A : H₁ →L[𝕜] H₂) (hA : IsClosed (A.range : Set H₂))
    [A.range.HasOrthogonalProjection] (X : H₂ →L[𝕜] H₁) :
    X = A.moorePenrose hA ↔
      A ∘L X = A.range.starProjection ∧
        ∃ (_ : X.range.HasOrthogonalProjection), X ∘L A = X.range.starProjection := by
  constructor
  · rintro rfl
    have : CompleteSpace (A.moorePenrose hA).range :=
      (A.isClosed_range_moorePenrose hA).completeSpace_coe
    exact ⟨A.comp_moorePenrose_eq_starProjection_range hA, inferInstance,
      (A.moorePenrose_comp_eq_starProjection_ker_orthogonal hA).trans
        (starProjection_congr (A.range_moorePenrose hA).symm)⟩
  · rintro ⟨hAX, _, hXA⟩
    rw [eq_moorePenrose_iff_penrose A hA X]
    refine ⟨?_, ?_, hAX ▸ (isSelfAdjoint_starProjection A.range).adjoint_eq,
      hXA ▸ (isSelfAdjoint_starProjection X.range).adjoint_eq⟩
    · ext x; change (A ∘L X) (A x) = A x
      rw [hAX]; exact Submodule.starProjection_eq_self_iff.mpr ⟨x, rfl⟩
    · ext y; change (X ∘L A) (X y) = X y
      rw [hXA]; exact Submodule.starProjection_eq_self_iff.mpr ⟨y, rfl⟩

/-- Complete `TFAE` bundling `X = A.moorePenrose hA` with characterizations (i)--(vi) of
`T MPI caracterizacion`. -/
theorem tfae_eq_moorePenrose (A : H₁ →L[𝕜] H₂) (hA : IsClosed (A.range : Set H₂))
    [A.range.HasOrthogonalProjection] [A.adjoint.range.HasOrthogonalProjection]
    [A.adjoint.ker.HasOrthogonalProjection] (X : H₂ →L[𝕜] H₁) :
    List.TFAE
      [ X = A.moorePenrose hA,
        A ∘L X = A.range.starProjection ∧ X.adjoint.ker = A.ker,
        A ∘L X = A.range.starProjection ∧
          X ∘L A = A.adjoint.range.starProjection ∧ X ∘L A ∘L X = X,
        X ∘L A ∘L A.adjoint = A.adjoint ∧ X ∘L X.adjoint ∘L A.adjoint = X,
        (X ∘L A) ∘L A.adjoint.range.starProjection = A.adjoint.range.starProjection ∧
          X ∘L A.adjoint.ker.starProjection = 0,
        X ∘L A = A.adjoint.range.starProjection ∧ X.ker = A.adjoint.ker,
        A ∘L X = A.range.starProjection ∧
          ∃ (_ : X.range.HasOrthogonalProjection), X ∘L A = X.range.starProjection ] := by
  tfae_have 1 ↔ 2 := eq_moorePenrose_iff_comp_eq_starProjection_range_and_ker_adjoint A hA X
  tfae_have 1 ↔ 3 := eq_moorePenrose_iff_comp_eq_starProjection_and_outer A hA X
  tfae_have 1 ↔ 4 := eq_moorePenrose_iff_comp_self_adjoint_eq_adjoint A hA X
  tfae_have 1 ↔ 5 := eq_moorePenrose_iff_comp_starProjection_range_adjoint A hA X
  tfae_have 1 ↔ 6 := eq_moorePenrose_iff_comp_adjoint_eq_starProjection_and_ker A hA X
  tfae_have 1 ↔ 7 := eq_moorePenrose_iff_comp_eq_starProjection_range_and_self A hA X
  tfae_finish

end Characterization

section AdjointExpressions

variable {𝕜 H₁ H₂ : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂] [CompleteSpace H₂]

/-- If `A` has closed range, then `A* ∘L A` has closed range (`A.kerᗮ`). -/
theorem isClosed_range_normalGram (A : H₁ →L[𝕜] H₂) (hA : IsClosed (A.range : Set H₂)) :
    IsClosed ((A.adjoint ∘L A).range : Set H₁) := by
  change IsClosed (A.normalGram.range : Set H₁)
  rw [A.range_normalGram_eq_orthogonal_ker_of_isClosed_range hA]
  exact A.ker.isClosed_orthogonal

/-- If `A` has closed range, then `A ∘L A*` has closed range. -/
theorem isClosed_range_self_comp_adjoint (A : H₁ →L[𝕜] H₂) (hA : IsClosed (A.range : Set H₂)) :
    IsClosed ((A ∘L A.adjoint).range : Set H₂) := by
  simpa only [ContinuousLinearMap.adjoint_adjoint] using
    isClosed_range_normalGram A.adjoint (A.isClosed_range_adjoint_of_isClosed_range hA)

/-- Proposition `P MPI usando adjunta`(i), left identity: `A† = (A* A)† A*`. -/
theorem moorePenrose_eq_moorePenrose_adjoint_comp_self_comp_adjoint
    (A : H₁ →L[𝕜] H₂) (hA : IsClosed (A.range : Set H₂)) :
    A.moorePenrose hA =
      (A.adjoint ∘L A).moorePenrose (isClosed_range_normalGram A hA) ∘L A.adjoint := by
  have : CompleteSpace A.adjoint.range :=
    (A.isClosed_range_adjoint_of_isClosed_range hA).completeSpace_coe
  have : CompleteSpace A.ker := (isClosed_singleton.preimage A.continuous).completeSpace_coe
  have h1 := isClosed_range_normalGram A hA
  have hAdjRange := A.range_adjoint_eq_orthogonal_ker_of_isClosed_range hA
  symm
  rw [eq_moorePenrose_iff_comp_adjoint_eq_starProjection_and_ker A hA]
  refine ⟨?_, ?_⟩
  · rw [ContinuousLinearMap.comp_assoc,
      (A.adjoint ∘L A).moorePenrose_comp_eq_starProjection_ker_orthogonal h1]
    exact starProjection_congr (by rw [A.ker_adjoint_comp_self, hAdjRange])
  · ext y
    change A.adjoint y ∈ ((A.adjoint ∘L A).moorePenrose h1).ker ↔ A.adjoint y = 0
    rw [(A.adjoint ∘L A).ker_moorePenrose h1,
      show (A.adjoint ∘L A).range = A.kerᗮ from
        A.range_normalGram_eq_orthogonal_ker_of_isClosed_range hA,
      Submodule.orthogonal_orthogonal]
    exact ⟨fun hy ↦ Submodule.disjoint_def.mp A.ker.orthogonal_disjoint _ hy
      (A.adjoint_apply_mem_orthogonal_ker y), fun hy ↦ by rw [hy]; exact Submodule.zero_mem _⟩

/-- Proposition `P MPI usando adjunta`(i), right identity: `A† = A* (A A*)†`. -/
theorem moorePenrose_eq_adjoint_comp_moorePenrose_self_comp_adjoint
    (A : H₁ →L[𝕜] H₂) (hA : IsClosed (A.range : Set H₂)) :
    A.moorePenrose hA =
      A.adjoint ∘L (A ∘L A.adjoint).moorePenrose (isClosed_range_self_comp_adjoint A hA) := by
  have h2 := isClosed_range_self_comp_adjoint A hA
  have hLeft := moorePenrose_eq_moorePenrose_adjoint_comp_self_comp_adjoint
    A.adjoint (A.isClosed_range_adjoint_of_isClosed_range hA)
  rw [moorePenrose_congr (by rw [ContinuousLinearMap.adjoint_adjoint]) _ h2,
    ContinuousLinearMap.adjoint_adjoint] at hLeft
  have hadj := congrArg ContinuousLinearMap.adjoint hLeft
  rw [A.moorePenrose_adjoint hA, ContinuousLinearMap.adjoint_adjoint,
    ContinuousLinearMap.adjoint_comp, ← ContinuousLinearMap.moorePenrose_adjoint,
    moorePenrose_congr
      (by rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint]) _ h2]
    at hadj
  exact hadj

/-- Proposition `P MPI usando adjunta`(ii): if `N(A) = {0}`, then `A* A` is invertible and
`A† = (A* A)⁻¹ A*`. -/
theorem isInvertible_adjoint_comp_self_and_moorePenrose_of_ker_eq_bot
    (A : H₁ →L[𝕜] H₂) (hA : IsClosed (A.range : Set H₂)) (hker : A.ker = ⊥) :
    (A.adjoint ∘L A).IsInvertible ∧
      A.moorePenrose hA = (A.adjoint ∘L A).inverse ∘L A.adjoint := by
  have hinj : Function.Injective A := (LinearMap.ker_eq_bot (f := (A : H₁ →ₗ[𝕜] H₂))).mp hker
  exact ⟨A.isInvertible_normalGram_of_injective_of_isClosed_range hinj hA,
    A.moorePenrose_eq_normalGram_inverse_comp_adjoint hinj hA⟩

/-- Proposition `P MPI usando adjunta`(iii): if `R(A) = H₂`, then `A A*` is invertible and
`A† = A* (A A*)⁻¹`. -/
theorem isInvertible_self_comp_adjoint_and_moorePenrose_of_range_eq_top
    (A : H₁ →L[𝕜] H₂) (hA : IsClosed (A.range : Set H₂)) (hrange : A.range = ⊤) :
    (A ∘L A.adjoint).IsInvertible ∧
      A.moorePenrose hA = A.adjoint ∘L (A ∘L A.adjoint).inverse := by
  have hAdjKer : A.adjoint.ker = ⊥ := by
    rw [← A.orthogonal_range, hrange, Submodule.top_orthogonal_eq_bot]
  obtain ⟨hinv, hmp⟩ := isInvertible_adjoint_comp_self_and_moorePenrose_of_ker_eq_bot
    A.adjoint (A.isClosed_range_adjoint_of_isClosed_range hA) hAdjKer
  rw [ContinuousLinearMap.adjoint_adjoint] at hinv hmp
  have hinvAdj : ((A ∘L A.adjoint).inverse).adjoint = (A ∘L A.adjoint).inverse := by
    rw [← ContinuousLinearMap.ringInverse_eq_inverse, ← ContinuousLinearMap.ringInverse_adjoint,
      ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint]
  have hadj := congrArg ContinuousLinearMap.adjoint hmp
  rw [A.moorePenrose_adjoint hA, ContinuousLinearMap.adjoint_adjoint,
    ContinuousLinearMap.adjoint_comp, hinvAdj] at hadj
  exact ⟨hinv, hadj⟩

end AdjointExpressions

section SumOfOperatorsNoFintype

variable {𝕜 H₁ H₂ ι : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂] [CompleteSpace H₂]

/-- Range orthogonality follows from `R(A k) ≤ N(A k'*)` (`k ≠ k'`). -/
theorem pairwise_isOrtho_range_of_range_le_ker_adjoint (A : ι → H₁ →L[𝕜] H₂)
    (hRange : ∀ k k', k ≠ k' → (A k).range ≤ (A k').adjoint.ker) :
    Pairwise (fun k k' ↦ (A k).range.IsOrtho (A k').range) := fun k k' hk ↦ by
  dsimp only; rw [Submodule.isOrtho_iff_le, (A k').orthogonal_range]; exact hRange k k' hk

/-- Adjoint-range orthogonality follows from `R(A k*) ≤ N(A k')` (`k ≠ k'`). -/
theorem pairwise_isOrtho_range_adjoint_of_range_adjoint_le_ker (A : ι → H₁ →L[𝕜] H₂)
    (hRangeAdj : ∀ k k', k ≠ k' → (A k).adjoint.range ≤ (A k').ker) :
    Pairwise (fun k k' ↦ (A k).adjoint.range.IsOrtho (A k').adjoint.range) := fun k k' hk ↦ by
  dsimp only
  rw [Submodule.isOrtho_iff_le, (A k').adjoint.orthogonal_range,
    ContinuousLinearMap.adjoint_adjoint]
  exact hRangeAdj k k' hk

private lemma isClosed_biSup_range_of_pairwise_isOrtho (W : ι → Submodule 𝕜 H₂)
    (hW : ∀ k, IsClosed (W k : Set H₂)) (hOrtho : Pairwise (fun k k' ↦ (W k).IsOrtho (W k')))
    (s : Finset ι) : IsClosed ((⨆ k ∈ s, W k : Submodule 𝕜 H₂) : Set H₂) := by
  classical
  induction s using Finset.induction with
  | empty =>
    have hempty : (⨆ k ∈ (∅ : Finset ι), W k : Submodule 𝕜 H₂) = ⊥ := by simp
    rw [hempty, Submodule.bot_coe]; exact isClosed_singleton
  | @insert a s ha ih =>
    have hsup : (⨆ k ∈ insert a s, W k : Submodule 𝕜 H₂) = W a ⊔ ⨆ k ∈ s, W k := by
      simp [Finset.mem_insert, iSup_or, iSup_sup_eq]
    rw [hsup]
    refine Submodule.isClosed_sup_of_isOrtho (hW a) ih
      (Submodule.isOrtho_iff_le.mpr (iSup₂_le fun k hk ↦ ?_)).symm
    exact Submodule.isOrtho_iff_le.mp (hOrtho (fun heq : k = a ↦ ha (heq ▸ hk)))

private lemma range_sum_finset_eq_biSup (A : ι → H₁ →L[𝕜] H₂)
    (hA : ∀ k, IsClosed ((A k).range : Set H₂))
    (hRangeAdj : ∀ k k', k ≠ k' → (A k).adjoint.range ≤ (A k').ker) (s : Finset ι) :
    (∑ k ∈ s, A k).range = ⨆ k ∈ s, (A k).range := by
  refine le_antisymm ?_ (iSup₂_le ?_)
  · rintro _ ⟨x, rfl⟩
    rw [ContinuousLinearMap.coe_coe, sum_apply]
    exact Submodule.sum_mem _ fun k hk ↦
      Submodule.mem_iSup_of_mem k (Submodule.mem_iSup_of_mem hk (LinearMap.mem_range_self _ x))
  · rintro k hk _ ⟨x, rfl⟩
    have : CompleteSpace (A k).ker :=
      (isClosed_singleton.preimage (A k).continuous).completeSpace_coe
    let u : H₁ := (A k).kerᗮ.starProjection x
    have hu_adj : u ∈ (A k).adjoint.range := by
      rw [(A k).range_adjoint_eq_orthogonal_ker_of_isClosed_range (hA k)]
      exact (A k).kerᗮ.starProjection_apply_mem x
    have hAk : A k u = A k x := by
      have hm : (A k).ker.starProjection x ∈ (A k).ker := (A k).ker.starProjection_apply_mem x
      have hx : x - u = (A k).ker.starProjection x := by
        dsimp [u]; rw [Submodule.starProjection_orthogonal_val, sub_sub_cancel]
      have h0 : A k (x - u) = 0 := by
        simpa only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, ← hx] using hm
      rw [map_sub, sub_eq_zero] at h0; exact h0.symm
    refine ⟨u, ?_⟩
    rw [ContinuousLinearMap.coe_coe, sum_apply]
    have hsum : ∑ j ∈ s, A j u = A k u := Finset.sum_eq_single_of_mem k hk fun j _ hjk ↦ by
      simpa only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] using
        hRangeAdj k j hjk.symm hu_adj
    rw [hsum, hAk, ContinuousLinearMap.coe_coe]

/-- Part (i) of `T MPI expression sum`, first identity: `A k ∘L (A k')† = 0` (`k ≠ k'`). -/
theorem comp_moorePenrose_eq_zero_of_ne (A : ι → H₁ →L[𝕜] H₂)
    (hA : ∀ k, IsClosed ((A k).range : Set H₂))
    (hRangeAdj : ∀ k k', k ≠ k' → (A k).adjoint.range ≤ (A k').ker)
    {k k' : ι} (hk : k ≠ k') : A k ∘L (A k').moorePenrose (hA k') = 0 := by
  ext y; rw [ContinuousLinearMap.comp_apply, zero_apply]
  have hmem : (A k').moorePenrose (hA k') y ∈ (A k').adjoint.range := by
    rw [(A k').range_adjoint_eq_orthogonal_ker_of_isClosed_range (hA k')]
    exact (A k').moorePenrose_apply_mem_ker_orthogonal (hA k') y
  simpa only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] using hRangeAdj k' k hk.symm hmem

/-- Part (i) of `T MPI expression sum`, second identity: `(A k)† ∘L A k' = 0` (`k ≠ k'`). -/
theorem moorePenrose_comp_eq_zero_of_ne (A : ι → H₁ →L[𝕜] H₂)
    (hA : ∀ k, IsClosed ((A k).range : Set H₂))
    (hRange : ∀ k k', k ≠ k' → (A k).range ≤ (A k').adjoint.ker)
    {k k' : ι} (hk : k ≠ k') : (A k).moorePenrose (hA k) ∘L A k' = 0 := by
  ext x; rw [ContinuousLinearMap.comp_apply, zero_apply]
  exact (A k).moorePenrose_apply_of_mem_orthogonal_range (hA k)
    ((A k).orthogonal_range ▸ hRange k' k hk.symm (LinearMap.mem_range_self _ x))

end SumOfOperatorsNoFintype

section SumOfOperators

variable {𝕜 H₁ H₂ ι : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂] [CompleteSpace H₂]
  [Fintype ι]

/-- Part (ii) of `T MPI expression sum`: `R(∑ k, A k) = ⨆ k, R(A k)`. -/
theorem range_sum_eq_iSup (A : ι → H₁ →L[𝕜] H₂)
    (hA : ∀ k, IsClosed ((A k).range : Set H₂))
    (hRangeAdj : ∀ k k', k ≠ k' → (A k).adjoint.range ≤ (A k').ker) :
    (∑ k : ι, A k).range = ⨆ k : ι, (A k).range := by
  simpa only [Finset.mem_univ, iSup_true] using
    range_sum_finset_eq_biSup A hA hRangeAdj Finset.univ

/-- Closedness of `R(∑ k, A k)` in `T MPI expression sum`. -/
theorem isClosed_range_sum (A : ι → H₁ →L[𝕜] H₂)
    (hA : ∀ k, IsClosed ((A k).range : Set H₂))
    (hRange : ∀ k k', k ≠ k' → (A k).range ≤ (A k').adjoint.ker)
    (hRangeAdj : ∀ k k', k ≠ k' → (A k).adjoint.range ≤ (A k').ker) :
    IsClosed ((∑ k : ι, A k).range : Set H₂) := by
  rw [range_sum_eq_iSup A hA hRangeAdj]
  simpa only [Finset.mem_univ, iSup_true] using
    isClosed_biSup_range_of_pairwise_isOrtho (fun k ↦ (A k).range) hA
      (pairwise_isOrtho_range_of_range_le_ker_adjoint A hRange) Finset.univ

/-- Part (ii) of `T MPI expression sum` for adjoints: `R(∑ k, A k*) = ⨆ k, R(A k*)`. -/
theorem range_sum_adjoint_eq_iSup (A : ι → H₁ →L[𝕜] H₂)
    (hA : ∀ k, IsClosed ((A k).range : Set H₂))
    (hRange : ∀ k k', k ≠ k' → (A k).range ≤ (A k').adjoint.ker) :
    (∑ k : ι, (A k).adjoint).range = ⨆ k : ι, (A k).adjoint.range :=
  range_sum_eq_iSup (fun k ↦ (A k).adjoint)
    (fun k ↦ (A k).isClosed_range_adjoint_of_isClosed_range (hA k)) fun k k' hk ↦ by
      simpa only [ContinuousLinearMap.adjoint_adjoint] using hRange k k' hk

/-- Closedness of `R(∑ k, A k*)` in `T MPI expression sum`. -/
theorem isClosed_range_sum_adjoint (A : ι → H₁ →L[𝕜] H₂)
    (hA : ∀ k, IsClosed ((A k).range : Set H₂))
    (hRange : ∀ k k', k ≠ k' → (A k).range ≤ (A k').adjoint.ker)
    (hRangeAdj : ∀ k k', k ≠ k' → (A k).adjoint.range ≤ (A k').ker) :
    IsClosed ((∑ k : ι, (A k).adjoint).range : Set H₁) := by
  have hadj : (∑ k : ι, (A k).adjoint) = (∑ k : ι, A k).adjoint := by rw [map_sum]
  exact hadj ▸ (∑ k : ι, A k).isClosed_range_adjoint_of_isClosed_range
    (isClosed_range_sum A hA hRange hRangeAdj)

/-- Part (iii) of `T MPI expression sum`: `N(∑ k, A k) = ⨅ k, N(A k)`. -/
theorem ker_sum_eq_iInf (A : ι → H₁ →L[𝕜] H₂)
    (hRange : ∀ k k', k ≠ k' → (A k).range ≤ (A k').adjoint.ker) :
    (∑ k : ι, A k).ker = ⨅ k : ι, (A k).ker := by
  classical
  ext x
  simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, sum_apply, Submodule.mem_iInf]
  refine ⟨fun hx k₀ ↦ ?_, fun hx ↦ Finset.sum_eq_zero fun k _ ↦ hx k⟩
  have hsplit : A k₀ x + ∑ k ∈ Finset.univ.erase k₀, A k x = 0 := by
    rwa [Finset.add_sum_erase Finset.univ (fun k ↦ A k x) (Finset.mem_univ k₀)]
  have hmem_orth : A k₀ x ∈ (A k₀).rangeᗮ := by
    rw [eq_neg_of_add_eq_zero_left hsplit]
    refine Submodule.neg_mem _ (Submodule.sum_mem _ fun k hk ↦ ?_)
    rw [(A k₀).orthogonal_range]
    exact hRange k k₀ (Finset.mem_erase.mp hk).1 (LinearMap.mem_range_self _ x)
  exact Submodule.disjoint_def.mp (A k₀).range.orthogonal_disjoint _
    (LinearMap.mem_range_self _ x) hmem_orth

/-- Part (iii) of `T MPI expression sum` for adjoints: `N(∑ k, A k*) = ⨅ k, N(A k*)`. -/
theorem ker_sum_adjoint_eq_iInf (A : ι → H₁ →L[𝕜] H₂)
    (hRangeAdj : ∀ k k', k ≠ k' → (A k).adjoint.range ≤ (A k').ker) :
    (∑ k : ι, (A k).adjoint).ker = ⨅ k : ι, (A k).adjoint.ker :=
  ker_sum_eq_iInf (fun k ↦ (A k).adjoint) fun k k' hk ↦ by
    simpa only [ContinuousLinearMap.adjoint_adjoint] using hRangeAdj k k' hk

/-- Part (iv) of `T MPI expression sum`: `(∑ k, A k)† = ∑ k, (A k)†`. -/
theorem moorePenrose_sum_eq_sum_moorePenrose (A : ι → H₁ →L[𝕜] H₂)
    (hA : ∀ k, IsClosed ((A k).range : Set H₂))
    (hRange : ∀ k k', k ≠ k' → (A k).range ≤ (A k').adjoint.ker)
    (hRangeAdj : ∀ k k', k ≠ k' → (A k).adjoint.range ≤ (A k').ker)
    (hSum : IsClosed ((∑ k : ι, A k).range : Set H₂)) :
    (∑ k : ι, A k).moorePenrose hSum = ∑ k : ι, (A k).moorePenrose (hA k) := by
  classical
  symm
  rw [eq_moorePenrose_iff_penrose (∑ k : ι, A k) hSum]
  have hSM : (∑ k : ι, A k) ∘L (∑ k : ι, (A k).moorePenrose (hA k)) =
      ∑ k : ι, A k ∘L (A k).moorePenrose (hA k) :=
    sum_comp_sum_diag A _ fun k k' hk ↦ comp_moorePenrose_eq_zero_of_ne A hA hRangeAdj hk
  have hMS : (∑ k : ι, (A k).moorePenrose (hA k)) ∘L (∑ k : ι, A k) =
      ∑ k : ι, (A k).moorePenrose (hA k) ∘L A k :=
    sum_comp_sum_diag _ A fun k k' hk ↦ moorePenrose_comp_eq_zero_of_ne A hA hRange hk
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← ContinuousLinearMap.comp_assoc, hSM]
    rw [sum_comp_sum_diag (fun k ↦ A k ∘L (A k).moorePenrose (hA k)) A fun k k' hk ↦ by
      rw [ContinuousLinearMap.comp_assoc, moorePenrose_comp_eq_zero_of_ne A hA hRange hk,
        ContinuousLinearMap.comp_zero]]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [ContinuousLinearMap.comp_assoc]
    exact ((eq_moorePenrose_iff_penrose (A k) (hA k) ((A k).moorePenrose (hA k))).mp rfl).1
  · rw [← ContinuousLinearMap.comp_assoc, hMS]
    rw [sum_comp_sum_diag (fun k ↦ (A k).moorePenrose (hA k) ∘L A k)
      (fun k ↦ (A k).moorePenrose (hA k)) fun k k' hk ↦ by
        rw [ContinuousLinearMap.comp_assoc, comp_moorePenrose_eq_zero_of_ne A hA hRangeAdj hk,
          ContinuousLinearMap.comp_zero]]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [ContinuousLinearMap.comp_assoc]
    exact ((eq_moorePenrose_iff_penrose (A k) (hA k) ((A k).moorePenrose (hA k))).mp rfl).2.1
  · rw [hSM, map_sum]
    exact Finset.sum_congr rfl fun k _ ↦
      ((eq_moorePenrose_iff_penrose (A k) (hA k) ((A k).moorePenrose (hA k))).mp rfl).2.2.1
  · rw [hMS, map_sum]
    exact Finset.sum_congr rfl fun k _ ↦
      ((eq_moorePenrose_iff_penrose (A k) (hA k) ((A k).moorePenrose (hA k))).mp rfl).2.2.2

/-- Orthogonal projection additivity for `R(∑ k, A k)`:
`P_{R(∑ k, A k)} = ∑ k, P_{R(A k)}`. -/
theorem starProjection_range_sum_eq_sum (A : ι → H₁ →L[𝕜] H₂)
    (hA : ∀ k, IsClosed ((A k).range : Set H₂))
    (hRange : ∀ k k', k ≠ k' → (A k).range ≤ (A k').adjoint.ker)
    (hRangeAdj : ∀ k k', k ≠ k' → (A k).adjoint.range ≤ (A k').ker)
    [(∑ k : ι, A k).range.HasOrthogonalProjection]
    [∀ k, (A k).range.HasOrthogonalProjection] :
    (∑ k : ι, A k).range.starProjection = ∑ k : ι, (A k).range.starProjection := by
  classical
  have hSum := isClosed_range_sum A hA hRange hRangeAdj
  rw [← (∑ k : ι, A k).comp_moorePenrose_eq_starProjection_range hSum,
    moorePenrose_sum_eq_sum_moorePenrose A hA hRange hRangeAdj hSum,
    sum_comp_sum_diag A _ fun k k' hk ↦ comp_moorePenrose_eq_zero_of_ne A hA hRangeAdj hk]
  exact Finset.sum_congr rfl fun k _ ↦ (A k).comp_moorePenrose_eq_starProjection_range (hA k)

/-- Corollary `C 134 inverse`: `(∑ k, A k)†` is a `{1, 3, 4}`-inverse of `A k₀` for each `k₀`. -/
theorem isOneThreeFourInverse_moorePenrose_sum (A : ι → H₁ →L[𝕜] H₂)
    (hA : ∀ k, IsClosed ((A k).range : Set H₂))
    (hRange : ∀ k k', k ≠ k' → (A k).range ≤ (A k').adjoint.ker)
    (hRangeAdj : ∀ k k', k ≠ k' → (A k).adjoint.range ≤ (A k').ker)
    (hSum : IsClosed ((∑ k : ι, A k).range : Set H₂)) (k₀ : ι) :
    IsOneThreeFourInverse (A k₀) ((∑ k : ι, A k).moorePenrose hSum) := by
  classical
  rw [moorePenrose_sum_eq_sum_moorePenrose A hA hRange hRangeAdj hSum]
  have hleft : A k₀ ∘L (∑ k : ι, (A k).moorePenrose (hA k)) =
      A k₀ ∘L (A k₀).moorePenrose (hA k₀) := by
    rw [clm_comp_sum]
    exact Finset.sum_eq_single k₀
      (fun k _ hk ↦ comp_moorePenrose_eq_zero_of_ne A hA hRangeAdj hk.symm)
      (fun h ↦ absurd (Finset.mem_univ k₀) h)
  have hright : (∑ k : ι, (A k).moorePenrose (hA k)) ∘L A k₀ =
      (A k₀).moorePenrose (hA k₀) ∘L A k₀ := by
    rw [clm_sum_comp]
    exact Finset.sum_eq_single k₀
      (fun k _ hk ↦ moorePenrose_comp_eq_zero_of_ne A hA hRange hk)
      (fun h ↦ absurd (Finset.mem_univ k₀) h)
  have h134 := isOneThreeFourInverse_moorePenrose (A k₀) (hA k₀)
  rw [isOneThreeFourInverse_iff] at h134 ⊢
  refine ⟨?_, hleft ▸ h134.2.1, hright ▸ h134.2.2⟩
  rw [← ContinuousLinearMap.comp_assoc, hleft, ContinuousLinearMap.comp_assoc]
  exact h134.1

end SumOfOperators

end Papers.arxiv_2112_10856
