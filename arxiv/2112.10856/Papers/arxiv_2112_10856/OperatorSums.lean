module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patricia Mariela Morillas, "Expressions and
   characterizations for the Moore-Penrose inverse", arXiv:2112.10856,
   https://arxiv.org/abs/2112.10856, DOI: https://doi.org/10.13001/ela.2023.7315. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_10856.OperatorsCore

/-!
# Moore--Penrose Inverse Expressions from Operator Sums and Series

Formalization of the operator-sum expressions, single-equation characterizations, and
norm-convergent infinite series result in Section 2 of Patricia Mariela Morillas, "Expressions and
characterizations for the Moore--Penrose inverse" (`arXiv:2112.10856`,
`main.tex`, lines 445--687). All theorems hold under standard Lean
axioms.

## Main declarations

* `range_adjoint_le_ker_sum_erase`, `range_sum_erase_le_ker_adjoint`, `isClosed_range_sum_erase`,
  `sum_adjoint_comp_sum`, `sum_comp_sum_adjoint`, `isClosed_range_sum_normalGram`,
  `isClosed_range_sum_self_comp_adjoint`: Remark (`main.tex:449-454`) and Gram-sum helpers.
* `moorePenrose_eq_moorePenrose_sum_normalGram_comp_sum_adjoint_sub`,
  `sum_normalGram_comp_moorePenrose`,
  `moorePenrose_eq_moorePenrose_sum_normalGram_comp_adjoint`,
  `ker_sum_eq_bot_iff_range_adjoint_eq_ker_sum_erase`,
  `isInvertible_sum_normalGram_of_ker_eq_bot`, `ker_sum_eq_bot_iff_injective`,
  `isInvertible_sum_normalGram_and_comp_eq_adjoint_iff_of_injective`:
  `T MPI expression sum injective` and `C MPI expression sum injective`.
* `moorePenrose_eq_sum_adjoint_comp_moorePenrose_sum_self_comp_adjoint_sub`,
  `moorePenrose_comp_sum_self_comp_adjoint`,
  `moorePenrose_eq_adjoint_comp_moorePenrose_sum_self_comp_adjoint`,
  `range_sum_eq_top_iff_range_sum_erase_eq_ker_adjoint`,
  `isInvertible_sum_self_comp_adjoint_of_range_eq_top`, `range_sum_eq_top_iff_surjective`,
  `isInvertible_sum_self_comp_adjoint_and_comp_eq_adjoint_iff_of_surjective`:
  `T MPI expression sum surjective` and `C MPI expression sum surjective`.
* `sum_comp_eq_starProjection_ker_sum_erase_adjoint_iff_of_isInvertible`,
  `comp_sum_eq_starProjection_ker_sum_erase_iff_of_isInvertible`,
  `eq_moorePenrose_iff_sum_comp_and_comp_sum_of_isInvertible`:
  `T MPI expression sum invertible`.
* `range_tail_le_range`, `eventually_eq_zero_of_hasSum_of_injective_or_surjective`,
  `sum_finset_eq_of_eventually_zero`: norm-convergent series Eq. (2.3) and finite-support
  `Proposition`.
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

private lemma clm_sum_comp {𝕜 E F G ι : Type*} [Semiring 𝕜] [TopologicalSpace E]
    [AddCommMonoid E] [Module 𝕜 E] [TopologicalSpace F] [AddCommMonoid F] [Module 𝕜 F]
    [TopologicalSpace G] [AddCommMonoid G] [Module 𝕜 G] [ContinuousAdd G]
    (s : Finset ι) (f : ι → F →L[𝕜] G) (g : E →L[𝕜] F) :
    (∑ i ∈ s, f i) ∘L g = ∑ i ∈ s, f i ∘L g := by ext x; simp [sum_apply]

private lemma clm_comp_sum {𝕜 E F G ι : Type*} [Semiring 𝕜] [TopologicalSpace E]
    [AddCommMonoid E] [Module 𝕜 E] [TopologicalSpace F] [AddCommMonoid F] [Module 𝕜 F]
    [ContinuousAdd F] [TopologicalSpace G] [AddCommMonoid G] [Module 𝕜 G] [ContinuousAdd G]
    (s : Finset ι) (g : F →L[𝕜] G) (f : ι → E →L[𝕜] F) :
    g ∘L (∑ i ∈ s, f i) = ∑ i ∈ s, g ∘L f i := by ext x; simp [sum_apply, map_sum]

private lemma sum_comp_sum_diag {𝕜 E F G ι : Type*} [Semiring 𝕜] [TopologicalSpace E]
    [AddCommMonoid E] [Module 𝕜 E] [TopologicalSpace F] [AddCommMonoid F] [Module 𝕜 F]
    [ContinuousAdd F] [TopologicalSpace G] [AddCommMonoid G] [Module 𝕜 G] [ContinuousAdd G]
    [Fintype ι] (f : ι → F →L[𝕜] G) (g : ι → E →L[𝕜] F)
    (hcross : ∀ k k', k ≠ k' → f k ∘L g k' = 0) :
    (∑ k : ι, f k) ∘L (∑ k : ι, g k) = ∑ k : ι, f k ∘L g k := by
  classical
  rw [clm_sum_comp]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [clm_comp_sum]
  exact Finset.sum_eq_single k (fun k' _ hk' ↦ hcross k k' hk'.symm)
    (fun h ↦ absurd (Finset.mem_univ k) h)

private lemma isSelfAdjoint_sum_self_comp_adjoint {𝕜 H₁ H₂ ι : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂] [CompleteSpace H₂]
    (s : Finset ι) (A : ι → H₁ →L[𝕜] H₂) :
    (∑ k ∈ s, A k ∘L (A k).adjoint).adjoint = ∑ k ∈ s, A k ∘L (A k).adjoint := by
  rw [map_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint]

private lemma adjoint_range_le_ker_adjoint_adjoint {𝕜 H₁ H₂ ι : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂] [CompleteSpace H₂]
    {A : ι → H₁ →L[𝕜] H₂} (hRangeAdj : ∀ k k', k ≠ k' → (A k).adjoint.range ≤ (A k').ker)
    {k k' : ι} (h : k ≠ k') : (A k).adjoint.range ≤ (A k').adjoint.adjoint.ker := by
  rw [ContinuousLinearMap.adjoint_adjoint]; exact hRangeAdj k k' h

private lemma adjoint_adjoint_range_le_ker_adjoint {𝕜 H₁ H₂ ι : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂] [CompleteSpace H₂]
    {A : ι → H₁ →L[𝕜] H₂} (hRange : ∀ k k', k ≠ k' → (A k).range ≤ (A k').adjoint.ker)
    {k k' : ι} (h : k ≠ k') : (A k).adjoint.adjoint.range ≤ (A k').adjoint.ker := by
  rw [ContinuousLinearMap.adjoint_adjoint]; exact hRange k k' h

end Helpers

section FiniteSumRemark

variable {𝕜 H₁ H₂ ι : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂] [CompleteSpace H₂]
  [Fintype ι]

/-- Remark (`main.tex:449-454`), first inclusion:
`R(A k₀*) ≤ N(∑ k ≠ k₀, A k)`. -/
theorem range_adjoint_le_ker_sum_erase [DecidableEq ι] (A : ι → H₁ →L[𝕜] H₂)
    (hRangeAdj : ∀ k k', k ≠ k' → (A k).adjoint.range ≤ (A k').ker) (k₀ : ι) :
    (A k₀).adjoint.range ≤ (∑ k ∈ Finset.univ.erase k₀, A k).ker := by
  rintro u hu
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, sum_apply]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  simpa only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] using
    hRangeAdj k₀ k (Finset.mem_erase.mp hk).1.symm hu

/-- Remark (`main.tex:449-454`), second inclusion:
`R(∑ k ≠ k₀, A k) ≤ N(A k₀*)`. -/
theorem range_sum_erase_le_ker_adjoint [DecidableEq ι] (A : ι → H₁ →L[𝕜] H₂)
    (hRange : ∀ k k', k ≠ k' → (A k).range ≤ (A k').adjoint.ker) (k₀ : ι) :
    (∑ k ∈ Finset.univ.erase k₀, A k).range ≤ (A k₀).adjoint.ker := by
  rintro _ ⟨x, rfl⟩
  rw [ContinuousLinearMap.coe_coe, sum_apply]
  exact Submodule.sum_mem _ fun k hk ↦
    hRange k k₀ (Finset.mem_erase.mp hk).1 (LinearMap.mem_range_self _ x)

/-- The truncated sum `∑ k ≠ k₀, A k` has closed range. -/
theorem isClosed_range_sum_erase [DecidableEq ι] (A : ι → H₁ →L[𝕜] H₂)
    (hA : ∀ k, IsClosed ((A k).range : Set H₂))
    (hRange : ∀ k k', k ≠ k' → (A k).range ≤ (A k').adjoint.ker)
    (hRangeAdj : ∀ k k', k ≠ k' → (A k).adjoint.range ≤ (A k').ker) (k₀ : ι) :
    IsClosed ((∑ k ∈ Finset.univ.erase k₀, A k).range : Set H₂) := by
  rw [← Finset.sum_coe_sort (Finset.univ.erase k₀) A]
  exact isClosed_range_sum (fun k : ↥(Finset.univ.erase k₀) ↦ A k.1) (fun k ↦ hA k.1)
    (fun k k' hk ↦ hRange k.1 k'.1 (Subtype.coe_ne_coe.mpr hk))
    (fun k k' hk ↦ hRangeAdj k.1 k'.1 (Subtype.coe_ne_coe.mpr hk))

/-- Cross terms vanish for normal Gram sums: `(∑ k, A k*) ∘L (∑ k, A k) = ∑ k, A k* ∘L A k`. -/
theorem sum_adjoint_comp_sum (A : ι → H₁ →L[𝕜] H₂)
    (hRange : ∀ k k', k ≠ k' → (A k).range ≤ (A k').adjoint.ker) :
    (∑ k : ι, (A k).adjoint) ∘L (∑ k : ι, A k) = ∑ k : ι, (A k).adjoint ∘L A k := by
  refine sum_comp_sum_diag (fun k ↦ (A k).adjoint) A fun k k' hk ↦ ?_
  ext x; rw [ContinuousLinearMap.comp_apply, zero_apply]
  simpa only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] using
    hRange k' k hk.symm (LinearMap.mem_range_self _ x)

/-- Cross terms vanish for co-Gram sums: `(∑ k, A k) ∘L (∑ k, A k*) = ∑ k, A k ∘L A k*`. -/
theorem sum_comp_sum_adjoint (A : ι → H₁ →L[𝕜] H₂)
    (hRangeAdj : ∀ k k', k ≠ k' → (A k).adjoint.range ≤ (A k').ker) :
    (∑ k : ι, A k) ∘L (∑ k : ι, (A k).adjoint) = ∑ k : ι, A k ∘L (A k).adjoint := by
  refine sum_comp_sum_diag A (fun k ↦ (A k).adjoint) fun k k' hk ↦ ?_
  ext y; rw [ContinuousLinearMap.comp_apply, zero_apply]
  simpa only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] using
    hRangeAdj k' k hk.symm (LinearMap.mem_range_self _ y)

/-- Closedness of the range of `∑ k, A k* ∘L A k`. -/
theorem isClosed_range_sum_normalGram (A : ι → H₁ →L[𝕜] H₂)
    (hA : ∀ k, IsClosed ((A k).range : Set H₂))
    (hRange : ∀ k k', k ≠ k' → (A k).range ≤ (A k').adjoint.ker)
    (hRangeAdj : ∀ k k', k ≠ k' → (A k).adjoint.range ≤ (A k').ker) :
    IsClosed ((∑ k : ι, (A k).adjoint ∘L A k).range : Set H₁) := by
  rw [← sum_adjoint_comp_sum A hRange, ← map_sum ContinuousLinearMap.adjoint]
  exact isClosed_range_normalGram (∑ k : ι, A k) (isClosed_range_sum A hA hRange hRangeAdj)

/-- Closedness of the range of `∑ k, A k ∘L A k*`. -/
theorem isClosed_range_sum_self_comp_adjoint (A : ι → H₁ →L[𝕜] H₂)
    (hA : ∀ k, IsClosed ((A k).range : Set H₂))
    (hRange : ∀ k k', k ≠ k' → (A k).range ≤ (A k').adjoint.ker)
    (hRangeAdj : ∀ k k', k ≠ k' → (A k).adjoint.range ≤ (A k').ker) :
    IsClosed ((∑ k : ι, A k ∘L (A k).adjoint).range : Set H₂) := by
  rw [← sum_comp_sum_adjoint A hRangeAdj, ← map_sum ContinuousLinearMap.adjoint]
  exact isClosed_range_self_comp_adjoint (∑ k : ι, A k) (isClosed_range_sum A hA hRange hRangeAdj)

end FiniteSumRemark

section SumInjective

variable {𝕜 H₁ H₂ ι : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂] [CompleteSpace H₂]
  [Fintype ι]

/-- Part (i) of `T MPI expression sum injective`:
`A k₀† = (∑ k, A k* A k)† (∑ k, A k*) - ∑ k ≠ k₀, A k†`. -/
theorem moorePenrose_eq_moorePenrose_sum_normalGram_comp_sum_adjoint_sub [DecidableEq ι]
    (A : ι → H₁ →L[𝕜] H₂) (hA : ∀ k, IsClosed ((A k).range : Set H₂))
    (hRange : ∀ k k', k ≠ k' → (A k).range ≤ (A k').adjoint.ker)
    (hRangeAdj : ∀ k k', k ≠ k' → (A k).adjoint.range ≤ (A k').ker)
    (hGram : IsClosed ((∑ k : ι, (A k).adjoint ∘L A k).range : Set H₁)) (k₀ : ι) :
    (A k₀).moorePenrose (hA k₀) =
      ((∑ k : ι, (A k).adjoint ∘L A k).moorePenrose hGram) ∘L (∑ k : ι, (A k).adjoint) -
        ∑ k ∈ Finset.univ.erase k₀, (A k).moorePenrose (hA k) := by
  have hSum := isClosed_range_sum A hA hRange hRangeAdj
  have hMP := moorePenrose_sum_eq_sum_moorePenrose A hA hRange hRangeAdj hSum
  rw [← Finset.add_sum_erase Finset.univ (fun k ↦ (A k).moorePenrose (hA k))
    (Finset.mem_univ k₀)] at hMP
  have hsub := eq_sub_of_add_eq hMP.symm
  rw [hsub, moorePenrose_eq_moorePenrose_adjoint_comp_self_comp_adjoint (∑ k : ι, A k) hSum]
  have heq : (∑ k : ι, A k).adjoint ∘L (∑ k : ι, A k) = ∑ k : ι, (A k).adjoint ∘L A k := by
    rw [map_sum]; exact sum_adjoint_comp_sum A hRange
  rw [moorePenrose_congr heq _ hGram, map_sum]

/-- First identity in part (ii) of `T MPI expression sum injective`:
`(∑ k, A k* A k) A k₀† = A k₀*`. -/
theorem sum_normalGram_comp_moorePenrose (A : ι → H₁ →L[𝕜] H₂)
    (hA : ∀ k, IsClosed ((A k).range : Set H₂))
    (hRangeAdj : ∀ k k', k ≠ k' → (A k).adjoint.range ≤ (A k').ker) (k₀ : ι) :
    (∑ k : ι, (A k).adjoint ∘L A k) ∘L (A k₀).moorePenrose (hA k₀) = (A k₀).adjoint := by
  classical
  rw [clm_sum_comp]
  have hsingle : (∑ k : ι, ((A k).adjoint ∘L A k) ∘L (A k₀).moorePenrose (hA k₀)) =
      ((A k₀).adjoint ∘L A k₀) ∘L (A k₀).moorePenrose (hA k₀) := by
    refine Finset.sum_eq_single k₀ (fun k _ hk ↦ ?_) (fun h ↦ absurd (Finset.mem_univ k₀) h)
    rw [ContinuousLinearMap.comp_assoc,
      comp_moorePenrose_eq_zero_of_ne A hA hRangeAdj hk, ContinuousLinearMap.comp_zero]
  rw [hsingle, ContinuousLinearMap.comp_assoc]
  have hp := (eq_moorePenrose_iff_penrose (A k₀) (hA k₀) ((A k₀).moorePenrose (hA k₀))).mp rfl
  have h1 : (A k₀ ∘L (A k₀).moorePenrose (hA k₀)) ∘L A k₀ = A k₀ := by
    rw [ContinuousLinearMap.comp_assoc]; exact hp.1
  have hadj := congrArg ContinuousLinearMap.adjoint h1
  rw [ContinuousLinearMap.adjoint_comp, hp.2.2.1] at hadj
  exact hadj

/-- Second identity in part (ii) of `T MPI expression sum injective`:
`A k₀† = (∑ k, A k* A k)† A k₀*`. -/
theorem moorePenrose_eq_moorePenrose_sum_normalGram_comp_adjoint (A : ι → H₁ →L[𝕜] H₂)
    (hA : ∀ k, IsClosed ((A k).range : Set H₂))
    (hRange : ∀ k k', k ≠ k' → (A k).range ≤ (A k').adjoint.ker)
    (hRangeAdj : ∀ k k', k ≠ k' → (A k).adjoint.range ≤ (A k').ker)
    (hGram : IsClosed ((∑ k : ι, (A k).adjoint ∘L A k).range : Set H₁)) (k₀ : ι) :
    (A k₀).moorePenrose (hA k₀) =
      ((∑ k : ι, (A k).adjoint ∘L A k).moorePenrose hGram) ∘L (A k₀).adjoint := by
  have hSum := isClosed_range_sum A hA hRange hRangeAdj
  have hleft := congrArg (((∑ k : ι, (A k).adjoint ∘L A k).moorePenrose hGram) ∘L ·)
    (sum_normalGram_comp_moorePenrose A hA hRangeAdj k₀)
  rw [← ContinuousLinearMap.comp_assoc,
    (∑ k : ι, (A k).adjoint ∘L A k).moorePenrose_comp_eq_starProjection_ker_orthogonal hGram]
    at hleft
  have hker : (∑ k : ι, (A k).adjoint ∘L A k).ker = (∑ k : ι, A k).ker := by
    have heq : ∑ k : ι, (A k).adjoint ∘L A k = (∑ k : ι, A k).normalGram := by
      rw [ContinuousLinearMap.normalGram_def, map_sum]; exact (sum_adjoint_comp_sum A hRange).symm
    rw [heq, ContinuousLinearMap.ker_normalGram_eq_ker]
  have hle : ((A k₀).moorePenrose (hA k₀)).range ≤ (∑ k : ι, (A k).adjoint ∘L A k).kerᗮ := by
    rw [hker, ← (∑ k : ι, A k).range_adjoint_eq_orthogonal_ker_of_isClosed_range hSum,
      map_sum ContinuousLinearMap.adjoint, range_sum_adjoint_eq_iSup A hA hRange,
      (A k₀).range_moorePenrose (hA k₀),
      ← (A k₀).range_adjoint_eq_orthogonal_ker_of_isClosed_range (hA k₀)]
    exact le_iSup (fun k ↦ (A k).adjoint.range) k₀
  rw [← hleft]; ext y
  exact (Submodule.starProjection_eq_self_iff.mpr (hle (LinearMap.mem_range_self _ y))).symm

/-- Part (iii) of `T MPI expression sum injective`:
`N(∑ k, A k) = {0}` iff `R(A k₀*) = N(∑ k ≠ k₀, A k)`. -/
theorem ker_sum_eq_bot_iff_range_adjoint_eq_ker_sum_erase [DecidableEq ι] (A : ι → H₁ →L[𝕜] H₂)
    (hA : ∀ k, IsClosed ((A k).range : Set H₂))
    (hRange : ∀ k k', k ≠ k' → (A k).range ≤ (A k').adjoint.ker)
    (hRangeAdj : ∀ k k', k ≠ k' → (A k).adjoint.range ≤ (A k').ker) (k₀ : ι) :
    (∑ k : ι, A k).ker = ⊥ ↔ (A k₀).adjoint.range = (∑ k ∈ Finset.univ.erase k₀, A k).ker := by
  have : CompleteSpace (A k₀).ker :=
    (isClosed_singleton.preimage (A k₀).continuous).completeSpace_coe
  have hAdjRange := (A k₀).range_adjoint_eq_orthogonal_ker_of_isClosed_range (hA k₀)
  constructor
  · intro hker
    refine le_antisymm (range_adjoint_le_ker_sum_erase A hRangeAdj k₀) fun f hf ↦ ?_
    have hsplit : (A k₀).ker.starProjection f + (A k₀).kerᗮ.starProjection f = f :=
      (A k₀).ker.starProjection_add_starProjection_orthogonal f
    have horth_mem : (A k₀).kerᗮ.starProjection f ∈ (∑ k ∈ Finset.univ.erase k₀, A k).ker :=
      range_adjoint_le_ker_sum_erase A hRangeAdj k₀
        (by rw [hAdjRange]; exact (A k₀).kerᗮ.starProjection_apply_mem f)
    have hker_mem : (A k₀).ker.starProjection f ∈ (∑ k ∈ Finset.univ.erase k₀, A k).ker := by
      rw [eq_sub_of_add_eq hsplit]; exact Submodule.sub_mem _ hf horth_mem
    have hsum0 : (∑ k : ι, A k) ((A k₀).ker.starProjection f) = 0 := by
      rw [sum_apply, ← Finset.add_sum_erase Finset.univ (fun k ↦ A k _) (Finset.mem_univ k₀)]
      have h1 : A k₀ ((A k₀).ker.starProjection f) = 0 := by
        simpa only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] using
          (A k₀).ker.starProjection_apply_mem f
      have h2 : ∑ k ∈ Finset.univ.erase k₀, A k ((A k₀).ker.starProjection f) = 0 := by
        simpa only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, sum_apply] using hker_mem
      rw [h1, h2, add_zero]
    have hp0 : (A k₀).ker.starProjection f = 0 := by
      have hm : (A k₀).ker.starProjection f ∈ (∑ k : ι, A k).ker := by
        simpa only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] using hsum0
      rwa [hker, Submodule.mem_bot] at hm
    rw [← hsplit, hp0, zero_add, hAdjRange]
    exact (A k₀).kerᗮ.starProjection_apply_mem f
  · intro heq
    rw [Submodule.eq_bot_iff]; intro f hf
    rw [ker_sum_eq_iInf A hRange, Submodule.mem_iInf] at hf
    have hf_erase : f ∈ (∑ k ∈ Finset.univ.erase k₀, A k).ker := by
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, sum_apply]
      exact Finset.sum_eq_zero fun k _ ↦ by
        simpa only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] using hf k
    exact Submodule.disjoint_def.mp (A k₀).ker.orthogonal_disjoint _ (hf k₀)
      (by rwa [← hAdjRange, heq])

/-- Part (iv) of `T MPI expression sum injective`:
if `N(∑ k, A k) = {0}`, then `∑ k, A k* A k` is invertible. -/
theorem isInvertible_sum_normalGram_of_ker_eq_bot (A : ι → H₁ →L[𝕜] H₂)
    (hA : ∀ k, IsClosed ((A k).range : Set H₂))
    (hRange : ∀ k k', k ≠ k' → (A k).range ≤ (A k').adjoint.ker)
    (hRangeAdj : ∀ k k', k ≠ k' → (A k).adjoint.range ≤ (A k').ker)
    (hker : (∑ k : ι, A k).ker = ⊥) :
    (∑ k : ι, (A k).adjoint ∘L A k).IsInvertible := by
  have heq : ∑ k : ι, (A k).adjoint ∘L A k = (∑ k : ι, A k).adjoint ∘L (∑ k : ι, A k) := by
    rw [map_sum]; exact (sum_adjoint_comp_sum A hRange).symm
  rw [heq]
  exact (isInvertible_adjoint_comp_self_and_moorePenrose_of_ker_eq_bot (∑ k : ι, A k)
    (isClosed_range_sum A hA hRange hRangeAdj) hker).1

omit [CompleteSpace H₁] [CompleteSpace H₂] in
/-- Kernel-triviality characterization of injectivity for `∑ k, A k`. -/
theorem ker_sum_eq_bot_iff_injective (A : ι → H₁ →L[𝕜] H₂) :
    (∑ k : ι, A k).ker = ⊥ ↔ Function.Injective (∑ k : ι, A k) := by
  have h : ⇑((∑ k : ι, A k : H₁ →L[𝕜] H₂) : H₁ →ₗ[𝕜] H₂) = ∑ k : ι, ⇑(A k) := by ext x; simp
  rw [LinearMap.ker_eq_bot, h]

/-- Corollary `C MPI expression sum injective`: if `∑ k, A k` is injective, then `∑ k, A k* A k`
is invertible and `A k₀†` is the unique solution of `(∑ k, A k* A k) ∘L X = A k₀*`. -/
theorem isInvertible_sum_normalGram_and_comp_eq_adjoint_iff_of_injective (A : ι → H₁ →L[𝕜] H₂)
    (hA : ∀ k, IsClosed ((A k).range : Set H₂))
    (hRange : ∀ k k', k ≠ k' → (A k).range ≤ (A k').adjoint.ker)
    (hRangeAdj : ∀ k k', k ≠ k' → (A k).adjoint.range ≤ (A k').ker)
    (hinj : Function.Injective (∑ k : ι, A k)) (k₀ : ι) :
    (∑ k : ι, (A k).adjoint ∘L A k).IsInvertible ∧
      ∀ X : H₂ →L[𝕜] H₁, (∑ k : ι, (A k).adjoint ∘L A k) ∘L X = (A k₀).adjoint ↔
        X = (A k₀).moorePenrose (hA k₀) := by
  have hker := (ker_sum_eq_bot_iff_injective A).mpr hinj
  have hinv := isInvertible_sum_normalGram_of_ker_eq_bot A hA hRange hRangeAdj hker
  refine ⟨hinv, fun X ↦ ⟨fun hX ↦ ?_, fun hX ↦ hX ▸ sum_normalGram_comp_moorePenrose A hA
    hRangeAdj k₀⟩⟩
  ext y
  exact hinv.injective (by
    change ((∑ k : ι, (A k).adjoint ∘L A k) ∘L X) y =
      ((∑ k : ι, (A k).adjoint ∘L A k) ∘L (A k₀).moorePenrose (hA k₀)) y
    rw [hX, sum_normalGram_comp_moorePenrose A hA hRangeAdj k₀])

end SumInjective

section SumSurjective

variable {𝕜 H₁ H₂ ι : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂] [CompleteSpace H₂]
  [Fintype ι]

/-- Part (i) of `T MPI expression sum surjective`:
`A k₀† = (∑ k, A k*) (∑ k, A k A k*)† - ∑ k ≠ k₀, A k†`. -/
theorem moorePenrose_eq_sum_adjoint_comp_moorePenrose_sum_self_comp_adjoint_sub [DecidableEq ι]
    (A : ι → H₁ →L[𝕜] H₂) (hA : ∀ k, IsClosed ((A k).range : Set H₂))
    (hRange : ∀ k k', k ≠ k' → (A k).range ≤ (A k').adjoint.ker)
    (hRangeAdj : ∀ k k', k ≠ k' → (A k).adjoint.range ≤ (A k').ker)
    (hGram' : IsClosed ((∑ k : ι, A k ∘L (A k).adjoint).range : Set H₂)) (k₀ : ι) :
    (A k₀).moorePenrose (hA k₀) =
      (∑ k : ι, (A k).adjoint) ∘L ((∑ k : ι, A k ∘L (A k).adjoint).moorePenrose hGram') -
        ∑ k ∈ Finset.univ.erase k₀, (A k).moorePenrose (hA k) := by
  have hB : ∀ k, IsClosed ((A k).adjoint.range : Set H₁) :=
    fun k ↦ (A k).isClosed_range_adjoint_of_isClosed_range (hA k)
  have hGramB : IsClosed ((∑ k : ι, (A k).adjoint.adjoint ∘L (A k).adjoint).range : Set H₂) := by
    simpa only [ContinuousLinearMap.adjoint_adjoint] using hGram'
  have hadj := congrArg ContinuousLinearMap.adjoint
    (moorePenrose_eq_moorePenrose_sum_normalGram_comp_sum_adjoint_sub (fun k ↦ (A k).adjoint)
      hB (fun _ _ h ↦ adjoint_range_le_ker_adjoint_adjoint hRangeAdj h)
      (fun _ _ h ↦ adjoint_adjoint_range_le_ker_adjoint hRange h) hGramB k₀)
  have hmp_sum : (∑ k ∈ Finset.univ.erase k₀, (A k).adjoint.moorePenrose (hB k)).adjoint =
      ∑ k ∈ Finset.univ.erase k₀, (A k).moorePenrose (hA k) := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [(A k).moorePenrose_adjoint (hA k), ContinuousLinearMap.adjoint_adjoint]
  have hmp_gram :
      ((∑ k : ι, (A k).adjoint.adjoint ∘L (A k).adjoint).moorePenrose hGramB).adjoint =
        (∑ k : ι, A k ∘L (A k).adjoint).moorePenrose hGram' := by
    rw [← ContinuousLinearMap.moorePenrose_adjoint]
    refine moorePenrose_congr ?_ _ hGram'
    simp only [ContinuousLinearMap.adjoint_adjoint, isSelfAdjoint_sum_self_comp_adjoint]
  rw [(A k₀).moorePenrose_adjoint (hA k₀), ContinuousLinearMap.adjoint_adjoint, map_sub,
    ContinuousLinearMap.adjoint_comp, hmp_gram, hmp_sum, map_sum] at hadj
  simpa only [ContinuousLinearMap.adjoint_adjoint] using hadj

/-- First identity in part (ii) of `T MPI expression sum surjective`:
`A k₀† (∑ k, A k A k*) = A k₀*`. -/
theorem moorePenrose_comp_sum_self_comp_adjoint (A : ι → H₁ →L[𝕜] H₂)
    (hA : ∀ k, IsClosed ((A k).range : Set H₂))
    (hRange : ∀ k k', k ≠ k' → (A k).range ≤ (A k').adjoint.ker) (k₀ : ι) :
    (A k₀).moorePenrose (hA k₀) ∘L (∑ k : ι, A k ∘L (A k).adjoint) = (A k₀).adjoint := by
  have hadj := congrArg ContinuousLinearMap.adjoint (sum_normalGram_comp_moorePenrose
    (fun k ↦ (A k).adjoint) (fun k ↦ (A k).isClosed_range_adjoint_of_isClosed_range (hA k))
    (fun _ _ h ↦ adjoint_adjoint_range_le_ker_adjoint hRange h) k₀)
  rw [ContinuousLinearMap.adjoint_comp, (A k₀).moorePenrose_adjoint (hA k₀),
    ContinuousLinearMap.adjoint_adjoint, ContinuousLinearMap.adjoint_adjoint] at hadj
  simpa only [ContinuousLinearMap.adjoint_adjoint, isSelfAdjoint_sum_self_comp_adjoint] using hadj

/-- Second identity in part (ii) of `T MPI expression sum surjective`:
`A k₀† = A k₀* (∑ k, A k A k*)†`. -/
theorem moorePenrose_eq_adjoint_comp_moorePenrose_sum_self_comp_adjoint (A : ι → H₁ →L[𝕜] H₂)
    (hA : ∀ k, IsClosed ((A k).range : Set H₂))
    (hRange : ∀ k k', k ≠ k' → (A k).range ≤ (A k').adjoint.ker)
    (hRangeAdj : ∀ k k', k ≠ k' → (A k).adjoint.range ≤ (A k').ker)
    (hGram' : IsClosed ((∑ k : ι, A k ∘L (A k).adjoint).range : Set H₂)) (k₀ : ι) :
    (A k₀).moorePenrose (hA k₀) =
      (A k₀).adjoint ∘L ((∑ k : ι, A k ∘L (A k).adjoint).moorePenrose hGram') := by
  have hGramB : IsClosed ((∑ k : ι, (A k).adjoint.adjoint ∘L (A k).adjoint).range : Set H₂) := by
    simpa only [ContinuousLinearMap.adjoint_adjoint] using hGram'
  have hadj := congrArg ContinuousLinearMap.adjoint
    (moorePenrose_eq_moorePenrose_sum_normalGram_comp_adjoint (fun k ↦ (A k).adjoint)
      (fun k ↦ (A k).isClosed_range_adjoint_of_isClosed_range (hA k))
      (fun _ _ h ↦ adjoint_range_le_ker_adjoint_adjoint hRangeAdj h)
      (fun _ _ h ↦ adjoint_adjoint_range_le_ker_adjoint hRange h) hGramB k₀)
  rw [(A k₀).moorePenrose_adjoint (hA k₀), ContinuousLinearMap.adjoint_adjoint,
    ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint,
    ← ContinuousLinearMap.moorePenrose_adjoint] at hadj
  refine hadj.trans (congrArg ((A k₀).adjoint ∘L ·) (moorePenrose_congr ?_ _ hGram'))
  simp only [ContinuousLinearMap.adjoint_adjoint, isSelfAdjoint_sum_self_comp_adjoint]

/-- Part (iii) of `T MPI expression sum surjective`:
`R(∑ k, A k) = H₂` iff `R(∑ k ≠ k₀, A k) = N(A k₀*)`. -/
theorem range_sum_eq_top_iff_range_sum_erase_eq_ker_adjoint [DecidableEq ι] (A : ι → H₁ →L[𝕜] H₂)
    (hA : ∀ k, IsClosed ((A k).range : Set H₂))
    (hRange : ∀ k k', k ≠ k' → (A k).range ≤ (A k').adjoint.ker)
    (hRangeAdj : ∀ k k', k ≠ k' → (A k).adjoint.range ≤ (A k').ker) (k₀ : ι) :
    (∑ k : ι, A k).range = ⊤ ↔ (∑ k ∈ Finset.univ.erase k₀, A k).range = (A k₀).adjoint.ker := by
  have hSum := isClosed_range_sum A hA hRange hRangeAdj
  have hErase := isClosed_range_sum_erase A hA hRange hRangeAdj k₀
  have : CompleteSpace (∑ k : ι, A k).range := hSum.completeSpace_coe
  have : CompleteSpace (∑ k ∈ Finset.univ.erase k₀, A k).range := hErase.completeSpace_coe
  have : CompleteSpace (A k₀).range := (hA k₀).completeSpace_coe
  have hInj := ker_sum_eq_bot_iff_range_adjoint_eq_ker_sum_erase (fun k ↦ (A k).adjoint)
    (fun k ↦ (A k).isClosed_range_adjoint_of_isClosed_range (hA k))
    (fun _ _ h ↦ adjoint_range_le_ker_adjoint_adjoint hRangeAdj h)
    (fun _ _ h ↦ adjoint_adjoint_range_le_ker_adjoint hRange h) k₀
  have hlhs : (∑ k : ι, (A k).adjoint).ker = ⊥ ↔ (∑ k : ι, A k).range = ⊤ := by
    rw [← map_sum ContinuousLinearMap.adjoint, ← (∑ k : ι, A k).orthogonal_range]
    refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, Submodule.top_orthogonal_eq_bot]⟩
    rw [← (∑ k : ι, A k).range.orthogonal_orthogonal, h, Submodule.bot_orthogonal_eq_top]
  have hrhs : ((A k₀).adjoint.adjoint.range = (∑ k ∈ Finset.univ.erase k₀, (A k).adjoint).ker) ↔
      (∑ k ∈ Finset.univ.erase k₀, A k).range = (A k₀).adjoint.ker := by
    rw [ContinuousLinearMap.adjoint_adjoint, ← map_sum ContinuousLinearMap.adjoint,
      ← (∑ k ∈ Finset.univ.erase k₀, A k).orthogonal_range, ← (A k₀).orthogonal_range]
    refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, Submodule.orthogonal_orthogonal]⟩
    rw [← (∑ k ∈ Finset.univ.erase k₀, A k).range.orthogonal_orthogonal, ← h]
  exact hlhs.symm.trans (hInj.trans hrhs)

/-- Part (iv) of `T MPI expression sum surjective`:
if `R(∑ k, A k) = H₂`, then `∑ k, A k A k*` is invertible. -/
theorem isInvertible_sum_self_comp_adjoint_of_range_eq_top (A : ι → H₁ →L[𝕜] H₂)
    (hA : ∀ k, IsClosed ((A k).range : Set H₂))
    (hRange : ∀ k k', k ≠ k' → (A k).range ≤ (A k').adjoint.ker)
    (hRangeAdj : ∀ k k', k ≠ k' → (A k).adjoint.range ≤ (A k').ker)
    (hrange : (∑ k : ι, A k).range = ⊤) :
    (∑ k : ι, A k ∘L (A k).adjoint).IsInvertible := by
  have heq : ∑ k : ι, A k ∘L (A k).adjoint = (∑ k : ι, A k) ∘L (∑ k : ι, A k).adjoint := by
    rw [map_sum]; exact (sum_comp_sum_adjoint A hRangeAdj).symm
  rw [heq]
  exact (isInvertible_self_comp_adjoint_and_moorePenrose_of_range_eq_top (∑ k : ι, A k)
    (isClosed_range_sum A hA hRange hRangeAdj) hrange).1

omit [CompleteSpace H₁] [CompleteSpace H₂] in
/-- Range-top characterization of surjectivity for `∑ k, A k`. -/
theorem range_sum_eq_top_iff_surjective (A : ι → H₁ →L[𝕜] H₂) :
    (∑ k : ι, A k).range = ⊤ ↔ Function.Surjective (∑ k : ι, A k) := by
  have h : ⇑((∑ k : ι, A k : H₁ →L[𝕜] H₂) : H₁ →ₗ[𝕜] H₂) = ∑ k : ι, ⇑(A k) := by ext x; simp
  rw [LinearMap.range_eq_top, h]

/-- Corollary `C MPI expression sum surjective`: if `∑ k, A k` is surjective, then `∑ k, A k A k*`
is invertible and `A k₀†` is the unique solution of `X ∘L (∑ k, A k A k*) = A k₀*`. -/
theorem isInvertible_sum_self_comp_adjoint_and_comp_eq_adjoint_iff_of_surjective
    (A : ι → H₁ →L[𝕜] H₂) (hA : ∀ k, IsClosed ((A k).range : Set H₂))
    (hRange : ∀ k k', k ≠ k' → (A k).range ≤ (A k').adjoint.ker)
    (hRangeAdj : ∀ k k', k ≠ k' → (A k).adjoint.range ≤ (A k').ker)
    (hsurj : Function.Surjective (∑ k : ι, A k)) (k₀ : ι) :
    (∑ k : ι, A k ∘L (A k).adjoint).IsInvertible ∧
      ∀ X : H₂ →L[𝕜] H₁, X ∘L (∑ k : ι, A k ∘L (A k).adjoint) = (A k₀).adjoint ↔
        X = (A k₀).moorePenrose (hA k₀) := by
  have hrange := (range_sum_eq_top_iff_surjective A).mpr hsurj
  have hinv := isInvertible_sum_self_comp_adjoint_of_range_eq_top A hA hRange hRangeAdj hrange
  refine ⟨hinv, fun X ↦ ⟨fun hX ↦ ?_, fun hX ↦ hX ▸ moorePenrose_comp_sum_self_comp_adjoint A hA
    hRange k₀⟩⟩
  ext y; obtain ⟨z, rfl⟩ := hinv.surjective y
  change (X ∘L (∑ k : ι, A k ∘L (A k).adjoint)) z =
    ((A k₀).moorePenrose (hA k₀) ∘L (∑ k : ι, A k ∘L (A k).adjoint)) z
  rw [hX, moorePenrose_comp_sum_self_comp_adjoint A hA hRange k₀]

end SumSurjective

section SumInvertible

variable {𝕜 H₁ H₂ ι : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂] [CompleteSpace H₂]
  [Fintype ι]

/-- First equation of `T MPI expression sum invertible`: if `∑ k, A k` is invertible, then
`(∑ k, A k) ∘L X = P_{N(∑ k ≠ k₀, A k*)}` iff `X = A k₀†`. -/
theorem sum_comp_eq_starProjection_ker_sum_erase_adjoint_iff_of_isInvertible [DecidableEq ι]
    (A : ι → H₁ →L[𝕜] H₂) (hA : ∀ k, IsClosed ((A k).range : Set H₂))
    (hRange : ∀ k k', k ≠ k' → (A k).range ≤ (A k').adjoint.ker)
    (hRangeAdj : ∀ k k', k ≠ k' → (A k).adjoint.range ≤ (A k').ker)
    (hinv : (∑ k : ι, A k).IsInvertible) (k₀ : ι)
    [(∑ k ∈ Finset.univ.erase k₀, (A k).adjoint).ker.HasOrthogonalProjection]
    (X : H₂ →L[𝕜] H₁) :
    (∑ k : ι, A k) ∘L X = (∑ k ∈ Finset.univ.erase k₀, (A k).adjoint).ker.starProjection ↔
      X = (A k₀).moorePenrose (hA k₀) := by
  have hSum := isClosed_range_sum A hA hRange hRangeAdj
  have hErase := isClosed_range_sum_erase A hA hRange hRangeAdj k₀
  have : CompleteSpace (∑ k ∈ Finset.univ.erase k₀, A k).range := hErase.completeSpace_coe
  have : ∀ k, CompleteSpace (A k).range := fun k ↦ (hA k).completeSpace_coe
  have heq : (∑ k : ι, A k) ∘L (A k₀).moorePenrose (hA k₀) =
      (∑ k ∈ Finset.univ.erase k₀, (A k).adjoint).ker.starProjection := by
    have hMP := moorePenrose_sum_eq_sum_moorePenrose A hA hRange hRangeAdj hSum
    rw [moorePenrose_eq_inverse_of_isInvertible _ hSum hinv,
      ← Finset.add_sum_erase Finset.univ (fun k ↦ (A k).moorePenrose (hA k))
        (Finset.mem_univ k₀)] at hMP
    have hsub := eq_sub_of_add_eq hMP.symm
    have hproj_sum : ∑ k ∈ Finset.univ.erase k₀, A k ∘L (A k).moorePenrose (hA k) =
        (∑ k ∈ Finset.univ.erase k₀, A k).range.starProjection := by
      let B : ↥(Finset.univ.erase k₀) → H₁ →L[𝕜] H₂ := fun k ↦ A k.1
      have hBeq : ∑ k, B k = ∑ k ∈ Finset.univ.erase k₀, A k :=
        Finset.sum_coe_sort (Finset.univ.erase k₀) A
      have : CompleteSpace (∑ k, B k).range := by rw [hBeq]; exact hErase.completeSpace_coe
      have hBproj : (∑ k, B k).range.starProjection = ∑ k, (B k).range.starProjection :=
        starProjection_range_sum_eq_sum B (fun k ↦ hA k.1)
          (fun k k' hk ↦ hRange k.1 k'.1 (Subtype.coe_ne_coe.mpr hk))
          (fun k k' hk ↦ hRangeAdj k.1 k'.1 (Subtype.coe_ne_coe.mpr hk))
      calc ∑ k ∈ Finset.univ.erase k₀, A k ∘L (A k).moorePenrose (hA k)
          = ∑ k ∈ Finset.univ.erase k₀, (A k).range.starProjection :=
            Finset.sum_congr rfl fun k _ ↦ (A k).comp_moorePenrose_eq_starProjection_range (hA k)
        _ = ∑ k, (B k).range.starProjection :=
            (Finset.sum_coe_sort (Finset.univ.erase k₀)
              fun k ↦ (A k).range.starProjection).symm
        _ = (∑ k, B k).range.starProjection := hBproj.symm
        _ = (∑ k ∈ Finset.univ.erase k₀, A k).range.starProjection :=
            starProjection_congr (congrArg (fun T : H₁ →L[𝕜] H₂ ↦ T.range) hBeq)
    have hcomp_erase : (∑ k : ι, A k) ∘L (∑ k ∈ Finset.univ.erase k₀, (A k).moorePenrose (hA k)) =
        ∑ k ∈ Finset.univ.erase k₀, A k ∘L (A k).moorePenrose (hA k) := by
      rw [clm_comp_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [clm_sum_comp]
      exact Finset.sum_eq_single k
        (fun j _ hj ↦ comp_moorePenrose_eq_zero_of_ne A hA hRangeAdj hj)
        (fun h ↦ absurd (Finset.mem_univ k) h)
    have hid_sub : ContinuousLinearMap.id 𝕜 H₂ -
        (∑ k ∈ Finset.univ.erase k₀, A k).range.starProjection =
        (∑ k ∈ Finset.univ.erase k₀, (A k).adjoint).ker.starProjection := by
      have horth : (∑ k ∈ Finset.univ.erase k₀, A k).rangeᗮ =
          (∑ k ∈ Finset.univ.erase k₀, (A k).adjoint).ker := by
        rw [(∑ k ∈ Finset.univ.erase k₀, A k).orthogonal_range,
          map_sum ContinuousLinearMap.adjoint]
      rw [← starProjection_congr horth]; ext y
      rw [sub_apply, ContinuousLinearMap.id_apply]
      exact (eq_sub_of_add_eq'
        ((∑ k ∈ Finset.univ.erase k₀, A k).range.starProjection_add_starProjection_orthogonal
          y)).symm
    rw [hsub, ContinuousLinearMap.comp_sub, hinv.self_comp_inverse, hcomp_erase, hproj_sum,
      hid_sub]
  refine ⟨fun hX ↦ ?_, fun hX ↦ hX ▸ heq⟩
  ext y
  exact hinv.injective (by
    change ((∑ k : ι, A k) ∘L X) y = ((∑ k : ι, A k) ∘L (A k₀).moorePenrose (hA k₀)) y
    rw [hX, heq])

/-- Second equation of `T MPI expression sum invertible`: if `∑ k, A k` is invertible, then
`X ∘L (∑ k, A k) = P_{N(∑ k ≠ k₀, A k)}` iff `X = A k₀†`. -/
theorem comp_sum_eq_starProjection_ker_sum_erase_iff_of_isInvertible [DecidableEq ι]
    (A : ι → H₁ →L[𝕜] H₂) (hA : ∀ k, IsClosed ((A k).range : Set H₂))
    (hRange : ∀ k k', k ≠ k' → (A k).range ≤ (A k').adjoint.ker)
    (hRangeAdj : ∀ k k', k ≠ k' → (A k).adjoint.range ≤ (A k').ker)
    (hinv : (∑ k : ι, A k).IsInvertible) (k₀ : ι)
    [(∑ k ∈ Finset.univ.erase k₀, A k).ker.HasOrthogonalProjection]
    (X : H₂ →L[𝕜] H₁) :
    X ∘L (∑ k : ι, A k) = (∑ k ∈ Finset.univ.erase k₀, A k).ker.starProjection ↔
      X = (A k₀).moorePenrose (hA k₀) := by
  have hinvB : (∑ k : ι, (A k).adjoint).IsInvertible := by
    rw [← map_sum ContinuousLinearMap.adjoint]
    refine ContinuousLinearMap.IsInvertible.of_inverse (g := (∑ k : ι, A k).inverse.adjoint)
      (by rw [← ContinuousLinearMap.adjoint_comp, hinv.inverse_comp_self,
        ContinuousLinearMap.adjoint_id])
      (by rw [← ContinuousLinearMap.adjoint_comp, hinv.self_comp_inverse,
        ContinuousLinearMap.adjoint_id])
  have : (∑ k ∈ Finset.univ.erase k₀, (A k).adjoint.adjoint).ker.HasOrthogonalProjection := by
    simpa only [ContinuousLinearMap.adjoint_adjoint] using
      (inferInstance : (∑ k ∈ Finset.univ.erase k₀, A k).ker.HasOrthogonalProjection)
  have hDual := sum_comp_eq_starProjection_ker_sum_erase_adjoint_iff_of_isInvertible
    (fun k ↦ (A k).adjoint) (fun k ↦ (A k).isClosed_range_adjoint_of_isClosed_range (hA k))
    (fun _ _ h ↦ adjoint_range_le_ker_adjoint_adjoint hRangeAdj h)
    (fun _ _ h ↦ adjoint_adjoint_range_le_ker_adjoint hRange h) hinvB k₀ X.adjoint
  have hadj_proj :
      ((∑ k ∈ Finset.univ.erase k₀, A k).ker.starProjection : H₁ →L[𝕜] H₁).adjoint =
        (∑ k ∈ Finset.univ.erase k₀, (A k).adjoint.adjoint).ker.starProjection := by
    rw [(isSelfAdjoint_starProjection (∑ k ∈ Finset.univ.erase k₀, A k).ker).adjoint_eq]
    exact starProjection_congr (by simp only [ContinuousLinearMap.adjoint_adjoint])
  constructor
  · intro hX
    have hX' := congrArg ContinuousLinearMap.adjoint hX
    rw [ContinuousLinearMap.adjoint_comp, map_sum ContinuousLinearMap.adjoint, hadj_proj] at hX'
    have hmp := hDual.mp hX'
    rw [(A k₀).moorePenrose_adjoint (hA k₀)] at hmp
    exact ContinuousLinearMap.adjoint.injective hmp
  · rintro rfl
    have hX := congrArg ContinuousLinearMap.adjoint
      (hDual.mpr ((A k₀).moorePenrose_adjoint (hA k₀)).symm)
    rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint,
      ← map_sum ContinuousLinearMap.adjoint, ContinuousLinearMap.adjoint_adjoint,
      ← hadj_proj, ContinuousLinearMap.adjoint_adjoint] at hX
    exact hX

/-- Combined `T MPI expression sum invertible`: when `∑ k, A k` is invertible, `A k₀†` is the
unique solution of both `(∑ k, A k) ∘L X = P_{N(∑ k ≠ k₀, A k*)}` and
`X ∘L (∑ k, A k) = P_{N(∑ k ≠ k₀, A k)}`. -/
theorem eq_moorePenrose_iff_sum_comp_and_comp_sum_of_isInvertible [DecidableEq ι]
    (A : ι → H₁ →L[𝕜] H₂) (hA : ∀ k, IsClosed ((A k).range : Set H₂))
    (hRange : ∀ k k', k ≠ k' → (A k).range ≤ (A k').adjoint.ker)
    (hRangeAdj : ∀ k k', k ≠ k' → (A k).adjoint.range ≤ (A k').ker)
    (hinv : (∑ k : ι, A k).IsInvertible) (k₀ : ι)
    [(∑ k ∈ Finset.univ.erase k₀, (A k).adjoint).ker.HasOrthogonalProjection]
    [(∑ k ∈ Finset.univ.erase k₀, A k).ker.HasOrthogonalProjection] :
    (∀ X : H₂ →L[𝕜] H₁,
        (∑ k : ι, A k) ∘L X = (∑ k ∈ Finset.univ.erase k₀, (A k).adjoint).ker.starProjection ↔
          X = (A k₀).moorePenrose (hA k₀)) ∧
      (∀ X : H₂ →L[𝕜] H₁,
        X ∘L (∑ k : ι, A k) = (∑ k ∈ Finset.univ.erase k₀, A k).ker.starProjection ↔
          X = (A k₀).moorePenrose (hA k₀)) :=
  ⟨fun X ↦ sum_comp_eq_starProjection_ker_sum_erase_adjoint_iff_of_isInvertible
      A hA hRange hRangeAdj hinv k₀ X,
   fun X ↦ comp_sum_eq_starProjection_ker_sum_erase_iff_of_isInvertible
      A hA hRange hRangeAdj hinv k₀ X⟩

end SumInvertible

section InfiniteSeries

variable {𝕜 H₁ H₂ : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂] [CompleteSpace H₂]

private lemma tendsto_sum_adjoint {A : ℕ → H₁ →L[𝕜] H₂} {S : H₁ →L[𝕜] H₂}
    (hSum : Filter.Tendsto (fun N ↦ ∑ k ∈ Finset.range N, A k) Filter.atTop (nhds S)) :
    Filter.Tendsto (fun N ↦ ∑ k ∈ Finset.range N, (A k).adjoint) Filter.atTop (nhds S.adjoint) := by
  have ht := (ContinuousLinearMap.adjoint : (H₁ →L[𝕜] H₂) ≃ₗᵢ⋆[𝕜] H₂ →L[𝕜] H₁).isometry
    |>.continuous.continuousAt.tendsto.comp hSum
  exact ht.congr fun N ↦ map_sum ContinuousLinearMap.adjoint A (Finset.range N)

/-- Equation (2.3) (`E MPI series N 2`): for any `K : ℕ`, the range of the tail
`S - ∑ k ∈ Finset.range K, A k` is contained in `R(S)`. -/
theorem range_tail_le_range (A : ℕ → H₁ →L[𝕜] H₂)
    (hRangeAdj : ∀ k k', k ≠ k' → (A k).adjoint.range ≤ (A k').ker)
    (S : H₁ →L[𝕜] H₂)
    (hSum : Filter.Tendsto (fun N ↦ ∑ k ∈ Finset.range N, A k) Filter.atTop (nhds S)) (K : ℕ) :
    (S - ∑ k ∈ Finset.range K, A k).range ≤ S.range := by
  let T : H₁ →L[𝕜] H₂ := ∑ k ∈ Finset.range K, A k
  let R : H₁ →L[𝕜] H₂ := S - T
  have : CompleteSpace R.ker := (isClosed_singleton.preimage R.continuous).completeSpace_coe
  have hT_adj : T.adjoint.range ≤ R.ker := by
    rintro _ ⟨y, rfl⟩
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
    have htend : Filter.Tendsto (fun N ↦ (∑ j ∈ Finset.range N, A j - T) (T.adjoint y))
        Filter.atTop (nhds (R (T.adjoint y))) :=
      (ContinuousLinearMap.apply 𝕜 H₂ (T.adjoint y)).continuous.continuousAt.tendsto.comp
        (hSum.sub tendsto_const_nhds)
    have hev : ∀ᶠ N in Filter.atTop, (∑ j ∈ Finset.range N, A j - T) (T.adjoint y) = 0 := by
      refine Filter.eventually_atTop.mpr ⟨K, fun N hKN ↦ ?_⟩
      have hsdiff : ∑ j ∈ Finset.range N, A j - T =
          ∑ j ∈ Finset.range N \ Finset.range K, A j := by
        dsimp [T]; rw [← Finset.sum_sdiff (Finset.range_mono hKN), add_sub_cancel_right]
      rw [hsdiff, sum_apply]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hj_not : j ∉ Finset.range K := (Finset.mem_sdiff.mp hj).2
      have hTy : T.adjoint y = ∑ k ∈ Finset.range K, (A k).adjoint y := by
        dsimp [T]; rw [map_sum, sum_apply]
      rw [hTy, map_sum]
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      simpa only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] using
        hRangeAdj k j (fun h ↦ hj_not (h ▸ hk)) (LinearMap.mem_range_self _ y)
    exact tendsto_nhds_unique htend (tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm))
  have horth_le : R.kerᗮ ≤ T.ker := by
    calc R.kerᗮ ≤ T.adjoint.rangeᗮ := Submodule.orthogonal_le hT_adj
      _ = T.adjoint.adjoint.ker := T.adjoint.orthogonal_range
      _ = T.ker := by rw [ContinuousLinearMap.adjoint_adjoint]
  rintro _ ⟨f, rfl⟩
  let u : H₁ := R.kerᗮ.starProjection f
  have hsplit : R.ker.starProjection f + u = f :=
    R.ker.starProjection_add_starProjection_orthogonal f
  have hRker : R (R.ker.starProjection f) = 0 := by
    simpa only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] using
      R.ker.starProjection_apply_mem f
  have hRu : R f = R u := by conv_lhs => rw [← hsplit, map_add, hRker, zero_add]
  have hTu : T u = 0 := by
    simpa only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] using
      horth_le (R.kerᗮ.starProjection_apply_mem f)
  refine ⟨u, ?_⟩
  change S u = R f
  rw [← add_sub_cancel T S, add_apply, hTu, zero_add, ← hRu]

private lemma eventually_ge_zero_of_tendsto_of_ker_eq_bot (A : ℕ → H₁ →L[𝕜] H₂)
    (hRangeAdj : ∀ k k', k ≠ k' → (A k).adjoint.range ≤ (A k').ker) (S : H₁ →L[𝕜] H₂)
    (hSum : Filter.Tendsto (fun N ↦ ∑ k ∈ Finset.range N, A k) Filter.atTop (nhds S))
    (hKer : S.ker = ⊥) (hS : IsClosed (S.range : Set H₂)) :
    ∃ K₀ : ℕ, ∀ k : ℕ, K₀ ≤ k → A k = 0 := by
  have hinj : Function.Injective S := (LinearMap.ker_eq_bot (f := (S : H₁ →ₗ[𝕜] H₂))).mp hKer
  have hleft : S.moorePenrose hS ∘L S = ContinuousLinearMap.id 𝕜 H₁ :=
    S.moorePenrose_comp_of_injective hS hinj
  have htend : Filter.Tendsto (fun K ↦ S - ∑ j ∈ Finset.range K, A j) Filter.atTop (nhds 0) := by
    simpa only [sub_self] using (tendsto_const_nhds (x := S)).sub hSum
  have hnorm_tend :
      Filter.Tendsto (fun K ↦ ‖S.moorePenrose hS‖ * ‖S - ∑ j ∈ Finset.range K, A j‖)
        Filter.atTop (nhds 0) := by
    simpa only [mul_zero] using
      tendsto_const_nhds.mul (tendsto_zero_iff_norm_tendsto_zero.mp htend)
  obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp (hnorm_tend.eventually (gt_mem_nhds zero_lt_one))
  refine ⟨K₀, fun k hk ↦ ?_⟩
  let R : H₁ →L[𝕜] H₂ := S - ∑ j ∈ Finset.range K₀, A j
  let T : H₁ →L[𝕜] H₁ := S.moorePenrose hS ∘L (∑ j ∈ Finset.range K₀, A j)
  have hsub : T - ContinuousLinearMap.id 𝕜 H₁ = -(S.moorePenrose hS ∘L R) := by
    dsimp [T, R]
    rw [← hleft, ← ContinuousLinearMap.comp_sub, ← neg_sub S, ContinuousLinearMap.comp_neg]
  have hnorm_lt : 1 * ‖T - ContinuousLinearMap.id 𝕜 H₁‖ < 1 := by
    rw [one_mul, hsub, norm_neg]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans_lt (hK₀ K₀ le_rfl)
  have hid_inv : (ContinuousLinearMap.id 𝕜 H₁).IsInvertible :=
    ⟨ContinuousLinearEquiv.refl 𝕜 H₁, rfl⟩
  have hid_norm : ‖(ContinuousLinearMap.id 𝕜 H₁).inverse‖ ≤ 1 := by
    have heq : (ContinuousLinearMap.id 𝕜 H₁).inverse = ContinuousLinearMap.id 𝕜 H₁ := by
      change ((ContinuousLinearEquiv.refl 𝕜 H₁ : H₁ →L[𝕜] H₁)).inverse = _
      rw [ContinuousLinearMap.inverse_equiv]; rfl
    rw [heq]; exact ContinuousLinearMap.norm_id_le
  have hTinv : T.IsInvertible := hid_inv.of_mul_norm_sub_lt hid_norm hnorm_lt
  have hzero : (∑ j ∈ Finset.range K₀, A j) ∘L (A k).adjoint = 0 := by
    rw [clm_sum_comp]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hne : k ≠ j := by have := Finset.mem_range.mp hj; omega
    ext y; rw [ContinuousLinearMap.comp_apply, zero_apply]
    simpa only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] using
      hRangeAdj k j hne (LinearMap.mem_range_self _ y)
  have hTzero : T ∘L (A k).adjoint = 0 := by
    dsimp [T]; rw [ContinuousLinearMap.comp_assoc, hzero, ContinuousLinearMap.comp_zero]
  have hadj0 : (A k).adjoint = 0 := by
    ext y
    exact hTinv.injective (by
      rw [← ContinuousLinearMap.comp_apply T (A k).adjoint, hTzero, zero_apply, map_zero])
  exact ContinuousLinearMap.adjoint.injective
    (hadj0.trans (map_zero ContinuousLinearMap.adjoint).symm)

/-- Main norm-convergent series `Proposition` (`main.tex:631-686`): if `∑' k, A k` converges in
operator norm to `S` (partial sums `∑ k ∈ Finset.range N, A k → S`), with mutually orthogonal
ranges and adjoint ranges, and either `N(S) = {0}` with `R(S)` closed or `R(S) = H₂`, then
`A k = 0` for all sufficiently large `k`. -/
theorem eventually_eq_zero_of_tendsto_of_injective_or_surjective (A : ℕ → H₁ →L[𝕜] H₂)
    (hRange : ∀ k k', k ≠ k' → (A k).range ≤ (A k').adjoint.ker)
    (hRangeAdj : ∀ k k', k ≠ k' → (A k).adjoint.range ≤ (A k').ker)
    (S : H₁ →L[𝕜] H₂)
    (hSum : Filter.Tendsto (fun N ↦ ∑ k ∈ Finset.range N, A k) Filter.atTop (nhds S))
    (hCond : (S.ker = ⊥ ∧ IsClosed (S.range : Set H₂)) ∨ S.range = ⊤) :
    ∃ K₀ : ℕ, ∀ k : ℕ, K₀ < k → A k = 0 := by
  rcases hCond with ⟨hKer, hS⟩ | hTop
  · obtain ⟨K₀, hK₀⟩ :=
      eventually_ge_zero_of_tendsto_of_ker_eq_bot A hRangeAdj S hSum hKer hS
    exact ⟨K₀, fun k hk ↦ hK₀ k hk.le⟩
  · have hS : IsClosed (S.range : Set H₂) := by
      rw [show (S.range : Set H₂) = Set.univ from by simp [hTop]]; exact isClosed_univ
    have hAdjKer : S.adjoint.ker = ⊥ := by
      rw [← S.orthogonal_range, hTop, Submodule.top_orthogonal_eq_bot]
    obtain ⟨K₀, hK₀⟩ := eventually_ge_zero_of_tendsto_of_ker_eq_bot (fun k ↦ (A k).adjoint)
      (fun _ _ h ↦ adjoint_adjoint_range_le_ker_adjoint hRange h) S.adjoint
      (tendsto_sum_adjoint hSum) hAdjKer (S.isClosed_range_adjoint_of_isClosed_range hS)
    exact ⟨K₀, fun k hk ↦ ContinuousLinearMap.adjoint.injective
      ((hK₀ k hk.le).trans (map_zero ContinuousLinearMap.adjoint).symm)⟩

/-- Unconditionally summable (`HasSum`) specialization of
`eventually_eq_zero_of_tendsto_of_injective_or_surjective`. -/
theorem eventually_eq_zero_of_hasSum_of_injective_or_surjective (A : ℕ → H₁ →L[𝕜] H₂)
    (hRange : ∀ k k', k ≠ k' → (A k).range ≤ (A k').adjoint.ker)
    (hRangeAdj : ∀ k k', k ≠ k' → (A k).adjoint.range ≤ (A k').ker)
    (S : H₁ →L[𝕜] H₂) (hHasSum : HasSum A S)
    (hCond : (S.ker = ⊥ ∧ IsClosed (S.range : Set H₂)) ∨ S.range = ⊤) :
    ∃ K₀ : ℕ, ∀ k : ℕ, K₀ < k → A k = 0 :=
  eventually_eq_zero_of_tendsto_of_injective_or_surjective A hRange hRangeAdj S
    hHasSum.tendsto_sum_nat hCond

omit [CompleteSpace H₁] [CompleteSpace H₂] in
/-- Tail-vanishing partial sum identity: if `∑ k ∈ Finset.range N, A k → S` in operator norm and
`A k = 0` for all `k ≥ K₀`, then `∑ k ∈ Finset.range K, A k = S` for all `K ≥ K₀`. -/
theorem sum_finset_eq_of_eventually_zero (A : ℕ → H₁ →L[𝕜] H₂) (S : H₁ →L[𝕜] H₂)
    (hSum : Filter.Tendsto (fun N ↦ ∑ k ∈ Finset.range N, A k) Filter.atTop (nhds S))
    {K₀ : ℕ} (hZero : ∀ k : ℕ, K₀ ≤ k → A k = 0) {K : ℕ} (hK : K₀ ≤ K) :
    ∑ k ∈ Finset.range K, A k = S := by
  have hev : ∀ᶠ N in Filter.atTop, ∑ k ∈ Finset.range N, A k = ∑ k ∈ Finset.range K, A k := by
    refine Filter.eventually_atTop.mpr ⟨K, fun N hKN ↦ ?_⟩
    rw [← Finset.sum_sdiff (Finset.range_mono hKN)]
    have hdiff : ∑ k ∈ Finset.range N \ Finset.range K, A k = 0 :=
      Finset.sum_eq_zero fun k hk ↦ hZero k (hK.trans (Nat.le_of_not_lt
        (Finset.mem_range.not.mp (Finset.mem_sdiff.mp hk).2)))
    rw [hdiff, zero_add]
  exact tendsto_nhds_unique (tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)) hSum

end InfiniteSeries

end Papers.arxiv_2112_10856
