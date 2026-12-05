module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcel Filoche, Svitlana Mayboroda, Terence
   Tao, "The effective potential of an $M$-matrix", arXiv:2101.01672,
   https://arxiv.org/abs/2101.01672, DOI: https://doi.org/10.1063/5.0042629. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_01672.Defs

/-!
# Well-Separation Geometry, Band-Matrix Barriers, and Spectral Subspace Projections

Geometric and spectral infrastructure for eigenvector decoupling and eigenvalue counting on real
symmetric matrices (`arXiv:2101.01672`):

1. **Graph boundaries and well-separation**: the inner, outer, and full graph boundaries
   `Papers.arxiv_2101_01672.innerBoundary`, `Papers.arxiv_2101_01672.outerBoundary`, and
   `Papers.arxiv_2101_01672.fullBoundary` of a vertex subset, the well-separation predicate
   `Papers.arxiv_2101_01672.IsWellSeparation` partitioning
   `Papers.arxiv_2101_01672.wellSet` into pairwise disjoint wells inside pairwise disjoint
   Agmon-separated neighborhoods, the full-boundary Agmon distance bound
   `Papers.arxiv_2101_01672.IsWellSeparation.le_agmonSetDist_well_of_mem_fullBoundary`, and the
   path-prefix implication `Papers.arxiv_2101_01672.agmonSetSep_compl_ge_of_innerBoundary_ge`
   from inner-boundary separation to exterior separation.
2. **Band-matrix Agmon barrier bound**: the explicit step-counting lower bound
   `Papers.arxiv_2101_01672.le_agmonDist_of_band_barrier` on
   `Papers.arxiv_2101_01672.agmonDist` across a potential barrier interval for matrices of
   bandwidth at most `W`.
3. **Spectral subspaces, orthogonal projections, residuals, and eigenvalue counting**: the global
   and local spectral interval subspaces `Papers.arxiv_2101_01672.globalEigenspaceSubmodule` and
   `Papers.arxiv_2101_01672.localEigenspaceSubmodule`, their orthogonal projections
   `Papers.arxiv_2101_01672.globalSpectralProj` and
   `Papers.arxiv_2101_01672.localSpectralProj`, spectral residual lower bounds
   `Papers.arxiv_2101_01672.mul_norm_sub_globalSpectralProj_sq_le` and
   `Papers.arxiv_2101_01672.mul_norm_sub_localSpectralProj_sq_le`, cumulative eigenvalue counting
   functions `Papers.arxiv_2101_01672.globalEigenvalueCount` and
   `Papers.arxiv_2101_01672.localEigenvalueCount`, and the Cauchy–Schwarz projection
   rank-comparison reductions
   `Papers.arxiv_2101_01672.min_localEigenvalueCount_le_globalEigenvalueCount_of_bound` and
   `Papers.arxiv_2101_01672.min_globalEigenvalueCount_le_localEigenvalueCount_of_bound`.

## Main declarations

* `Papers.arxiv_2101_01672.innerBoundary`,
  `Papers.arxiv_2101_01672.innerBoundary_def`,
  `Papers.arxiv_2101_01672.mem_innerBoundary_iff`,
  `Papers.arxiv_2101_01672.innerBoundary_subset`,
  `Papers.arxiv_2101_01672.outerBoundary`,
  `Papers.arxiv_2101_01672.outerBoundary_def`,
  `Papers.arxiv_2101_01672.mem_outerBoundary_iff`,
  `Papers.arxiv_2101_01672.disjoint_outerBoundary`,
  `Papers.arxiv_2101_01672.fullBoundary`,
  `Papers.arxiv_2101_01672.fullBoundary_def`,
  `Papers.arxiv_2101_01672.mem_fullBoundary_iff`.
* `Papers.arxiv_2101_01672.IsWellSeparation`,
  `Papers.arxiv_2101_01672.isWellSeparation_def`,
  `Papers.arxiv_2101_01672.IsWellSeparation.pos`,
  `Papers.arxiv_2101_01672.IsWellSeparation.pairwise_disjoint_wells`,
  `Papers.arxiv_2101_01672.IsWellSeparation.iUnion_wells`,
  `Papers.arxiv_2101_01672.IsWellSeparation.well_subset`,
  `Papers.arxiv_2101_01672.IsWellSeparation.pairwise_disjoint_nbhds`,
  `Papers.arxiv_2101_01672.IsWellSeparation.le_sep_compl`,
  `Papers.arxiv_2101_01672.IsWellSeparation.le_sep_innerBoundary`,
  `Papers.arxiv_2101_01672.IsWellSeparation.wellSet_inter_nbhd`,
  `Papers.arxiv_2101_01672.IsWellSeparation.wellSet_diff_compl_nbhd`,
  `Papers.arxiv_2101_01672.IsWellSeparation.le_agmonSetDist_well_of_mem_fullBoundary`,
  `Papers.arxiv_2101_01672.agmonSetSep_compl_ge_of_innerBoundary_ge`.
* `Papers.arxiv_2101_01672.le_agmonDist_of_band_barrier`.
* `Papers.arxiv_2101_01672.globalEigenspaceSubmodule`,
  `Papers.arxiv_2101_01672.globalEigenspaceSubmodule_def`,
  `Papers.arxiv_2101_01672.globalEigenspaceSubmodule_eq_sSup`,
  `Papers.arxiv_2101_01672.eigenspace_le_globalEigenspaceSubmodule`,
  `Papers.arxiv_2101_01672.globalSpectralProj`,
  `Papers.arxiv_2101_01672.globalSpectralProj_def`,
  `Papers.arxiv_2101_01672.localEigenspaceSubmodule`,
  `Papers.arxiv_2101_01672.localEigenspaceSubmodule_def`,
  `Papers.arxiv_2101_01672.localEigenspaceSubmodule_eq_iSup_sSup`,
  `Papers.arxiv_2101_01672.localEigenspace_le_localEigenspaceSubmodule`,
  `Papers.arxiv_2101_01672.localSpectralProj`,
  `Papers.arxiv_2101_01672.localSpectralProj_def`.
* `Papers.arxiv_2101_01672.mul_norm_sub_globalSpectralProj_sq_le`,
  `Papers.arxiv_2101_01672.mul_norm_sub_localSpectralProj_sq_le`.
* `Papers.arxiv_2101_01672.globalEigenvalueCount`,
  `Papers.arxiv_2101_01672.globalEigenvalueCount_def`,
  `Papers.arxiv_2101_01672.localEigenvalueCount`,
  `Papers.arxiv_2101_01672.localEigenvalueCount_def`,
  `Papers.arxiv_2101_01672.min_localEigenvalueCount_le_globalEigenvalueCount_of_bound`,
  `Papers.arxiv_2101_01672.min_globalEigenvalueCount_le_localEigenvalueCount_of_bound`.

## Source correspondence

Corresponds to `Filoche-Mayboroda-Tao-arXiv-v2.tex`:
* `` (and boundary/barrier discussion in ``):
  `Papers.arxiv_2101_01672.innerBoundary`,
  `Papers.arxiv_2101_01672.outerBoundary`,
  `Papers.arxiv_2101_01672.fullBoundary`,
  `Papers.arxiv_2101_01672.IsWellSeparation`,
  `Papers.arxiv_2101_01672.IsWellSeparation.le_agmonSetDist_well_of_mem_fullBoundary`,
  `Papers.arxiv_2101_01672.agmonSetSep_compl_ge_of_innerBoundary_ge`,
  `Papers.arxiv_2101_01672.le_agmonDist_of_band_barrier`.
* `` (spectral projections and spectral-theorem residual steps):
  `Papers.arxiv_2101_01672.globalEigenspaceSubmodule`,
  `Papers.arxiv_2101_01672.globalSpectralProj`,
  `Papers.arxiv_2101_01672.localEigenspaceSubmodule`,
  `Papers.arxiv_2101_01672.localSpectralProj`,
  `Papers.arxiv_2101_01672.mul_norm_sub_globalSpectralProj_sq_le`,
  `Papers.arxiv_2101_01672.mul_norm_sub_localSpectralProj_sq_le`.
* `` (``):
  `Papers.arxiv_2101_01672.globalEigenvalueCount`,
  `Papers.arxiv_2101_01672.localEigenvalueCount`,
  `Papers.arxiv_2101_01672.min_localEigenvalueCount_le_globalEigenvalueCount_of_bound`,
  `Papers.arxiv_2101_01672.min_globalEigenvalueCount_le_localEigenvalueCount_of_bound`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2101_01672

open scoped Function InnerProductSpace Matrix ENNReal NNReal RealInnerProductSpace
open Real Matrix

/-! ### 1. Graph boundaries and well-separation -/

section Boundaries

variable {ι : Type*}

/-- The **inner boundary** `{k ∈ M | ∃ j ∉ M, A k j ≠ 0}` of a vertex subset `M : Set ι` with
respect to a matrix `A : Matrix ι ι ℝ`. -/
def innerBoundary (A : Matrix ι ι ℝ) (M : Set ι) : Set ι :=
  {k ∈ M | ∃ j ∉ M, A k j ≠ 0}

/-- Definitional expansion of `Papers.arxiv_2101_01672.innerBoundary`. -/
theorem innerBoundary_def (A : Matrix ι ι ℝ) (M : Set ι) :
    innerBoundary A M = {k ∈ M | ∃ j ∉ M, A k j ≠ 0} := by rfl

@[simp, grind =]
theorem mem_innerBoundary_iff {A : Matrix ι ι ℝ} {M : Set ι} {k : ι} :
    k ∈ innerBoundary A M ↔ k ∈ M ∧ ∃ j ∉ M, A k j ≠ 0 := by rfl

/-- The inner boundary `innerBoundary A M` is contained in `M`. -/
theorem innerBoundary_subset (A : Matrix ι ι ℝ) (M : Set ι) :
    innerBoundary A M ⊆ M := fun _ hk ↦ hk.1

/-- The **outer boundary** `{j ∉ M | ∃ k ∈ M, A k j ≠ 0}` of a vertex subset `M : Set ι` with
respect to a matrix `A : Matrix ι ι ℝ`. -/
def outerBoundary (A : Matrix ι ι ℝ) (M : Set ι) : Set ι :=
  {j ∉ M | ∃ k ∈ M, A k j ≠ 0}

/-- Definitional expansion of `Papers.arxiv_2101_01672.outerBoundary`. -/
theorem outerBoundary_def (A : Matrix ι ι ℝ) (M : Set ι) :
    outerBoundary A M = {j ∉ M | ∃ k ∈ M, A k j ≠ 0} := by rfl

@[simp, grind =]
theorem mem_outerBoundary_iff {A : Matrix ι ι ℝ} {M : Set ι} {j : ι} :
    j ∈ outerBoundary A M ↔ j ∉ M ∧ ∃ k ∈ M, A k j ≠ 0 := by rfl

/-- Every vertex subset `M` is disjoint from its outer boundary `outerBoundary A M`. -/
theorem disjoint_outerBoundary (A : Matrix ι ι ℝ) (M : Set ι) :
    Disjoint M (outerBoundary A M) :=
  Set.disjoint_left.mpr fun _ hm h ↦ h.1 hm

/-- The **full boundary** `innerBoundary A M ∪ outerBoundary A M` of a vertex subset `M : Set ι`
with respect to a matrix `A : Matrix ι ι ℝ`. -/
def fullBoundary (A : Matrix ι ι ℝ) (M : Set ι) : Set ι :=
  innerBoundary A M ∪ outerBoundary A M

/-- Definitional expansion of `Papers.arxiv_2101_01672.fullBoundary`. -/
theorem fullBoundary_def (A : Matrix ι ι ℝ) (M : Set ι) :
    fullBoundary A M = innerBoundary A M ∪ outerBoundary A M := by rfl

@[simp, grind =]
theorem mem_fullBoundary_iff {A : Matrix ι ι ℝ} {M : Set ι} {x : ι} :
    x ∈ fullBoundary A M ↔ x ∈ innerBoundary A M ∨ x ∈ outerBoundary A M := by rfl

end Boundaries

section WellSeparation

variable {ι L : Type*} [Fintype ι]

/-- **Well-separation hypothesis** for the potential well set `wellSet A u Ebar`: `0 < S`,
`K_part` partitions `wellSet A u Ebar` into pairwise disjoint wells, and `Ω` assigns pairwise
disjoint neighborhoods `K_part ℓ ⊆ Ω ℓ` whose complements `(Ω ℓ)ᶜ` and inner boundaries
`innerBoundary A (Ω ℓ)` stay at Agmon separation at least `S` from `K_part ℓ`. -/
def IsWellSeparation (A : Matrix ι ι ℝ) (u : ι → ℝ)
    (Ebar S : ℝ) (K_part Ω : L → Set ι) : Prop :=
  0 < S ∧
    Pairwise (Disjoint on K_part) ∧
    (⋃ ℓ : L, K_part ℓ) = wellSet A u Ebar ∧
    (∀ ℓ : L, K_part ℓ ⊆ Ω ℓ) ∧
    Pairwise (Disjoint on Ω) ∧
    (∀ ℓ : L, ENNReal.ofReal S ≤ agmonSetSep A u Ebar (Ω ℓ)ᶜ (K_part ℓ)) ∧
    (∀ ℓ : L, ENNReal.ofReal S ≤ agmonSetSep A u Ebar (innerBoundary A (Ω ℓ)) (K_part ℓ))

/-- Definitional expansion of `Papers.arxiv_2101_01672.IsWellSeparation`. -/
theorem isWellSeparation_def (A : Matrix ι ι ℝ) (u : ι → ℝ)
    (Ebar S : ℝ) (K_part Ω : L → Set ι) :
    IsWellSeparation A u Ebar S K_part Ω ↔
      0 < S ∧
        Pairwise (Disjoint on K_part) ∧
        (⋃ ℓ : L, K_part ℓ) = wellSet A u Ebar ∧
        (∀ ℓ : L, K_part ℓ ⊆ Ω ℓ) ∧
        Pairwise (Disjoint on Ω) ∧
        (∀ ℓ : L, ENNReal.ofReal S ≤ agmonSetSep A u Ebar (Ω ℓ)ᶜ (K_part ℓ)) ∧
        (∀ ℓ : L, ENNReal.ofReal S ≤ agmonSetSep A u Ebar (innerBoundary A (Ω ℓ)) (K_part ℓ)) := by
  rfl

/-- Strict positivity `0 < S` of the Agmon separation parameter in
`Papers.arxiv_2101_01672.IsWellSeparation`. -/
theorem IsWellSeparation.pos {A : Matrix ι ι ℝ} {u : ι → ℝ} {Ebar S : ℝ}
    {K_part Ω : L → Set ι} (h : IsWellSeparation A u Ebar S K_part Ω) :
    0 < S := h.1

/-- Pairwise disjointness of the individual wells `K_part ℓ` in
`Papers.arxiv_2101_01672.IsWellSeparation`. -/
theorem IsWellSeparation.pairwise_disjoint_wells {A : Matrix ι ι ℝ} {u : ι → ℝ} {Ebar S : ℝ}
    {K_part Ω : L → Set ι} (h : IsWellSeparation A u Ebar S K_part Ω) :
    Pairwise (Disjoint on K_part) := h.2.1

/-- The union `⋃ ℓ, K_part ℓ` equals `wellSet A u Ebar` under
`Papers.arxiv_2101_01672.IsWellSeparation`. -/
theorem IsWellSeparation.iUnion_wells {A : Matrix ι ι ℝ} {u : ι → ℝ} {Ebar S : ℝ}
    {K_part Ω : L → Set ι} (h : IsWellSeparation A u Ebar S K_part Ω) :
    (⋃ ℓ : L, K_part ℓ) = wellSet A u Ebar := h.2.2.1

/-- Inclusion `K_part ℓ ⊆ Ω ℓ` of each well inside its neighborhood under
`Papers.arxiv_2101_01672.IsWellSeparation`. -/
theorem IsWellSeparation.well_subset {A : Matrix ι ι ℝ} {u : ι → ℝ} {Ebar S : ℝ}
    {K_part Ω : L → Set ι} (h : IsWellSeparation A u Ebar S K_part Ω) (ℓ : L) :
    K_part ℓ ⊆ Ω ℓ := h.2.2.2.1 ℓ

/-- Pairwise disjointness of the neighborhoods `Ω ℓ` under
`Papers.arxiv_2101_01672.IsWellSeparation`. -/
theorem IsWellSeparation.pairwise_disjoint_nbhds {A : Matrix ι ι ℝ} {u : ι → ℝ} {Ebar S : ℝ}
    {K_part Ω : L → Set ι} (h : IsWellSeparation A u Ebar S K_part Ω) :
    Pairwise (Disjoint on Ω) := h.2.2.2.2.1

/-- Lower bound `ENNReal.ofReal S ≤ agmonSetSep A u Ebar (Ω ℓ)ᶜ (K_part ℓ)` on exterior Agmon
separation under `Papers.arxiv_2101_01672.IsWellSeparation`. -/
theorem IsWellSeparation.le_sep_compl {A : Matrix ι ι ℝ} {u : ι → ℝ} {Ebar S : ℝ}
    {K_part Ω : L → Set ι} (h : IsWellSeparation A u Ebar S K_part Ω) (ℓ : L) :
    ENNReal.ofReal S ≤ agmonSetSep A u Ebar (Ω ℓ)ᶜ (K_part ℓ) := h.2.2.2.2.2.1 ℓ

/-- Lower bound `ENNReal.ofReal S ≤ agmonSetSep A u Ebar (innerBoundary A (Ω ℓ)) (K_part ℓ)` on
inner-boundary Agmon separation under `Papers.arxiv_2101_01672.IsWellSeparation`. -/
theorem IsWellSeparation.le_sep_innerBoundary {A : Matrix ι ι ℝ} {u : ι → ℝ} {Ebar S : ℝ}
    {K_part Ω : L → Set ι} (h : IsWellSeparation A u Ebar S K_part Ω) (ℓ : L) :
    ENNReal.ofReal S ≤ agmonSetSep A u Ebar (innerBoundary A (Ω ℓ)) (K_part ℓ) :=
  h.2.2.2.2.2.2 ℓ

/-- Under `Papers.arxiv_2101_01672.IsWellSeparation`, intersecting the full well set
`wellSet A u Ebar` with `Ω ℓ` recovers the single well `K_part ℓ`. -/
theorem IsWellSeparation.wellSet_inter_nbhd {A : Matrix ι ι ℝ} {u : ι → ℝ} {Ebar S : ℝ}
    {K_part Ω : L → Set ι} (h : IsWellSeparation A u Ebar S K_part Ω) (ℓ : L) :
    wellSet A u Ebar ∩ Ω ℓ = K_part ℓ := by
  ext x
  rw [← h.iUnion_wells, Set.mem_inter_iff, Set.mem_iUnion]
  refine ⟨?_, fun hx ↦ ⟨⟨ℓ, hx⟩, h.well_subset ℓ hx⟩⟩
  rintro ⟨⟨ℓ', hx'⟩, hxΩ⟩
  by_cases hℓ : ℓ' = ℓ
  · exact hℓ ▸ hx'
  · exact False.elim
      (Set.disjoint_left.mp (h.pairwise_disjoint_nbhds hℓ) (h.well_subset ℓ' hx') hxΩ)

/-- Under `Papers.arxiv_2101_01672.IsWellSeparation`, removing `(Ω ℓ)ᶜ` from
`wellSet A u Ebar` recovers `K_part ℓ`. -/
theorem IsWellSeparation.wellSet_diff_compl_nbhd {A : Matrix ι ι ℝ} {u : ι → ℝ} {Ebar S : ℝ}
    {K_part Ω : L → Set ι} (h : IsWellSeparation A u Ebar S K_part Ω) (ℓ : L) :
    wellSet A u Ebar \ (Ω ℓ)ᶜ = K_part ℓ := by
  rw [Set.sdiff_compl]
  exact h.wellSet_inter_nbhd ℓ

/-- **Full-boundary Agmon separation from the wells**: for a symmetric matrix `A` satisfying
`IsWellSeparation A u Ebar S K_part Ω`, every vertex `k ∈ fullBoundary A (Ω ℓ)` lies at Agmon
distance at least `S` from `K_part ℓ`, lies at Agmon distance at least `S` from the entire well
set `wellSet A u Ebar`, and consequently lies outside `wellSet A u Ebar`. -/
theorem IsWellSeparation.le_agmonSetDist_well_of_mem_fullBoundary {A : Matrix ι ι ℝ}
    (hSymm : A.IsSymm) {u : ι → ℝ} {Ebar S : ℝ} {K_part Ω : L → Set ι}
    (hSep : IsWellSeparation A u Ebar S K_part Ω) {ℓ : L} {k : ι}
    (hk : k ∈ fullBoundary A (Ω ℓ)) :
    ENNReal.ofReal S ≤ agmonSetDist A u Ebar k (K_part ℓ) ∧
      ENNReal.ofReal S ≤ agmonSetDist A u Ebar k (wellSet A u Ebar) ∧
      k ∉ wellSet A u Ebar := by
  have hk_single : ENNReal.ofReal S ≤ agmonSetDist A u Ebar k (K_part ℓ) := by
    rcases mem_fullBoundary_iff.mp hk with h_in | h_out
    · exact (hSep.le_sep_innerBoundary ℓ).trans (agmonSetSep_le_agmonSetDist A u Ebar _ h_in)
    · exact (hSep.le_sep_compl ℓ).trans (agmonSetSep_le_agmonSetDist A u Ebar _ h_out.1)
  have hk_all : ∀ ℓ' : L, ENNReal.ofReal S ≤ agmonSetDist A u Ebar k (K_part ℓ') := by
    intro ℓ'
    by_cases hkΩ' : k ∈ Ω ℓ'
    · rcases mem_fullBoundary_iff.mp hk with h_in | h_out
      · have heq : ℓ = ℓ' := by
          by_contra hne
          exact Set.disjoint_left.mp (hSep.pairwise_disjoint_nbhds hne) h_in.1 hkΩ'
        exact heq ▸ hk_single
      · obtain ⟨hk_not, m, hmΩ, hAmk⟩ := mem_outerBoundary_iff.mp h_out
        have hne : ℓ ≠ ℓ' := fun heq ↦ hk_not (heq ▸ hkΩ')
        have hm_not : m ∉ Ω ℓ' :=
          Set.disjoint_left.mp (hSep.pairwise_disjoint_nbhds hne) hmΩ
        have hk_in' : k ∈ innerBoundary A (Ω ℓ') :=
          mem_innerBoundary_iff.mpr ⟨hkΩ', m, hm_not, fun hkm ↦ hAmk ((hSymm.apply k m).trans hkm)⟩
        exact (hSep.le_sep_innerBoundary ℓ').trans (agmonSetSep_le_agmonSetDist A u Ebar _ hk_in')
    · exact (hSep.le_sep_compl ℓ').trans (agmonSetSep_le_agmonSetDist A u Ebar _ hkΩ')
  have hk_well : ENNReal.ofReal S ≤ agmonSetDist A u Ebar k (wellSet A u Ebar) := by
    refine le_agmonSetDist_iff.mpr fun j hj ↦ ?_
    rw [← hSep.iUnion_wells, Set.mem_iUnion] at hj
    obtain ⟨ℓ', hj'⟩ := hj
    exact (hk_all ℓ').trans (agmonSetDist_le_of_mem A u Ebar k hj')
  refine ⟨hk_single, hk_well, fun hk_mem ↦ ?_⟩
  have hzero : agmonSetDist A u Ebar k (wellSet A u Ebar) = 0 :=
    agmonSetDist_eq_zero_of_mem A u Ebar hk_mem
  have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal S := ENNReal.ofReal_pos.mpr hSep.pos
  exact (hpos.trans_le (hzero ▸ hk_well)).false

/-- **Inner-boundary separation implies exterior separation**: for a symmetric matrix `A` and
`K ⊆ M`, any lower bound `c ≤ agmonSetSep A u Ebar (innerBoundary A M) K` automatically yields
`c ≤ agmonSetSep A u Ebar Mᶜ K`, since every valid walk from `K` to `Mᶜ` exits `M` through some
vertex of `innerBoundary A M`. -/
theorem agmonSetSep_compl_ge_of_innerBoundary_ge {A : Matrix ι ι ℝ} (hSymm : A.IsSymm)
    (u : ι → ℝ) (Ebar : ℝ) {K M : Set ι} (hKM : K ⊆ M) {c : ℝ≥0∞}
    (h : c ≤ agmonSetSep A u Ebar (innerBoundary A M) K) :
    c ≤ agmonSetSep A u Ebar Mᶜ K := by
  classical
  rw [agmonSetSep_comm hSymm] at h ⊢
  refine le_agmonSetSep_iff.mpr fun j hjK ↦ le_agmonSetDist_iff.mpr fun i hiM ↦ ?_
  rw [agmonDist_def]
  refine le_sInf ?_
  rintro _ ⟨L, p, hp0, hpL, hne, rfl⟩
  let S_out : Finset (Fin (L + 1)) := Finset.univ.filter fun s ↦ p s ∉ M
  have hlast_mem : Fin.last L ∈ S_out :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [hpL] using hiM⟩
  let s₀ : Fin (L + 1) := S_out.min' ⟨Fin.last L, hlast_mem⟩
  have hs₀_mem : p s₀ ∉ M := (Finset.mem_filter.mp (S_out.min'_mem ⟨Fin.last L, hlast_mem⟩)).2
  have hs₀_ne : s₀ ≠ 0 := by
    intro hs₀_eq
    rw [hs₀_eq] at hs₀_mem
    exact hs₀_mem (hKM (hp0 ▸ hjK))
  let r : Fin L := s₀.pred hs₀_ne
  have hr_succ : r.succ = s₀ := Fin.succ_pred s₀ hs₀_ne
  have hr_cast_lt : r.castSucc < s₀ := by
    rw [← hr_succ]
    exact Fin.castSucc_lt_succ
  have hr_in : p r.castSucc ∈ M := by
    by_contra hnot
    have hmem : r.castSucc ∈ S_out := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩
    exact (S_out.min'_le r.castSucc hmem).not_gt hr_cast_lt
  have hr_bdry : p r.castSucc ∈ innerBoundary A M :=
    mem_innerBoundary_iff.mpr ⟨hr_in, p r.succ, hr_succ ▸ hs₀_mem, hne r⟩
  let q : Fin (r.1 + 1) → ι := fun m ↦ p ⟨m.1, by omega⟩
  have hq0 : q 0 = j := by simpa [q] using hp0
  have hqL : q (Fin.last r.1) = p r.castSucc := rfl
  have hq_ne : ∀ ℓ : Fin r.1, A (q ℓ.castSucc) (q ℓ.succ) ≠ 0 := fun ℓ ↦ hne ⟨ℓ.1, by omega⟩
  have hdist_le :
      agmonDist A u Ebar j (p r.castSucc) ≤
        ∑ ℓ : Fin r.1, agmonEdgeWeight A u Ebar (q ℓ.castSucc) (q ℓ.succ) := by
    rw [agmonDist_def]
    exact sInf_le ⟨r.1, q, hq0, hqL, hq_ne, rfl⟩
  let emb : Fin r.1 ↪ Fin L := ⟨fun ℓ ↦ ⟨ℓ.1, by omega⟩, fun a b hab ↦
    Fin.ext (by simpa using congrArg Fin.val hab)⟩
  have hprefix_le :
      (∑ ℓ : Fin r.1, agmonEdgeWeight A u Ebar (q ℓ.castSucc) (q ℓ.succ)) ≤
        ∑ ℓ : Fin L, agmonEdgeWeight A u Ebar (p ℓ.castSucc) (p ℓ.succ) := by
    calc
      ∑ ℓ : Fin r.1, agmonEdgeWeight A u Ebar (q ℓ.castSucc) (q ℓ.succ)
        = ∑ ℓ ∈ Finset.univ.map emb, agmonEdgeWeight A u Ebar (p ℓ.castSucc) (p ℓ.succ) := by
          rw [Finset.sum_map]
          rfl
      _ ≤ ∑ ℓ : Fin L, agmonEdgeWeight A u Ebar (p ℓ.castSucc) (p ℓ.succ) :=
          Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  exact (h.trans (agmonSetSep_le_agmonDist A u Ebar hjK hr_bdry)).trans (hdist_le.trans hprefix_le)

end WellSeparation

/-! ### 2. Band-matrix Agmon distance lower bound across a potential barrier -/

section BandBarrier

private lemma agmonEdgeWeight_ge_of_shiftedPotential_ge {ι : Type*} [Fintype ι]
    {A : Matrix ι ι ℝ} (hMax : 0 < maxEntryAbs A) (u : ι → ℝ) (E : ℝ) {vmin : ℝ}
    (hvmin : 0 ≤ vmin) {x y : ι} (hxy : A x y ≠ 0)
    (hvx : vmin ≤ shiftedPotential A u E x) (hvy : vmin ≤ shiftedPotential A u E y) :
    ENNReal.ofReal (log (1 + sqrt (vmin / maxEntryAbs A))) ≤ agmonEdgeWeight A u E x y := by
  have hv_prod : vmin ^ 2 ≤ shiftedPotential A u E x * shiftedPotential A u E y := by
    rw [sq]
    exact mul_le_mul hvx hvy hvmin (shiftedPotential_nonneg A u E x)
  have hv_sqrt : vmin ≤ sqrt (shiftedPotential A u E x * shiftedPotential A u E y) := by
    calc
      vmin = sqrt (vmin ^ 2) := (sqrt_sq hvmin).symm
      _ ≤ sqrt (shiftedPotential A u E x * shiftedPotential A u E y) := sqrt_le_sqrt hv_prod
  have hdiv_le :
      vmin / maxEntryAbs A ≤
        sqrt (shiftedPotential A u E x * shiftedPotential A u E y) / |A x y| := by
    calc
      vmin / maxEntryAbs A
        ≤ sqrt (shiftedPotential A u E x * shiftedPotential A u E y) / maxEntryAbs A :=
          div_le_div_of_nonneg_right hv_sqrt hMax.le
      _ ≤ sqrt (shiftedPotential A u E x * shiftedPotential A u E y) / |A x y| :=
          div_le_div_of_nonneg_left (sqrt_nonneg _) (abs_pos.mpr hxy)
            (abs_apply_le_maxEntryAbs A x y)
  rw [agmonEdgeWeight_def]
  refine ENNReal.ofReal_le_ofReal (log_le_log ?_ ?_)
  · linarith [sqrt_nonneg (vmin / maxEntryAbs A)]
  · linarith [sqrt_le_sqrt hdiv_le]

/-- **Band-matrix Agmon barrier lower bound**: if `A : Matrix (Fin N) (Fin N) ℝ` has bandwidth at
most `W ≥ 1` (`A i j = 0` whenever `W < |i - j|`), positive entrywise maximum `0 < maxEntryAbs A`,
and shifted potential bounded below by `vmin ≥ 0` on the discrete barrier `[i₁, iq]`, then for
any `a < i₁` and `iq < b` on opposite sides of the barrier, `agmonDist A u E a b` is bounded
below by `⌊(iq - i₁ + 1 - W) / W⌋ * log (1 + sqrt (vmin / maxEntryAbs A))` in `ℝ≥0∞`. -/
theorem le_agmonDist_of_band_barrier {N W : ℕ} (hW : 1 ≤ W) {A : Matrix (Fin N) (Fin N) ℝ}
    (hBand : ∀ i j : Fin N, (W : ℤ) < |(i : ℤ) - (j : ℤ)| → A i j = 0)
    (hMax : 0 < maxEntryAbs A) (u : Fin N → ℝ) (E : ℝ) {vmin : ℝ} (hvmin : 0 ≤ vmin)
    {i₁ iq : ℕ} (hi : i₁ ≤ iq)
    (hBarrier : ∀ i : Fin N, i₁ ≤ i.1 → i.1 ≤ iq → vmin ≤ shiftedPotential A u E i)
    {a b : Fin N} (ha : a.1 < i₁) (hb : iq < b.1) :
    ENNReal.ofReal
        ((⌊((iq : ℝ) - (i₁ : ℝ) + 1 - (W : ℝ)) / (W : ℝ)⌋ : ℝ) *
          log (1 + sqrt (vmin / maxEntryAbs A))) ≤
      agmonDist A u E a b := by
  classical
  let m : ℤ := ⌊((iq : ℝ) - (i₁ : ℝ) + 1 - (W : ℝ)) / (W : ℝ)⌋
  let c : ℝ := log (1 + sqrt (vmin / maxEntryAbs A))
  have hc_nonneg : 0 ≤ c := log_nonneg (by linarith [sqrt_nonneg (vmin / maxEntryAbs A)])
  by_cases hm : m ≤ 0
  · rw [ENNReal.ofReal_eq_zero.mpr
        (mul_nonpos_of_nonpos_of_nonneg (Int.cast_nonpos.mpr hm) hc_nonneg)]
    exact zero_le
  · push Not at hm
    have hcast : ((iq : ℝ) - (i₁ : ℝ) + 1 - (W : ℝ)) =
        (((iq : ℤ) - (i₁ : ℤ) + 1 - (W : ℤ) : ℤ) : ℝ) := by push_cast; ring
    have hm_eq : m = ((iq : ℤ) - (i₁ : ℤ) + 1 - (W : ℤ)) / (W : ℤ) := by
      dsimp only [m]
      rw [Int.floor_div_natCast, hcast, Int.floor_intCast]
    have hm_mul : m * (W : ℤ) ≤ (iq : ℤ) - (i₁ : ℤ) + 1 - (W : ℤ) := by
      rw [hm_eq]; exact Int.ediv_mul_le _ (by omega)
    let k : ℕ := m.toNat
    have hk_cast : (k : ℤ) = m := Int.toNat_of_nonneg (by omega)
    have hiq_bound : (i₁ : ℤ) + ((k : ℤ) + 1) * (W : ℤ) - 1 ≤ (iq : ℤ) := by
      rw [hk_cast]; linarith
    have hab_lt : a.1 < b.1 := (ha.trans_le hi).trans hb
    rw [agmonDist_def]
    refine le_sInf ?_
    rintro _ ⟨L, p, hp0, hpL, hne, rfl⟩
    have hL_pos : 0 < L := by
      by_contra hL0
      have hL_eq : L = 0 := by omega
      subst hL_eq
      exact hab_lt.ne (congrArg Fin.val (hp0.symm.trans hpL))
    let thresh : Fin k → ℤ := fun r ↦ (i₁ : ℤ) + ((r.1 : ℤ) + 1) * (W : ℤ)
    let S_hit : Fin k → Finset (Fin (L + 1)) := fun r ↦
      Finset.univ.filter fun s ↦ thresh r ≤ ((p s).1 : ℤ)
    have hlast_in : ∀ r : Fin k, Fin.last L ∈ S_hit r := fun r ↦ by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have hmul_le : ((r.1 : ℤ) + 1) * (W : ℤ) ≤ ((k : ℤ) + 1) * (W : ℤ) :=
        mul_le_mul_of_nonneg_right (by omega) (by omega)
      have hpL_val : ((p (Fin.last L)).1 : ℤ) = (b.1 : ℤ) := by rw [hpL]
      dsimp only [thresh]; linarith [show (iq : ℤ) + 1 ≤ (b.1 : ℤ) by omega]
    let sMin : Fin k → Fin (L + 1) := fun r ↦ (S_hit r).min' ⟨Fin.last L, hlast_in r⟩
    have hsMin_ne_zero : ∀ r : Fin k, sMin r ≠ 0 := fun r h0 ↦ by
      have hmem : (0 : Fin (L + 1)) ∈ S_hit r := h0 ▸ (S_hit r).min'_mem ⟨Fin.last L, hlast_in r⟩
      have hge : thresh r ≤ ((p 0).1 : ℤ) := (Finset.mem_filter.mp hmem).2
      have hp0_val : ((p 0).1 : ℤ) = (a.1 : ℤ) := by rw [hp0]
      have hmul_pos : (0 : ℤ) < ((r.1 : ℤ) + 1) * (W : ℤ) := mul_pos (by omega) (by omega)
      dsimp only [thresh] at hge; omega
    let step : Fin k → Fin L := fun r ↦ (sMin r).pred (hsMin_ne_zero r)
    have hstep_succ : ∀ r : Fin k, (step r).succ = sMin r :=
      fun r ↦ Fin.succ_pred (sMin r) (hsMin_ne_zero r)
    have hstep_ge : ∀ r : Fin k, thresh r ≤ ((p (step r).succ).1 : ℤ) := fun r ↦ by
      rw [hstep_succ r]
      exact (Finset.mem_filter.mp ((S_hit r).min'_mem ⟨Fin.last L, hlast_in r⟩)).2
    have hstep_lt : ∀ r : Fin k, ((p (step r).castSucc).1 : ℤ) < thresh r := fun r ↦ by
      by_contra hnot; push Not at hnot
      have hle := (S_hit r).min'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩)
      have hlt : (step r).castSucc < sMin r := by
        rw [← hstep_succ r]; exact Fin.castSucc_lt_succ
      exact hle.not_gt hlt
    have hstep_band : ∀ r : Fin k,
        |((p (step r).castSucc).1 : ℤ) - ((p (step r).succ).1 : ℤ)| ≤ (W : ℤ) := fun r ↦ by
      by_contra hgt; push Not at hgt
      exact hne (step r) (hBand (p (step r).castSucc) (p (step r).succ) hgt)
    have hstep_inj : Function.Injective step := fun r₁ r₂ heq ↦ by
      have hlt₁ := hstep_lt r₁; have hge₂ := hstep_ge r₂
      have hband₁ := (abs_le.mp (hstep_band r₁)).1
      rw [heq] at hlt₁ hband₁
      have hlt₂ := hstep_lt r₂; have hge₁ := hstep_ge r₁
      rw [heq] at hge₁
      dsimp only [thresh] at hlt₁ hlt₂ hge₁ hge₂
      have hr₂₁ := lt_of_mul_lt_mul_right
        (show ((r₂.1 : ℤ) + 1) * W < ((r₁.1 : ℤ) + 2) * W by linarith) (by omega : (0 : ℤ) ≤ W)
      have hr₁₂ := lt_of_mul_lt_mul_right
        (show ((r₁.1 : ℤ) + 1) * W < ((r₂.1 : ℤ) + 2) * W by linarith) (by omega : (0 : ℤ) ≤ W)
      exact Fin.ext (by omega)
    have hedge_ge : ∀ r : Fin k,
        ENNReal.ofReal c ≤ agmonEdgeWeight A u E (p (step r).castSucc) (p (step r).succ) := by
      intro r
      let x : Fin N := p (step r).castSucc
      let y : Fin N := p (step r).succ
      have hlt_r := hstep_lt r; have hge_r := hstep_ge r
      have hband_r := abs_le.mp (hstep_band r)
      dsimp only [thresh] at hlt_r hge_r
      have hmul_r_nonneg : (0 : ℤ) ≤ (r.1 : ℤ) * (W : ℤ) := mul_nonneg (by omega) (by omega)
      have hmul_r1_le : ((r.1 : ℤ) + 1) * (W : ℤ) ≤ ((k : ℤ) + 1) * (W : ℤ) :=
        mul_le_mul_of_nonneg_right (by omega) (by omega)
      have hmul_r2_le : ((r.1 : ℤ) + 2) * (W : ℤ) ≤ ((k : ℤ) + 1) * (W : ℤ) :=
        mul_le_mul_of_nonneg_right (by omega) (by omega)
      have hexp1 : ((r.1 : ℤ) + 1) * (W : ℤ) = (r.1 : ℤ) * (W : ℤ) + (W : ℤ) := by ring
      have hexp2 : ((r.1 : ℤ) + 2) * (W : ℤ) = ((r.1 : ℤ) + 1) * (W : ℤ) + (W : ℤ) := by ring
      have hx_eq : (x.1 : ℤ) = ((p (step r).castSucc).1 : ℤ) := rfl
      have hy_eq : (y.1 : ℤ) = ((p (step r).succ).1 : ℤ) := rfl
      have hle_r : (x.1 : ℤ) ≤ (i₁ : ℤ) + ((r.1 : ℤ) + 1) * (W : ℤ) - 1 := by omega
      have hx_lo : i₁ ≤ x.1 := Int.ofNat_le.mp (by linarith [hband_r.1])
      have hx_hi : x.1 ≤ iq := Int.ofNat_le.mp (by linarith)
      have hy_lo : i₁ ≤ y.1 := Int.ofNat_le.mp (by linarith)
      have hy_hi : y.1 ≤ iq := Int.ofNat_le.mp (by linarith [hband_r.1])
      exact agmonEdgeWeight_ge_of_shiftedPotential_ge hMax u E hvmin (hne (step r))
        (hBarrier x hx_lo hx_hi) (hBarrier y hy_lo hy_hi)
    calc
      ENNReal.ofReal ((m : ℝ) * c)
        = ENNReal.ofReal ((k : ℝ) * c) := by rw [← hk_cast, Int.cast_natCast]
      _ = ∑ _r : Fin k, ENNReal.ofReal c := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ENNReal.ofReal_mul (Nat.cast_nonneg k), ENNReal.ofReal_natCast]
      _ ≤ ∑ r : Fin k, agmonEdgeWeight A u E (p (step r).castSucc) (p (step r).succ) :=
          Finset.sum_le_sum fun r _ ↦ hedge_ge r
      _ = ∑ ℓ ∈ Finset.univ.image step, agmonEdgeWeight A u E (p ℓ.castSucc) (p ℓ.succ) :=
          (Finset.sum_image
            (f := fun ℓ : Fin L ↦ agmonEdgeWeight A u E (p ℓ.castSucc) (p ℓ.succ))
            fun _ _ _ _ h ↦ hstep_inj h).symm
      _ ≤ ∑ ℓ : Fin L, agmonEdgeWeight A u E (p ℓ.castSucc) (p ℓ.succ) :=
          Finset.sum_le_sum_of_subset (Finset.subset_univ _)

end BandBarrier

/-! ### 3. Spectral subspaces, orthogonal projections, residual bounds, and eigenvalue counting -/

section SpectralProjections

variable {ι L : Type*} [Fintype ι] [DecidableEq ι]

/-- Subspace of `EuclideanSpace ℝ ι` spanned by all global eigenspaces of `A` with eigenvalue in
the open interval `Set.Ioo a b`. -/
noncomputable def globalEigenspaceSubmodule (A : Matrix ι ι ℝ) (a b : ℝ) :
    Submodule ℝ (EuclideanSpace ℝ ι) :=
  ⨆ lam ∈ Set.Ioo a b, Module.End.eigenspace (toEuclideanLin A) lam

/-- Definitional expansion of `Papers.arxiv_2101_01672.globalEigenspaceSubmodule`. -/
theorem globalEigenspaceSubmodule_def (A : Matrix ι ι ℝ) (a b : ℝ) :
    globalEigenspaceSubmodule A a b =
      ⨆ lam ∈ Set.Ioo a b, Module.End.eigenspace (toEuclideanLin A) lam := by rfl

/-- Set-supremum representation of `Papers.arxiv_2101_01672.globalEigenspaceSubmodule`. -/
theorem globalEigenspaceSubmodule_eq_sSup (A : Matrix ι ι ℝ) (a b : ℝ) :
    globalEigenspaceSubmodule A a b =
      sSup ((fun lam ↦ Module.End.eigenspace (toEuclideanLin A) lam) '' Set.Ioo a b) :=
  sSup_image.symm

/-- Every eigenspace of `toEuclideanLin A` for `lam ∈ Set.Ioo a b` lies in
`globalEigenspaceSubmodule A a b`. -/
theorem eigenspace_le_globalEigenspaceSubmodule (A : Matrix ι ι ℝ) {a b lam : ℝ}
    (hlam : lam ∈ Set.Ioo a b) :
    Module.End.eigenspace (toEuclideanLin A) lam ≤ globalEigenspaceSubmodule A a b := by
  rw [globalEigenspaceSubmodule_eq_sSup]
  exact le_sSup ⟨lam, hlam, rfl⟩

/-- Orthogonal projection in `EuclideanSpace ℝ ι` onto `globalEigenspaceSubmodule A a b`. -/
noncomputable def globalSpectralProj (A : Matrix ι ι ℝ) (a b : ℝ) :
    EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
  (globalEigenspaceSubmodule A a b).starProjection

/-- Definitional expansion of `Papers.arxiv_2101_01672.globalSpectralProj`. -/
theorem globalSpectralProj_def (A : Matrix ι ι ℝ) (a b : ℝ) :
    globalSpectralProj A a b = (globalEigenspaceSubmodule A a b).starProjection := by rfl

/-- Subspace of `EuclideanSpace ℝ ι` spanned by all local eigenspaces
`localEigenspace A (Ω ℓ) mu` with `ℓ : L` and `mu ∈ Set.Ioo a b`. -/
noncomputable def localEigenspaceSubmodule (A : Matrix ι ι ℝ) (Ω : L → Set ι) (a b : ℝ) :
    Submodule ℝ (EuclideanSpace ℝ ι) :=
  ⨆ ℓ : L, ⨆ mu ∈ Set.Ioo a b, localEigenspace A (Ω ℓ) mu

/-- Definitional expansion of `Papers.arxiv_2101_01672.localEigenspaceSubmodule`. -/
theorem localEigenspaceSubmodule_def (A : Matrix ι ι ℝ) (Ω : L → Set ι) (a b : ℝ) :
    localEigenspaceSubmodule A Ω a b =
      ⨆ ℓ : L, ⨆ mu ∈ Set.Ioo a b, localEigenspace A (Ω ℓ) mu := by rfl

/-- Indexed set-supremum representation of
`Papers.arxiv_2101_01672.localEigenspaceSubmodule`. -/
theorem localEigenspaceSubmodule_eq_iSup_sSup (A : Matrix ι ι ℝ) (Ω : L → Set ι) (a b : ℝ) :
    localEigenspaceSubmodule A Ω a b =
      ⨆ ℓ : L, sSup ((localEigenspace A (Ω ℓ)) '' Set.Ioo a b) := by
  simp_rw [sSup_image]
  rfl

/-- Every local eigenspace `localEigenspace A (Ω ℓ) mu` with `mu ∈ Set.Ioo a b` lies in
`localEigenspaceSubmodule A Ω a b`. -/
theorem localEigenspace_le_localEigenspaceSubmodule (A : Matrix ι ι ℝ) (Ω : L → Set ι) (ℓ : L)
    {a b mu : ℝ} (hmu : mu ∈ Set.Ioo a b) :
    localEigenspace A (Ω ℓ) mu ≤ localEigenspaceSubmodule A Ω a b := by
  rw [localEigenspaceSubmodule_eq_iSup_sSup]
  exact le_iSup_of_le ℓ (le_sSup ⟨mu, hmu, rfl⟩)

/-- Orthogonal projection in `EuclideanSpace ℝ ι` onto
`localEigenspaceSubmodule A Ω a b`. -/
noncomputable def localSpectralProj (A : Matrix ι ι ℝ) (Ω : L → Set ι) (a b : ℝ) :
    EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
  (localEigenspaceSubmodule A Ω a b).starProjection

/-- Definitional expansion of `Papers.arxiv_2101_01672.localSpectralProj`. -/
theorem localSpectralProj_def (A : Matrix ι ι ℝ) (Ω : L → Set ι) (a b : ℝ) :
    localSpectralProj A Ω a b = (localEigenspaceSubmodule A Ω a b).starProjection := by rfl

private lemma norm_sub_starProjection_sq_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (U : Submodule ℝ E) [U.HasOrthogonalProjection]
    (y w : E) (hw : w ∈ U) :
    ‖y - U.starProjection y‖ ^ 2 ≤ ‖y - w‖ ^ 2 := by
  have hmem : U.starProjection y - w ∈ U := U.sub_mem (U.starProjection_apply_mem y) hw
  have horth : ⟪y - U.starProjection y, U.starProjection y - w⟫_ℝ = 0 :=
    U.starProjection_inner_eq_zero y _ hmem
  have hsplit : y - w = (y - U.starProjection y) + (U.starProjection y - w) := by abel
  rw [hsplit, norm_add_sq_real, horth, mul_zero, add_zero]
  linarith [sq_nonneg ‖U.starProjection y - w‖]

private lemma norm_sum_smul_orthonormal_sq {E α : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {v : α → E} (hv : Orthonormal ℝ v) (s : Finset α) (f : α → ℝ) :
    ‖∑ a ∈ s, f a • v a‖ ^ 2 = ∑ a ∈ s, (f a) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, hv.inner_sum f f s]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp [sq]

private lemma toEuclideanLin_eigenvectorBasis {κ : Type*} [Fintype κ] [DecidableEq κ]
    {B : Matrix κ κ ℝ} (hB : B.IsHermitian) (j : κ) :
    toEuclideanLin B (hB.eigenvectorBasis j) = hB.eigenvalues j • hB.eigenvectorBasis j := by
  ext i
  exact congrFun (hB.mulVec_eigenvectorBasis j) i

private lemma spectral_interval_approx_sq {κ : Type*} [Fintype κ] [DecidableEq κ]
    {B : Matrix κ κ ℝ} (hB : B.IsHermitian) {μ δ : ℝ} (hδ : 0 < δ) (φ : EuclideanSpace ℝ κ) :
    let sIn : Finset κ :=
      Finset.univ.filter fun j ↦ hB.eigenvalues j ∈ Set.Ioo (μ - δ) (μ + δ)
    δ ^ 2 * ‖φ - ∑ j ∈ sIn, ⟪hB.eigenvectorBasis j, φ⟫_ℝ • hB.eigenvectorBasis j‖ ^ 2 ≤
      ‖toEuclideanLin B φ - μ • φ‖ ^ 2 := by
  classical
  intro sIn
  let b := hB.eigenvectorBasis
  let ev := hB.eigenvalues
  let c : κ → ℝ := fun j ↦ ⟪b j, φ⟫_ℝ
  let sOut : Finset κ := Finset.univ.filter fun j ↦ ev j ∉ Set.Ioo (μ - δ) (μ + δ)
  have hφ_eq : φ = ∑ j : κ, c j • b j := (b.sum_repr' φ).symm
  have hdiff : φ - ∑ j ∈ sIn, c j • b j = ∑ j ∈ sOut, c j • b j := by
    have hpart :=
      (Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun j : κ ↦ ev j ∈ Set.Ioo (μ - δ) (μ + δ)) (fun j ↦ c j • b j)).symm
    change φ - ∑ j ∈ sIn, c j • b j = ∑ j ∈ sOut, c j • b j
    rw [sub_eq_iff_eq_add']
    exact hφ_eq.trans hpart
  have hres : toEuclideanLin B φ - μ • φ = ∑ j : κ, ((ev j - μ) * c j) • b j := by
    conv_lhs => rw [hφ_eq]
    rw [map_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, toEuclideanLin_eigenvectorBasis hB j, smul_smul, smul_smul, ← sub_smul]
    congr 1
    dsimp only [ev]
    ring
  rw [hdiff, norm_sum_smul_orthonormal_sq b.orthonormal sOut c,
    hres, norm_sum_smul_orthonormal_sq b.orthonormal Finset.univ (fun j ↦ (ev j - μ) * c j),
    Finset.mul_sum]
  refine le_trans (Finset.sum_le_sum fun j hj ↦ ?_)
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ sOut) fun j _ _ ↦ sq_nonneg _)
  have hout : ev j ≤ μ - δ ∨ μ + δ ≤ ev j := by
    have hnot : ¬ (μ - δ < ev j ∧ ev j < μ + δ) := (Finset.mem_filter.mp hj).2
    rcases not_and_or.mp hnot with h1 | h2
    · exact Or.inl (not_lt.mp h1)
    · exact Or.inr (not_lt.mp h2)
  have habs : δ ≤ |ev j - μ| := by
    rcases hout with h1 | h2
    · rw [abs_of_nonpos (by linarith)]
      linarith
    · rw [abs_of_nonneg (by linarith)]
      linarith
  have hsq : δ ^ 2 ≤ (ev j - μ) ^ 2 := by
    have h1 : δ ^ 2 ≤ |ev j - μ| ^ 2 := pow_le_pow_left₀ hδ.le habs 2
    rwa [sq_abs] at h1
  calc
    δ ^ 2 * (c j) ^ 2 ≤ (ev j - μ) ^ 2 * (c j) ^ 2 :=
      mul_le_mul_of_nonneg_right hsq (sq_nonneg (c j))
    _ = ((ev j - μ) * c j) ^ 2 := by ring

/-- **Global spectral residual bound**: for any symmetric matrix `A`, `0 < δ`, `μ : ℝ`, and
`φ : EuclideanSpace ℝ ι`, the squared distance from `φ` to the spectral subspace on
`Set.Ioo (μ - δ) (μ + δ)` satisfies
`δ ^ 2 * ‖φ - globalSpectralProj A (μ - δ) (μ + δ) φ‖ ^ 2 ≤`
`‖toEuclideanLin A φ - μ • φ‖ ^ 2`. -/
theorem mul_norm_sub_globalSpectralProj_sq_le {A : Matrix ι ι ℝ} (hSymm : A.IsSymm)
    {μ δ : ℝ} (hδ : 0 < δ) (φ : EuclideanSpace ℝ ι) :
    δ ^ 2 * ‖φ - globalSpectralProj A (μ - δ) (μ + δ) φ‖ ^ 2 ≤
      ‖toEuclideanLin A φ - μ • φ‖ ^ 2 := by
  classical
  let hA : A.IsHermitian := isHermitian_iff_isSymm.mpr hSymm
  let sIn : Finset ι :=
    Finset.univ.filter fun j ↦ hA.eigenvalues j ∈ Set.Ioo (μ - δ) (μ + δ)
  let φIn : EuclideanSpace ℝ ι :=
    ∑ j ∈ sIn, ⟪hA.eigenvectorBasis j, φ⟫_ℝ • hA.eigenvectorBasis j
  have hφIn_mem : φIn ∈ globalEigenspaceSubmodule A (μ - δ) (μ + δ) := by
    refine Submodule.sum_mem _ fun j hj ↦ Submodule.smul_mem _ _ ?_
    have hjIoo : hA.eigenvalues j ∈ Set.Ioo (μ - δ) (μ + δ) := (Finset.mem_filter.mp hj).2
    refine eigenspace_le_globalEigenspaceSubmodule A hjIoo ?_
    rw [Module.End.mem_eigenspace_iff]
    exact toEuclideanLin_eigenvectorBasis hA j
  have hmin :
      ‖φ - globalSpectralProj A (μ - δ) (μ + δ) φ‖ ^ 2 ≤ ‖φ - φIn‖ ^ 2 :=
    norm_sub_starProjection_sq_le _ φ φIn hφIn_mem
  exact (mul_le_mul_of_nonneg_left hmin (sq_nonneg δ)).trans
    (spectral_interval_approx_sq hA hδ φ)

end SpectralProjections

/-! #### Zero-extension and restriction helpers on vertex subsets -/

section SubspaceEmbedHelpers

private noncomputable def embedSubspace {ι : Type*} (M : Set ι) :
    EuclideanSpace ℝ ↥M →ₗ[ℝ] EuclideanSpace ℝ ι where
  toFun v := by
    classical
    exact WithLp.toLp 2 fun i ↦ if hi : i ∈ M then v.ofLp ⟨i, hi⟩ else 0
  map_add' u v := by
    classical
    ext i
    by_cases hi : i ∈ M <;> simp [hi]
  map_smul' c v := by
    classical
    ext i
    by_cases hi : i ∈ M <;> simp [hi]

private lemma embedSubspace_ofLp_of_mem {ι : Type*} (M : Set ι) (v : EuclideanSpace ℝ ↥M)
    {i : ι} (hi : i ∈ M) :
    (embedSubspace M v).ofLp i = v.ofLp ⟨i, hi⟩ := by
  classical
  simp [embedSubspace, hi]

private lemma embedSubspace_ofLp_of_notMem {ι : Type*} (M : Set ι) (v : EuclideanSpace ℝ ↥M)
    {i : ι} (hi : i ∉ M) :
    (embedSubspace M v).ofLp i = 0 := by
  classical
  simp [embedSubspace, hi]

private lemma inner_embedSubspace_self {ι : Type*} [Fintype ι] (M : Set ι) [Fintype ↥M]
    (u v : EuclideanSpace ℝ ↥M) :
    ⟪embedSubspace M u, embedSubspace M v⟫_ℝ = ⟪u, v⟫_ℝ := by
  classical
  rw [PiLp.inner_apply, PiLp.inner_apply]
  have hsum :
      ∑ i : ι, ⟪(embedSubspace M u).ofLp i, (embedSubspace M v).ofLp i⟫_ℝ =
        ∑ i ∈ Finset.univ.filter (· ∈ M),
          ⟪(embedSubspace M u).ofLp i, (embedSubspace M v).ofLp i⟫_ℝ := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ M)]
    have hzero :
        ∑ i ∈ Finset.univ.filter (fun x ↦ x ∉ M),
          ⟪(embedSubspace M u).ofLp i, (embedSubspace M v).ofLp i⟫_ℝ = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        rw [embedSubspace_ofLp_of_notMem M u (Finset.mem_filter.mp hi).2, inner_zero_left]
    change (∑ i ∈ Finset.univ.filter (· ∈ M), _) +
        (∑ i ∈ Finset.univ.filter (fun x ↦ x ∉ M), _) = _
    rw [hzero, add_zero]
  rw [hsum]
  refine Finset.sum_bij (fun i hi ↦ (⟨i, (Finset.mem_filter.mp hi).2⟩ : ↥M))
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Subtype.mk.inj h)
    (fun x _ ↦ ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩, Subtype.eta x _⟩) ?_
  intro i hi
  have hiM : i ∈ M := (Finset.mem_filter.mp hi).2
  rw [embedSubspace_ofLp_of_mem M u hiM, embedSubspace_ofLp_of_mem M v hiM]

private lemma norm_embedSubspace {ι : Type*} [Fintype ι] (M : Set ι) [Fintype ↥M]
    (v : EuclideanSpace ℝ ↥M) :
    ‖embedSubspace M v‖ = ‖v‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq, inner_embedSubspace_self]

private lemma inner_embedSubspace_of_disjoint {ι : Type*} [Fintype ι] {M₁ M₂ : Set ι}
    (hdisj : Disjoint M₁ M₂) (v₁ : EuclideanSpace ℝ ↥M₁) (v₂ : EuclideanSpace ℝ ↥M₂) :
    ⟪embedSubspace M₁ v₁, embedSubspace M₂ v₂⟫_ℝ = 0 := by
  rw [PiLp.inner_apply]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  by_cases hi₁ : i ∈ M₁
  · have hi₂ : i ∉ M₂ := Set.disjoint_left.mp hdisj hi₁
    rw [embedSubspace_ofLp_of_notMem M₂ v₂ hi₂, inner_zero_right]
  · rw [embedSubspace_ofLp_of_notMem M₁ v₁ hi₁, inner_zero_left]

private noncomputable def projSubspace {ι : Type*} (M : Set ι) (ψ : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ↥M :=
  WithLp.toLp 2 fun x : ↥M ↦ ψ.ofLp x.1

private lemma ofLp_sum_apply {ι α : Type*} (s : Finset α) (g : α → EuclideanSpace ℝ ι) (i : ι) :
    (∑ a ∈ s, g a).ofLp i = ∑ a ∈ s, (g a).ofLp i := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

end SubspaceEmbedHelpers

section LocalSpectralAndCounting

variable {ι L : Type*} [Fintype ι] [DecidableEq ι]

private lemma restrictVec_embedSubspace (M : Set ι) (v : EuclideanSpace ℝ ↥M) :
    restrictVec M (embedSubspace M v) = embedSubspace M v := by
  ext i
  by_cases hi : i ∈ M
  · rw [restrictVec_ofLp_of_mem _ hi]
  · rw [restrictVec_ofLp_of_notMem _ hi, embedSubspace_ofLp_of_notMem M v hi]

private lemma embedSubspace_projSubspace (M : Set ι) (ψ : EuclideanSpace ℝ ι) :
    embedSubspace M (projSubspace M ψ) = restrictVec M ψ := by
  ext i
  by_cases hi : i ∈ M
  · rw [embedSubspace_ofLp_of_mem M _ hi, restrictVec_ofLp_of_mem ψ hi]
    rfl
  · rw [embedSubspace_ofLp_of_notMem M _ hi, restrictVec_ofLp_of_notMem ψ hi]

private lemma toEuclideanLin_restrictMatrix_embedSubspace (A : Matrix ι ι ℝ) (M : Set ι)
    [Fintype ↥M] (v : EuclideanSpace ℝ ↥M) :
    toEuclideanLin (restrictMatrix A M) (embedSubspace M v) =
      embedSubspace M (toEuclideanLin (A.submatrix Subtype.val Subtype.val) v) := by
  classical
  ext i
  simp only [ofLp_toLpLin, toLin'_apply, mulVec, dotProduct]
  by_cases hi : i ∈ M
  · rw [embedSubspace_ofLp_of_mem M _ hi]
    simp only [ofLp_toLpLin, toLin'_apply, mulVec, dotProduct, submatrix_apply]
    have hsum :
        ∑ k : ι, restrictMatrix A M i k * (embedSubspace M v).ofLp k =
          ∑ k ∈ Finset.univ.filter (· ∈ M),
            restrictMatrix A M i k * (embedSubspace M v).ofLp k := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ M)]
      have hzero :
          ∑ k ∈ Finset.univ.filter (fun x ↦ x ∉ M),
            restrictMatrix A M i k * (embedSubspace M v).ofLp k = 0 :=
        Finset.sum_eq_zero fun k hk ↦ by
          rw [embedSubspace_ofLp_of_notMem M v (Finset.mem_filter.mp hk).2, mul_zero]
      change (∑ k ∈ Finset.univ.filter (· ∈ M), _) +
          (∑ k ∈ Finset.univ.filter (fun x ↦ x ∉ M), _) = _
      rw [hzero, add_zero]
    rw [hsum]
    refine Finset.sum_bij (fun k hk ↦ (⟨k, (Finset.mem_filter.mp hk).2⟩ : ↥M))
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Subtype.mk.inj h)
      (fun x _ ↦ ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩, Subtype.eta x _⟩) ?_
    intro k hk
    have hkM : k ∈ M := (Finset.mem_filter.mp hk).2
    rw [restrictMatrix_apply, embedSubspace_ofLp_of_mem M v hkM]
    simp only [hi, hkM, and_self, ↓reduceIte]
  · rw [embedSubspace_ofLp_of_notMem M _ hi]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [restrictMatrix_apply]
    simp only [hi, false_and, ↓reduceIte, zero_mul]

private lemma isLocalEigenvector_embedSubspace_eigenvectorBasis {A : Matrix ι ι ℝ}
    {M : Set ι} [Fintype ↥M]
    (hSub : (A.submatrix (Subtype.val : ↥M → ι) Subtype.val).IsHermitian) (j : ↥M) :
    IsLocalEigenvector A M (hSub.eigenvalues j) (embedSubspace M (hSub.eigenvectorBasis j)) := by
  rw [isLocalEigenvector_iff]
  refine ⟨restrictVec_embedSubspace M _, ?_⟩
  rw [toEuclideanLin_restrictMatrix_embedSubspace A M (hSub.eigenvectorBasis j),
    toEuclideanLin_eigenvectorBasis hSub j, map_smul]

/-- **Local spectral residual bound**: for any symmetric matrix `A`, pairwise disjoint subsets
`Ω : L → Set ι`, `0 < δ`, `lam : ℝ`, and `ψ : EuclideanSpace ℝ ι`, the weighted squared distance
`δ ^ 2 * ‖ψ - localSpectralProj A Ω (lam - δ) (lam + δ) ψ‖ ^ 2` is bounded above by the sum over
`ℓ : L` of the local squared residuals on `Ω ℓ` plus `δ ^ 2 * ‖restrictVec (⋃ ℓ, Ω ℓ)ᶜ ψ‖ ^ 2`. -/
theorem mul_norm_sub_localSpectralProj_sq_le [Fintype L] {A : Matrix ι ι ℝ} (hSymm : A.IsSymm)
    {Ω : L → Set ι} (hΩ : Pairwise (Disjoint on Ω)) {lam δ : ℝ} (hδ : 0 < δ)
    (ψ : EuclideanSpace ℝ ι) :
    δ ^ 2 * ‖ψ - localSpectralProj A Ω (lam - δ) (lam + δ) ψ‖ ^ 2 ≤
      (∑ ℓ : L, ‖toEuclideanLin (restrictMatrix A (Ω ℓ)) (restrictVec (Ω ℓ) ψ) -
        lam • restrictVec (Ω ℓ) ψ‖ ^ 2) +
      δ ^ 2 * ‖restrictVec (⋃ ℓ : L, Ω ℓ)ᶜ ψ‖ ^ 2 := by
  classical
  let hSub : ∀ ℓ : L, (A.submatrix (Subtype.val : ↥(Ω ℓ) → ι) Subtype.val).IsHermitian :=
    fun ℓ ↦ isHermitian_iff_isSymm.mpr (hSymm.submatrix Subtype.val)
  let sIn : ∀ ℓ : L, Finset ↥(Ω ℓ) := fun ℓ ↦
    Finset.univ.filter fun j ↦ (hSub ℓ).eigenvalues j ∈ Set.Ioo (lam - δ) (lam + δ)
  let ψSub : ∀ ℓ : L, EuclideanSpace ℝ ↥(Ω ℓ) := fun ℓ ↦ projSubspace (Ω ℓ) ψ
  let vSub : ∀ ℓ : L, EuclideanSpace ℝ ↥(Ω ℓ) := fun ℓ ↦
    ∑ j ∈ sIn ℓ, ⟪(hSub ℓ).eigenvectorBasis j, ψSub ℓ⟫_ℝ • (hSub ℓ).eigenvectorBasis j
  let w : EuclideanSpace ℝ ι := ∑ ℓ : L, embedSubspace (Ω ℓ) (vSub ℓ)
  have hw_mem : w ∈ localEigenspaceSubmodule A Ω (lam - δ) (lam + δ) := by
    refine Submodule.sum_mem _ fun ℓ _ ↦ ?_
    rw [map_sum]
    refine Submodule.sum_mem _ fun j hj ↦ ?_
    rw [map_smul]
    refine Submodule.smul_mem _ _ ?_
    have hjIoo : (hSub ℓ).eigenvalues j ∈ Set.Ioo (lam - δ) (lam + δ) :=
      (Finset.mem_filter.mp hj).2
    refine localEigenspace_le_localEigenspaceSubmodule A Ω ℓ hjIoo ?_
    rw [mem_localEigenspace_iff]
    exact isLocalEigenvector_embedSubspace_eigenvectorBasis (hSub ℓ) j
  have hw_decomp :
      ‖ψ - w‖ ^ 2 =
        (∑ ℓ : L, ‖ψSub ℓ - vSub ℓ‖ ^ 2) + ‖restrictVec (⋃ ℓ : L, Ω ℓ)ᶜ ψ‖ ^ 2 := by
    let F : L → Finset ι := fun ℓ ↦ Finset.univ.filter (· ∈ Ω ℓ)
    have hF_disj : ((Finset.univ : Finset L) : Set L).PairwiseDisjoint F := by
      intro ℓ₁ _ ℓ₂ _ hne
      refine Finset.disjoint_left.mpr fun i hi₁ hi₂ ↦ ?_
      exact Set.disjoint_left.mp (hΩ hne)
        (Finset.mem_filter.mp hi₁).2 (Finset.mem_filter.mp hi₂).2
    have hbiU_eq :
        Finset.univ.biUnion F = Finset.univ.filter (· ∈ ⋃ ℓ : L, Ω ℓ) := by
      ext i
      simp [F]
    have hcomp_eq :
        Finset.univ.filter (fun i : ι ↦ i ∉ ⋃ ℓ : L, Ω ℓ) =
          Finset.univ.filter (· ∈ (⋃ ℓ : L, Ω ℓ)ᶜ) := rfl
    rw [EuclideanSpace.real_norm_sq_eq,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ ⋃ ℓ : L, Ω ℓ)]
    change (∑ i ∈ Finset.univ.filter (· ∈ ⋃ ℓ : L, Ω ℓ), ((ψ - w).ofLp i) ^ 2) +
        (∑ i ∈ Finset.univ.filter (fun x ↦ x ∉ ⋃ ℓ : L, Ω ℓ), ((ψ - w).ofLp i) ^ 2) = _
    rw [← hbiU_eq, Finset.sum_biUnion hF_disj, hcomp_eq, norm_restrictVec_sq]
    congr 1
    · refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      have hblock :
          ∑ i ∈ F ℓ, ((ψ - w).ofLp i) ^ 2 =
            ∑ i ∈ F ℓ, ((embedSubspace (Ω ℓ) (ψSub ℓ - vSub ℓ)).ofLp i) ^ 2 := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hiℓ : i ∈ Ω ℓ := (Finset.mem_filter.mp hi).2
        have hw_at_i : w.ofLp i = (embedSubspace (Ω ℓ) (vSub ℓ)).ofLp i := by
          rw [ofLp_sum_apply Finset.univ (fun ℓ' ↦ embedSubspace (Ω ℓ') (vSub ℓ')) i,
            Finset.sum_eq_single ℓ]
          · intro ℓ' _ hne
            have hi_not : i ∉ Ω ℓ' := Set.disjoint_left.mp (hΩ hne.symm) hiℓ
            exact embedSubspace_ofLp_of_notMem (Ω ℓ') (vSub ℓ') hi_not
          · intro hnot
            exact False.elim (hnot (Finset.mem_univ ℓ))
        have hsub_at_i :
            (embedSubspace (Ω ℓ) (ψSub ℓ - vSub ℓ)).ofLp i = (ψ - w).ofLp i := by
          rw [map_sub, PiLp.sub_apply, PiLp.sub_apply, hw_at_i,
            embedSubspace_ofLp_of_mem (Ω ℓ) (ψSub ℓ) hiℓ]
          rfl
        rw [hsub_at_i]
      rw [hblock, ← norm_embedSubspace (Ω ℓ) (ψSub ℓ - vSub ℓ), EuclideanSpace.real_norm_sq_eq,
        ← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ Ω ℓ)]
      have hzero :
          ∑ i ∈ Finset.univ.filter (fun x ↦ x ∉ Ω ℓ),
            ((embedSubspace (Ω ℓ) (ψSub ℓ - vSub ℓ)).ofLp i) ^ 2 = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by
          rw [embedSubspace_ofLp_of_notMem (Ω ℓ) _ (Finset.mem_filter.mp hi).2, sq, mul_zero]
      change _ = (∑ i ∈ F ℓ, _) + (∑ i ∈ Finset.univ.filter (fun x ↦ x ∉ Ω ℓ), _)
      rw [hzero, add_zero]
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi_not_all : ∀ ℓ : L, i ∉ Ω ℓ := by
        intro ℓ hiℓ
        exact (Finset.mem_filter.mp hi).2 (Set.mem_iUnion.mpr ⟨ℓ, hiℓ⟩)
      have hw_zero : w.ofLp i = 0 := by
        rw [ofLp_sum_apply Finset.univ (fun ℓ ↦ embedSubspace (Ω ℓ) (vSub ℓ)) i]
        exact Finset.sum_eq_zero fun ℓ _ ↦ embedSubspace_ofLp_of_notMem (Ω ℓ) _ (hi_not_all ℓ)
      rw [PiLp.sub_apply, hw_zero, sub_zero]
  have hres_block : ∀ ℓ : L,
      δ ^ 2 * ‖ψSub ℓ - vSub ℓ‖ ^ 2 ≤
        ‖toEuclideanLin (restrictMatrix A (Ω ℓ)) (restrictVec (Ω ℓ) ψ) -
          lam • restrictVec (Ω ℓ) ψ‖ ^ 2 := by
    intro ℓ
    have heq_norm :
        ‖toEuclideanLin (A.submatrix (Subtype.val : ↥(Ω ℓ) → ι) Subtype.val) (ψSub ℓ) -
            lam • ψSub ℓ‖ =
          ‖toEuclideanLin (restrictMatrix A (Ω ℓ)) (restrictVec (Ω ℓ) ψ) -
            lam • restrictVec (Ω ℓ) ψ‖ := by
      rw [← norm_embedSubspace (Ω ℓ), map_sub, map_smul,
        ← toEuclideanLin_restrictMatrix_embedSubspace A (Ω ℓ) (ψSub ℓ),
        embedSubspace_projSubspace]
    rw [← heq_norm]
    exact spectral_interval_approx_sq (hSub ℓ) hδ (ψSub ℓ)
  have hmin :
      ‖ψ - localSpectralProj A Ω (lam - δ) (lam + δ) ψ‖ ^ 2 ≤ ‖ψ - w‖ ^ 2 :=
    norm_sub_starProjection_sq_le _ ψ w hw_mem
  calc
    δ ^ 2 * ‖ψ - localSpectralProj A Ω (lam - δ) (lam + δ) ψ‖ ^ 2
      ≤ δ ^ 2 * ‖ψ - w‖ ^ 2 := mul_le_mul_of_nonneg_left hmin (sq_nonneg δ)
    _ = (∑ ℓ : L, δ ^ 2 * ‖ψSub ℓ - vSub ℓ‖ ^ 2) +
          δ ^ 2 * ‖restrictVec (⋃ ℓ : L, Ω ℓ)ᶜ ψ‖ ^ 2 := by
        rw [hw_decomp, mul_add, Finset.mul_sum]
    _ ≤ (∑ ℓ : L, ‖toEuclideanLin (restrictMatrix A (Ω ℓ)) (restrictVec (Ω ℓ) ψ) -
          lam • restrictVec (Ω ℓ) ψ‖ ^ 2) +
          δ ^ 2 * ‖restrictVec (⋃ ℓ : L, Ω ℓ)ᶜ ψ‖ ^ 2 :=
        add_le_add (Finset.sum_le_sum fun ℓ _ ↦ hres_block ℓ) le_rfl

/-! ### 4. Eigenvalue counting functions and projection rank comparison -/

/-- **Global eigenvalue counting function** `#{j : ι | eigenvalues j ≤ lam}` for a real symmetric
matrix `A`. -/
noncomputable def globalEigenvalueCount {A : Matrix ι ι ℝ} (hSymm : A.IsSymm) (lam : ℝ) : ℕ :=
  (Finset.univ.filter fun j : ι ↦ (isHermitian_iff_isSymm.mpr hSymm).eigenvalues j ≤ lam).card

/-- Definitional expansion of `Papers.arxiv_2101_01672.globalEigenvalueCount`. -/
theorem globalEigenvalueCount_def {A : Matrix ι ι ℝ} (hSymm : A.IsSymm) (lam : ℝ) :
    globalEigenvalueCount hSymm lam =
      (Finset.univ.filter fun j : ι ↦
        (isHermitian_iff_isSymm.mpr hSymm).eigenvalues j ≤ lam).card := by
  rfl

/-- **Combined local eigenvalue counting function** summing over `ℓ : L` the number of eigenvalues
at most `mu` of the principal submatrix `A|_{Ω ℓ}`. -/
noncomputable def localEigenvalueCount [Fintype L] {A : Matrix ι ι ℝ} (hSymm : A.IsSymm)
    (Ω : L → Set ι) (mu : ℝ) : ℕ := by
  classical
  exact ∑ ℓ : L,
    (Finset.univ.filter fun j : ↥(Ω ℓ) ↦
      (isHermitian_iff_isSymm.mpr
        (hSymm.submatrix (Subtype.val : ↥(Ω ℓ) → ι))).eigenvalues j ≤ mu).card

/-- Definitional expansion of `Papers.arxiv_2101_01672.localEigenvalueCount`. -/
theorem localEigenvalueCount_def [Fintype L] {A : Matrix ι ι ℝ} (hSymm : A.IsSymm)
    (Ω : L → Set ι) (mu : ℝ) :
    localEigenvalueCount hSymm Ω mu =
      (by
        classical
        exact ∑ ℓ : L,
          (Finset.univ.filter fun j : ↥(Ω ℓ) ↦
            (isHermitian_iff_isSymm.mpr
              (hSymm.submatrix (Subtype.val : ↥(Ω ℓ) → ι))).eigenvalues j ≤ mu).card) := by
  rfl

end LocalSpectralAndCounting

section OrthonormalRankHelpers

private lemma eq_sum_inner_smul_of_mem_span_orthonormal {ι β : Type*} [Fintype ι]
    {w : β → EuclideanSpace ℝ ι} (hw : Orthonormal ℝ w) (t : Finset β)
    {z : EuclideanSpace ℝ ι} (hz : z ∈ Submodule.span ℝ (w '' (t : Set β))) :
    z = ∑ b ∈ t, ⟪w b, z⟫_ℝ • w b := by
  classical
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
  · rintro x ⟨b₀, hb₀, rfl⟩
    have hb₀_mem : b₀ ∈ t := hb₀
    have hsum :
        ∑ b ∈ t, ⟪w b, w b₀⟫_ℝ • w b = ∑ b ∈ t, (if b = b₀ then (1 : ℝ) else 0) • w b := by
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [orthonormal_iff_ite.mp hw b b₀]
    rw [hsum]
    simp [hb₀_mem]
  · simp
  · intro x y _ _ ihx ihy
    simp_rw [inner_add_right, add_smul, Finset.sum_add_distrib]
    rw [← ihx, ← ihy]
  · intro c x _ ihx
    simp_rw [real_inner_smul_right, mul_smul, ← Finset.smul_sum]
    rw [← ihx]

private lemma sq_sum_le_card_mul_sum_sq {α : Type*} (s : Finset α) (f : α → ℝ) :
    (∑ a ∈ s, f a) ^ 2 ≤ (s.card : ℝ) * ∑ a ∈ s, (f a) ^ 2 := by
  have hnonneg : 0 ≤ ∑ a ∈ s, ∑ b ∈ s, (f a - f b) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hexp :
      ∑ a ∈ s, ∑ b ∈ s, (f a - f b) ^ 2 =
        2 * ((s.card : ℝ) * ∑ a ∈ s, (f a) ^ 2 - (∑ a ∈ s, f a) ^ 2) := by
    have h1 : ∑ a ∈ s, ∑ _b ∈ s, (f a) ^ 2 = (s.card : ℝ) * ∑ a ∈ s, (f a) ^ 2 := by
      simp_rw [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    have h2 : ∑ _a ∈ s, ∑ b ∈ s, (f b) ^ 2 = (s.card : ℝ) * ∑ b ∈ s, (f b) ^ 2 := by
      rw [Finset.sum_const, nsmul_eq_mul]
    have h3 : ∑ a ∈ s, ∑ b ∈ s, f a * f b = (∑ a ∈ s, f a) ^ 2 := by
      rw [sq, Finset.sum_mul]
      exact Finset.sum_congr rfl fun a _ ↦ (Finset.mul_sum _ _ _).symm
    have hpt :
        ∑ a ∈ s, ∑ b ∈ s, (f a - f b) ^ 2 =
          (∑ a ∈ s, ∑ _b ∈ s, (f a) ^ 2) + (∑ _a ∈ s, ∑ b ∈ s, (f b) ^ 2) -
            2 * ∑ a ∈ s, ∑ b ∈ s, f a * f b := by
      rw [Finset.mul_sum]
      simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      ring
    rw [hpt, h1, h2, h3]
    ring
  linarith

private lemma min_card_le_card_of_orthonormal_norm_sub_sq_le {ι α β : Type*} [Fintype ι]
    {v : α → EuclideanSpace ℝ ι} (hv : Orthonormal ℝ v)
    {w : β → EuclideanSpace ℝ ι} (hw : Orthonormal ℝ w)
    (s : Finset α) (t : Finset β)
    {C : ℝ} (hC : 0 ≤ C) {Nbar : ℕ} (hNbar : (Nbar : ℝ) * C < 1)
    (hproj : ∀ a ∈ s,
      ‖v a - (Submodule.span ℝ (w '' (t : Set β))).starProjection (v a)‖ ^ 2 ≤ C) :
    min Nbar s.card ≤ t.card := by
  classical
  obtain ⟨s₀, hs₀_sub, hs₀_card⟩ := Finset.exists_subset_card_eq (min_le_right Nbar s.card)
  rw [← hs₀_card]
  have hs₀_le_Nbar : s₀.card ≤ Nbar := hs₀_card.trans_le (min_le_left Nbar s.card)
  have hs₀C_lt : (s₀.card : ℝ) * C < 1 :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hs₀_le_Nbar) hC).trans_lt hNbar
  let W : Submodule ℝ (EuclideanSpace ℝ ι) := Submodule.span ℝ (w '' (t : Set β))
  let P : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι := W.starProjection
  let Q : (↥s₀ → ℝ) →ₗ[ℝ] (↥t → ℝ) :=
    { toFun := fun f b ↦ ⟪w b.1, P (∑ a : ↥s₀, f a • v a.1)⟫_ℝ
      map_add' := fun f g ↦ by
        ext b
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, map_add, inner_add_right]
      map_smul' := fun r f ↦ by
        ext b
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, map_smul,
          real_inner_smul_right, RingHom.id_apply] }
  have hQ_inj : Function.Injective Q := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro f hf
    rw [LinearMap.mem_ker] at hf
    by_contra hf_ne
    let x : EuclideanSpace ℝ ι := ∑ a : ↥s₀, f a • v a.1
    have hPx_eq_zero : P x = 0 := by
      have hPx_mem : P x ∈ W := W.starProjection_apply_mem x
      rw [eq_sum_inner_smul_of_mem_span_orthonormal hw t hPx_mem]
      refine Finset.sum_eq_zero fun b hb ↦ ?_
      have hjb : ⟪w b, P x⟫_ℝ = 0 := congrFun hf ⟨b, hb⟩
      rw [hjb, zero_smul]
    have hv_sub : Orthonormal ℝ (fun a : ↥s₀ ↦ v a.1) :=
      hv.comp Subtype.val Subtype.val_injective
    have hx_norm_sq : ‖x‖ ^ 2 = ∑ a : ↥s₀, (f a) ^ 2 :=
      norm_sum_smul_orthonormal_sq hv_sub Finset.univ f
    have hx_pos : 0 < ‖x‖ ^ 2 := by
      obtain ⟨a₀, ha₀⟩ : ∃ a : ↥s₀, f a ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hf_ne (funext hall)
      rw [hx_norm_sq]
      exact lt_of_lt_of_le (sq_pos_of_ne_zero ha₀)
        (Finset.single_le_sum (fun a _ ↦ sq_nonneg (f a)) (Finset.mem_univ a₀))
    have hdiff_eq : x - P x = ∑ a : ↥s₀, f a • (v a.1 - P (v a.1)) := by
      simp_rw [smul_sub, Finset.sum_sub_distrib, ← map_smul, ← map_sum]
      rfl
    have htri : ‖x - P x‖ ≤ ∑ a : ↥s₀, |f a| * ‖v a.1 - P (v a.1)‖ := by
      rw [hdiff_eq]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ ↦ ?_)
      rw [norm_smul, Real.norm_eq_abs]
    have hcs :
        ‖x - P x‖ ^ 2 ≤ (s₀.card : ℝ) * C * ‖x‖ ^ 2 := by
      calc
        ‖x - P x‖ ^ 2
          ≤ (∑ a : ↥s₀, |f a| * ‖v a.1 - P (v a.1)‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) htri 2
        _ ≤ ((Finset.univ : Finset ↥s₀).card : ℝ) *
              ∑ a : ↥s₀, (|f a| * ‖v a.1 - P (v a.1)‖) ^ 2 :=
            sq_sum_le_card_mul_sum_sq Finset.univ _
        _ = (s₀.card : ℝ) * ∑ a : ↥s₀, (f a) ^ 2 * ‖v a.1 - P (v a.1)‖ ^ 2 := by
            rw [Finset.card_univ, Fintype.card_coe]
            congr 1
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [mul_pow, sq_abs]
        _ ≤ (s₀.card : ℝ) * ∑ a : ↥s₀, (f a) ^ 2 * C := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ ↦ ?_)
              (Nat.cast_nonneg _)
            exact mul_le_mul_of_nonneg_left (hproj a.1 (hs₀_sub a.2)) (sq_nonneg _)
        _ = (s₀.card : ℝ) * C * ‖x‖ ^ 2 := by
            rw [← Finset.sum_mul, ← hx_norm_sq]
            ring
    have hstrict : ‖x - P x‖ ^ 2 < ‖x‖ ^ 2 :=
      hcs.trans_lt (by simpa using mul_lt_mul_of_pos_right hs₀C_lt hx_pos)
    rw [hPx_eq_zero, sub_zero] at hstrict
    exact hstrict.false
  have hfin := LinearMap.finrank_le_finrank_of_injective hQ_inj
  simpa [Module.finrank_pi] using hfin

private lemma mem_span_eigenvectorBasis_le_of_eigenvector {κ : Type*} [Fintype κ] [DecidableEq κ]
    {B : Matrix κ κ ℝ} (hB : B.IsHermitian) {ν mu : ℝ} (hν : ν ≤ mu)
    {φ : EuclideanSpace ℝ κ} (hφ : toEuclideanLin B φ = ν • φ) :
    φ ∈ Submodule.span ℝ
      ((hB.eigenvectorBasis : κ → EuclideanSpace ℝ κ) ''
        ((Finset.univ.filter fun j : κ ↦ hB.eigenvalues j ≤ mu) : Set κ)) := by
  let b := hB.eigenvectorBasis
  let t : Finset κ := Finset.univ.filter fun j : κ ↦ hB.eigenvalues j ≤ mu
  have hφ_sum : φ = ∑ j ∈ t, ⟪b j, φ⟫_ℝ • b j := by
    conv_lhs => rw [(b.sum_repr' φ).symm]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : κ ↦ hB.eigenvalues j ≤ mu)]
    have hzero :
        ∑ j ∈ Finset.univ.filter (fun j : κ ↦ ¬ hB.eigenvalues j ≤ mu), ⟪b j, φ⟫_ℝ • b j = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hj_gt : mu < hB.eigenvalues j := not_le.mp (Finset.mem_filter.mp hj).2
      have hij_zero : ⟪b j, φ⟫_ℝ = 0 := by
        by_contra hne
        have hsym := (isSymmetric_toEuclideanLin_iff.mpr hB) (b j) φ
        rw [toEuclideanLin_eigenvectorBasis hB j, hφ, real_inner_smul_left,
          real_inner_smul_right] at hsym
        have heq : hB.eigenvalues j = ν := mul_right_cancel₀ hne hsym
        linarith
      rw [hij_zero, zero_smul]
    change (∑ j ∈ t, _) + (∑ j ∈ Finset.univ.filter (fun j : κ ↦ ¬ hB.eigenvalues j ≤ mu), _) = _
    rw [hzero, add_zero]
  rw [hφ_sum]
  refine Submodule.sum_mem _ fun j hj ↦ Submodule.smul_mem _ _ ?_
  exact Submodule.subset_span ⟨j, hj, rfl⟩

private lemma orthonormal_local_eigenfamily {ι L : Type*} [Fintype ι] {A : Matrix ι ι ℝ}
    (hSymm : A.IsSymm) {Ω : L → Set ι} (hΩ : Pairwise (Disjoint on Ω))
    [∀ ℓ : L, Fintype ↥(Ω ℓ)] [∀ ℓ : L, DecidableEq ↥(Ω ℓ)] :
    Orthonormal ℝ (fun p : Σ ℓ : L, ↥(Ω ℓ) ↦
      embedSubspace (Ω p.1)
        ((isHermitian_iff_isSymm.mpr
          (hSymm.submatrix (Subtype.val : ↥(Ω p.1) → ι))).eigenvectorBasis p.2)) := by
  classical
  rw [orthonormal_iff_ite]
  rintro ⟨ℓ₁, j₁⟩ ⟨ℓ₂, j₂⟩
  by_cases hℓ : ℓ₁ = ℓ₂
  · subst hℓ
    let hSub := isHermitian_iff_isSymm.mpr (hSymm.submatrix (Subtype.val : ↥(Ω ℓ₁) → ι))
    rw [inner_embedSubspace_self, orthonormal_iff_ite.mp hSub.eigenvectorBasis.orthonormal j₁ j₂]
    simp
  · rw [inner_embedSubspace_of_disjoint (hΩ hℓ)]
    simp [hℓ]

end OrthonormalRankHelpers

section EigenvalueCountingComparison

variable {ι L : Type*} [Fintype ι] [DecidableEq ι] [Fintype L]

/-- **Local-to-global eigenvalue count comparison**: if `A` is symmetric, `Ω` is a pairwise
disjoint family of vertex subsets, `(Nbar : ℝ) * C < 1` (`0 ≤ C`), and every local eigenvector `φ`
on any `Ω ℓ` with eigenvalue `μ ≤ mu - δ` satisfies
`‖φ - globalSpectralProj A (μ - δ) (μ + δ) φ‖ ^ 2 ≤ C * ‖φ‖ ^ 2`, then
`min Nbar (localEigenvalueCount hSymm Ω (mu - δ)) ≤ globalEigenvalueCount hSymm mu`. -/
theorem min_localEigenvalueCount_le_globalEigenvalueCount_of_bound
    {A : Matrix ι ι ℝ} (hSymm : A.IsSymm) {Ω : L → Set ι} (hΩ : Pairwise (Disjoint on Ω))
    {mu δ C : ℝ} (hC : 0 ≤ C) {Nbar : ℕ} (hNbar : (Nbar : ℝ) * C < 1)
    (hBound : ∀ (ℓ : L) (μ : ℝ), μ ≤ mu - δ → ∀ φ : EuclideanSpace ℝ ι,
      IsLocalEigenvector A (Ω ℓ) μ φ →
      ‖φ - globalSpectralProj A (μ - δ) (μ + δ) φ‖ ^ 2 ≤ C * ‖φ‖ ^ 2) :
    min Nbar (localEigenvalueCount hSymm Ω (mu - δ)) ≤ globalEigenvalueCount hSymm mu := by
  classical
  let hA : A.IsHermitian := isHermitian_iff_isSymm.mpr hSymm
  let hSub : ∀ ℓ : L, (A.submatrix (Subtype.val : ↥(Ω ℓ) → ι) Subtype.val).IsHermitian :=
    fun ℓ ↦ isHermitian_iff_isSymm.mpr (hSymm.submatrix Subtype.val)
  let vLoc : (Σ ℓ : L, ↥(Ω ℓ)) → EuclideanSpace ℝ ι :=
    fun p ↦ embedSubspace (Ω p.1) ((hSub p.1).eigenvectorBasis p.2)
  let wGlob : ι → EuclideanSpace ℝ ι := fun j ↦ hA.eigenvectorBasis j
  let s : Finset (Σ ℓ : L, ↥(Ω ℓ)) :=
    Finset.univ.sigma fun ℓ : L ↦
      Finset.univ.filter fun j : ↥(Ω ℓ) ↦ (hSub ℓ).eigenvalues j ≤ mu - δ
  let t : Finset ι := Finset.univ.filter fun j : ι ↦ hA.eigenvalues j ≤ mu
  have hvLoc : Orthonormal ℝ vLoc := orthonormal_local_eigenfamily hSymm hΩ
  have hs_card : s.card = localEigenvalueCount hSymm Ω (mu - δ) := by
    rw [Finset.card_sigma, localEigenvalueCount_def]
  have ht_card : t.card = globalEigenvalueCount hSymm mu := rfl
  rw [← hs_card, ← ht_card]
  refine min_card_le_card_of_orthonormal_norm_sub_sq_le hvLoc hA.eigenvectorBasis.orthonormal
    s t hC hNbar ?_
  rintro ⟨ℓ, j⟩ hmem
  have hj_le : (hSub ℓ).eigenvalues j ≤ mu - δ :=
    (Finset.mem_filter.mp (Finset.mem_sigma.mp hmem).2).2
  have hloc_eig : IsLocalEigenvector A (Ω ℓ) ((hSub ℓ).eigenvalues j) (vLoc ⟨ℓ, j⟩) :=
    isLocalEigenvector_embedSubspace_eigenvectorBasis (hSub ℓ) j
  have hsub_W :
      globalEigenspaceSubmodule A ((hSub ℓ).eigenvalues j - δ) ((hSub ℓ).eigenvalues j + δ) ≤
        Submodule.span ℝ (wGlob '' (t : Set ι)) := by
    rw [globalEigenspaceSubmodule_eq_sSup, sSup_le_iff]
    rintro _ ⟨ν, hνIoo, rfl⟩ φ hφ
    rw [Module.End.mem_eigenspace_iff] at hφ
    have hν_le : ν ≤ mu := by linarith [hνIoo.2]
    exact mem_span_eigenvectorBasis_le_of_eigenvector hA hν_le hφ
  have hproj_mem :
      globalSpectralProj A ((hSub ℓ).eigenvalues j - δ) ((hSub ℓ).eigenvalues j + δ)
        (vLoc ⟨ℓ, j⟩) ∈ Submodule.span ℝ (wGlob '' (t : Set ι)) :=
    hsub_W ((globalEigenspaceSubmodule A _ _).starProjection_apply_mem _)
  have hmin :=
    norm_sub_starProjection_sq_le (Submodule.span ℝ (wGlob '' (t : Set ι)))
      (vLoc ⟨ℓ, j⟩) _ hproj_mem
  have hv_norm : ‖vLoc ⟨ℓ, j⟩‖ = 1 := hvLoc.1 ⟨ℓ, j⟩
  calc
    ‖vLoc ⟨ℓ, j⟩ - (Submodule.span ℝ (wGlob '' (t : Set ι))).starProjection (vLoc ⟨ℓ, j⟩)‖ ^ 2
      ≤ ‖vLoc ⟨ℓ, j⟩ -
          globalSpectralProj A ((hSub ℓ).eigenvalues j - δ) ((hSub ℓ).eigenvalues j + δ)
            (vLoc ⟨ℓ, j⟩)‖ ^ 2 := hmin
    _ ≤ C * ‖vLoc ⟨ℓ, j⟩‖ ^ 2 := hBound ℓ ((hSub ℓ).eigenvalues j) hj_le (vLoc ⟨ℓ, j⟩) hloc_eig
    _ = C := by rw [hv_norm, one_pow, mul_one]

/-- **Global-to-local eigenvalue count comparison**: if `A` is symmetric, `Ω` is a pairwise
disjoint family of vertex subsets, `(Nbar : ℝ) * C < 1` (`0 ≤ C`), and every global eigenvector `ψ`
of `A` with eigenvalue `lam ≤ mu - δ` satisfies
`‖ψ - localSpectralProj A Ω (lam - δ) (lam + δ) ψ‖ ^ 2 ≤ C * ‖ψ‖ ^ 2`, then
`min Nbar (globalEigenvalueCount hSymm (mu - δ)) ≤ localEigenvalueCount hSymm Ω mu`. -/
theorem min_globalEigenvalueCount_le_localEigenvalueCount_of_bound
    {A : Matrix ι ι ℝ} (hSymm : A.IsSymm) {Ω : L → Set ι} (hΩ : Pairwise (Disjoint on Ω))
    {mu δ C : ℝ} (hC : 0 ≤ C) {Nbar : ℕ} (hNbar : (Nbar : ℝ) * C < 1)
    (hBound : ∀ (lam : ℝ), lam ≤ mu - δ → ∀ ψ : EuclideanSpace ℝ ι,
      toEuclideanLin A ψ = lam • ψ →
      ‖ψ - localSpectralProj A Ω (lam - δ) (lam + δ) ψ‖ ^ 2 ≤ C * ‖ψ‖ ^ 2) :
    min Nbar (globalEigenvalueCount hSymm (mu - δ)) ≤ localEigenvalueCount hSymm Ω mu := by
  classical
  let hA : A.IsHermitian := isHermitian_iff_isSymm.mpr hSymm
  let hSub : ∀ ℓ : L, (A.submatrix (Subtype.val : ↥(Ω ℓ) → ι) Subtype.val).IsHermitian :=
    fun ℓ ↦ isHermitian_iff_isSymm.mpr (hSymm.submatrix Subtype.val)
  let vGlob : ι → EuclideanSpace ℝ ι := fun j ↦ hA.eigenvectorBasis j
  let wLoc : (Σ ℓ : L, ↥(Ω ℓ)) → EuclideanSpace ℝ ι :=
    fun p ↦ embedSubspace (Ω p.1) ((hSub p.1).eigenvectorBasis p.2)
  let s : Finset ι := Finset.univ.filter fun j : ι ↦ hA.eigenvalues j ≤ mu - δ
  let t : Finset (Σ ℓ : L, ↥(Ω ℓ)) :=
    Finset.univ.sigma fun ℓ : L ↦
      Finset.univ.filter fun j : ↥(Ω ℓ) ↦ (hSub ℓ).eigenvalues j ≤ mu
  have hwLoc : Orthonormal ℝ wLoc := orthonormal_local_eigenfamily hSymm hΩ
  have hs_card : s.card = globalEigenvalueCount hSymm (mu - δ) := rfl
  have ht_card : t.card = localEigenvalueCount hSymm Ω mu := by
    rw [Finset.card_sigma, localEigenvalueCount_def]
  rw [← hs_card, ← ht_card]
  refine min_card_le_card_of_orthonormal_norm_sub_sq_le hA.eigenvectorBasis.orthonormal hwLoc
    s t hC hNbar ?_
  intro j hmem
  have hj_le : hA.eigenvalues j ≤ mu - δ := (Finset.mem_filter.mp hmem).2
  have hglob_eig : toEuclideanLin A (vGlob j) = hA.eigenvalues j • vGlob j :=
    toEuclideanLin_eigenvectorBasis hA j
  have hsub_W :
      localEigenspaceSubmodule A Ω (hA.eigenvalues j - δ) (hA.eigenvalues j + δ) ≤
        Submodule.span ℝ (wLoc '' (t : Set (Σ ℓ : L, ↥(Ω ℓ)))) := by
    rw [localEigenspaceSubmodule_eq_iSup_sSup]
    refine iSup_le fun ℓ ↦ sSup_le ?_
    rintro _ ⟨ν, hνIoo, rfl⟩ φ hφ
    rw [mem_localEigenspace_iff, isLocalEigenvector_iff] at hφ
    have hν_le : ν ≤ mu := by linarith [hνIoo.2]
    let φ₀ : EuclideanSpace ℝ ↥(Ω ℓ) := projSubspace (Ω ℓ) φ
    have hφ_eq : embedSubspace (Ω ℓ) φ₀ = φ :=
      (embedSubspace_projSubspace (Ω ℓ) φ).trans hφ.1
    have hφ₀_eig :
        toEuclideanLin (A.submatrix (Subtype.val : ↥(Ω ℓ) → ι) Subtype.val) φ₀ = ν • φ₀ := by
      have hinj : Function.Injective (embedSubspace (Ω ℓ)) := by
        rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
        intro u hu
        rw [LinearMap.mem_ker] at hu
        have hnorm : ‖u‖ = 0 := by rw [← norm_embedSubspace (Ω ℓ) u, hu, norm_zero]
        exact norm_eq_zero.mp hnorm
      refine hinj ?_
      rw [← toEuclideanLin_restrictMatrix_embedSubspace A (Ω ℓ) φ₀, hφ_eq, hφ.2, map_smul, hφ_eq]
    have hφ₀_mem := mem_span_eigenvectorBasis_le_of_eigenvector (hSub ℓ) hν_le hφ₀_eig
    rw [← hφ_eq]
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hφ₀_mem
    · rintro _ ⟨k, hk, rfl⟩
      have hk_mem : (⟨ℓ, k⟩ : Σ ℓ' : L, ↥(Ω ℓ')) ∈ t :=
        Finset.mem_sigma.mpr ⟨Finset.mem_univ ℓ, hk⟩
      exact Submodule.subset_span ⟨⟨ℓ, k⟩, hk_mem, rfl⟩
    · rw [map_zero]
      exact Submodule.zero_mem _
    · intro x y _ _ ihx ihy
      rw [map_add]
      exact Submodule.add_mem _ ihx ihy
    · intro c x _ ihx
      rw [map_smul]
      exact Submodule.smul_mem _ c ihx
  have hproj_mem :
      localSpectralProj A Ω (hA.eigenvalues j - δ) (hA.eigenvalues j + δ) (vGlob j) ∈
        Submodule.span ℝ (wLoc '' (t : Set (Σ ℓ : L, ↥(Ω ℓ)))) :=
    hsub_W ((localEigenspaceSubmodule A Ω _ _).starProjection_apply_mem _)
  have hmin :=
    norm_sub_starProjection_sq_le (Submodule.span ℝ (wLoc '' (t : Set (Σ ℓ : L, ↥(Ω ℓ)))))
      (vGlob j) _ hproj_mem
  have hv_norm : ‖vGlob j‖ = 1 := hA.eigenvectorBasis.orthonormal.1 j
  calc
    ‖vGlob j -
        (Submodule.span ℝ (wLoc '' (t : Set (Σ ℓ : L, ↥(Ω ℓ))))).starProjection (vGlob j)‖ ^ 2
      ≤ ‖vGlob j -
          localSpectralProj A Ω (hA.eigenvalues j - δ) (hA.eigenvalues j + δ) (vGlob j)‖ ^ 2 :=
        hmin
    _ ≤ C * ‖vGlob j‖ ^ 2 := hBound (hA.eigenvalues j) hj_le (vGlob j) hglob_eig
    _ = C := by rw [hv_norm, one_pow, mul_one]

end EigenvalueCountingComparison

end Papers.arxiv_2101_01672
