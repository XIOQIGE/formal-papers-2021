module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jorge L. Arocha, Jorge Fernández-Hidalgo,
   "Reconstructing triangulations of 3-manifolds from their intersection matrix",
   arXiv:2102.13230, https://arxiv.org/abs/2102.13230. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.AlgebraicTopology.SimplicialComplex.CombinatorialSphere
public import PaperLib.AlgebraicTopology.SimplicialComplex.HomologySphere
public import PaperLib.AlgebraicTopology.SimplicialComplex.LocallyInjective
public import Mathlib.AlgebraicTopology.SimplicialComplex.Basic
public import TauCeti.AlgebraicTopology.SimplicialComplex.CombinatorialManifold.PL

/-!
# Core Definitions for Reconstructing 3-Manifold Triangulations

Formalizes the foundational definitions of Arocha and Fernández-Hidalgo (`arXiv:2102.13230`):
simplices of dimension $i$, facets, simplicial isomorphisms, vertex neighborhoods, triangulations
of closed $3$-manifolds, intersection-preserving facet maps and their extensions, $n$-cyclic and
$n$-lineal shells, shell lifting, and the canonical $2$-dimensional and $3$-dimensional shell
models.

## Main declarations

- `Papers.arxiv_2102_13230.simplicesOfDim`, `Papers.arxiv_2102_13230.SimplexOfDim`,
  `Papers.arxiv_2102_13230.IsFacet`, `Papers.arxiv_2102_13230.SimplicialIso`:
  $i$-simplices ($\Delta_i$), maximal facets, and simplicial complex isomorphisms.
- `Papers.arxiv_2102_13230.vertexNeighborhood`,
  `Papers.arxiv_2102_13230.IsThreeManifoldTriangulation`,
  `IsThreeManifoldTriangulation.nonempty_homeomorph_vertexNeighborhood_sphere`,
  `Papers.arxiv_2102_13230.isThreeManifoldTriangulation_standardSuccSimplexBoundary_three`:
  vertex neighborhoods, closed $3$-manifold triangulations, Observation 1.4, PL
  realization bridge, and the minimal $5$-vertex $3$-sphere witness.
- `Papers.arxiv_2102_13230.IsIntersectionPreserving`,
  `Papers.arxiv_2102_13230.ExtendsToIso`, `Papers.arxiv_2102_13230.facetExtension`:
  intersection-preserving bijections between $3$-simplices, isomorphism extensions, and the
  canonical intersection extension $F(X)$.
- `Papers.arxiv_2102_13230.IsCyclicShellFacets`, `Papers.arxiv_2102_13230.IsCyclicShell`,
  `Papers.arxiv_2102_13230.IsLinealShellFacets`, `Papers.arxiv_2102_13230.IsLinealShell`,
  `Papers.arxiv_2102_13230.liftFacets`, `Papers.arxiv_2102_13230.SpansShell`:
  $n$-cyclic and $n$-lineal shells, lifting of $2$-shells to $3$-shells, and canonical model
  facet families ($2LW_k, 2CW_k, LE_4\text{--}LE_6, CE_5, CE_6, 3LW_k, 3CW_k, 3LE_4\text{--}3LE_6,
  3CE_5, 3CE_6, LS_5, LF_6\text{--}LF_8, CS_6, CF_8$).

## Source correspondence & errata

- `main.tex` (Section 1, Definitions 1.1–1.5, Observation 1.4).
- `extend.tex` (Section 2, Definition 2.1).
- `shells.tex` (Section 3, Definitions 3.1, 3.3, 3.4,
  Observation 3.2, Theorems 3.5–3.6 models).
- Source discrepancies: None for core definitions; see `README.md#formalization-notes` for Section 3
  cyclic-shell $k = 3$ book notes.
-/

public section

namespace Papers.arxiv_2102_13230

open Finset PreAbstractSimplicialComplex AbstractSimplicialComplex
  PaperLib.PreAbstractSimplicialComplex TauCeti
open scoped Manifold

/-! ### 1. Simplices, facets, and simplicial isomorphisms -/

section Simplices

variable {V V' : Type*}

/-- The set $\Delta_i$ of $i$-simplices of an abstract simplicial complex $K$, i.e., faces of
cardinality $i + 1$. -/
def simplicesOfDim (K : AbstractSimplicialComplex V) (i : ℕ) : Set (Finset V) :=
  {σ : Finset V | σ ∈ K ∧ σ.card = i + 1}

theorem simplicesOfDim_def (K : AbstractSimplicialComplex V) (i : ℕ) :
    simplicesOfDim K i = {σ : Finset V | σ ∈ K ∧ σ.card = i + 1} := by rfl

@[grind =]
theorem mem_simplicesOfDim_iff {K : AbstractSimplicialComplex V} {i : ℕ} {σ : Finset V} :
    σ ∈ simplicesOfDim K i ↔ σ ∈ K ∧ σ.card = i + 1 := by rfl

/-- The subtype of $i$-simplices of $K$. -/
abbrev SimplexOfDim (K : AbstractSimplicialComplex V) (i : ℕ) :=
  {σ : Finset V // σ ∈ K ∧ σ.card = i + 1}

/-- A simplex $\sigma \in K$ is a facet if it is maximal under inclusion among faces of $K$. -/
def IsFacet (K : AbstractSimplicialComplex V) (σ : Finset V) : Prop :=
  Maximal (· ∈ K) σ

theorem isFacet_def (K : AbstractSimplicialComplex V) (σ : Finset V) :
    IsFacet K σ ↔ Maximal (· ∈ K) σ := by rfl

@[grind =]
theorem isFacet_iff {K : AbstractSimplicialComplex V} {σ : Finset V} :
    IsFacet K σ ↔ σ ∈ K ∧ ∀ ⦃τ⦄, τ ∈ K → σ ⊆ τ → τ ⊆ σ := by rfl

/-- In a pure $n$-dimensional simplicial complex, facets are precisely the $n$-simplices. -/
theorem isFacet_iff_mem_simplicesOfDim {K : AbstractSimplicialComplex V} {n : ℕ}
    (hpure : K.toPreAbstractSimplicialComplex.IsPure n) {σ : Finset V} :
    IsFacet K σ ↔ σ ∈ simplicesOfDim K n := by
  rw [isFacet_iff, mem_simplicesOfDim_iff]
  refine ⟨fun ⟨hσ, hmax⟩ ↦ ⟨hσ, ?_⟩, fun ⟨hσ, hcard⟩ ↦ ⟨hσ, fun τ hτ hστ ↦ ?_⟩⟩
  · obtain ⟨τ, hτ, hστ, hcard⟩ := hpure.exists_coface hσ
    exact (le_antisymm hστ (hmax hτ hστ)) ▸ hcard
  · have hτcard := hpure.card_le hτ
    exact (Finset.eq_of_subset_of_card_le hστ (by omega)).symm.subset

/-- A simplicial isomorphism between abstract simplicial complexes is a bijection on vertices
preserving and reflecting faces (`PreAbstractSimplicialComplex.SimplicialEquiv`). -/
abbrev SimplicialIso (K : AbstractSimplicialComplex V) (K' : AbstractSimplicialComplex V') :=
  PreAbstractSimplicialComplex.SimplicialEquiv
    K.toPreAbstractSimplicialComplex K'.toPreAbstractSimplicialComplex

end Simplices

/-! ### 2. Vertex neighborhoods and closed 3-manifold triangulations -/

section ThreeManifold

/-- The neighborhood of a vertex $v \in V$ in a $3$-dimensional simplicial complex $K$, defined as
the $2$-dimensional simplicial precomplex spanned by
$\{X \setminus \{v\} \mid v \in X \in \Delta_3\}$. -/
def vertexNeighborhood {V : Type*} [DecidableEq V] (K : AbstractSimplicialComplex V) (v : V) :
    PreAbstractSimplicialComplex V where
  faces := {ρ : Finset V | ρ.Nonempty ∧ ∃ X ∈ simplicesOfDim K 3, v ∈ X ∧ ρ ⊆ X.erase v}
  isRelLowerSet_faces := fun {_} ⟨hne, X, hX, hvX, hsub⟩ ↦
    ⟨hne, fun {_} hωρ hωne ↦ ⟨hωne, X, hX, hvX, hωρ.trans hsub⟩⟩

theorem vertexNeighborhood_def {V : Type*} [DecidableEq V]
    (K : AbstractSimplicialComplex V) (v : V) :
    (vertexNeighborhood K v).faces =
      {ρ : Finset V | ρ.Nonempty ∧ ∃ X ∈ simplicesOfDim K 3, v ∈ X ∧ ρ ⊆ X.erase v} := by rfl

@[grind =]
theorem mem_vertexNeighborhood_iff {V : Type*} [DecidableEq V]
    {K : AbstractSimplicialComplex V} {v : V} {ρ : Finset V} :
    ρ ∈ vertexNeighborhood K v ↔
      ρ.Nonempty ∧ ∃ X ∈ simplicesOfDim K 3, v ∈ X ∧ ρ ⊆ X.erase v := by rfl

/-- In a pure $3$-dimensional complex, the vertex neighborhood of $v$ coincides with the simplicial
link `PreAbstractSimplicialComplex.link K.toPreAbstractSimplicialComplex {v}`. -/
theorem vertexNeighborhood_eq_link {V : Type*} [DecidableEq V]
    {K : AbstractSimplicialComplex V} (hpure : K.toPreAbstractSimplicialComplex.IsPure 3) (v : V) :
    vertexNeighborhood K v =
      PreAbstractSimplicialComplex.link K.toPreAbstractSimplicialComplex {v} := by
  refine SetLike.ext fun ρ ↦ ?_
  rw [mem_vertexNeighborhood_iff, PreAbstractSimplicialComplex.mem_link_nonempty,
    Finset.disjoint_singleton_right, Finset.union_singleton]
  refine ⟨fun ⟨hne, X, ⟨hXK, _⟩, hvX, hsub⟩ ↦ ⟨hne, fun hvρ ↦
      (Finset.notMem_erase v X) (hsub hvρ), ?_⟩, fun ⟨hne, hvρ, hins⟩ ↦ ?_⟩
  · exact (K.isRelLowerSet_faces hXK).2
      (Finset.insert_subset hvX (hsub.trans (Finset.erase_subset v X))) (Finset.insert_nonempty v ρ)
  · obtain ⟨X, hXK, hsubX, hcardX⟩ := hpure.exists_coface hins
    refine ⟨hne, X, ⟨hXK, hcardX⟩, hsubX (Finset.mem_insert_self v ρ), fun x hxρ ↦ ?_⟩
    exact Finset.mem_erase.mpr
      ⟨fun hxv ↦ hvρ (hxv ▸ hxρ), hsubX (Finset.mem_insert_of_mem hxρ)⟩

/-- A finite-type abstract simplicial complex $K$ is a triangulation of a closed $3$-manifold when
it is pure of dimension $3$ and the link of every vertex is a combinatorial $2$-sphere. -/
def IsThreeManifoldTriangulation {V : Type*} [DecidableEq V]
    (K : AbstractSimplicialComplex V) : Prop :=
  K.toPreAbstractSimplicialComplex.IsPure 3 ∧
    ∀ v : V,
      (PreAbstractSimplicialComplex.link
        K.toPreAbstractSimplicialComplex {v}).IsCombinatorialSphere 2

theorem isThreeManifoldTriangulation_def {V : Type*} [DecidableEq V]
    (K : AbstractSimplicialComplex V) :
    IsThreeManifoldTriangulation K ↔
      K.toPreAbstractSimplicialComplex.IsPure 3 ∧
        ∀ v : V,
          (PreAbstractSimplicialComplex.link K.toPreAbstractSimplicialComplex
            {v}).IsCombinatorialSphere 2 := by rfl

@[grind =]
theorem isThreeManifoldTriangulation_iff {V : Type*} [DecidableEq V]
    {K : AbstractSimplicialComplex V} :
    IsThreeManifoldTriangulation K ↔
      K.toPreAbstractSimplicialComplex.IsPure 3 ∧
        ∀ v : V,
          (PreAbstractSimplicialComplex.link K.toPreAbstractSimplicialComplex
            {v}).IsCombinatorialSphere 2 := by rfl

/-- Every triangulation of a closed $3$-manifold has a boundaryless $3$-dimensional PL manifold
chart atlas on its geometric realization. -/
theorem IsThreeManifoldTriangulation.exists_chartedSpace_hasGroupoid
    {V : Type*} [DecidableEq V] {K : AbstractSimplicialComplex V}
    (hK : IsThreeManifoldTriangulation K) :
    ∃ C : ChartedSpace (Fin 3 → ℝ) (Realization K),
      let _ := C
      HasGroupoid (Realization K) (PLGroupoid 𝓘(ℝ, Fin 3 → ℝ)) :=
  K.exists_chartedSpace_hasGroupoid_of_isCombinatorialSphere_link hK.2

/-- **Observation 1.4**: In a triangulation of a closed $3$-manifold, the
neighborhood of every vertex $v \in V$ spans a subspace of the geometric realization homeomorphic
to the $2$-sphere. -/
theorem IsThreeManifoldTriangulation.nonempty_homeomorph_vertexNeighborhood_sphere
    {V : Type*} [DecidableEq V] {K : AbstractSimplicialComplex V}
    (hK : IsThreeManifoldTriangulation K) (v : V) :
    Nonempty ({x : Realization K // x.1.support ∈ vertexNeighborhood K v} ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  rw [vertexNeighborhood_eq_link hK.1 v]
  exact (hK.2 v).nonempty_homeomorph_sphere PreAbstractSimplicialComplex.link_le

/-- The minimal $5$-vertex triangulation of $S^3$ (`standardSuccSimplexBoundary 3`) is a
closed $3$-manifold triangulation. -/
theorem isThreeManifoldTriangulation_standardSuccSimplexBoundary_three :
    IsThreeManifoldTriangulation (standardSuccSimplexBoundary 3) := by
  refine isThreeManifoldTriangulation_iff.mpr ⟨?_, fun v ↦ ?_⟩
  · rw [standardSuccSimplexBoundary_toPreAbstractSimplicialComplex]
    exact PreAbstractSimplicialComplex.isPure_simplexBoundary (by simp)
  · rw [standardSuccSimplexBoundary_toPreAbstractSimplicialComplex,
      PreAbstractSimplicialComplex.link_simplexBoundary (Finset.singleton_subset_iff.mpr
        (Finset.mem_univ v))]
    exact PreAbstractSimplicialComplex.isCombinatorialSphere_simplexBoundary
      (by simp [Finset.card_sdiff])

end ThreeManifold

/-! ### 3. Intersection-preserving maps and canonical extension -/

section IntersectionMap

variable {V V' : Type*}

/-- A map $f : \Delta_3 \to \Delta'_3$ between the $3$-simplices of two simplicial complexes is
intersection-preserving if it is bijective and preserves the cardinality of every pairwise
intersection $|X \cap Y| = |f(X) \cap f(Y)|$. -/
def IsIntersectionPreserving [DecidableEq V] [DecidableEq V']
    (K : AbstractSimplicialComplex V) (K' : AbstractSimplicialComplex V')
    (f : SimplexOfDim K 3 → SimplexOfDim K' 3) : Prop :=
  Function.Bijective f ∧
    ∀ X Y : SimplexOfDim K 3, (X.1 ∩ Y.1).card = ((f X).1 ∩ (f Y).1).card

theorem isIntersectionPreserving_def [DecidableEq V] [DecidableEq V']
    (K : AbstractSimplicialComplex V) (K' : AbstractSimplicialComplex V')
    (f : SimplexOfDim K 3 → SimplexOfDim K' 3) :
    IsIntersectionPreserving K K' f ↔
      Function.Bijective f ∧
        ∀ X Y : SimplexOfDim K 3, (X.1 ∩ Y.1).card = ((f X).1 ∩ (f Y).1).card := by rfl

@[grind =]
theorem isIntersectionPreserving_iff [DecidableEq V] [DecidableEq V']
    {K : AbstractSimplicialComplex V} {K' : AbstractSimplicialComplex V'}
    {f : SimplexOfDim K 3 → SimplexOfDim K' 3} :
    IsIntersectionPreserving K K' f ↔
      Function.Bijective f ∧
        ∀ X Y : SimplexOfDim K 3, (X.1 ∩ Y.1).card = ((f X).1 ∩ (f Y).1).card := by rfl

/-- A facet map $f : \Delta_3 \to \Delta'_3$ extends to a simplicial isomorphism if there exists a
simplicial isomorphism $\varphi : K \simeq K'$ with $\varphi(X) = f(X)$ for every $X \in \Delta_3$.
-/
def ExtendsToIso [DecidableEq V']
    {K : AbstractSimplicialComplex V} {K' : AbstractSimplicialComplex V'}
    (f : SimplexOfDim K 3 → SimplexOfDim K' 3) : Prop :=
  ∃ φ : SimplicialIso K K', ∀ X : SimplexOfDim K 3, X.1.image φ = (f X).1

theorem extendsToIso_def [DecidableEq V']
    {K : AbstractSimplicialComplex V} {K' : AbstractSimplicialComplex V'}
    (f : SimplexOfDim K 3 → SimplexOfDim K' 3) :
    ExtendsToIso f ↔
      ∃ φ : SimplicialIso K K', ∀ X : SimplexOfDim K 3, X.1.image φ = (f X).1 := by rfl

@[grind =]
theorem extendsToIso_iff [DecidableEq V']
    {K : AbstractSimplicialComplex V} {K' : AbstractSimplicialComplex V'}
    {f : SimplexOfDim K 3 → SimplexOfDim K' 3} :
    ExtendsToIso f ↔
      ∃ φ : SimplicialIso K K', ∀ X : SimplexOfDim K 3, X.1.image φ = (f X).1 := by rfl

/-- The canonical extension $F(X) = \bigcap_{Y \in \Delta_3 \mid X \subseteq Y} f(Y)$ of a map
$f : \Delta_3 \to \Delta'_3$ on finite vertex types. -/
noncomputable def facetExtension [Fintype V] [DecidableEq V] [Fintype V'] [DecidableEq V']
    {K : AbstractSimplicialComplex V} {K' : AbstractSimplicialComplex V'}
    (f : SimplexOfDim K 3 → SimplexOfDim K' 3) (X : Finset V) : Finset V' := by
  classical
  let _ : Fintype (SimplexOfDim K 3) := Subtype.fintype _
  exact (Finset.univ.filter fun Y : SimplexOfDim K 3 ↦ X ⊆ Y.1).inf fun Y ↦ (f Y).1

theorem facetExtension_def [Fintype V] [DecidableEq V] [Fintype V'] [DecidableEq V']
    {K : AbstractSimplicialComplex V} {K' : AbstractSimplicialComplex V'}
    (f : SimplexOfDim K 3 → SimplexOfDim K' 3) (X : Finset V) :
    facetExtension f X = by
      classical
      let _ : Fintype (SimplexOfDim K 3) := Subtype.fintype _
      exact (Finset.univ.filter fun Y : SimplexOfDim K 3 ↦ X ⊆ Y.1).inf fun Y ↦ (f Y).1 := by rfl

/-- Membership characterization for `facetExtension f X`: a vertex $w \in V'$ belongs to $F(X)$
iff $w \in f(Y)$ for every $3$-simplex $Y \in \Delta_3$ containing $X$. -/
@[grind =]
theorem mem_facetExtension_iff [Fintype V] [DecidableEq V] [Fintype V'] [DecidableEq V']
    {K : AbstractSimplicialComplex V} {K' : AbstractSimplicialComplex V'}
    {f : SimplexOfDim K 3 → SimplexOfDim K' 3} {X : Finset V} {w : V'} :
    w ∈ facetExtension f X ↔ ∀ Y : SimplexOfDim K 3, X ⊆ Y.1 → w ∈ (f Y).1 := by
  classical
  rw [facetExtension_def]
  convert Finset.mem_inf using 1
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

end IntersectionMap

/-! ### 4. Cyclic shells, lineal shells, lifting, and canonical shell models -/

section Shells

/-- A family of $k \ge 3$ distinct $(n+1)$-element subsets $H_0, \dots, H_{k-1}$ ($n \ge 2$) forms
an $n$-cyclic shell facet sequence if $|H_i \cap H_j| = n$ when $j = i + 1$ or $(i, j) = (0, k-1)$,
and $|H_i \cap H_j| = n - 1$ for all other $0 \le i < j < k$. -/
def IsCyclicShellFacets {V : Type*} [DecidableEq V] (n k : ℕ) (H : Fin k → Finset V) : Prop :=
  2 ≤ n ∧ 3 ≤ k ∧ Function.Injective H ∧ (∀ i : Fin k, (H i).card = n + 1) ∧
    ∀ i j : Fin k, i.1 < j.1 →
      (H i ∩ H j).card = if j.1 = i.1 + 1 ∨ (i.1 = 0 ∧ j.1 = k - 1) then n else n - 1

theorem isCyclicShellFacets_def {V : Type*} [DecidableEq V] (n k : ℕ) (H : Fin k → Finset V) :
    IsCyclicShellFacets n k H ↔
      2 ≤ n ∧ 3 ≤ k ∧ Function.Injective H ∧ (∀ i : Fin k, (H i).card = n + 1) ∧
        ∀ i j : Fin k, i.1 < j.1 →
          (H i ∩ H j).card = if j.1 = i.1 + 1 ∨ (i.1 = 0 ∧ j.1 = k - 1) then n else n - 1 := by
  rfl

@[grind =]
theorem isCyclicShellFacets_iff {V : Type*} [DecidableEq V] {n k : ℕ} {H : Fin k → Finset V} :
    IsCyclicShellFacets n k H ↔
      2 ≤ n ∧ 3 ≤ k ∧ Function.Injective H ∧ (∀ i : Fin k, (H i).card = n + 1) ∧
        ∀ i j : Fin k, i.1 < j.1 →
          (H i ∩ H j).card = if j.1 = i.1 + 1 ∨ (i.1 = 0 ∧ j.1 = k - 1) then n else n - 1 := by
  rfl

/-- An abstract simplicial complex $K$ is an $n$-cyclic shell spanned by $H : \mathrm{Fin}\,k \to
\mathrm{Finset}\,V$ if $H$ is an $n$-cyclic shell facet sequence and $K = \mathrm{ofFacetFinset}
(\mathrm{range}\, H)$. -/
def IsCyclicShell {V : Type*} [DecidableEq V] (n : ℕ) (K : AbstractSimplicialComplex V)
    (k : ℕ) (H : Fin k → Finset V) : Prop :=
  IsCyclicShellFacets n k H ∧
    K.toPreAbstractSimplicialComplex =
      PreAbstractSimplicialComplex.ofFacetFinset (Finset.univ.image H)

theorem isCyclicShell_def {V : Type*} [DecidableEq V] (n : ℕ) (K : AbstractSimplicialComplex V)
    (k : ℕ) (H : Fin k → Finset V) :
    IsCyclicShell n K k H ↔
      IsCyclicShellFacets n k H ∧
        K.toPreAbstractSimplicialComplex =
          PreAbstractSimplicialComplex.ofFacetFinset (Finset.univ.image H) := by rfl

@[grind =]
theorem isCyclicShell_iff {V : Type*} [DecidableEq V] {n : ℕ} {K : AbstractSimplicialComplex V}
    {k : ℕ} {H : Fin k → Finset V} :
    IsCyclicShell n K k H ↔
      IsCyclicShellFacets n k H ∧
        K.toPreAbstractSimplicialComplex =
          PreAbstractSimplicialComplex.ofFacetFinset (Finset.univ.image H) := by rfl

/-- A family of $k \ge 2$ distinct $(n+1)$-element subsets $H_0, \dots, H_{k-1}$ ($n \ge 2$) forms
an $n$-lineal shell facet sequence if $|H_i \cap H_j| = n$ when $j = i + 1$, and
$|H_i \cap H_j| = n - 1$ for all $0 \le i < j < k$ with $j \ne i + 1$. -/
def IsLinealShellFacets {V : Type*} [DecidableEq V] (n k : ℕ) (H : Fin k → Finset V) : Prop :=
  2 ≤ n ∧ 2 ≤ k ∧ Function.Injective H ∧ (∀ i : Fin k, (H i).card = n + 1) ∧
    ∀ i j : Fin k, i.1 < j.1 →
      (H i ∩ H j).card = if j.1 = i.1 + 1 then n else n - 1

theorem isLinealShellFacets_def {V : Type*} [DecidableEq V] (n k : ℕ) (H : Fin k → Finset V) :
    IsLinealShellFacets n k H ↔
      2 ≤ n ∧ 2 ≤ k ∧ Function.Injective H ∧ (∀ i : Fin k, (H i).card = n + 1) ∧
        ∀ i j : Fin k, i.1 < j.1 →
          (H i ∩ H j).card = if j.1 = i.1 + 1 then n else n - 1 := by rfl

@[grind =]
theorem isLinealShellFacets_iff {V : Type*} [DecidableEq V] {n k : ℕ} {H : Fin k → Finset V} :
    IsLinealShellFacets n k H ↔
      2 ≤ n ∧ 2 ≤ k ∧ Function.Injective H ∧ (∀ i : Fin k, (H i).card = n + 1) ∧
        ∀ i j : Fin k, i.1 < j.1 →
          (H i ∩ H j).card = if j.1 = i.1 + 1 then n else n - 1 := by rfl

/-- An abstract simplicial complex $K$ is an $n$-lineal shell spanned by $H : \mathrm{Fin}\,k \to
\mathrm{Finset}\,V$ if $H$ is an $n$-lineal shell facet sequence and $K = \mathrm{ofFacetFinset}
(\mathrm{range}\, H)$. -/
def IsLinealShell {V : Type*} [DecidableEq V] (n : ℕ) (K : AbstractSimplicialComplex V)
    (k : ℕ) (H : Fin k → Finset V) : Prop :=
  IsLinealShellFacets n k H ∧
    K.toPreAbstractSimplicialComplex =
      PreAbstractSimplicialComplex.ofFacetFinset (Finset.univ.image H)

theorem isLinealShell_def {V : Type*} [DecidableEq V] (n : ℕ) (K : AbstractSimplicialComplex V)
    (k : ℕ) (H : Fin k → Finset V) :
    IsLinealShell n K k H ↔
      IsLinealShellFacets n k H ∧
        K.toPreAbstractSimplicialComplex =
          PreAbstractSimplicialComplex.ofFacetFinset (Finset.univ.image H) := by rfl

@[grind =]
theorem isLinealShell_iff {V : Type*} [DecidableEq V] {n : ℕ} {K : AbstractSimplicialComplex V}
    {k : ℕ} {H : Fin k → Finset V} :
    IsLinealShell n K k H ↔
      IsLinealShellFacets n k H ∧
        K.toPreAbstractSimplicialComplex =
          PreAbstractSimplicialComplex.ofFacetFinset (Finset.univ.image H) := by rfl

/-- Lifting a $2$-dimensional facet family $H$ by coning with a fresh apex `none : Option V`. -/
@[expose] def liftFacets {V : Type*} [DecidableEq V] {k : ℕ} (H : Fin k → Finset V) :
    Fin k → Finset (Option V) :=
  fun i ↦ insert none ((H i).image Option.some)

theorem liftFacets_def {V : Type*} [DecidableEq V] {k : ℕ} (H : Fin k → Finset V) :
    liftFacets H = fun i ↦ insert none ((H i).image Option.some) := rfl

@[simp, grind =]
theorem liftFacets_apply {V : Type*} [DecidableEq V] {k : ℕ} (H : Fin k → Finset V) (i : Fin k) :
    liftFacets H i = insert none ((H i).image Option.some) := rfl

/-- A facet family $H : \mathrm{Fin}\,k \to \mathrm{Finset}\,V$ spans a shell isomorphic to a model
facet family $M : \mathrm{Fin}\,m \to \mathrm{Finset}\,W$ if there is a simplicial equivalence
between their active subcomplexes (restricting to vertices appearing in the facets). -/
def SpansShell {V W : Type*} [DecidableEq V] [DecidableEq W] {k m : ℕ}
    (H : Fin k → Finset V) (M : Fin m → Finset W) : Prop :=
  Nonempty (SimplicialEquiv
    (activeComplex (ofFacetFinset (Finset.univ.image H))).toPreAbstractSimplicialComplex
    (activeComplex (ofFacetFinset (Finset.univ.image M))).toPreAbstractSimplicialComplex)

theorem spansShell_def {V W : Type*} [DecidableEq V] [DecidableEq W] {k m : ℕ}
    (H : Fin k → Finset V) (M : Fin m → Finset W) :
    SpansShell H M ↔
      Nonempty (SimplicialEquiv
        (activeComplex (ofFacetFinset (Finset.univ.image H))).toPreAbstractSimplicialComplex
        (activeComplex (ofFacetFinset (Finset.univ.image M))).toPreAbstractSimplicialComplex) := by
  rfl

@[grind =]
theorem spansShell_iff {V W : Type*} [DecidableEq V] [DecidableEq W] {k m : ℕ}
    {H : Fin k → Finset V} {M : Fin m → Finset W} :
    SpansShell H M ↔
      Nonempty (SimplicialEquiv
        (activeComplex (ofFacetFinset (Finset.univ.image H))).toPreAbstractSimplicialComplex
        (activeComplex (ofFacetFinset (Finset.univ.image M))).toPreAbstractSimplicialComplex) := by
  rfl

/-! ### 5. Canonical 2-dimensional and 3-dimensional shell models -/

/-- Canonical $2$-lineal wheel $2LW_k$: facets $\{v_i, v_{i+1}, t\}$ on `Fin (k + 2)` where
$v_i = i$ ($0 \le i \le k$) and $t = k + 1$. -/
@[expose] def facets2LW (k : ℕ) : Fin k → Finset (Fin (k + 2)) :=
  fun i ↦ {⟨i.1, by omega⟩, ⟨i.1 + 1, by omega⟩, ⟨k + 1, by omega⟩}

theorem facets2LW_def (k : ℕ) :
    facets2LW k = fun i ↦ {⟨i.1, by omega⟩, ⟨i.1 + 1, by omega⟩, ⟨k + 1, by omega⟩} := rfl

@[simp]
theorem facets2LW_apply (k : ℕ) (i : Fin k) :
    facets2LW k i = {⟨i.1, by omega⟩, ⟨i.1 + 1, by omega⟩, ⟨k + 1, by omega⟩} := rfl

/-- Canonical $2$-cyclic wheel $2CW_k$: facets $\{v_i, v_{(i+1) \bmod k}, t\}$ on `Fin (k + 1)`
where $v_i = i$ ($0 \le i < k$) and $t = k$. -/
@[expose] def facets2CW (k : ℕ) : Fin k → Finset (Fin (k + 1)) :=
  fun i ↦
    if hk : 0 < k then
      {⟨i.1, by omega⟩, ⟨(i.1 + 1) % k, by have := Nat.mod_lt (i.1 + 1) hk; omega⟩, ⟨k, by omega⟩}
    else ∅

theorem facets2CW_def (k : ℕ) :
    facets2CW k = fun i ↦
      if hk : 0 < k then
        {⟨i.1, by omega⟩, ⟨(i.1 + 1) % k, by have := Nat.mod_lt (i.1 + 1) hk; omega⟩, ⟨k, by omega⟩}
      else ∅ := rfl

@[simp]
theorem facets2CW_apply {k : ℕ} (hk : 0 < k) (i : Fin k) :
    facets2CW k i =
      {⟨i.1, by omega⟩, ⟨(i.1 + 1) % k, by have := Nat.mod_lt (i.1 + 1) hk; omega⟩,
       ⟨k, by omega⟩} := by
  simp only [facets2CW, hk, ↓reduceDIte]

/-- Exceptional $2$-lineal shell $LE_4$ on $\{v=0, a=1, b=2, b'=3, a'=4\}$. -/
@[expose] def facetsLE4 : Fin 4 → Finset (Fin 5)
  | 0 => {0, 1, 2}
  | 1 => {1, 2, 3}
  | 2 => {4, 2, 3}
  | 3 => {0, 4, 3}

/-- Exceptional $2$-lineal shell $LE_5$ on $\{v=0, a=1, b=2, b'=3, a'=4, c=5\}$. -/
@[expose] def facetsLE5 : Fin 5 → Finset (Fin 6)
  | 0 => {0, 1, 2}
  | 1 => {1, 2, 3}
  | 2 => {4, 2, 3}
  | 3 => {0, 4, 3}
  | 4 => {3, 0, 5}

/-- Exceptional $2$-lineal shell $LE_6$ on $\{v=0, a=1, b=2, b'=3, a'=4, c=5, d=6\}$. -/
@[expose] def facetsLE6 : Fin 6 → Finset (Fin 7)
  | 0 => {0, 1, 2}
  | 1 => {1, 2, 3}
  | 2 => {4, 2, 3}
  | 3 => {0, 4, 3}
  | 4 => {3, 0, 5}
  | 5 => {0, 6, 2}

/-- Exceptional $2$-cyclic shell $CE_5$ on $\{v=0, a=1, b=2, b'=3, a'=4\}$. -/
@[expose] def facetsCE5 : Fin 5 → Finset (Fin 5)
  | 0 => {0, 1, 2}
  | 1 => {1, 2, 3}
  | 2 => {4, 2, 3}
  | 3 => {0, 4, 3}
  | 4 => {0, 1, 4}

/-- Exceptional $2$-cyclic shell $CE_6$ on $\{v=0, a=1, b=2, b'=3, a'=4, c=5\}$. -/
@[expose] def facetsCE6 : Fin 6 → Finset (Fin 6)
  | 0 => {0, 1, 2}
  | 1 => {1, 2, 3}
  | 2 => {4, 2, 3}
  | 3 => {0, 4, 3}
  | 4 => {3, 0, 5}
  | 5 => {0, 2, 5}

/-- Canonical $3$-lineal wheel $3LW_k$: facets $\{v_i, v_{i+1}, t, b\}$ on `Fin (k + 3)`. -/
@[expose] def facets3LW (k : ℕ) : Fin k → Finset (Fin (k + 3)) :=
  fun i ↦ {⟨i.1, by omega⟩, ⟨i.1 + 1, by omega⟩, ⟨k + 1, by omega⟩, ⟨k + 2, by omega⟩}

theorem facets3LW_def (k : ℕ) :
    facets3LW k = fun i ↦
      {⟨i.1, by omega⟩, ⟨i.1 + 1, by omega⟩, ⟨k + 1, by omega⟩, ⟨k + 2, by omega⟩} := rfl

@[simp]
theorem facets3LW_apply (k : ℕ) (i : Fin k) :
    facets3LW k i =
      {⟨i.1, by omega⟩, ⟨i.1 + 1, by omega⟩, ⟨k + 1, by omega⟩, ⟨k + 2, by omega⟩} := rfl

/-- Canonical $3$-cyclic wheel $3CW_k$: facets $\{v_i, v_{(i+1) \bmod k}, t, b\}$ on `Fin (k + 2)`.
-/
@[expose] def facets3CW (k : ℕ) : Fin k → Finset (Fin (k + 2)) :=
  fun i ↦
    if hk : 0 < k then
      {⟨i.1, by omega⟩, ⟨(i.1 + 1) % k, by have := Nat.mod_lt (i.1 + 1) hk; omega⟩,
       ⟨k, by omega⟩, ⟨k + 1, by omega⟩}
    else ∅

theorem facets3CW_def (k : ℕ) :
    facets3CW k = fun i ↦
      if hk : 0 < k then
        {⟨i.1, by omega⟩, ⟨(i.1 + 1) % k, by have := Nat.mod_lt (i.1 + 1) hk; omega⟩,
         ⟨k, by omega⟩, ⟨k + 1, by omega⟩}
      else ∅ := rfl

@[simp]
theorem facets3CW_apply {k : ℕ} (hk : 0 < k) (i : Fin k) :
    facets3CW k i =
      {⟨i.1, by omega⟩, ⟨(i.1 + 1) % k, by have := Nat.mod_lt (i.1 + 1) hk; omega⟩,
       ⟨k, by omega⟩, ⟨k + 1, by omega⟩} := by
  simp only [facets3CW, hk, ↓reduceDIte]

/-- Lifted $3$-lineal shell $3LE_4$. -/
@[expose] def facets3LE4 : Fin 4 → Finset (Option (Fin 5)) := liftFacets facetsLE4

/-- Lifted $3$-lineal shell $3LE_5$. -/
@[expose] def facets3LE5 : Fin 5 → Finset (Option (Fin 6)) := liftFacets facetsLE5

/-- Lifted $3$-lineal shell $3LE_6$. -/
@[expose] def facets3LE6 : Fin 6 → Finset (Option (Fin 7)) := liftFacets facetsLE6

/-- Lifted $3$-cyclic shell $3CE_5$. -/
@[expose] def facets3CE5 : Fin 5 → Finset (Option (Fin 5)) := liftFacets facetsCE5

/-- Lifted $3$-cyclic shell $3CE_6$. -/
@[expose] def facets3CE6 : Fin 6 → Finset (Option (Fin 6)) := liftFacets facetsCE6

/-- Non-lifted $3$-lineal shell $LS_5$ on $\{v_0=0, v_1=1, v_2=2, v_3=3, t=4, b=5\}$. -/
@[expose] def facetsLS5 : Fin 5 → Finset (Fin 6)
  | 0 => {0, 1, 3, 4}
  | 1 => {0, 1, 4, 5}
  | 2 => {1, 2, 4, 5}
  | 3 => {2, 3, 4, 5}
  | 4 => {0, 2, 3, 5}

/-- Non-lifted $3$-lineal shell $LF_6$ on $\{a_0=0, \dots, a_6=6\}$. -/
@[expose] def facetsLF6 : Fin 6 → Finset (Fin 7)
  | 0 => {0, 1, 2, 6}
  | 1 => {0, 1, 2, 4}
  | 2 => {2, 3, 4, 0}
  | 3 => {2, 3, 4, 6}
  | 4 => {4, 5, 6, 2}
  | 5 => {4, 5, 6, 0}

/-- Non-lifted $3$-lineal shell $LF_7$ on $\{a_0=0, \dots, a_7=7\}$. -/
@[expose] def facetsLF7 : Fin 7 → Finset (Fin 8)
  | 0 => {0, 1, 2, 6}
  | 1 => {0, 1, 2, 4}
  | 2 => {2, 3, 4, 0}
  | 3 => {2, 3, 4, 6}
  | 4 => {4, 5, 6, 2}
  | 5 => {4, 5, 6, 0}
  | 6 => {4, 6, 0, 7}

/-- Non-lifted $3$-lineal shell $LF_8$ on $\{a_0=0, \dots, a_7=7, a_{-1}=8\}$. -/
@[expose] def facetsLF8 : Fin 8 → Finset (Fin 9)
  | 0 => {2, 0, 6, 8}
  | 1 => {0, 1, 2, 6}
  | 2 => {0, 1, 2, 4}
  | 3 => {2, 3, 4, 0}
  | 4 => {2, 3, 4, 6}
  | 5 => {4, 5, 6, 2}
  | 6 => {4, 5, 6, 0}
  | 7 => {4, 6, 0, 7}

/-- Non-lifted $3$-cyclic shell $CS_6$ on $\{v_0=0, v_1=1, v_2=2, v_3=3, t=4, b=5\}$. -/
@[expose] def facetsCS6 : Fin 6 → Finset (Fin 6)
  | 0 => {0, 1, 3, 4}
  | 1 => {0, 1, 4, 5}
  | 2 => {1, 2, 4, 5}
  | 3 => {2, 3, 4, 5}
  | 4 => {0, 2, 3, 5}
  | 5 => {0, 3, 1, 2}

/-- Non-lifted $3$-cyclic shell $CF_8$ on $\{a_0=0, \dots, a_7=7\}$. -/
@[expose] def facetsCF8 : Fin 8 → Finset (Fin 8)
  | 0 => {0, 1, 2, 6}
  | 1 => {0, 1, 2, 4}
  | 2 => {2, 3, 4, 0}
  | 3 => {2, 3, 4, 6}
  | 4 => {4, 5, 6, 2}
  | 5 => {4, 5, 6, 0}
  | 6 => {4, 6, 0, 7}
  | 7 => {0, 6, 2, 7}

end Shells

end Papers.arxiv_2102_13230
