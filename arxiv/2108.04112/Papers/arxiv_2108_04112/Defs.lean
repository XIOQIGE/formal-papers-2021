module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Kryven, Rik Versendaal, "Giant
   component in the configuration model under geometric constraints", arXiv:2108.04112,
   https://arxiv.org/abs/2108.04112. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Combinatorics.ConfigurationModel.Basic
public import PaperLib.Probability.RandomWalk.TorusWalk
public import TauCeti.Combinatorics.Graph.Connectivity.Component

/-!
# Compartment Configuration Model on a Discrete Torus: Geometric Carriers and Induced Multigraph

This module formalizes the geometric vertex/half-edge carriers, allowed partial and maximal
matchings, and induced multigraph of Section 2 (``) of Ivan Kryven and
Rik Versendaal, *Giant component in the configuration model under geometric constraints*
(`arXiv:2108.04112`), under standard Lean axioms:

1. **Torus compartments, vertices, and allowed connections**: compartment indices
   `CompartmentIdx d k := Fin d → ZMod k`, compartmented vertices
   `CompartmentVertex d k m := CompartmentIdx d k × Fin m`, compartment fibers
   `compartmentFinset`, torus $\ell^1$-nearest-neighbor adjacency `AreAllowedCompartments`
   via `ProbabilityTheory.torusLeeDist`, and distinct allowed half-edge pairs `AreAllowedHalfEdges`
   on `SimpleGraph.HalfEdge deg`.
2. **Allowed partial matchings and induced multigraph**: involutive torus-local half-edge
   matchings `IsAllowedPartialMatching`, maximal allowed matchings `IsMaximalAllowedMatching`,
   the per-compartment residual bound `card_unmatched_compartment_le_one` (at most one unmatched
   half-edge per compartment at termination), the canonical multigraph `toCompartmentGraph` on
   `Graph (CompartmentVertex d k m) (Sym2 (SimpleGraph.HalfEdge deg))` supporting both self-loops
   and parallel edges, vertex incidence bounds, reachable component finsets `componentFinset`,
   and the largest component order `largestComponentSize`.

## Main declarations

- `Papers.arxiv_2108_04112.CompartmentIdx`, `Papers.arxiv_2108_04112.CompartmentVertex`,
  `Papers.arxiv_2108_04112.compartmentFinset`, `Papers.arxiv_2108_04112.AreAllowedCompartments`,
  `Papers.arxiv_2108_04112.AreAllowedHalfEdges`
- `Papers.arxiv_2108_04112.IsAllowedPartialMatching`,
  `Papers.arxiv_2108_04112.IsMaximalAllowedMatching`,
  `Papers.arxiv_2108_04112.card_unmatched_compartment_le_one`,
  `Papers.arxiv_2108_04112.toCompartmentGraph`, `Papers.arxiv_2108_04112.componentFinset`,
  `Papers.arxiv_2108_04112.largestComponentSize`

## Source correspondence

`Compartments_Higher_dimensions_ArXiv_15_12_2021.tex`
(`arXiv:2108.04112`, Section 2 ``, L279–303):
- Geometric torus compartments, allowed connections, residual unmatched stub bound, and multigraph
  components (L289–299): `CompartmentIdx`, `CompartmentVertex`, `AreAllowedCompartments`,
  `AreAllowedHalfEdges`, `IsAllowedPartialMatching`, `IsMaximalAllowedMatching`,
  `card_unmatched_compartment_le_one`, `toCompartmentGraph`, `componentFinset`,
  `largestComponentSize`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2108_04112

open Graph
open scoped Finset Sym2

/-! ### 1. Compartments, vertices, and torus-local half-edge compatibility -/

/-- Discrete $d$-torus compartment index $(\mathbb{Z}/k\mathbb{Z})^d$. -/
abbrev CompartmentIdx (d k : ℕ) : Type :=
  Fin d → ZMod k

/-- Vertex of the compartment configuration model: a pair `(i, s)` consisting of its torus
compartment `i : CompartmentIdx d k` and intra-compartment label `s : Fin m`. -/
abbrev CompartmentVertex (d k m : ℕ) : Type :=
  CompartmentIdx d k × Fin m

/-- The finite set $C_i$ of the $m$ vertices belonging to compartment `i`. -/
def compartmentFinset (d k m : ℕ) (i : CompartmentIdx d k) :
    Finset (CompartmentVertex d k m) :=
  (Finset.univ : Finset (Fin m)).map ⟨fun s ↦ (i, s), fun _ _ h ↦ (Prod.mk.injEq .. ▸ h).2⟩

theorem compartmentFinset_def (d k m : ℕ) (i : CompartmentIdx d k) :
    compartmentFinset d k m i =
      (Finset.univ : Finset (Fin m)).map
        ⟨fun s ↦ (i, s), fun _ _ h ↦ (Prod.mk.injEq .. ▸ h).2⟩ := by
  rfl

@[simp, grind =]
theorem mem_compartmentFinset {d k m : ℕ} {i : CompartmentIdx d k}
    {x : CompartmentVertex d k m} :
    x ∈ compartmentFinset d k m i ↔ x.1 = i := by
  rcases x with ⟨j, s⟩
  rw [compartmentFinset_def, Finset.mem_map]
  refine ⟨?_, fun h ↦ ⟨s, Finset.mem_univ s, Prod.ext h.symm rfl⟩⟩
  rintro ⟨a, -, ha⟩
  exact (Prod.mk.injEq .. ▸ ha).1.symm

theorem compartmentFinset_eq_filter {d k m : ℕ} [NeZero k] (i : CompartmentIdx d k) :
    compartmentFinset d k m i =
      Finset.univ.filter (fun x : CompartmentVertex d k m ↦ x.1 = i) := by
  ext x
  simp

@[simp, grind =]
theorem card_compartmentFinset (d k m : ℕ) (i : CompartmentIdx d k) :
    #(compartmentFinset d k m i) = m := by
  simp [compartmentFinset_def]

theorem card_compartmentIdx (d k : ℕ) [NeZero k] :
    Fintype.card (CompartmentIdx d k) = k ^ d := by
  simp [CompartmentIdx]

theorem card_compartmentVertex (d k m : ℕ) [NeZero k] :
    Fintype.card (CompartmentVertex d k m) = k ^ d * m := by
  simp [CompartmentVertex]

/-- Two torus compartments `i` and `j` are allowed to be connected when their $\ell^1$ Lee torus
distance satisfies `ProbabilityTheory.torusLeeDist i j ≤ 1`. -/
def AreAllowedCompartments {d k : ℕ} (i j : CompartmentIdx d k) : Prop :=
  ProbabilityTheory.torusLeeDist i j ≤ 1

theorem areAllowedCompartments_def {d k : ℕ} (i j : CompartmentIdx d k) :
    AreAllowedCompartments i j = (ProbabilityTheory.torusLeeDist i j ≤ 1) := by
  rfl

@[simp, grind =]
theorem areAllowedCompartments_iff {d k : ℕ} {i j : CompartmentIdx d k} :
    AreAllowedCompartments i j ↔ ProbabilityTheory.torusLeeDist i j ≤ 1 := by
  rfl

/-- Decidability of `AreAllowedCompartments`. -/
instance instDecidableAreAllowedCompartments {d k : ℕ} (i j : CompartmentIdx d k) :
    Decidable (AreAllowedCompartments i j) :=
  decidable_of_iff' (ProbabilityTheory.torusLeeDist i j ≤ 1) areAllowedCompartments_iff

theorem areAllowedCompartments_refl {d k : ℕ} (i : CompartmentIdx d k) :
    AreAllowedCompartments i i := by
  simp [areAllowedCompartments_iff, ProbabilityTheory.torusDist_self]

theorem AreAllowedCompartments.symm {d k : ℕ} {i j : CompartmentIdx d k}
    (h : AreAllowedCompartments i j) :
    AreAllowedCompartments j i := by
  rwa [areAllowedCompartments_iff, ProbabilityTheory.torusDist_comm]

theorem areAllowedCompartments_comm {d k : ℕ} (i j : CompartmentIdx d k) :
    AreAllowedCompartments i j ↔ AreAllowedCompartments j i :=
  ⟨AreAllowedCompartments.symm, AreAllowedCompartments.symm⟩

theorem mem_torusBall_one_iff_areAllowedCompartments {d k : ℕ} [NeZero k]
    {i j : CompartmentIdx d k} :
    j ∈ ProbabilityTheory.torusBall i 1 ↔ AreAllowedCompartments i j := by
  rw [ProbabilityTheory.mem_torusBall, areAllowedCompartments_iff]

/-- Two labelled half-edges `h₁, h₂ : SimpleGraph.HalfEdge deg` are allowed to be paired if they
are distinct and belong to torus compartments within $\ell^1$ distance `1`. -/
def AreAllowedHalfEdges {d k m : ℕ} {deg : CompartmentVertex d k m → ℕ}
    (h₁ h₂ : SimpleGraph.HalfEdge deg) : Prop :=
  h₁ ≠ h₂ ∧ AreAllowedCompartments h₁.1.1 h₂.1.1

theorem areAllowedHalfEdges_def {d k m : ℕ} {deg : CompartmentVertex d k m → ℕ}
    (h₁ h₂ : SimpleGraph.HalfEdge deg) :
    AreAllowedHalfEdges h₁ h₂ = (h₁ ≠ h₂ ∧ AreAllowedCompartments h₁.1.1 h₂.1.1) := by
  rfl

@[simp, grind =]
theorem areAllowedHalfEdges_iff {d k m : ℕ} {deg : CompartmentVertex d k m → ℕ}
    {h₁ h₂ : SimpleGraph.HalfEdge deg} :
    AreAllowedHalfEdges h₁ h₂ ↔ h₁ ≠ h₂ ∧ AreAllowedCompartments h₁.1.1 h₂.1.1 := by
  rfl

/-- Decidability of `AreAllowedHalfEdges`. -/
instance instDecidableAreAllowedHalfEdges {d k m : ℕ} {deg : CompartmentVertex d k m → ℕ}
    (h₁ h₂ : SimpleGraph.HalfEdge deg) :
    Decidable (AreAllowedHalfEdges h₁ h₂) :=
  decidable_of_iff' (h₁ ≠ h₂ ∧ AreAllowedCompartments h₁.1.1 h₂.1.1)
    areAllowedHalfEdges_iff

theorem not_areAllowedHalfEdges_self {d k m : ℕ} {deg : CompartmentVertex d k m → ℕ}
    (h : SimpleGraph.HalfEdge deg) :
    ¬ AreAllowedHalfEdges h h := by
  simp [areAllowedHalfEdges_iff]

theorem AreAllowedHalfEdges.symm {d k m : ℕ} {deg : CompartmentVertex d k m → ℕ}
    {h₁ h₂ : SimpleGraph.HalfEdge deg} (h : AreAllowedHalfEdges h₁ h₂) :
    AreAllowedHalfEdges h₂ h₁ := by
  rw [areAllowedHalfEdges_iff] at h ⊢
  exact ⟨h.1.symm, h.2.symm⟩

theorem areAllowedHalfEdges_comm {d k m : ℕ} {deg : CompartmentVertex d k m → ℕ}
    (h₁ h₂ : SimpleGraph.HalfEdge deg) :
    AreAllowedHalfEdges h₁ h₂ ↔ AreAllowedHalfEdges h₂ h₁ :=
  ⟨AreAllowedHalfEdges.symm, AreAllowedHalfEdges.symm⟩

/-! ### 2. Partial matchings, residual stubs, and induced multigraph -/

/-- A permutation `σ` of half-edges is an allowed partial matching if it is an involution (fixed
points represent unmatched half-edges) and every matched half-edge `σ h ≠ h` connects allowed
compartments. -/
def IsAllowedPartialMatching {d k m : ℕ} {deg : CompartmentVertex d k m → ℕ}
    (σ : Equiv.Perm (SimpleGraph.HalfEdge deg)) : Prop :=
  Function.Involutive σ ∧ ∀ h, σ h ≠ h → AreAllowedCompartments h.1.1 (σ h).1.1

theorem isAllowedPartialMatching_def {d k m : ℕ} {deg : CompartmentVertex d k m → ℕ}
    (σ : Equiv.Perm (SimpleGraph.HalfEdge deg)) :
    IsAllowedPartialMatching σ =
      (Function.Involutive σ ∧ ∀ h, σ h ≠ h → AreAllowedCompartments h.1.1 (σ h).1.1) := by
  rfl

@[simp, grind =]
theorem isAllowedPartialMatching_iff {d k m : ℕ} {deg : CompartmentVertex d k m → ℕ}
    {σ : Equiv.Perm (SimpleGraph.HalfEdge deg)} :
    IsAllowedPartialMatching σ ↔
      Function.Involutive σ ∧ ∀ h, σ h ≠ h → AreAllowedCompartments h.1.1 (σ h).1.1 := by
  rfl

/-- Decidability of `IsAllowedPartialMatching` on finite torus sizes `[NeZero k]`. -/
instance instDecidableIsAllowedPartialMatching {d k m : ℕ} [NeZero k]
    {deg : CompartmentVertex d k m → ℕ} (σ : Equiv.Perm (SimpleGraph.HalfEdge deg)) :
    Decidable (IsAllowedPartialMatching σ) :=
  decidable_of_iff'
    ((∀ h, σ (σ h) = h) ∧ ∀ h, σ h ≠ h → AreAllowedCompartments h.1.1 (σ h).1.1)
    isAllowedPartialMatching_iff

theorem isAllowedPartialMatching_one {d k m : ℕ} {deg : CompartmentVertex d k m → ℕ} :
    IsAllowedPartialMatching (1 : Equiv.Perm (SimpleGraph.HalfEdge deg)) := by
  rw [isAllowedPartialMatching_iff]
  exact ⟨fun _ ↦ rfl, fun _ hne ↦ (hne rfl).elim⟩

/-- An allowed partial matching `σ` is maximal if no two unmatched half-edges (`σ h₁ = h₁` and
`σ h₂ = h₂`) form an allowed pair. -/
def IsMaximalAllowedMatching {d k m : ℕ} {deg : CompartmentVertex d k m → ℕ}
    (σ : Equiv.Perm (SimpleGraph.HalfEdge deg)) : Prop :=
  IsAllowedPartialMatching σ ∧
    ∀ h₁ h₂, σ h₁ = h₁ → σ h₂ = h₂ → ¬ AreAllowedHalfEdges h₁ h₂

theorem isMaximalAllowedMatching_def {d k m : ℕ} {deg : CompartmentVertex d k m → ℕ}
    (σ : Equiv.Perm (SimpleGraph.HalfEdge deg)) :
    IsMaximalAllowedMatching σ =
      (IsAllowedPartialMatching σ ∧
        ∀ h₁ h₂, σ h₁ = h₁ → σ h₂ = h₂ → ¬ AreAllowedHalfEdges h₁ h₂) := by
  rfl

@[simp, grind =]
theorem isMaximalAllowedMatching_iff {d k m : ℕ} {deg : CompartmentVertex d k m → ℕ}
    {σ : Equiv.Perm (SimpleGraph.HalfEdge deg)} :
    IsMaximalAllowedMatching σ ↔
      IsAllowedPartialMatching σ ∧
        ∀ h₁ h₂, σ h₁ = h₁ → σ h₂ = h₂ → ¬ AreAllowedHalfEdges h₁ h₂ := by
  rfl

/-- Decidability of `IsMaximalAllowedMatching` on finite torus sizes `[NeZero k]`. -/
instance instDecidableIsMaximalAllowedMatching {d k m : ℕ} [NeZero k]
    {deg : CompartmentVertex d k m → ℕ} (σ : Equiv.Perm (SimpleGraph.HalfEdge deg)) :
    Decidable (IsMaximalAllowedMatching σ) :=
  let _ : Fintype (SimpleGraph.HalfEdge deg) := inferInstance
  let _ : DecidableEq (SimpleGraph.HalfEdge deg) := inferInstance
  decidable_of_iff'
    (IsAllowedPartialMatching σ ∧
      ∀ h₁ h₂, σ h₁ = h₁ → σ h₂ = h₂ → ¬ AreAllowedHalfEdges h₁ h₂)
    isMaximalAllowedMatching_iff

/-- In any maximal allowed matching, each compartment contains at most one unmatched half-edge,
since any two distinct unmatched half-edges in the same compartment have torus distance `0 ≤ 1`. -/
theorem card_unmatched_compartment_le_one {d k m : ℕ} [NeZero k]
    {deg : CompartmentVertex d k m → ℕ} {σ : Equiv.Perm (SimpleGraph.HalfEdge deg)}
    (hσ : IsMaximalAllowedMatching σ) (i : CompartmentIdx d k) :
    #(Finset.univ.filter (fun h : SimpleGraph.HalfEdge deg ↦ h.1.1 = i ∧ σ h = h)) ≤ 1 := by
  rw [isMaximalAllowedMatching_iff] at hσ
  refine Finset.card_le_one.mpr fun h₁ hh₁ h₂ hh₂ ↦ ?_
  rw [Finset.mem_filter] at hh₁ hh₂
  by_contra hne
  refine hσ.2 h₁ h₂ hh₁.2.2 hh₂.2.2 ?_
  rw [areAllowedHalfEdges_iff, hh₁.2.1, hh₂.2.1]
  exact ⟨hne, areAllowedCompartments_refl i⟩

/-- Across the entire torus, a maximal allowed matching leaves at most `k ^ d` unmatched
half-edges. -/
theorem card_unmatched_le_pow {d k m : ℕ} [NeZero k]
    {deg : CompartmentVertex d k m → ℕ} {σ : Equiv.Perm (SimpleGraph.HalfEdge deg)}
    (hσ : IsMaximalAllowedMatching σ) :
    #(Finset.univ.filter (fun h : SimpleGraph.HalfEdge deg ↦ σ h = h)) ≤ k ^ d := by
  have hpart :
      #(Finset.univ.filter (fun h : SimpleGraph.HalfEdge deg ↦ σ h = h)) =
        ∑ i : CompartmentIdx d k,
          #(Finset.univ.filter (fun h : SimpleGraph.HalfEdge deg ↦ h.1.1 = i ∧ σ h = h)) := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext h
      simp
    · intro i _ j _ hij
      refine Finset.disjoint_left.mpr fun h hi hj ↦ hij ?_
      rw [Finset.mem_filter] at hi hj
      exact hi.2.1.symm.trans hj.2.1
  rw [hpart]
  calc
    ∑ i : CompartmentIdx d k,
        #(Finset.univ.filter (fun h : SimpleGraph.HalfEdge deg ↦ h.1.1 = i ∧ σ h = h))
      ≤ ∑ _i : CompartmentIdx d k, 1 :=
        Finset.sum_le_sum fun i _ ↦ card_unmatched_compartment_le_one hσ i
    _ = k ^ d := by simp

/-- Canonical multigraph on `CompartmentVertex d k m` induced by a half-edge permutation `σ`,
whose edges are unordered 2-cycles `s(h₁, h₂)` of `σ` (`h₁ ≠ h₂`, `σ h₁ = h₂`, `σ h₂ = h₁`),
preserving self-loops and parallel edges. -/
def toCompartmentGraph {d k m : ℕ} {deg : CompartmentVertex d k m → ℕ}
    (σ : Equiv.Perm (SimpleGraph.HalfEdge deg)) :
    Graph (CompartmentVertex d k m) (Sym2 (SimpleGraph.HalfEdge deg)) where
  vertexSet := Set.univ
  IsLink e x y :=
    ∃ h₁ h₂ : SimpleGraph.HalfEdge deg,
      h₁ ≠ h₂ ∧ σ h₁ = h₂ ∧ σ h₂ = h₁ ∧ e = s(h₁, h₂) ∧
        ((h₁.1 = x ∧ h₂.1 = y) ∨ (h₁.1 = y ∧ h₂.1 = x))
  isLink_symm _ _ :=
    ⟨fun _ _ ⟨h₁, h₂, hne, h12, h21, he, hends⟩ ↦ ⟨h₁, h₂, hne, h12, h21, he, hends.symm⟩⟩
  eq_or_eq_of_isLink_of_isLink := by
    rintro e x y v w ⟨h₁, h₂, -, -, -, rfl, hx⟩ ⟨h₁', h₂', -, -, -, heq, hv⟩
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases hv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  left_mem_of_isLink _ _ _ _ := Set.mem_univ _

@[simp, grind =]
theorem vertexSet_toCompartmentGraph {d k m : ℕ} {deg : CompartmentVertex d k m → ℕ}
    (σ : Equiv.Perm (SimpleGraph.HalfEdge deg)) :
    V(toCompartmentGraph σ) = Set.univ := by
  rfl

theorem mem_vertexSet_toCompartmentGraph {d k m : ℕ} {deg : CompartmentVertex d k m → ℕ}
    (σ : Equiv.Perm (SimpleGraph.HalfEdge deg)) (x : CompartmentVertex d k m) :
    x ∈ V(toCompartmentGraph σ) := by
  rw [vertexSet_toCompartmentGraph]
  exact Set.mem_univ x

@[simp, grind =]
theorem toCompartmentGraph_isLink {d k m : ℕ} {deg : CompartmentVertex d k m → ℕ}
    (σ : Equiv.Perm (SimpleGraph.HalfEdge deg))
    (e : Sym2 (SimpleGraph.HalfEdge deg)) (x y : CompartmentVertex d k m) :
    (toCompartmentGraph σ).IsLink e x y ↔
      ∃ h₁ h₂ : SimpleGraph.HalfEdge deg,
        h₁ ≠ h₂ ∧ σ h₁ = h₂ ∧ σ h₂ = h₁ ∧ e = s(h₁, h₂) ∧
          ((h₁.1 = x ∧ h₂.1 = y) ∨ (h₁.1 = y ∧ h₂.1 = x)) := by
  rfl

theorem mem_edgeSet_toCompartmentGraph {d k m : ℕ} {deg : CompartmentVertex d k m → ℕ}
    (σ : Equiv.Perm (SimpleGraph.HalfEdge deg)) (e : Sym2 (SimpleGraph.HalfEdge deg)) :
    e ∈ E(toCompartmentGraph σ) ↔
      ∃ h₁ h₂ : SimpleGraph.HalfEdge deg,
        h₁ ≠ h₂ ∧ σ h₁ = h₂ ∧ σ h₂ = h₁ ∧ e = s(h₁, h₂) := by
  rw [(toCompartmentGraph σ).edge_mem_iff_exists_isLink]
  simp only [toCompartmentGraph_isLink]
  refine ⟨fun ⟨x, y, h₁, h₂, hne, h12, h21, he, _⟩ ↦ ⟨h₁, h₂, hne, h12, h21, he⟩, ?_⟩
  rintro ⟨h₁, h₂, hne, h12, h21, he⟩
  exact ⟨h₁.1, h₂.1, h₁, h₂, hne, h12, h21, he, Or.inl ⟨rfl, rfl⟩⟩

/-- Adjacency in `toCompartmentGraph σ` holds iff some non-fixed 2-cycle of `σ` connects a
half-edge at `x` to a half-edge at `y`. -/
theorem toCompartmentGraph_adj {d k m : ℕ} {deg : CompartmentVertex d k m → ℕ}
    (σ : Equiv.Perm (SimpleGraph.HalfEdge deg)) (x y : CompartmentVertex d k m) :
    (toCompartmentGraph σ).Adj x y ↔
      ∃ h₁ h₂ : SimpleGraph.HalfEdge deg,
        h₁ ≠ h₂ ∧ σ h₁ = h₂ ∧ σ h₂ = h₁ ∧ h₁.1 = x ∧ h₂.1 = y := by
  rw [Graph.Adj]
  simp only [toCompartmentGraph_isLink]
  refine ⟨?_, fun ⟨h₁, h₂, hne, h12, h21, hx, hy⟩ ↦
    ⟨s(h₁, h₂), h₁, h₂, hne, h12, h21, rfl, Or.inl ⟨hx, hy⟩⟩⟩
  rintro ⟨e, h₁, h₂, hne, h12, h21, -, ⟨hx, hy⟩ | ⟨hy, hx⟩⟩
  · exact ⟨h₁, h₂, hne, h12, h21, hx, hy⟩
  · exact ⟨h₂, h₁, hne.symm, h21, h12, hx, hy⟩

/-- When `σ` is involutive, adjacency in `toCompartmentGraph σ` holds iff some matched half-edge
`h` incident to `x` has `σ h` incident to `y`. -/
theorem toCompartmentGraph_adj_of_involutive {d k m : ℕ} {deg : CompartmentVertex d k m → ℕ}
    {σ : Equiv.Perm (SimpleGraph.HalfEdge deg)} (hσ : Function.Involutive σ)
    (x y : CompartmentVertex d k m) :
    (toCompartmentGraph σ).Adj x y ↔
      ∃ h : SimpleGraph.HalfEdge deg, σ h ≠ h ∧ h.1 = x ∧ (σ h).1 = y := by
  rw [toCompartmentGraph_adj]
  refine ⟨fun ⟨h₁, h₂, hne, h12, _, hx, hy⟩ ↦ ⟨h₁, h12 ▸ hne.symm, hx, h12 ▸ hy⟩, ?_⟩
  rintro ⟨h, hne, hx, hy⟩
  exact ⟨h, σ h, hne.symm, rfl, hσ h, hx, hy⟩

/-- Two distinct half-edges `h₁, h₂` on the same vertex `x` paired by `σ` produce a genuine
self-loop `s(h₁, h₂)` at `x` in `toCompartmentGraph σ`. -/
theorem isLoopAt_toCompartmentGraph_of_pair {d k m : ℕ} {deg : CompartmentVertex d k m → ℕ}
    {σ : Equiv.Perm (SimpleGraph.HalfEdge deg)} {h₁ h₂ : SimpleGraph.HalfEdge deg}
    {x : CompartmentVertex d k m} (hne : h₁ ≠ h₂) (h12 : σ h₁ = h₂) (h21 : σ h₂ = h₁)
    (hx₁ : h₁.1 = x) (hx₂ : h₂.1 = x) :
    (toCompartmentGraph σ).IsLoopAt s(h₁, h₂) x := by
  rw [← Graph.isLink_self_iff, toCompartmentGraph_isLink]
  exact ⟨h₁, h₂, hne, h12, h21, rfl, Or.inl ⟨hx₁, hx₂⟩⟩

/-- Distinct 2-cycles `(h₁, h₂)` and `(h₁', h₂')` between the same vertex pair `(x, y)` induce
distinct parallel edges `s(h₁, h₂) ≠ s(h₁', h₂')` in `toCompartmentGraph σ`. -/
theorem parallel_isLink_toCompartmentGraph_of_pairs {d k m : ℕ}
    {deg : CompartmentVertex d k m → ℕ} {σ : Equiv.Perm (SimpleGraph.HalfEdge deg)}
    {h₁ h₂ h₁' h₂' : SimpleGraph.HalfEdge deg} {x y : CompartmentVertex d k m}
    (hne : h₁ ≠ h₂) (h12 : σ h₁ = h₂) (h21 : σ h₂ = h₁) (hx : h₁.1 = x) (hy : h₂.1 = y)
    (hne' : h₁' ≠ h₂') (h12' : σ h₁' = h₂') (h21' : σ h₂' = h₁') (hx' : h₁'.1 = x)
    (hy' : h₂'.1 = y) (hdisj : h₁ ≠ h₁' ∧ h₁ ≠ h₂') :
    s(h₁, h₂) ≠ s(h₁', h₂') ∧
      (toCompartmentGraph σ).IsLink s(h₁, h₂) x y ∧
      (toCompartmentGraph σ).IsLink s(h₁', h₂') x y := by
  rw [toCompartmentGraph_isLink, toCompartmentGraph_isLink]
  refine ⟨fun heq ↦ ?_, ⟨h₁, h₂, hne, h12, h21, rfl, Or.inl ⟨hx, hy⟩⟩,
    ⟨h₁', h₂', hne', h12', h21', rfl, Or.inl ⟨hx', hy'⟩⟩⟩
  rcases Sym2.eq_iff.mp heq with ⟨rfl, -⟩ | ⟨rfl, -⟩
  · exact hdisj.1 rfl
  · exact hdisj.2 rfl

/-- Under an allowed partial matching `σ`, every edge of `toCompartmentGraph σ` links vertices in
allowed torus compartments. -/
theorem areAllowedCompartments_of_isLink {d k m : ℕ} {deg : CompartmentVertex d k m → ℕ}
    {σ : Equiv.Perm (SimpleGraph.HalfEdge deg)} (hσ : IsAllowedPartialMatching σ)
    {e : Sym2 (SimpleGraph.HalfEdge deg)} {x y : CompartmentVertex d k m}
    (he : (toCompartmentGraph σ).IsLink e x y) :
    AreAllowedCompartments x.1 y.1 := by
  rw [isAllowedPartialMatching_iff] at hσ
  rw [toCompartmentGraph_isLink] at he
  rcases he with ⟨h₁, h₂, hne, h12, -, -, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · have hallow := hσ.2 h₁ (h12 ▸ hne.symm)
    rwa [h12] at hallow
  · have hallow := hσ.2 h₁ (h12 ▸ hne.symm)
    rw [h12] at hallow
    exact hallow.symm

/-- Under an allowed partial matching `σ`, adjacent vertices in `toCompartmentGraph σ` lie in
allowed torus compartments. -/
theorem areAllowedCompartments_of_adj {d k m : ℕ} {deg : CompartmentVertex d k m → ℕ}
    {σ : Equiv.Perm (SimpleGraph.HalfEdge deg)} (hσ : IsAllowedPartialMatching σ)
    {x y : CompartmentVertex d k m} (hadj : (toCompartmentGraph σ).Adj x y) :
    AreAllowedCompartments x.1 y.1 := by
  obtain ⟨e, he⟩ := hadj
  exact areAllowedCompartments_of_isLink hσ he

/-- Every vertex `x` in `toCompartmentGraph σ` is incident to at most `deg x` edges. -/
theorem ncard_incidenceSet_toCompartmentGraph_le {d k m : ℕ}
    {deg : CompartmentVertex d k m → ℕ} (σ : Equiv.Perm (SimpleGraph.HalfEdge deg))
    (x : CompartmentVertex d k m) :
    ((toCompartmentGraph σ).incidenceSet x).ncard ≤ deg x := by
  let f : Fin (deg x) → Sym2 (SimpleGraph.HalfEdge deg) :=
    fun r ↦ s((⟨x, r⟩ : SimpleGraph.HalfEdge deg), σ ⟨x, r⟩)
  have hsub : (toCompartmentGraph σ).incidenceSet x ⊆ f '' Set.univ := by
    intro e he
    rw [Graph.mem_incidenceSet, Graph.Inc] at he
    rcases he with ⟨y, he_link⟩
    rw [toCompartmentGraph_isLink] at he_link
    rcases he_link with ⟨h₁, h₂, -, h12, h21, rfl, ⟨hx, -⟩ | ⟨-, hx⟩⟩
    · rcases h₁ with ⟨v, r⟩
      subst hx
      exact ⟨r, Set.mem_univ r, by simp [f, h12]⟩
    · rcases h₂ with ⟨v, r⟩
      subst hx
      exact ⟨r, Set.mem_univ r, by simp [f, h21, Sym2.eq_swap]⟩
  calc
    ((toCompartmentGraph σ).incidenceSet x).ncard
      ≤ (f '' Set.univ).ncard := Set.ncard_le_ncard hsub (Set.finite_univ.image f)
    _ ≤ (Set.univ : Set (Fin (deg x))).ncard := Set.ncard_image_le Set.finite_univ
    _ = deg x := by simp

/-- Finite set of vertices in the connected component of `x` in `toCompartmentGraph σ`. -/
noncomputable def componentFinset {d k m : ℕ} [NeZero k]
    {deg : CompartmentVertex d k m → ℕ} (σ : Equiv.Perm (SimpleGraph.HalfEdge deg))
    (x : CompartmentVertex d k m) : Finset (CompartmentVertex d k m) :=
  let _ : DecidablePred ((toCompartmentGraph σ).Reachable x) := Classical.decPred _
  Finset.univ.filter ((toCompartmentGraph σ).Reachable x)

theorem componentFinset_def {d k m : ℕ} [NeZero k]
    {deg : CompartmentVertex d k m → ℕ} (σ : Equiv.Perm (SimpleGraph.HalfEdge deg))
    (x : CompartmentVertex d k m) :
    componentFinset σ x =
      @Finset.filter _ ((toCompartmentGraph σ).Reachable x) (Classical.decPred _) Finset.univ := by
  rfl

@[simp, grind =]
theorem mem_componentFinset {d k m : ℕ} [NeZero k]
    {deg : CompartmentVertex d k m → ℕ} {σ : Equiv.Perm (SimpleGraph.HalfEdge deg)}
    {x y : CompartmentVertex d k m} :
    y ∈ componentFinset σ x ↔ (toCompartmentGraph σ).Reachable x y := by
  simp [componentFinset_def]

theorem mem_componentFinset_iff_mem_connectedComponentOf {d k m : ℕ} [NeZero k]
    {deg : CompartmentVertex d k m → ℕ} {σ : Equiv.Perm (SimpleGraph.HalfEdge deg)}
    {x y : CompartmentVertex d k m} :
    y ∈ componentFinset σ x ↔
      y ∈ V(((toCompartmentGraph σ).connectedComponentOf x
        (mem_vertexSet_toCompartmentGraph σ x)).1) := by
  rw [mem_componentFinset, Graph.mem_vertexSet_connectedComponentOf_iff]

theorem mem_componentFinset_iff_connectedComponentMk_eq {d k m : ℕ} [NeZero k]
    {deg : CompartmentVertex d k m → ℕ} {σ : Equiv.Perm (SimpleGraph.HalfEdge deg)}
    {x y : CompartmentVertex d k m} :
    y ∈ componentFinset σ x ↔
      (toCompartmentGraph σ).toSimpleGraph.connectedComponentMk
        ⟨x, mem_vertexSet_toCompartmentGraph σ x⟩ =
        (toCompartmentGraph σ).toSimpleGraph.connectedComponentMk
          ⟨y, mem_vertexSet_toCompartmentGraph σ y⟩ := by
  rw [mem_componentFinset]
  exact (Graph.toSimpleGraph_connectedComponentMk_eq_iff
    (z := ⟨x, mem_vertexSet_toCompartmentGraph σ x⟩)
    (w := ⟨y, mem_vertexSet_toCompartmentGraph σ y⟩)).symm

theorem self_mem_componentFinset {d k m : ℕ} [NeZero k]
    {deg : CompartmentVertex d k m → ℕ} (σ : Equiv.Perm (SimpleGraph.HalfEdge deg))
    (x : CompartmentVertex d k m) :
    x ∈ componentFinset σ x := by
  rw [mem_componentFinset_iff_mem_connectedComponentOf]
  exact Graph.mem_vertexSet_connectedComponentOf_self (mem_vertexSet_toCompartmentGraph σ x)

theorem componentFinset_nonempty {d k m : ℕ} [NeZero k]
    {deg : CompartmentVertex d k m → ℕ} (σ : Equiv.Perm (SimpleGraph.HalfEdge deg))
    (x : CompartmentVertex d k m) :
    (componentFinset σ x).Nonempty :=
  ⟨x, self_mem_componentFinset σ x⟩

theorem componentFinset_eq_of_mem {d k m : ℕ} [NeZero k]
    {deg : CompartmentVertex d k m → ℕ} {σ : Equiv.Perm (SimpleGraph.HalfEdge deg)}
    {x y : CompartmentVertex d k m} (hy : y ∈ componentFinset σ x) :
    componentFinset σ y = componentFinset σ x := by
  ext z
  rw [mem_componentFinset, mem_componentFinset]
  rw [mem_componentFinset] at hy
  exact ⟨fun hyz ↦ hy.trans hyz, fun hxz ↦ hy.symm.trans hxz⟩

theorem coe_componentFinset_eq_vertexSet_connectedComponentOf {d k m : ℕ} [NeZero k]
    {deg : CompartmentVertex d k m → ℕ} (σ : Equiv.Perm (SimpleGraph.HalfEdge deg))
    (x : CompartmentVertex d k m) :
    (componentFinset σ x : Set (CompartmentVertex d k m)) =
      V(((toCompartmentGraph σ).connectedComponentOf x
        (mem_vertexSet_toCompartmentGraph σ x)).1) := by
  ext y
  exact mem_componentFinset_iff_mem_connectedComponentOf

theorem card_componentFinset_eq_ncard_connectedComponentOf {d k m : ℕ} [NeZero k]
    {deg : CompartmentVertex d k m → ℕ} (σ : Equiv.Perm (SimpleGraph.HalfEdge deg))
    (x : CompartmentVertex d k m) :
    #(componentFinset σ x) =
      V(((toCompartmentGraph σ).connectedComponentOf x
        (mem_vertexSet_toCompartmentGraph σ x)).1).ncard := by
  rw [← Set.ncard_coe_finset, coe_componentFinset_eq_vertexSet_connectedComponentOf]

theorem card_componentFinset_le {d k m : ℕ} [NeZero k]
    {deg : CompartmentVertex d k m → ℕ} (σ : Equiv.Perm (SimpleGraph.HalfEdge deg))
    (x : CompartmentVertex d k m) :
    #(componentFinset σ x) ≤ k ^ d * m :=
  (Finset.card_le_univ _).trans_eq (card_compartmentVertex d k m)

/-- Order $L_1(G_n)$ of the largest connected component of `toCompartmentGraph σ`. -/
noncomputable def largestComponentSize {d k m : ℕ} [NeZero k]
    {deg : CompartmentVertex d k m → ℕ} (σ : Equiv.Perm (SimpleGraph.HalfEdge deg)) : ℕ :=
  Finset.univ.sup fun x ↦ #(componentFinset σ x)

theorem largestComponentSize_def {d k m : ℕ} [NeZero k]
    {deg : CompartmentVertex d k m → ℕ} (σ : Equiv.Perm (SimpleGraph.HalfEdge deg)) :
    largestComponentSize σ = Finset.univ.sup fun x ↦ #(componentFinset σ x) := by
  rfl

theorem card_componentFinset_le_largestComponentSize {d k m : ℕ} [NeZero k]
    {deg : CompartmentVertex d k m → ℕ} (σ : Equiv.Perm (SimpleGraph.HalfEdge deg))
    (x : CompartmentVertex d k m) :
    #(componentFinset σ x) ≤ largestComponentSize σ := by
  rw [largestComponentSize_def]
  exact Finset.le_sup (f := fun y ↦ #(componentFinset σ y)) (Finset.mem_univ x)

theorem largestComponentSize_le {d k m : ℕ} [NeZero k]
    {deg : CompartmentVertex d k m → ℕ} (σ : Equiv.Perm (SimpleGraph.HalfEdge deg)) :
    largestComponentSize σ ≤ k ^ d * m := by
  rw [largestComponentSize_def]
  exact Finset.sup_le fun x _ ↦ card_componentFinset_le σ x

/-- When `0 < m`, `largestComponentSize σ` equals the supremum of component vertex-set
cardinalities over `C : (toCompartmentGraph σ).ConnectedComponent`. -/
theorem largestComponentSize_eq_iSup_connectedComponent {d k m : ℕ} [NeZero k] (hm : 0 < m)
    {deg : CompartmentVertex d k m → ℕ} (σ : Equiv.Perm (SimpleGraph.HalfEdge deg)) :
    largestComponentSize σ =
      ⨆ C : (toCompartmentGraph σ).ConnectedComponent, V(C.1).ncard := by
  have hfin_V : Finite V(toCompartmentGraph σ) := by
    rw [vertexSet_toCompartmentGraph]
    infer_instance
  have hne : Nonempty (toCompartmentGraph σ).ConnectedComponent :=
    ⟨(toCompartmentGraph σ).connectedComponentOf (0, ⟨0, hm⟩)
      (mem_vertexSet_toCompartmentGraph σ _)⟩
  have hbdd :
      BddAbove (Set.range fun C : (toCompartmentGraph σ).ConnectedComponent ↦ V(C.1).ncard) :=
    (Set.finite_range _).bddAbove
  refine le_antisymm ?_ ?_
  · rw [largestComponentSize_def]
    refine Finset.sup_le fun x _ ↦ ?_
    rw [card_componentFinset_eq_ncard_connectedComponentOf]
    exact le_ciSup hbdd
      ((toCompartmentGraph σ).connectedComponentOf x (mem_vertexSet_toCompartmentGraph σ x))
  · refine ciSup_le fun C ↦ ?_
    obtain ⟨x, hx⟩ := C.property.nonempty
    rw [C.eq_connectedComponentOf hx, ← card_componentFinset_eq_ncard_connectedComponentOf]
    exact card_componentFinset_le_largestComponentSize σ x

end Papers.arxiv_2108_04112
