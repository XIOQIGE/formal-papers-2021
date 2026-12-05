module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Lanchier, Axel La Salle, "First and
   second moments of the size distribution of bond percolation clusters on regular graphs",
   arXiv:2111.01982, https://arxiv.org/abs/2111.01982. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_01982.BranchingComparison
public import Papers.arxiv_2111_01982.IsolatedVertices
public import Papers.arxiv_2111_01982.Model
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite

import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Tactic.FinCases

/-!
# First Three Platonic Solids: Concrete Regular Graph Examples

This module formalizes Section 5 of Nicolas Lanchier and Axel La Salle,
*"First and second moments of the size distribution of bond percolation clusters on regular
graphs"* (`arXiv:2111.01982`), constructing the first three Platonic solid graphs—the tetrahedron
$K_4$ ($D = 3, N = 4$), the cube $Q_3$ ($D = 3, N = 8$), and the octahedron $K_{2,2,2}$
($D = 4, N = 6$)—proving that each is a finite connected $D$-regular graph, and instantiating both
the branching-process and isolated-vertex moment bounds on each solid.

## Main declarations

- `Papers.arxiv_2111_01982.tetrahedronGraph`,
  `Papers.arxiv_2111_01982.tetrahedronGraph_isRegularOfDegree`,
  `Papers.arxiv_2111_01982.tetrahedronGraph_connected`: the $3$-regular connected tetrahedron
  graph on `Fin 4`.
- `Papers.arxiv_2111_01982.cubeGraph`,
  `Papers.arxiv_2111_01982.cubeGraph_isRegularOfDegree`,
  `Papers.arxiv_2111_01982.cubeGraph_connected`: the $3$-regular connected cube graph on
  `Fin 2 × Fin 2 × Fin 2`.
- `Papers.arxiv_2111_01982.octahedronGraph`,
  `Papers.arxiv_2111_01982.octahedronGraph_isRegularOfDegree`,
  `Papers.arxiv_2111_01982.octahedronGraph_connected`: the $4$-regular connected octahedron
  graph on `Fin 3 × Fin 2`.
- `Papers.arxiv_2111_01982.tetrahedron_branching_bounds`,
  `Papers.arxiv_2111_01982.tetrahedron_branching_bounds_critical`,
  `Papers.arxiv_2111_01982.tetrahedron_isolated_vertices_bounds`,
  `Papers.arxiv_2111_01982.cube_branching_bounds`,
  `Papers.arxiv_2111_01982.cube_branching_bounds_critical`,
  `Papers.arxiv_2111_01982.cube_isolated_vertices_bounds`,
  `Papers.arxiv_2111_01982.octahedron_branching_bounds`,
  `Papers.arxiv_2111_01982.octahedron_branching_bounds_critical`,
  `Papers.arxiv_2111_01982.octahedron_isolated_vertices_bounds`: explicit moment upper bounds for
  the tetrahedron, cube, and octahedron.

## Source correspondence

- `lanchier_lasalle.tex`, Section 5 (`\label{sec:examples}`,
  lines 339–343):
  - Tetrahedron ($D = 3, N = 4$), cube ($D = 3, N = 8$), and octahedron ($D = 4, N = 6$)
    constructions and Theorem 1 / Theorem 2 instantiations.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2111_01982

open MeasureTheory SimpleGraph

/-! ### 1. Graph constructions, regularity, and connectivity -/

section PlatonicGraphs

/-- The tetrahedron graph $K_4$ on $4$ vertices (`Fin 4`). -/
def tetrahedronGraph : SimpleGraph (Fin 4) := ⊤

/-- Definitional expansion of `tetrahedronGraph`. -/
theorem tetrahedronGraph_def : tetrahedronGraph = (⊤ : SimpleGraph (Fin 4)) := rfl

/-- Two vertices of `tetrahedronGraph` are adjacent iff they are distinct. -/
@[simp]
theorem tetrahedronGraph_adj (u v : Fin 4) : tetrahedronGraph.Adj u v ↔ u ≠ v := Iff.rfl

/-- Decidable adjacency relation on `tetrahedronGraph`. -/
instance instDecidableRelTetrahedronGraphAdj : DecidableRel tetrahedronGraph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u ≠ v))

/-- The tetrahedron graph $K_4$ is $3$-regular. -/
theorem tetrahedronGraph_isRegularOfDegree : tetrahedronGraph.IsRegularOfDegree 3 := by
  intro u
  have hnf : tetrahedronGraph.neighborFinset u = Finset.univ.erase u := by
    ext v
    simp [Finset.mem_erase, ne_comm]
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hnf,
    Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, Fintype.card_fin]

/-- The tetrahedron graph $K_4$ is connected. -/
theorem tetrahedronGraph_connected : tetrahedronGraph.Connected := by
  rw [tetrahedronGraph_def]
  exact SimpleGraph.connected_top

/-- The cube graph $Q_3$ on $8$ vertices (`Fin 2 × Fin 2 × Fin 2`), joining vertices that differ
in exactly one binary coordinate. -/
def cubeGraph : SimpleGraph (Fin 2 × Fin 2 × Fin 2) where
  Adj u v :=
    (u.1 ≠ v.1 ∧ u.2.1 = v.2.1 ∧ u.2.2 = v.2.2) ∨
      (u.1 = v.1 ∧ u.2.1 ≠ v.2.1 ∧ u.2.2 = v.2.2) ∨
      (u.1 = v.1 ∧ u.2.1 = v.2.1 ∧ u.2.2 ≠ v.2.2)
  symm := ⟨by
    rintro ⟨a₁, b₁, c₁⟩ ⟨a₂, b₂, c₂⟩ (⟨h1, rfl, rfl⟩ | ⟨rfl, h2, rfl⟩ | ⟨rfl, rfl, h3⟩)
    · exact Or.inl ⟨h1.symm, rfl, rfl⟩
    · exact Or.inr (Or.inl ⟨rfl, h2.symm, rfl⟩)
    · exact Or.inr (Or.inr ⟨rfl, rfl, h3.symm⟩)⟩
  loopless := ⟨by
    rintro ⟨a, b, c⟩ (⟨h, _⟩ | ⟨_, h, _⟩ | ⟨_, _, h⟩) <;> exact h rfl⟩

/-- Adjacency characterization for `cubeGraph`. -/
@[simp]
theorem cubeGraph_adj (u v : Fin 2 × Fin 2 × Fin 2) :
    cubeGraph.Adj u v ↔
      (u.1 ≠ v.1 ∧ u.2.1 = v.2.1 ∧ u.2.2 = v.2.2) ∨
        (u.1 = v.1 ∧ u.2.1 ≠ v.2.1 ∧ u.2.2 = v.2.2) ∨
        (u.1 = v.1 ∧ u.2.1 = v.2.1 ∧ u.2.2 ≠ v.2.2) := Iff.rfl

/-- Decidable adjacency relation on `cubeGraph`. -/
instance instDecidableRelCubeGraphAdj : DecidableRel cubeGraph.Adj := fun u v ↦
  inferInstanceAs (Decidable
    ((u.1 ≠ v.1 ∧ u.2.1 = v.2.1 ∧ u.2.2 = v.2.2) ∨
      (u.1 = v.1 ∧ u.2.1 ≠ v.2.1 ∧ u.2.2 = v.2.2) ∨
      (u.1 = v.1 ∧ u.2.1 = v.2.1 ∧ u.2.2 ≠ v.2.2)))

/-- The cube graph $Q_3$ is $3$-regular. -/
theorem cubeGraph_isRegularOfDegree : cubeGraph.IsRegularOfDegree 3 := by
  rintro ⟨a, b, c⟩
  let s : Finset (Fin 2 × Fin 2 × Fin 2) :=
    {(a + 1, b, c), (a, b + 1, c), (a, b, c + 1)}
  have hne1 : (a + 1, b, c) ∉ ({(a, b + 1, c), (a, b, c + 1)} :
      Finset (Fin 2 × Fin 2 × Fin 2)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or, not_and]
    refine ⟨fun ha _ _ ↦ by omega, fun ha _ _ ↦ by omega⟩
  have hne2 : (a, b + 1, c) ∉ ({(a, b, c + 1)} : Finset (Fin 2 × Fin 2 × Fin 2)) := by
    simp only [Finset.mem_singleton, Prod.mk.injEq, not_and]
    intro _ hb _
    omega
  have hcard : s.card = 3 := by
    dsimp [s]
    rw [Finset.card_insert_of_notMem hne1, Finset.card_insert_of_notMem hne2,
      Finset.card_singleton]
  have hnf : cubeGraph.neighborFinset (a, b, c) = s := by
    ext ⟨a', b', c'⟩
    simp only [SimpleGraph.mem_neighborFinset, cubeGraph_adj, s, Finset.mem_insert,
      Finset.mem_singleton, Prod.mk.injEq]
    omega
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hnf, hcard]

private def cubeAxisWalk1 (a₁ a₂ b c : Fin 2) :
    cubeGraph.Walk (a₁, b, c) (a₂, b, c) :=
  if h : a₁ = a₂ then h ▸ Walk.nil
  else Walk.cons (by simp [h]) Walk.nil

private def cubeAxisWalk2 (a b₁ b₂ c : Fin 2) :
    cubeGraph.Walk (a, b₁, c) (a, b₂, c) :=
  if h : b₁ = b₂ then h ▸ Walk.nil
  else Walk.cons (by simp [h]) Walk.nil

private def cubeAxisWalk3 (a b c₁ c₂ : Fin 2) :
    cubeGraph.Walk (a, b, c₁) (a, b, c₂) :=
  if h : c₁ = c₂ then h ▸ Walk.nil
  else Walk.cons (by simp [h]) Walk.nil

/-- The cube graph $Q_3$ is connected. -/
theorem cubeGraph_connected : cubeGraph.Connected := by
  refine SimpleGraph.Connected.mk ?_
  rintro ⟨a₁, b₁, c₁⟩ ⟨a₂, b₂, c₂⟩
  exact ⟨(cubeAxisWalk1 a₁ a₂ b₁ c₁).append
    ((cubeAxisWalk2 a₂ b₁ b₂ c₁).append (cubeAxisWalk3 a₂ b₂ c₁ c₂))⟩

/-- The octahedron graph $K_{2,2,2}$ on $6$ vertices (`Fin 3 × Fin 2`), joining vertices in
distinct antipodal pairs. -/
def octahedronGraph : SimpleGraph (Fin 3 × Fin 2) where
  Adj u v := u.1 ≠ v.1
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ h rfl⟩

/-- Adjacency characterization for `octahedronGraph`. -/
@[simp]
theorem octahedronGraph_adj (u v : Fin 3 × Fin 2) :
    octahedronGraph.Adj u v ↔ u.1 ≠ v.1 := Iff.rfl

/-- Decidable adjacency relation on `octahedronGraph`. -/
instance instDecidableRelOctahedronGraphAdj : DecidableRel octahedronGraph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u.1 ≠ v.1))

/-- The octahedron graph $K_{2,2,2}$ is $4$-regular. -/
theorem octahedronGraph_isRegularOfDegree : octahedronGraph.IsRegularOfDegree 4 := by
  rintro ⟨i, a⟩
  have hnf : octahedronGraph.neighborFinset (i, a) =
      Finset.univ.erase i ×ˢ (Finset.univ : Finset (Fin 2)) := by
    ext ⟨j, b⟩
    simp [Finset.mem_erase, ne_comm]
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hnf, Finset.card_product,
    Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Finset.card_univ,
    Fintype.card_fin, Fintype.card_fin]

private lemma fin3_ne_add_one (i : Fin 3) : i ≠ i + 1 := by
  fin_cases i <;> decide

/-- The octahedron graph $K_{2,2,2}$ is connected. -/
theorem octahedronGraph_connected : octahedronGraph.Connected := by
  refine SimpleGraph.Connected.mk ?_
  rintro ⟨i, a⟩ ⟨j, b⟩
  by_cases hij : i = j
  · subst hij
    have hik : octahedronGraph.Adj (i, a) (i + 1, 0) :=
      (octahedronGraph_adj (i, a) (i + 1, 0)).mpr (fin3_ne_add_one i)
    have hki : octahedronGraph.Adj (i + 1, 0) (i, b) :=
      (octahedronGraph_adj (i + 1, 0) (i, b)).mpr (fin3_ne_add_one i).symm
    exact ⟨Walk.cons hik (Walk.cons hki Walk.nil)⟩
  · exact ⟨Walk.cons ((octahedronGraph_adj (i, a) (j, b)).mpr hij) Walk.nil⟩

end PlatonicGraphs

/-! ### 2. Moment bounds on the first three Platonic solids -/

section PlatonicMomentBounds

/-- Branching-process first- and second-moment bounds on the tetrahedron $K_4$ ($D = 3, N = 4$)
for all $p \in [0, 1]$ with $2 p \ne 1$. -/
theorem tetrahedron_branching_bounds (p : unitInterval) (hν : (2 : ℝ) * p ≠ 1) :
    let _ : MeasurableSpace (Fin 4) := ⊤
    let _ : MeasurableSingletonClass (Fin 4) := ⟨fun _ ↦ trivial⟩
    let ν : ℝ := 2 * (p : ℝ)
    ∫ z, (clusterSize tetrahedronGraph z.2 z.1 : ℝ)
        ∂(percolationModelMeasure tetrahedronGraph p) ≤
        1 + 3 * (p : ℝ) * ((1 - ν ^ 3) / (1 - ν)) ∧
      ∫ z, (clusterSize tetrahedronGraph z.2 z.1 : ℝ) ^ 2
          ∂(percolationModelMeasure tetrahedronGraph p) ≤
        (1 + 3 * (p : ℝ) * ((1 - ν ^ 3) / (1 - ν))) ^ 2 +
          3 * (p : ℝ) * (1 - p) / (1 - ν) ^ 2 *
            ((1 - ν ^ 3) * (1 + ν ^ 4) / (1 - ν) - 6 * ν ^ 3) := by
  let _ : MeasurableSpace (Fin 4) := ⊤
  let _ : MeasurableSingletonClass (Fin 4) := ⟨fun _ ↦ trivial⟩
  have hν' : ((3 : ℝ) - 1) * p ≠ 1 := by
    rw [show ((3 : ℝ) - 1) * p = 2 * (p : ℝ) by ring]
    exact hν
  simpa [show ((3 : ℝ) - 1) * p = 2 * (p : ℝ) by ring,
    show (6 : ℝ) * (2 * (p : ℝ)) ^ 3 = 2 * (3 : ℝ) * (2 * (p : ℝ)) ^ 3 by ring] using
    branching_moment_bounds tetrahedronGraph 3 tetrahedronGraph_isRegularOfDegree p hν'

/-- Critical branching-process moment bounds on the tetrahedron $K_4$ ($D = 3, N = 4$) at
$p = 1 / 2$ ($\nu = 2 p = 1$). -/
theorem tetrahedron_branching_bounds_critical (p : unitInterval) (hp : (p : ℝ) = 1 / 2) :
    let _ : MeasurableSpace (Fin 4) := ⊤
    let _ : MeasurableSingletonClass (Fin 4) := ⟨fun _ ↦ trivial⟩
    ∫ z, (clusterSize tetrahedronGraph z.2 z.1 : ℝ)
        ∂(percolationModelMeasure tetrahedronGraph p) ≤ 11 / 2 ∧
      ∫ z, (clusterSize tetrahedronGraph z.2 z.1 : ℝ) ^ 2
          ∂(percolationModelMeasure tetrahedronGraph p) ≤ 163 / 4 := by
  let _ : MeasurableSpace (Fin 4) := ⊤
  let _ : MeasurableSingletonClass (Fin 4) := ⟨fun _ ↦ trivial⟩
  have hν : ((3 : ℝ) - 1) * p = 1 := by rw [hp]; norm_num
  obtain ⟨h1, h2⟩ := branching_moment_bounds_critical tetrahedronGraph 3
    tetrahedronGraph_isRegularOfDegree p hν
  simp only [Fintype.card_fin] at h1 h2
  rw [hp] at h1 h2
  refine ⟨?_, ?_⟩ <;> norm_num at h1 h2 ⊢ <;> linarith

/-- Isolated-vertex first- and second-moment bounds on the tetrahedron $K_4$ ($D = 3, N = 4$)
for all $p \in [0, 1]$ with $q = 1 - p$. -/
theorem tetrahedron_isolated_vertices_bounds (p : unitInterval) :
    let _ : MeasurableSpace (Fin 4) := ⊤
    let _ : MeasurableSingletonClass (Fin 4) := ⟨fun _ ↦ trivial⟩
    let q : ℝ := 1 - (p : ℝ)
    ∫ z, (clusterSize tetrahedronGraph z.2 z.1 : ℝ)
        ∂(percolationModelMeasure tetrahedronGraph p) ≤ 4 - 3 * q ^ 3 ∧
      ∫ z, (clusterSize tetrahedronGraph z.2 z.1 : ℝ) ^ 2
          ∂(percolationModelMeasure tetrahedronGraph p) ≤ 16 - 21 * q ^ 3 + 6 * q ^ 5 := by
  let _ : MeasurableSpace (Fin 4) := ⊤
  let _ : MeasurableSingletonClass (Fin 4) := ⟨fun _ ↦ trivial⟩
  obtain ⟨h1, h2⟩ := isolated_vertices_moment_bounds tetrahedronGraph 3
    tetrahedronGraph_isRegularOfDegree tetrahedronGraph_connected p
  simp only [Fintype.card_fin] at h1 h2
  refine ⟨?_, ?_⟩ <;> norm_num at h1 h2 ⊢ <;> linarith

/-- Branching-process first- and second-moment bounds on the cube $Q_3$ ($D = 3, N = 8$) for
all $p \in [0, 1]$ with $2 p \ne 1$. -/
theorem cube_branching_bounds (p : unitInterval) (hν : (2 : ℝ) * p ≠ 1) :
    let _ : MeasurableSpace (Fin 2 × Fin 2 × Fin 2) := ⊤
    let _ : MeasurableSingletonClass (Fin 2 × Fin 2 × Fin 2) := ⟨fun _ ↦ trivial⟩
    let ν : ℝ := 2 * (p : ℝ)
    ∫ z, (clusterSize cubeGraph z.2 z.1 : ℝ)
        ∂(percolationModelMeasure cubeGraph p) ≤
        1 + 3 * (p : ℝ) * ((1 - ν ^ 7) / (1 - ν)) ∧
      ∫ z, (clusterSize cubeGraph z.2 z.1 : ℝ) ^ 2
          ∂(percolationModelMeasure cubeGraph p) ≤
        (1 + 3 * (p : ℝ) * ((1 - ν ^ 7) / (1 - ν))) ^ 2 +
          3 * (p : ℝ) * (1 - p) / (1 - ν) ^ 2 *
            ((1 - ν ^ 7) * (1 + ν ^ 8) / (1 - ν) - 14 * ν ^ 7) := by
  let _ : MeasurableSpace (Fin 2 × Fin 2 × Fin 2) := ⊤
  let _ : MeasurableSingletonClass (Fin 2 × Fin 2 × Fin 2) := ⟨fun _ ↦ trivial⟩
  have hν' : ((3 : ℝ) - 1) * p ≠ 1 := by
    rw [show ((3 : ℝ) - 1) * p = 2 * (p : ℝ) by ring]
    exact hν
  have hcard : Fintype.card (Fin 2 × Fin 2 × Fin 2) = 8 := by simp
  have hbm := branching_moment_bounds cubeGraph 3 cubeGraph_isRegularOfDegree p hν'
  simp only [hcard] at hbm
  simpa [show ((3 : ℝ) - 1) * p = 2 * (p : ℝ) by ring,
    show (14 : ℝ) * (2 * (p : ℝ)) ^ 7 = 2 * (7 : ℝ) * (2 * (p : ℝ)) ^ 7 by ring] using hbm

/-- Critical branching-process moment bounds on the cube $Q_3$ ($D = 3, N = 8$) at
$p = 1 / 2$ ($\nu = 2 p = 1$). -/
theorem cube_branching_bounds_critical (p : unitInterval) (hp : (p : ℝ) = 1 / 2) :
    let _ : MeasurableSpace (Fin 2 × Fin 2 × Fin 2) := ⊤
    let _ : MeasurableSingletonClass (Fin 2 × Fin 2 × Fin 2) := ⟨fun _ ↦ trivial⟩
    ∫ z, (clusterSize cubeGraph z.2 z.1 : ℝ)
        ∂(percolationModelMeasure cubeGraph p) ≤ 23 / 2 ∧
      ∫ z, (clusterSize cubeGraph z.2 z.1 : ℝ) ^ 2
          ∂(percolationModelMeasure cubeGraph p) ≤ 949 / 4 := by
  let _ : MeasurableSpace (Fin 2 × Fin 2 × Fin 2) := ⊤
  let _ : MeasurableSingletonClass (Fin 2 × Fin 2 × Fin 2) := ⟨fun _ ↦ trivial⟩
  have hν : ((3 : ℝ) - 1) * p = 1 := by rw [hp]; norm_num
  have hcard : Fintype.card (Fin 2 × Fin 2 × Fin 2) = 8 := by simp
  obtain ⟨h1, h2⟩ := branching_moment_bounds_critical cubeGraph 3
    cubeGraph_isRegularOfDegree p hν
  simp only [hcard] at h1 h2
  rw [hp] at h1 h2
  refine ⟨?_, ?_⟩ <;> norm_num at h1 h2 ⊢ <;> linarith

/-- Isolated-vertex first- and second-moment bounds on the cube $Q_3$ ($D = 3, N = 8$) for
all $p \in [0, 1]$ with $q = 1 - p$. -/
theorem cube_isolated_vertices_bounds (p : unitInterval) :
    let _ : MeasurableSpace (Fin 2 × Fin 2 × Fin 2) := ⊤
    let _ : MeasurableSingletonClass (Fin 2 × Fin 2 × Fin 2) := ⟨fun _ ↦ trivial⟩
    let q : ℝ := 1 - (p : ℝ)
    ∫ z, (clusterSize cubeGraph z.2 z.1 : ℝ)
        ∂(percolationModelMeasure cubeGraph p) ≤ 8 - 7 * q ^ 3 ∧
      ∫ z, (clusterSize cubeGraph z.2 z.1 : ℝ) ^ 2
          ∂(percolationModelMeasure cubeGraph p) ≤ 64 - 105 * q ^ 3 + 42 * q ^ 5 := by
  let _ : MeasurableSpace (Fin 2 × Fin 2 × Fin 2) := ⊤
  let _ : MeasurableSingletonClass (Fin 2 × Fin 2 × Fin 2) := ⟨fun _ ↦ trivial⟩
  have hcard : Fintype.card (Fin 2 × Fin 2 × Fin 2) = 8 := by simp
  obtain ⟨h1, h2⟩ := isolated_vertices_moment_bounds cubeGraph 3
    cubeGraph_isRegularOfDegree cubeGraph_connected p
  simp only [hcard] at h1 h2
  refine ⟨?_, ?_⟩ <;> norm_num at h1 h2 ⊢ <;> linarith

/-- Branching-process first- and second-moment bounds on the octahedron $K_{2,2,2}$
($D = 4, N = 6$) for all $p \in [0, 1]$ with $3 p \ne 1$. -/
theorem octahedron_branching_bounds (p : unitInterval) (hν : (3 : ℝ) * p ≠ 1) :
    let _ : MeasurableSpace (Fin 3 × Fin 2) := ⊤
    let _ : MeasurableSingletonClass (Fin 3 × Fin 2) := ⟨fun _ ↦ trivial⟩
    let ν : ℝ := 3 * (p : ℝ)
    ∫ z, (clusterSize octahedronGraph z.2 z.1 : ℝ)
        ∂(percolationModelMeasure octahedronGraph p) ≤
        1 + 4 * (p : ℝ) * ((1 - ν ^ 5) / (1 - ν)) ∧
      ∫ z, (clusterSize octahedronGraph z.2 z.1 : ℝ) ^ 2
          ∂(percolationModelMeasure octahedronGraph p) ≤
        (1 + 4 * (p : ℝ) * ((1 - ν ^ 5) / (1 - ν))) ^ 2 +
          4 * (p : ℝ) * (1 - p) / (1 - ν) ^ 2 *
            ((1 - ν ^ 5) * (1 + ν ^ 6) / (1 - ν) - 10 * ν ^ 5) := by
  let _ : MeasurableSpace (Fin 3 × Fin 2) := ⊤
  let _ : MeasurableSingletonClass (Fin 3 × Fin 2) := ⟨fun _ ↦ trivial⟩
  have hν' : ((4 : ℝ) - 1) * p ≠ 1 := by
    rw [show ((4 : ℝ) - 1) * p = 3 * (p : ℝ) by ring]
    exact hν
  have hcard : Fintype.card (Fin 3 × Fin 2) = 6 := by simp
  have hbm := branching_moment_bounds octahedronGraph 4 octahedronGraph_isRegularOfDegree p hν'
  simp only [hcard] at hbm
  simpa [show ((4 : ℝ) - 1) * p = 3 * (p : ℝ) by ring,
    show (10 : ℝ) * (3 * (p : ℝ)) ^ 5 = 2 * (5 : ℝ) * (3 * (p : ℝ)) ^ 5 by ring] using hbm

/-- Critical branching-process moment bounds on the octahedron $K_{2,2,2}$ ($D = 4, N = 6$) at
$p = 1 / 3$ ($\nu = 3 p = 1$). -/
theorem octahedron_branching_bounds_critical (p : unitInterval) (hp : (p : ℝ) = 1 / 3) :
    let _ : MeasurableSpace (Fin 3 × Fin 2) := ⊤
    let _ : MeasurableSingletonClass (Fin 3 × Fin 2) := ⟨fun _ ↦ trivial⟩
    ∫ z, (clusterSize octahedronGraph z.2 z.1 : ℝ)
        ∂(percolationModelMeasure octahedronGraph p) ≤ 23 / 3 ∧
      ∫ z, (clusterSize octahedronGraph z.2 z.1 : ℝ) ^ 2
          ∂(percolationModelMeasure octahedronGraph p) ≤ 323 / 3 := by
  let _ : MeasurableSpace (Fin 3 × Fin 2) := ⊤
  let _ : MeasurableSingletonClass (Fin 3 × Fin 2) := ⟨fun _ ↦ trivial⟩
  have hν : ((4 : ℝ) - 1) * p = 1 := by rw [hp]; norm_num
  have hcard : Fintype.card (Fin 3 × Fin 2) = 6 := by simp
  obtain ⟨h1, h2⟩ := branching_moment_bounds_critical octahedronGraph 4
    octahedronGraph_isRegularOfDegree p hν
  simp only [hcard] at h1 h2
  rw [hp] at h1 h2
  refine ⟨?_, ?_⟩ <;> norm_num at h1 h2 ⊢ <;> linarith

/-- Isolated-vertex first- and second-moment bounds on the octahedron $K_{2,2,2}$
($D = 4, N = 6$) for all $p \in [0, 1]$ with $q = 1 - p$. -/
theorem octahedron_isolated_vertices_bounds (p : unitInterval) :
    let _ : MeasurableSpace (Fin 3 × Fin 2) := ⊤
    let _ : MeasurableSingletonClass (Fin 3 × Fin 2) := ⟨fun _ ↦ trivial⟩
    let q : ℝ := 1 - (p : ℝ)
    ∫ z, (clusterSize octahedronGraph z.2 z.1 : ℝ)
        ∂(percolationModelMeasure octahedronGraph p) ≤ 6 - 5 * q ^ 4 ∧
      ∫ z, (clusterSize octahedronGraph z.2 z.1 : ℝ) ^ 2
          ∂(percolationModelMeasure octahedronGraph p) ≤ 36 - 55 * q ^ 4 + 20 * q ^ 7 := by
  let _ : MeasurableSpace (Fin 3 × Fin 2) := ⊤
  let _ : MeasurableSingletonClass (Fin 3 × Fin 2) := ⟨fun _ ↦ trivial⟩
  have hcard : Fintype.card (Fin 3 × Fin 2) = 6 := by simp
  obtain ⟨h1, h2⟩ := isolated_vertices_moment_bounds octahedronGraph 4
    octahedronGraph_isRegularOfDegree octahedronGraph_connected p
  simp only [hcard] at h1 h2
  refine ⟨?_, ?_⟩ <;> norm_num at h1 h2 ⊢ <;> linarith

end PlatonicMomentBounds

end Papers.arxiv_2111_01982
