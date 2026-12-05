module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timoteo Carletti, Duccio Fanelli,
   "Dynamical systems on hypergraphs", arXiv:2104.01973 (v1), https://arxiv.org/abs/2104.01973.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Hypergraph.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Card

/-!
# Hypergraph Incidence, Adjacency, and Higher-Order Laplacians

This module formalizes the hypergraph matrix operators and limiting reductions from Sections 2.1,
2.2, and 3 of Timoteo Carletti and Duccio Fanelli, *Dynamical systems on hypergraphs*
(`arXiv:2104.01973v1`).

## Main declarations

- `Papers.arxiv_2104_01973.incidenceMatrix`: node-hyperedge incidence matrix $e_{i\alpha}$.
- `Papers.arxiv_2104_01973.hyperAdjMatrix`: hypergraph adjacency matrix
  $\mathbf{A} = \mathbf{e}\mathbf{e}^\top$.
- `Papers.arxiv_2104_01973.hyperEdgeMatrix`: hyperedge intersection matrix
  $\mathbf{C} = \mathbf{e}^\top\mathbf{e}$.
- `Papers.arxiv_2104_01973.withSingletonLoops`: augmentation of a hypergraph by trivial
  singleton hyperedges $\{v\}$.
- `Papers.arxiv_2104_01973.rawWeightedAdjMatrix`: raw weighted matrix
  $\mathbf{e}\Phi\mathbf{e}^\top$.
- `Papers.arxiv_2104_01973.weightedAdjMatrix`: size-biased weighted adjacency matrix
  $\mathbf{D}$ with diagonal $D_{ii} = \varphi(1)$.
- `Papers.arxiv_2104_01973.nodeWeightedDegree`: weighted node strength $d_i = \sum_j D_{ij}$.
- `Papers.arxiv_2104_01973.combHyperLaplacian`: combinatorial higher-order Laplacian
  $\mathbf{L}^H = \mathbf{D} - \mathbf{d}$.
- `Papers.arxiv_2104_01973.consensusHyperLaplacian`: normalized consensus higher-order
  Laplacian $\mathcal{L}_{ij} = D_{ij}/d_i - \delta_{ij}$.
- `Papers.arxiv_2104_01973.isolated_systems_reduction`: reduction to uncoupled replicas when
  all hyperedges have size $1$.
- `Papers.arxiv_2104_01973.pairwise_systems_reduction`: reduction to pairwise network coupling
  when all hyperedges have size $2$ and $\varphi \equiv 1$.
- `Papers.arxiv_2104_01973.combHyperLaplacian_twoUniform_eq_neg_lapMatrix`: identification of
  $-\mathbf{L}^H$ with the standard simple-graph Laplacian for $2$-uniform hypergraphs with
  $\varphi \equiv 1$.

## Source correspondence

- `CarlettiFanelli.tex:105-127` (``, `\eqref{eq:incid}`, `\eqref{eq:hyperadj}`,
  `\eqref{eq:hyperC}`): incidence, adjacency, and hyperedge intersection matrices.
- `CarlettiFanelli.tex:151-185` (``, `\eqref{eq:matrixD}`, ``,
  ``): weighted adjacency matrix $\mathbf{D}$ and isolated/pairwise limits.
- `CarlettiFanelli.tex:213-216` (`\eqref{eq:consLapHG}`): consensus higher-order Laplacian
  $\mathcal{L}$.
- `CarlettiFanelli.tex:367-388`, `445-446` (``, `\eqref{eq:Laphg}`): random-walk
  transition matrix, power-law weight specializations, combinatorial Laplacian $\mathbf{L}^H$,
  and graph Laplacian limit.

## Formalization Notes

- In `CarlettiFanelli.tex:160` (`\eqref{eq:matrixD}`) and `CarlettiFanelli.tex:179`
  (``), the matrix $\mathbf{e}\Phi\mathbf{e}^\top$ has diagonal entry
  $\sum_\alpha e_{i\alpha}\varphi(C_{\alpha\alpha})$ rather than $\varphi(1)$ or $\varphi(1)A_{ii}$
  whenever node $i$ belongs to non-singleton hyperedges; see `Errata.lean`.
-/

@[expose] public section

namespace Papers.arxiv_2104_01973

open Matrix BigOperators

section Incidence

variable {V : Type*} (H : Hypergraph V)

/-- Node-hyperedge incidence matrix $e_{i\alpha} \in \{0, 1\}$ (`\eqref{eq:incid}`), equal to $1$
when vertex $i \in V(H)$ belongs to hyperedge $\alpha \in E(H)$ and $0$ otherwise. -/
noncomputable def incidenceMatrix : Matrix H.vertexSet H.edgeSet ℝ :=
  fun i α ↦ by
    classical
    exact if (i : V) ∈ (α : Set V) then 1 else 0

@[simp]
lemma incidenceMatrix_apply (i : H.vertexSet) (α : H.edgeSet) :
    incidenceMatrix H i α = by
      classical
      exact if (i : V) ∈ (α : Set V) then 1 else 0 := rfl

lemma incidenceMatrix_apply_of_mem {i : H.vertexSet} {α : H.edgeSet}
    (h : (i : V) ∈ (α : Set V)) : incidenceMatrix H i α = 1 := by
  classical
  simp [incidenceMatrix_apply, h]

lemma incidenceMatrix_apply_of_notMem {i : H.vertexSet} {α : H.edgeSet}
    (h : (i : V) ∉ (α : Set V)) : incidenceMatrix H i α = 0 := by
  classical
  simp [incidenceMatrix_apply, h]

lemma incidenceMatrix_nonneg (i : H.vertexSet) (α : H.edgeSet) :
    0 ≤ incidenceMatrix H i α := by
  classical
  rw [incidenceMatrix_apply]
  split_ifs <;> norm_num

end Incidence

section AdjacencyAndEdge

variable {V : Type*} (H : Hypergraph V)

/-- Hypergraph adjacency matrix $\mathbf{A} = \mathbf{e}\mathbf{e}^\top$ (`\eqref{eq:hyperadj}`).
Entry $A_{ij}$ counts the hyperedges containing both $i$ and $j$. -/
noncomputable def hyperAdjMatrix [Fintype H.edgeSet] : Matrix H.vertexSet H.vertexSet ℝ :=
  incidenceMatrix H * (incidenceMatrix H)ᵀ

@[simp]
lemma hyperAdjMatrix_apply [Fintype H.edgeSet] (i j : H.vertexSet) :
    hyperAdjMatrix H i j = ∑ α : H.edgeSet, incidenceMatrix H i α * incidenceMatrix H j α := by
  simp [hyperAdjMatrix, Matrix.mul_apply]

theorem isSymm_hyperAdjMatrix [Fintype H.edgeSet] : (hyperAdjMatrix H).IsSymm := by
  ext i j
  simp [mul_comm]

theorem hyperAdjMatrix_apply_eq_card [Fintype H.edgeSet] (i j : H.vertexSet) :
    hyperAdjMatrix H i j =
      ({α : H.edgeSet | (i : V) ∈ (α : Set V) ∧ (j : V) ∈ (α : Set V)}.ncard : ℝ) := by
  classical
  rw [hyperAdjMatrix_apply, Set.ncard_eq_toFinset_card', Set.toFinset_ofPred, Finset.card_filter]
  push_cast
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  simp only [incidenceMatrix_apply]
  split_ifs <;> simp_all

/-- Hyperedge intersection matrix $\mathbf{C} = \mathbf{e}^\top\mathbf{e}$ (`\eqref{eq:hyperC}`).
Entry $C_{\alpha\beta}$ counts the vertices in $E_\alpha \cap E_\beta$, so $C_{\alpha\alpha}$ is
the cardinality of $E_\alpha$. -/
noncomputable def hyperEdgeMatrix [Fintype H.vertexSet] : Matrix H.edgeSet H.edgeSet ℝ :=
  (incidenceMatrix H)ᵀ * incidenceMatrix H

@[simp]
lemma hyperEdgeMatrix_apply [Fintype H.vertexSet] (α β : H.edgeSet) :
    hyperEdgeMatrix H α β = ∑ i : H.vertexSet, incidenceMatrix H i α * incidenceMatrix H i β := by
  simp [hyperEdgeMatrix, Matrix.mul_apply]

theorem isSymm_hyperEdgeMatrix [Fintype H.vertexSet] : (hyperEdgeMatrix H).IsSymm := by
  ext α β
  simp [mul_comm]

theorem hyperEdgeMatrix_apply_eq_card [Fintype H.vertexSet] (α β : H.edgeSet) :
    hyperEdgeMatrix H α β =
      ({i : H.vertexSet | (i : V) ∈ (α : Set V) ∧ (i : V) ∈ (β : Set V)}.ncard : ℝ) := by
  classical
  rw [hyperEdgeMatrix_apply, Set.ncard_eq_toFinset_card', Set.toFinset_ofPred, Finset.card_filter]
  push_cast
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [incidenceMatrix_apply]
  split_ifs <;> simp_all

theorem hyperEdgeMatrix_diag_eq_ncard [Fintype H.vertexSet] (α : H.edgeSet) :
    hyperEdgeMatrix H α α = ((α : Set V).ncard : ℝ) := by
  classical
  rw [hyperEdgeMatrix_apply_eq_card]
  congr 1
  have hsub : (α : Set V) ⊆ H.vertexSet := H.subset_vertexSet_of_mem_edgeSet α.property
  have hfin : (α : Set V).Finite := Set.Finite.subset H.vertexSet.toFinite hsub
  rw [Set.ncard_eq_toFinset_card _ (Set.toFinite _), Set.ncard_eq_toFinset_card (α : Set V) hfin]
  refine Finset.card_bij (fun (i : H.vertexSet) _ ↦ (i : V)) ?_ ?_ ?_
  · intro i hi
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hi
    exact hfin.mem_toFinset.mpr hi.1
  · intro i₁ _ i₂ _ h
    exact Subtype.ext h
  · intro x hx
    rw [hfin.mem_toFinset] at hx
    refine ⟨⟨x, hsub hx⟩, ?_, rfl⟩
    simp [hx]

end AdjacencyAndEdge

section SingletonLoops

variable {V : Type*} (H : Hypergraph V)

/-- Augmentation of a hypergraph `H` by all trivial singleton hyperedges $\{v\}$ for $v \in V(H)$,
corresponding to the convention in Section 2.1 (`CarlettiFanelli.tex:122`). -/
def withSingletonLoops : Hypergraph V where
  vertexSet := H.vertexSet
  edgeSet := H.edgeSet ∪ Set.range (fun v : H.vertexSet ↦ ({(v : V)} : Set V))
  subset_vertexSet_of_mem_edgeSet' := by
    rintro e (he | ⟨v, rfl⟩)
    · exact H.subset_vertexSet_of_mem_edgeSet he
    · exact Set.singleton_subset_iff.mpr v.property

@[simp]
lemma withSingletonLoops_vertexSet : (withSingletonLoops H).vertexSet = H.vertexSet := rfl

@[simp]
lemma mem_withSingletonLoops_edgeSet_iff {e : Set V} :
    e ∈ (withSingletonLoops H).edgeSet ↔
      e ∈ H.edgeSet ∨ ∃ v : H.vertexSet, ({(v : V)} : Set V) = e :=
  Iff.rfl

theorem one_le_hyperAdjMatrix_withSingletonLoops_diag
    [Fintype (withSingletonLoops H).edgeSet] (i : (withSingletonLoops H).vertexSet) :
    1 ≤ hyperAdjMatrix (withSingletonLoops H) i i := by
  classical
  rw [hyperAdjMatrix_apply_eq_card]
  norm_cast
  let e₀ : (withSingletonLoops H).edgeSet := ⟨{(i : V)}, Or.inr ⟨i, rfl⟩⟩
  refine (Set.ncard_pos (Set.toFinite _)).mpr ⟨e₀, ?_⟩
  simp [e₀]

end SingletonLoops

section WeightedOperators

variable {V : Type*} (H : Hypergraph V)

/-- Raw weighted hypergraph matrix $\mathbf{e}\Phi\mathbf{e}^\top$ where $\Phi_{\alpha\alpha} =
\varphi(|E_\alpha|)$ (`CarlettiFanelli.tex:156`). -/
noncomputable def rawWeightedAdjMatrix [Fintype H.edgeSet] (φ : ℕ → ℝ) :
    Matrix H.vertexSet H.vertexSet ℝ :=
  fun i j ↦
    ∑ α : H.edgeSet, incidenceMatrix H i α * φ (α : Set V).ncard * incidenceMatrix H j α

@[simp]
lemma rawWeightedAdjMatrix_apply [Fintype H.edgeSet] (φ : ℕ → ℝ) (i j : H.vertexSet) :
    rawWeightedAdjMatrix H φ i j =
      ∑ α : H.edgeSet,
        incidenceMatrix H i α * φ (α : Set V).ncard * incidenceMatrix H j α := rfl

/-- Size-biased weighted adjacency matrix $\mathbf{D}$ (`\eqref{eq:matrixD}`): for $i \neq j$,
$D_{ij} = \sum_\alpha e_{i\alpha}\varphi(|E_\alpha|)e_{j\alpha}$, while $D_{ii} = \varphi(1)$. -/
noncomputable def weightedAdjMatrix [Fintype H.edgeSet] (φ : ℕ → ℝ) :
    Matrix H.vertexSet H.vertexSet ℝ :=
  fun i j ↦ by
    classical
    exact if i = j then φ 1 else rawWeightedAdjMatrix H φ i j

@[simp]
lemma weightedAdjMatrix_apply_diag [Fintype H.edgeSet] (φ : ℕ → ℝ) (i : H.vertexSet) :
    weightedAdjMatrix H φ i i = φ 1 := by
  classical
  simp [weightedAdjMatrix]

@[simp]
lemma weightedAdjMatrix_apply_of_ne [Fintype H.edgeSet] (φ : ℕ → ℝ) {i j : H.vertexSet}
    (hij : i ≠ j) :
    weightedAdjMatrix H φ i j = rawWeightedAdjMatrix H φ i j := by
  classical
  simp [weightedAdjMatrix, hij]

theorem isSymm_weightedAdjMatrix [Fintype H.edgeSet] (φ : ℕ → ℝ) :
    (weightedAdjMatrix H φ).IsSymm := by
  ext i j
  by_cases hij : i = j
  · subst hij; rfl
  · simp only [Matrix.transpose_apply, weightedAdjMatrix_apply_of_ne H φ hij,
      weightedAdjMatrix_apply_of_ne H φ (Ne.symm hij), rawWeightedAdjMatrix_apply]
    refine Finset.sum_congr rfl fun α _ ↦ by ring

theorem weightedAdjMatrix_nonneg [Fintype H.edgeSet] (φ : ℕ → ℝ) (h1 : 0 ≤ φ 1)
    (hφ : ∀ α : H.edgeSet, 0 ≤ φ (α : Set V).ncard) (i j : H.vertexSet) :
    0 ≤ weightedAdjMatrix H φ i j := by
  by_cases hij : i = j
  · subst hij; simpa using h1
  · rw [weightedAdjMatrix_apply_of_ne H φ hij, rawWeightedAdjMatrix_apply]
    refine Finset.sum_nonneg fun α _ ↦ ?_
    exact mul_nonneg (mul_nonneg (incidenceMatrix_nonneg H i α) (hφ α))
      (incidenceMatrix_nonneg H j α)

/-- Weighted node strength $d_i = \sum_j D_{ij}$ (`CarlettiFanelli.tex:163`). -/
noncomputable def nodeWeightedDegree [Fintype H.vertexSet] [Fintype H.edgeSet]
    (φ : ℕ → ℝ) (i : H.vertexSet) : ℝ :=
  ∑ j : H.vertexSet, weightedAdjMatrix H φ i j

lemma nodeWeightedDegree_def [Fintype H.vertexSet] [Fintype H.edgeSet]
    (φ : ℕ → ℝ) (i : H.vertexSet) :
    nodeWeightedDegree H φ i = ∑ j : H.vertexSet, weightedAdjMatrix H φ i j := rfl

/-- Combinatorial higher-order Laplacian $\mathbf{L}^H = \mathbf{D} - \mathbf{d}$
(`\eqref{eq:Laphg}`), with entries $L^H_{ij} = D_{ij} - d_i \delta_{ij}$. -/
noncomputable def combHyperLaplacian [Fintype H.vertexSet] [Fintype H.edgeSet] (φ : ℕ → ℝ) :
    Matrix H.vertexSet H.vertexSet ℝ :=
  fun i j ↦ by
    classical
    exact weightedAdjMatrix H φ i j - if i = j then nodeWeightedDegree H φ i else 0

@[simp]
lemma combHyperLaplacian_apply [Fintype H.vertexSet] [Fintype H.edgeSet]
    (φ : ℕ → ℝ) (i j : H.vertexSet) :
    combHyperLaplacian H φ i j =
      weightedAdjMatrix H φ i j -
        (by classical exact if i = j then nodeWeightedDegree H φ i else 0) := rfl

/-- The combinatorial higher-order Laplacian $\mathbf{L}^H = \mathbf{D} - \mathbf{d}$ is
invariant under replacing $\mathbf{D}$ by $\mathbf{e}\Phi\mathbf{e}^\top$, because diagonal
terms cancel in $D_{ij} - (\sum_k D_{ik})\delta_{ij}$. -/
theorem combHyperLaplacian_eq_raw [Fintype H.vertexSet] [Fintype H.edgeSet] (φ : ℕ → ℝ) :
    combHyperLaplacian H φ =
      fun i j ↦ by
        classical
        exact rawWeightedAdjMatrix H φ i j -
          if i = j then ∑ k : H.vertexSet, rawWeightedAdjMatrix H φ i k else 0 := by
  classical
  ext i j
  simp only [combHyperLaplacian_apply, nodeWeightedDegree_def]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, weightedAdjMatrix_apply_diag]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    simp only [weightedAdjMatrix_apply_diag]
    have hsum :
        ∑ k ∈ Finset.univ.erase i, weightedAdjMatrix H φ i k =
          ∑ k ∈ Finset.univ.erase i, rawWeightedAdjMatrix H φ i k := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      exact weightedAdjMatrix_apply_of_ne H φ (Ne.symm (Finset.ne_of_mem_erase hk))
    rw [hsum]
    ring
  · simp [hij]

/-- Normalized consensus higher-order Laplacian $\mathcal{L}_{ij} = D_{ij}/d_i - \delta_{ij}$
(`\eqref{eq:consLapHG}`). -/
noncomputable def consensusHyperLaplacian [Fintype H.vertexSet] [Fintype H.edgeSet] (φ : ℕ → ℝ) :
    Matrix H.vertexSet H.vertexSet ℝ :=
  fun i j ↦ by
    classical
    exact weightedAdjMatrix H φ i j / nodeWeightedDegree H φ i - if i = j then 1 else 0

@[simp]
lemma consensusHyperLaplacian_apply [Fintype H.vertexSet] [Fintype H.edgeSet]
    (φ : ℕ → ℝ) (i j : H.vertexSet) :
    consensusHyperLaplacian H φ i j =
      weightedAdjMatrix H φ i j / nodeWeightedDegree H φ i -
        (by classical exact if i = j then 1 else 0) := rfl

/-- Random-walk transition probability matrix $T_{ij} = D_{ij}/d_i$
(`CarlettiFanelli.tex:374`). -/
noncomputable def rwTransitionMatrix [Fintype H.vertexSet] [Fintype H.edgeSet] (φ : ℕ → ℝ) :
    Matrix H.vertexSet H.vertexSet ℝ :=
  fun i j ↦ weightedAdjMatrix H φ i j / nodeWeightedDegree H φ i

@[simp]
lemma rwTransitionMatrix_apply [Fintype H.vertexSet] [Fintype H.edgeSet]
    (φ : ℕ → ℝ) (i j : H.vertexSet) :
    rwTransitionMatrix H φ i j = weightedAdjMatrix H φ i j / nodeWeightedDegree H φ i := rfl

/-- Random-walk Laplacian $L_{ij} = \delta_{ij} - T_{ij}$ (`CarlettiFanelli.tex:381`). -/
noncomputable def rwLaplacian [Fintype H.vertexSet] [Fintype H.edgeSet] [DecidableEq H.vertexSet]
    (φ : ℕ → ℝ) : Matrix H.vertexSet H.vertexSet ℝ :=
  1 - rwTransitionMatrix H φ

@[simp]
lemma rwLaplacian_apply [Fintype H.vertexSet] [Fintype H.edgeSet] [DecidableEq H.vertexSet]
    (φ : ℕ → ℝ) (i j : H.vertexSet) :
    rwLaplacian H φ i j =
      (if i = j then 1 else 0) - rwTransitionMatrix H φ i j := by
  simp [rwLaplacian, Matrix.one_apply]

theorem consensusHyperLaplacian_eq_neg_rwLaplacian
    [Fintype H.vertexSet] [Fintype H.edgeSet] [DecidableEq H.vertexSet] (φ : ℕ → ℝ) :
    consensusHyperLaplacian H φ = -rwLaplacian H φ := by
  classical
  ext i j
  simp [consensusHyperLaplacian_apply, rwLaplacian_apply, rwTransitionMatrix_apply]

theorem combHyperLaplacian_eq_mul_consensus
    [Fintype H.vertexSet] [Fintype H.edgeSet] [DecidableEq H.vertexSet] (φ : ℕ → ℝ)
    (hd : ∀ i : H.vertexSet, nodeWeightedDegree H φ i ≠ 0) :
    combHyperLaplacian H φ =
      diagonal (nodeWeightedDegree H φ) * consensusHyperLaplacian H φ := by
  classical
  ext i j
  simp only [combHyperLaplacian_apply, consensusHyperLaplacian_apply, Matrix.mul_apply,
    Matrix.diagonal_apply]
  rw [Finset.sum_eq_single i]
  · simp only [↓reduceIte]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, weightedAdjMatrix_apply_diag]
      have hne := hd i
      field_simp [hne]
    · simp only [hij, ↓reduceIte, sub_zero]
      have hne := hd i
      field_simp [hne]
  · intro k _ hki
    simp [Ne.symm hki]
  · intro hi
    exact False.elim (hi (Finset.mem_univ i))

/-- Power-law hyperedge size bias $\varphi_\sigma(c) = c^\sigma$ (`CarlettiFanelli.tex:376`),
covering linear size bias ($\sigma = 1$), Zhou's normalization ($\sigma = -1$), and the
clique-reduced multigraph ($\sigma = 0$). -/
noncomputable def powerWeight (σ : ℝ) (c : ℕ) : ℝ := (c : ℝ) ^ σ

lemma powerWeight_def (σ : ℝ) (c : ℕ) : powerWeight σ c = (c : ℝ) ^ σ := rfl

@[simp]
lemma powerWeight_apply (σ : ℝ) (c : ℕ) : powerWeight σ c = (c : ℝ) ^ σ := rfl

lemma powerWeight_zero_exp (c : ℕ) : powerWeight 0 c = 1 := by
  simp [powerWeight]

lemma powerWeight_one_exp (c : ℕ) : powerWeight 1 c = (c : ℝ) := by
  simp [powerWeight]

lemma powerWeight_neg_one_exp (c : ℕ) : powerWeight (-1) c = (c : ℝ)⁻¹ := by
  simp [powerWeight, Real.rpow_neg_one]

end WeightedOperators

section LimitingCases

variable {V : Type*} (H : Hypergraph V) [Fintype H.vertexSet] [Fintype H.edgeSet]

/-- **Remark (``, Isolated systems)**: when every hyperedge of `H` has size $1$,
off-diagonal entries of $\mathbf{D}$ vanish, $d_i = \varphi(1)$, and for $\varphi(1) \neq 0$ and
$\mathbf{F}(\mathbf{x}, \mathbf{x}) = \mathbf{f}(\mathbf{x})$, the coupled growth rate reduces
to the isolated system $\mathbf{f}(\mathbf{x}^{(i)})$. -/
theorem isolated_systems_reduction {E : Type*} [AddCommGroup E] [Module ℝ E]
    (h1 : ∀ α : H.edgeSet, (α : Set V).ncard = 1) (φ : ℕ → ℝ) (hφ1 : φ 1 ≠ 0)
    (f : E → E) (F : E → E → E) (hF : ∀ z : E, F z z = f z)
    (x : H.vertexSet → E) (i : H.vertexSet) :
    (1 / nodeWeightedDegree H φ i) •
      ∑ j : H.vertexSet, weightedAdjMatrix H φ i j • F (x i) (x j) = f (x i) := by
  classical
  have hoff : ∀ j : H.vertexSet, j ≠ i → weightedAdjMatrix H φ i j = 0 := by
    intro j hji
    rw [weightedAdjMatrix_apply_of_ne H φ (Ne.symm hji), rawWeightedAdjMatrix_apply]
    refine Finset.sum_eq_zero fun α _ ↦ ?_
    by_cases hi : (i : V) ∈ (α : Set V)
    · obtain ⟨w, hw⟩ := Set.ncard_eq_one.mp (h1 α)
      have hiw : (i : V) = w := by simpa [hw] using hi
      have hj : (j : V) ∉ (α : Set V) := by
        rw [hw, Set.mem_singleton_iff, ← hiw]
        exact fun hjeq ↦ hji (Subtype.ext hjeq)
      simp [hj]
    · simp [hi]
  have hd : nodeWeightedDegree H φ i = φ 1 := by
    rw [nodeWeightedDegree_def, Finset.sum_eq_single i]
    · exact weightedAdjMatrix_apply_diag H φ i
    · intro j _ hji; exact hoff j hji
    · intro hi; exact False.elim (hi (Finset.mem_univ i))
  rw [hd, Finset.sum_eq_single i]
  · rw [weightedAdjMatrix_apply_diag, hF, ← mul_smul, one_div, inv_mul_cancel₀ hφ1, one_smul]
  · intro j _ hji
    rw [hoff j hji, zero_smul]
  · intro hi
    exact False.elim (hi (Finset.mem_univ i))

/-- **Remark (``, Pairwise interacting systems)**: when every hyperedge in `H`
has size $2$ and $\varphi \equiv 1$, the matrix $\mathbf{D}$ agrees with the adjacency matrix
$\mathbf{A}'$ of `withSingletonLoops H` (when every non-loop edge has size $2$), so the
normalized higher-order coupling equals the standard pairwise network average
$\frac{1}{k_i}\sum_j A'_{ij} \mathbf{F}(\mathbf{x}^{(i)}, \mathbf{x}^{(j)})$. -/
theorem pairwise_systems_reduction [DecidableEq H.vertexSet]
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    (h2 : ∀ α : H.edgeSet, (α : Set V).ncard = 2)
    (F : E → E → E) (x : H.vertexSet → E) (i : H.vertexSet) :
    (1 / nodeWeightedDegree H (fun _ ↦ 1) i) •
      ∑ j : H.vertexSet, weightedAdjMatrix H (fun _ ↦ 1) i j • F (x i) (x j) =
    (1 / ∑ j : H.vertexSet, (if i = j then (1 : ℝ) else hyperAdjMatrix H i j)) •
      ∑ j : H.vertexSet, (if i = j then (1 : ℝ) else hyperAdjMatrix H i j) • F (x i) (x j) := by
  have hD : ∀ a b : H.vertexSet,
      weightedAdjMatrix H (fun _ ↦ 1) a b = if a = b then (1 : ℝ) else hyperAdjMatrix H a b := by
    intro a b
    by_cases hab : a = b
    · subst hab; simp
    · simp [hab]
  have hd : nodeWeightedDegree H (fun _ ↦ 1) i =
      ∑ j : H.vertexSet, (if i = j then (1 : ℝ) else hyperAdjMatrix H i j) := by
    rw [nodeWeightedDegree_def]
    exact Finset.sum_congr rfl fun j _ ↦ hD i j
  have _ := h2
  rw [hd]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hD i j]

end LimitingCases

section GraphLimit

variable {V : Type*} (H : Hypergraph V) [Fintype V] [DecidableEq V]
variable [Fintype H.vertexSet] [Fintype H.edgeSet] [DecidableRel H.primalGraph.Adj]

/-- When `H` is a $2$-uniform hypergraph on `Set.univ` (`H.vertexSet = Set.univ`, `H.IsUniform 2`)
and $\varphi \equiv 1$, the negative combinatorial hypergraph Laplacian $-\mathbf{L}^H$ equals the
standard simple-graph Laplacian `SimpleGraph.lapMatrix ℝ H.primalGraph`
(`CarlettiFanelli.tex:446`). -/
theorem combHyperLaplacian_twoUniform_eq_neg_lapMatrix
    (hV : H.vertexSet = Set.univ) (hu : H.IsUniform 2) (i j : H.vertexSet) :
    -combHyperLaplacian H (fun _ ↦ 1) i j = H.primalGraph.lapMatrix ℝ (i : V) (j : V) := by
  classical
  have hadj : ∀ a b : H.vertexSet, a ≠ b →
      weightedAdjMatrix H (fun _ ↦ 1) a b =
        if H.primalGraph.Adj (a : V) (b : V) then 1 else 0 := by
    intro a b hab
    rw [weightedAdjMatrix_apply_of_ne H _ hab, rawWeightedAdjMatrix_apply]
    by_cases hG : H.primalGraph.Adj (a : V) (b : V)
    · simp only [hG, ↓reduceIte]
      rw [H.primalGraph_def] at hG
      obtain ⟨_, ⟨e, heE, hae, hbe⟩⟩ := hG
      have he_card : e.ncard = 2 := hu.ncard_eq heE
      have he_fin : e.Finite := hu.finite_of_mem heE
      have he_eq : e = {(a : V), (b : V)} := by
        symm
        refine Set.eq_of_subset_of_ncard_le ?_ ?_ he_fin
        · intro x hx
          rcases hx with rfl | rfl
          · exact hae
          · exact hbe
        · rw [he_card, Set.ncard_pair (fun h ↦ hab (Subtype.ext h))]
      rw [Finset.sum_eq_single ⟨e, heE⟩]
      · simp [hae, hbe]
      · intro α _ hαe
        by_cases haα : (a : V) ∈ (α : Set V)
        · by_cases hbα : (b : V) ∈ (α : Set V)
          · exfalso
            have hα_card : (α : Set V).ncard = 2 := hu.ncard_eq α.property
            have hα_fin : (α : Set V).Finite := hu.finite_of_mem α.property
            have hα_eq : (α : Set V) = {(a : V), (b : V)} := by
              symm
              refine Set.eq_of_subset_of_ncard_le ?_ ?_ hα_fin
              · intro x hx
                rcases hx with rfl | rfl
                · exact haα
                · exact hbα
              · rw [hα_card, Set.ncard_pair (fun h ↦ hab (Subtype.ext h))]
            exact hαe (Subtype.ext (hα_eq.trans he_eq.symm))
          · simp [hbα]
        · simp [haα]
      · intro hmem
        exact False.elim (hmem (Finset.mem_univ _))
    · simp only [hG, ↓reduceIte]
      refine Finset.sum_eq_zero fun α _ ↦ ?_
      by_cases haα : (a : V) ∈ (α : Set V)
      · by_cases hbα : (b : V) ∈ (α : Set V)
        · exfalso
          apply hG
          rw [H.primalGraph_def]
          exact ⟨fun h ↦ hab (Subtype.ext h), α, α.property, haα, hbα⟩
        · simp [hbα]
      · simp [haα]
  have hdeg : ∀ a : H.vertexSet,
      nodeWeightedDegree H (fun _ ↦ 1) a = 1 + (H.primalGraph.degree (a : V) : ℝ) := by
    intro a
    rw [nodeWeightedDegree_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ a),
      weightedAdjMatrix_apply_diag]
    congr 1
    rw [SimpleGraph.degree_eq_sum_if_adj]
    have hsum1 :
        ∑ b ∈ Finset.univ.erase a, weightedAdjMatrix H (fun _ ↦ 1) a b =
          ∑ b ∈ Finset.univ.erase a, if H.primalGraph.Adj (a : V) (b : V) then (1 : ℝ) else 0 := by
      refine Finset.sum_congr rfl fun b hb ↦ ?_
      exact hadj a b (Ne.symm (Finset.ne_of_mem_erase hb))
    rw [hsum1, ← Finset.add_sum_erase _ _ (Finset.mem_univ (a : V))]
    simp only [SimpleGraph.irrefl, ↓reduceIte, zero_add]
    refine Finset.sum_bij (fun (b : H.vertexSet) _ ↦ (b : V)) ?_ ?_ ?_ ?_
    · intro b hb
      exact Finset.mem_erase.mpr
        ⟨fun h ↦ (Finset.ne_of_mem_erase hb) (Subtype.ext h), Finset.mem_univ _⟩
    · intro b₁ _ b₂ _ h
      exact Subtype.ext h
    · intro v hv
      have hvH : v ∈ H.vertexSet := by rw [hV]; trivial
      exact ⟨⟨v, hvH⟩, Finset.mem_erase.mpr
        ⟨fun h ↦ (Finset.ne_of_mem_erase hv) (congrArg Subtype.val h), Finset.mem_univ _⟩, rfl⟩
    · intro b _
      rfl
  simp only [combHyperLaplacian_apply, SimpleGraph.lapMatrix, SimpleGraph.degMatrix,
    SimpleGraph.adjMatrix, Matrix.sub_apply, Matrix.diagonal_apply, Matrix.of_apply]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, weightedAdjMatrix_apply_diag, hdeg i, SimpleGraph.irrefl, sub_zero]
    ring
  · have hijV : (i : V) ≠ (j : V) := fun h ↦ hij (Subtype.ext h)
    simp only [hij, hijV, ↓reduceIte, sub_zero, hadj i j hij]
    ring

end GraphLimit

end Papers.arxiv_2104_01973

end
