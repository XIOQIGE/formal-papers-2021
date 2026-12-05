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

public import Mathlib.LinearAlgebra.Matrix.Trace
public import Papers.arxiv_2104_01973.HypergraphOperators

/-!
# Source Discrepancies and Sharp Repairs

This module formalizes counterexamples and exact repairs for two mathematical discrepancies in
Timoteo Carletti and Duccio Fanelli, *Dynamical systems on hypergraphs* (`arXiv:2104.01973v1`),
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2104_01973.rawWeightedAdjMatrix_diag_eq_sum`: exact diagonal formula
  $(\mathbf{e}\Phi\mathbf{e}^\top)_{ii} = \sum_{\alpha : i \in E_\alpha} \varphi(|E_\alpha|)$.
- `Papers.arxiv_2104_01973.pairwiseLoopHypergraph`: concrete $2$-vertex hypergraph with
  hyperedges $\{\{0\}, \{1\}, \{0, 1\}\}$.
- `Papers.arxiv_2104_01973.erratum_matrixD_diag_counterexample`: disproof of both
  $(\mathbf{e}\Phi\mathbf{e}^\top)_{ii} = \varphi(1)$ (`\eqref{eq:matrixD}`) and
  $D_{ii} = \varphi(1) A_{ii}$ (``) on `pairwiseLoopHypergraph` with
  $\varphi \equiv 1$.
- `Papers.arxiv_2104_01973.erratum_matrixD_repair`: exact diagonal difference between
  $\mathbf{e}\Phi\mathbf{e}^\top$ and $\mathbf{D}$.
- `Papers.arxiv_2104_01973.erratum_combHyperLaplacian_invariant`: invariance of
  $\mathbf{L}^H = \mathbf{D} - \mathbf{d}$ under the diagonal convention.
- `Papers.arxiv_2104_01973.volterraModeMatrix`: linearized eigenmode matrix
  $\mathbf{J}^{(\alpha)}$ (`\eqref{eq:VoltnospaceHG2lin}`) for the higher-order Volterra model.
- `Papers.arxiv_2104_01973.printedVolterraTrace`: the trace expression printed at
  `CarlettiFanelli.tex:319`.
- `Papers.arxiv_2104_01973.volterraModeMatrix_trace_repair`: exact identity
  $\mathrm{tr}\,\mathbf{J}^{(\alpha)} = -s y^* + \Lambda(-s y^* + a c_1 y^*)$.
- `Papers.arxiv_2104_01973.erratum_volterraTrace_counterexample`: disproof of the printed trace
  formula at the paper's benchmark parameters ($c_1 = 2, c_2 = 13, r = 1, s = 1, d = 1/2$,
  $a = 0$, $\Lambda = -1$).

## Source correspondence

- `CarlettiFanelli.tex:156-161` (`\eqref{eq:matrixD}`) and `CarlettiFanelli.tex:179-180`
  (``): diagonal entries of $\mathbf{D}$ versus
  $\mathbf{e}\Phi\mathbf{e}^\top$.
- `CarlettiFanelli.tex:293-320` (`\eqref{eq:VoltnospaceHG2lin}`, `\eqref{eq:instab}`): trace of
  the linearized Volterra eigenmode Jacobian $\mathbf{J}^{(\alpha)}$.
-/

public section

namespace Papers.arxiv_2104_01973

open Matrix BigOperators

section MatrixDDiagonal

/-- Exact diagonal entry of the raw weighted matrix $\mathbf{e}\Phi\mathbf{e}^\top$:
$(\mathbf{e}\Phi\mathbf{e}^\top)_{ii} = \sum_{\alpha : i \in E_\alpha} \varphi(|E_\alpha|)$
(`CarlettiFanelli.tex:156-160`). -/
theorem rawWeightedAdjMatrix_diag_eq_sum {V : Type*} (H : Hypergraph V) [Fintype H.edgeSet]
    (φ : ℕ → ℝ) (i : H.vertexSet) :
    rawWeightedAdjMatrix H φ i i =
      ∑ α : H.edgeSet,
        (by classical exact if (i : V) ∈ (α : Set V) then φ (α : Set V).ncard else 0) := by
  classical
  rw [rawWeightedAdjMatrix_apply]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  by_cases hi : (i : V) ∈ (α : Set V)
  · rw [incidenceMatrix_apply_of_mem H hi]
    simp [hi]
  · rw [incidenceMatrix_apply_of_notMem H hi]
    simp [hi]

/-- Concrete $2$-vertex hypergraph with vertex set $\{0, 1\}$ and hyperedge set
$\{\{0\}, \{1\}, \{0, 1\}\}$, corresponding to a pairwise edge $\{0, 1\}$ augmented with singleton
loops (`CarlettiFanelli.tex:122, 177`). -/
@[expose] def pairwiseLoopHypergraph : Hypergraph (Fin 2) where
  vertexSet := Set.univ
  edgeSet := {({(0 : Fin 2)} : Set (Fin 2)), {1}, {0, 1}}
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _

lemma pairwiseLoopHypergraph_vertexSet : pairwiseLoopHypergraph.vertexSet = Set.univ := rfl

lemma pairwiseLoopHypergraph_edgeSet :
    pairwiseLoopHypergraph.edgeSet = {({(0 : Fin 2)} : Set (Fin 2)), {1}, {0, 1}} := rfl

/-- Finite edge-set instance for `pairwiseLoopHypergraph`. -/
noncomputable instance instFintypePairwiseLoopEdgeSet : Fintype pairwiseLoopHypergraph.edgeSet :=
  Fintype.ofFinite _

private def loopEdgeZero : pairwiseLoopHypergraph.edgeSet :=
  ⟨{(0 : Fin 2)}, by simp [pairwiseLoopHypergraph_edgeSet]⟩

private def loopEdgeOne : pairwiseLoopHypergraph.edgeSet :=
  ⟨{(1 : Fin 2)}, by simp [pairwiseLoopHypergraph_edgeSet]⟩

private def pairEdgeZeroOne : pairwiseLoopHypergraph.edgeSet :=
  ⟨{(0 : Fin 2), 1}, by simp [pairwiseLoopHypergraph_edgeSet]⟩

private lemma pairwiseLoop_edges_distinct :
    loopEdgeZero ≠ loopEdgeOne ∧ loopEdgeZero ≠ pairEdgeZeroOne ∧
      loopEdgeOne ≠ pairEdgeZeroOne := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have hval : ({(0 : Fin 2)} : Set (Fin 2)) = {1} := congrArg Subtype.val h
    have hmem : (0 : Fin 2) ∈ ({(1 : Fin 2)} : Set (Fin 2)) :=
      hval ▸ Set.mem_singleton (0 : Fin 2)
    simp at hmem
  · intro h
    have hval : ({(0 : Fin 2)} : Set (Fin 2)) = {0, 1} := congrArg Subtype.val h
    have hmem : (1 : Fin 2) ∈ ({(0 : Fin 2)} : Set (Fin 2)) :=
      hval.symm ▸ (by simp : (1 : Fin 2) ∈ ({(0 : Fin 2), 1} : Set (Fin 2)))
    simp at hmem
  · intro h
    have hval : ({(1 : Fin 2)} : Set (Fin 2)) = {0, 1} := congrArg Subtype.val h
    have hmem : (0 : Fin 2) ∈ ({(1 : Fin 2)} : Set (Fin 2)) :=
      hval.symm ▸ (by simp : (0 : Fin 2) ∈ ({(0 : Fin 2), 1} : Set (Fin 2)))
    simp at hmem

private lemma univ_pairwiseLoop_edges :
    (Finset.univ : Finset pairwiseLoopHypergraph.edgeSet) =
      {loopEdgeZero, loopEdgeOne, pairEdgeZeroOne} := by
  ext α
  rcases α with ⟨s, hs⟩
  rw [pairwiseLoopHypergraph_edgeSet, Set.mem_insert_iff, Set.mem_insert_iff,
    Set.mem_singleton_iff] at hs
  rcases hs with rfl | rfl | rfl <;> simp [loopEdgeZero, loopEdgeOne, pairEdgeZeroOne]

private lemma sum_pairwiseLoop_edges (f : pairwiseLoopHypergraph.edgeSet → ℝ) :
    ∑ α : pairwiseLoopHypergraph.edgeSet, f α =
      f loopEdgeZero + f loopEdgeOne + f pairEdgeZeroOne := by
  obtain ⟨h01, h02, h12⟩ := pairwiseLoop_edges_distinct
  rw [univ_pairwiseLoop_edges, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
  · ring
  · simp [h12]
  · simp [h01, h02]

/-- **Erratum (`CarlettiFanelli.tex:156-161`, `\eqref{eq:matrixD}`, and `179-180`,
``)**: on the non-degenerate $2$-vertex pairwise hypergraph with singleton
loops `pairwiseLoopHypergraph` and weight $\varphi \equiv 1$, we have $D_{00} = 1 = \varphi(1)$,
whereas $(\mathbf{e}\Phi\mathbf{e}^\top)_{00} = 2 \neq \varphi(1)$ and
$\varphi(1) A_{00} = 2 \neq D_{00}$. -/
theorem erratum_matrixD_diag_counterexample :
    let φ : ℕ → ℝ := fun _ ↦ 1
    let v₀ : pairwiseLoopHypergraph.vertexSet := ⟨0, trivial⟩
    weightedAdjMatrix pairwiseLoopHypergraph φ v₀ v₀ = 1 ∧
    rawWeightedAdjMatrix pairwiseLoopHypergraph φ v₀ v₀ = 2 ∧
    φ 1 * hyperAdjMatrix pairwiseLoopHypergraph v₀ v₀ = 2 ∧
    rawWeightedAdjMatrix pairwiseLoopHypergraph φ v₀ v₀ ≠ φ 1 ∧
    weightedAdjMatrix pairwiseLoopHypergraph φ v₀ v₀ ≠
      φ 1 * hyperAdjMatrix pairwiseLoopHypergraph v₀ v₀ := by
  classical
  dsimp only
  have hD : weightedAdjMatrix pairwiseLoopHypergraph (fun _ ↦ 1) ⟨0, trivial⟩ ⟨0, trivial⟩ = 1 := by
    rw [weightedAdjMatrix_apply_diag]
  have hraw :
      rawWeightedAdjMatrix pairwiseLoopHypergraph (fun _ ↦ 1) ⟨0, trivial⟩ ⟨0, trivial⟩ = 2 := by
    rw [rawWeightedAdjMatrix_diag_eq_sum, sum_pairwiseLoop_edges]
    simp only [loopEdgeZero, loopEdgeOne, pairEdgeZeroOne, Set.mem_singleton_iff,
      zero_ne_one, ↓reduceIte, Set.mem_insert_iff, or_false]
    norm_num
  have hA :
      (1 : ℝ) * hyperAdjMatrix pairwiseLoopHypergraph ⟨0, trivial⟩ ⟨0, trivial⟩ = 2 := by
    rw [hyperAdjMatrix_apply, sum_pairwiseLoop_edges]
    have hm0 : ((⟨0, trivial⟩ : pairwiseLoopHypergraph.vertexSet) : Fin 2) ∈
        (loopEdgeZero : Set (Fin 2)) := by simp [loopEdgeZero]
    have hm1 : ((⟨0, trivial⟩ : pairwiseLoopHypergraph.vertexSet) : Fin 2) ∉
        (loopEdgeOne : Set (Fin 2)) := by simp [loopEdgeOne]
    have hm01 : ((⟨0, trivial⟩ : pairwiseLoopHypergraph.vertexSet) : Fin 2) ∈
        (pairEdgeZeroOne : Set (Fin 2)) := by simp [pairEdgeZeroOne]
    rw [incidenceMatrix_apply_of_mem pairwiseLoopHypergraph hm0,
      incidenceMatrix_apply_of_notMem pairwiseLoopHypergraph hm1,
      incidenceMatrix_apply_of_mem pairwiseLoopHypergraph hm01]
    norm_num
  refine ⟨hD, hraw, hA, ?_, ?_⟩
  · rw [hraw]; norm_num
  · rw [hD, hA]; norm_num

/-- **Sharp repair (`CarlettiFanelli.tex:156-161`)**: the discrepancy between the diagonal entry of
$\mathbf{e}\Phi\mathbf{e}^\top$ and $D_{ii} = \varphi(1)$ equals the excess sum over incident
hyperedges minus $\varphi(1)$. -/
theorem erratum_matrixD_repair {V : Type*} (H : Hypergraph V) [Fintype H.edgeSet]
    (φ : ℕ → ℝ) (i : H.vertexSet) :
    rawWeightedAdjMatrix H φ i i - weightedAdjMatrix H φ i i =
      (∑ α : H.edgeSet,
        (by classical exact if (i : V) ∈ (α : Set V) then φ (α : Set V).ncard else 0)) - φ 1 := by
  rw [rawWeightedAdjMatrix_diag_eq_sum, weightedAdjMatrix_apply_diag]

/-- As established in `combHyperLaplacian_eq_raw`, the combinatorial higher-order Laplacian
$\mathbf{L}^H = \mathbf{D} - \mathbf{d}$ is unaffected by whether the diagonal entries of
$\mathbf{D}$ are set to $\varphi(1)$ or $(\mathbf{e}\Phi\mathbf{e}^\top)_{ii}$. -/
theorem erratum_combHyperLaplacian_invariant {V : Type*} (H : Hypergraph V)
    [Fintype H.vertexSet] [Fintype H.edgeSet] (φ : ℕ → ℝ) :
    combHyperLaplacian H φ =
      fun i j ↦ by
        classical
        exact rawWeightedAdjMatrix H φ i j -
          if i = j then ∑ k : H.vertexSet, rawWeightedAdjMatrix H φ i k else 0 :=
  combHyperLaplacian_eq_raw H φ

end MatrixDDiagonal

section VolterraTrace

/-- Linearized eigenmode Jacobian matrix $\mathbf{J}^{(\alpha)} = \mathbf{J} + \Lambda \mathbf{J}_2$
of the higher-order Volterra model about $(x^*, y^*)$ (`\eqref{eq:VoltnospaceHG2lin}`). -/
@[expose] def volterraModeMatrix (c₁ c₂ s a xStar yStar Λ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(0 : ℝ), c₁ * xStar; -c₂ * yStar, -s * yStar] +
    Λ • !![a * c₁ * yStar, (1 - a) * c₁ * xStar; -c₂ * yStar, -s * yStar]

lemma volterraModeMatrix_def (c₁ c₂ s a xStar yStar Λ : ℝ) :
    volterraModeMatrix c₁ c₂ s a xStar yStar Λ =
      !![(0 : ℝ), c₁ * xStar; -c₂ * yStar, -s * yStar] +
        Λ • !![a * c₁ * yStar, (1 - a) * c₁ * xStar; -c₂ * yStar, -s * yStar] := rfl

@[simp]
lemma volterraModeMatrix_apply (c₁ c₂ s a xStar yStar Λ : ℝ) (i j : Fin 2) :
    volterraModeMatrix c₁ c₂ s a xStar yStar Λ i j =
      (!![(0 : ℝ), c₁ * xStar; -c₂ * yStar, -s * yStar] +
        Λ • !![a * c₁ * yStar, (1 - a) * c₁ * xStar; -c₂ * yStar, -s * yStar]) i j := rfl

/-- The trace expression $-s y^* + \Lambda(-s + a c_1)$ printed in `CarlettiFanelli.tex:319`,
which omits the factor $y^*$ in the $\Lambda$-proportional term. -/
@[expose] def printedVolterraTrace (s yStar Λ a c₁ : ℝ) : ℝ :=
  -s * yStar + Λ * (-s + a * c₁)

@[simp]
lemma printedVolterraTrace_apply (s yStar Λ a c₁ : ℝ) :
    printedVolterraTrace s yStar Λ a c₁ = -s * yStar + Λ * (-s + a * c₁) := rfl

/-- **Sharp repair (`CarlettiFanelli.tex:319`)**: the true trace of $\mathbf{J}^{(\alpha)}$ from
`\eqref{eq:VoltnospaceHG2lin}` is $-s y^* + \Lambda(-s y^* + a c_1 y^*)$. -/
theorem volterraModeMatrix_trace_repair (c₁ c₂ s a xStar yStar Λ : ℝ) :
    Matrix.trace (volterraModeMatrix c₁ c₂ s a xStar yStar Λ) =
      -s * yStar + Λ * (-s * yStar + a * c₁ * yStar) := by
  simp [Matrix.trace, Fin.sum_univ_two, volterraModeMatrix_apply]
  ring

/-- **Erratum (`CarlettiFanelli.tex:319`)**: at the paper's benchmark ecological parameters
$c_1 = 2, c_2 = 13, r = 1, s = 1, d = 1/2$ ($x^* = 3/52 > 0, y^* = 1/4 > 0$), team-hunting
parameter $a = 0 \in [0, 1]$ (`CarlettiFanelli.tex:277`), and Laplacian eigenvalue
$\Lambda = -1 \in [-2, 0]$, the true trace is $0$, whereas the printed formula yields $3/4$. -/
theorem erratum_volterraTrace_counterexample :
    let c₁ : ℝ := 2
    let c₂ : ℝ := 13
    let s : ℝ := 1
    let a : ℝ := 0
    let xStar : ℝ := 3 / 52
    let yStar : ℝ := 1 / 4
    let Λ : ℝ := -1
    Matrix.trace (volterraModeMatrix c₁ c₂ s a xStar yStar Λ) = 0 ∧
    printedVolterraTrace s yStar Λ a c₁ = 3 / 4 ∧
    Matrix.trace (volterraModeMatrix c₁ c₂ s a xStar yStar Λ) ≠
      printedVolterraTrace s yStar Λ a c₁ := by
  dsimp only
  rw [volterraModeMatrix_trace_repair, printedVolterraTrace_apply]
  norm_num

end VolterraTrace

end Papers.arxiv_2104_01973

end
