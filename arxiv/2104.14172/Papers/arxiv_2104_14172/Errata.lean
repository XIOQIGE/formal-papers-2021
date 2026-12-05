module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alain Hertz, Hadrien Mélot, Sébastien
   Bonte, Gauvain Devillez, "Lower Bounds and properties for the average number of colors in the
   non-equivalent colorings of a graph", arXiv:2104.14172 (v1),
   https://arxiv.org/abs/2104.14172, DOI: https://doi.org/10.1016/j.dam.2022.08.011. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.GraphicalBell.TailTriangle
public import Papers.arxiv_2104_14172.Conjectures

import PaperLib.Combinatorics.SimpleGraph.GraphicalBell.Cycles
import PaperLib.Combinatorics.SimpleGraph.GraphicalBell.Families
import PaperLib.Combinatorics.SimpleGraph.GraphicalBell.Operations
import Papers.arxiv_2104_14172.BasicProperties

/-!
# Source Discrepancies and Repaired Witnesses for Average Color Counts

Formal counterexamples on genuine `SimpleGraph` carriers satisfying the standing hypotheses of
Alain Hertz, Hadrien Mélot, Sébastien Bonte, and Gauvain Devillez, *Lower Bounds and properties for
the average number of colors in the non-equivalent colorings of a graph*
(`avcolLB.tex`, `arXiv:2104.14172v1`), together with repaired
statements for the four compiled-source statement and proof discrepancies.

## Main declarations

* `Papers.«arxiv-2104.14172».erratum_lem_AddNode_counterexample`,
  `Papers.«arxiv-2104.14172».erratum_lem_AddNode_repaired_fin_one`: $n = 1$ ($K_1$) counterexample
  to the $k = 1 \dots n - 1$ form of the $\mathcal{T}(G)$ formula in `\label{lem:AddNode}`, and
  verification of the repaired $k = 0 \dots n - 1$ formula from `lem_AddNode_twoBell`.
* `Papers.«arxiv-2104.14172».erratum_lem12_empty_four_counterexample`,
  `Papers.«arxiv-2104.14172».erratum_delta2_cycle4_edge_deletion_witness`,
  `Papers.«arxiv-2104.14172».erratum_lem12_bell_direction_counterexample`,
  `Papers.«arxiv-2104.14172».repaired_lem12_bell_lt`,
  `Papers.«arxiv-2104.14172».repaired_lem12_three_avgColorCount_lt`: equality witness
  $\mathcal{A}(C_4) = \mathcal{A}(P_4) = 3$ refuting strict inequality in `\label{lem:12}` and the
  strict-decrease edge-deletion steps in `\label{thm:lb_delta2a}` / `\label{thm:lb_delta2b}`,
  counterexamples and repaired proof for the reversed $\mathcal{B}$-inequality in the proof of
  `\label{lem:12}`, and strict inequality for $n = 3$.
* `Papers.«arxiv-2104.14172».paperAlpha`, `Papers.«arxiv-2104.14172».paperAlpha_def`,
  `Papers.«arxiv-2104.14172».erratum_cor_ncolkC3K1_counterexample`,
  `Papers.«arxiv-2104.14172».erratum_cor_avcolC3Cx_alpha_zero`,
  `Papers.«arxiv-2104.14172».erratum_cor_ncolkC3K1_repaired_five`: literal $\alpha_i$ definition
  and $(n, x, k) = (5, 5, 3)$ counterexample to `\label{cor:ncolkC3K1}` and the positivity step
  in the proof of `\label{cor:avcolC3Cx}`, alongside the repaired shifted-index identity.
* `Papers.«arxiv-2104.14172».erratum_chordal_delta_clique_counterexample`: $K_3$ counterexample to
  the non-clique parenthetical in the chordal $\Delta(G)$ proof (Section 5.1, line 739).

## Source correspondence

* Section 3 (`\label{lem:AddNode}`, line 384): `erratum_lem_AddNode_counterexample`,
  `erratum_lem_AddNode_repaired_fin_one`.
* Section 5.1 (chordal $\Delta(G)$ proof, line 739):
  `erratum_chordal_delta_clique_counterexample`.
* Section 5.2 (`\label{lem:12}`, lines 776–780, and lines 904, 919):
  `erratum_lem12_empty_four_counterexample`, `erratum_delta2_cycle4_edge_deletion_witness`,
  `erratum_lem12_bell_direction_counterexample`, `repaired_lem12_bell_lt`,
  `repaired_lem12_three_avgColorCount_lt`.
* Section 5.2 (`\label{cor:ncolkC3K1}`, lines 835–842, and `\label{cor:avcolC3Cx}`,
  lines 885–886): `paperAlpha`, `paperAlpha_def`, `erratum_cor_ncolkC3K1_counterexample`,
  `erratum_cor_avcolC3Cx_alpha_zero`, `erratum_cor_ncolkC3K1_repaired_five`.

## Formalization notes

* **Section 3 (`\label{lem:AddNode}`, line 384)**: Reindexing
  $\sum_{k=1}^n k S_{N(v), i}(G - v, k - 1)$ at line 402 drops the $k = 0$ term when $n = 1$
  ($G \simeq K_1$). Since $G - v$ has order $0$, $S_{\emptyset, 0}(\emptyset, 0) = 1$ contributes
  $1$ to the sum from $k = 0$, whereas the stated $k = 1 \dots n - 1$ sum evaluates to $0 \ne 1$.
  Repaired in `lem_AddNode_twoBell` (summing $k = 0 \dots n - 1$) and
  `lem_AddNode_twoBell_of_two_le` (for $n \ge 2$).
* **Section 5.2 (`\label{lem:12}`, lines 776–780, and downstream lines 904, 919)**:
  1. For $n = 4$ and $G = \overline{K_0}$, $\mathcal{A}(G \cup C_4) = \mathcal{A}(G \cup P_4) = 3$,
     so strict inequality fails; likewise, deleting an edge of $C_4$ ($\Delta(C_4) = 2$) produces
     $P_4$ with $\mathcal{A}(C_4) = \mathcal{A}(P_4) = 3$, contrary to the strict-decrease claim
     at each edge removal in lines 904 and 919.
  2. Line 780 states $\mathcal{B}(G \cup C_n) > \mathcal{B}(G \cup P_n)$ from $P_n \subseteq C_n$,
     which reverses the true direction $\mathcal{B}(G \cup C_n) < \mathcal{B}(G \cup P_n)$ valid
     for every finite graph $G$ and $n \ge 3$ (`repaired_lem12_bell_lt`).
* **Section 5.2 (`\label{cor:ncolkC3K1}`, lines 835–842, and `\label{cor:avcolC3Cx}`,
  lines 885–886)**: Reindexing the even and odd sums at lines 857–859 shifts the index by $1$
  and swaps the parity of the $-1$ offset; the literal formula `paperAlpha` evaluates to $0$ at
  $i = 0$ (both breaking the $n = 5, x = 5, k = 3$ identity $9 \ne 5$ and violating positivity
  required by `\label{thm:pro_avcolInfSum}` at line 889). Repaired by `tailTriangleDiffCoeff`.
* **Section 5.1 (chordal $\Delta(G)$ proof, line 739)**: The parenthetical asserting that
  $G[N_2(v) \cup \overline{N}_2(v) \cup \{v\}]$ is not a clique fails whenever $G = K_n$
  ($n \ge 3$), e.g. $G = K_3$, where $G[S] = K_3$ is a clique while $w = 1 \in S \setminus \{0\}$
  is still simplicial in $G[S]$.
-/

public section

namespace Papers.arxiv_2104_14172

open SimpleGraph
open scoped Nat Finset

section Helpers

private lemma bell_one_eq : Nat.bell 1 = 1 := by simp

private lemma bell_two_eq : Nat.bell 2 = 2 := by
  rw [Nat.bell_succ, ← Nat.range_succ_eq_Iic, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_zero]
  simp

private lemma bell_three_eq : Nat.bell 3 = 5 := by
  rw [Nat.bell_succ, ← Nat.range_succ_eq_Iic, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_zero]
  simp

private lemma bell_four_eq : Nat.bell 4 = 15 := by
  rw [Nat.bell_succ, ← Nat.range_succ_eq_Iic, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
  simp [bell_three_eq]

private def isoBotFinZeroSum {W : Type*} (H : SimpleGraph W) :
    ((⊥ : SimpleGraph (Fin 0)) ⊕g H) ≃g H where
  toFun := Sum.elim Fin.elim0 id
  invFun := Sum.inr
  left_inv := by rintro (i | y); exacts [Fin.elim0 i, rfl]
  right_inv _ := rfl
  map_rel_iff' := by
    rintro (i | a) <;> rintro (j | b)
    · exact Fin.elim0 i
    · exact Fin.elim0 i
    · exact Fin.elim0 j
    · rfl

private def isoSumBotFinZero {V : Type*} (G : SimpleGraph V) :
    (G ⊕g (⊥ : SimpleGraph (Fin 0))) ≃g G where
  toFun := Sum.elim id Fin.elim0
  invFun := Sum.inl
  left_inv := by rintro (x | i); exacts [rfl, Fin.elim0 i]
  right_inv _ := rfl
  map_rel_iff' := by
    rintro (a | i) <;> rintro (b | j)
    · rfl
    · exact Fin.elim0 j
    · exact Fin.elim0 i
    · exact Fin.elim0 i

private def isoSumComm {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) :
    (G ⊕g H) ≃g (H ⊕g G) where
  toEquiv := Equiv.sumComm V W
  map_rel_iff' := by
    rintro (a | b) <;> rintro (c | d) <;> simp

private lemma top_fin_one_eq_bot :
    (⊤ : SimpleGraph (Fin 1)) = (⊥ : SimpleGraph (Fin 1)) := by
  ext x y
  simp [Subsingleton.elim x y]

private def isoCycleThreeTop : cycleGraph 3 ≃g (⊤ : SimpleGraph (Fin 3)) where
  toEquiv := Equiv.refl (Fin 3)
  map_rel_iff' {u v} := by
    fin_cases u <;> fin_cases v <;> decide

private def isoSumCongr {V₁ V₂ W₁ W₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂} (e₁ : G₁ ≃g G₂) (e₂ : H₁ ≃g H₂) :
    (G₁ ⊕g H₁) ≃g (G₂ ⊕g H₂) where
  toEquiv := Equiv.sumCongr e₁.toEquiv e₂.toEquiv
  map_rel_iff' {x y} := by
    rcases x with x | x <;> rcases y with y | y
    · exact e₁.map_rel_iff
    · simp
    · simp
    · exact e₂.map_rel_iff

end Helpers

section ErratumAddNode

/-- Counterexample at order $n = 1$ for the $\mathcal{T}(G)$ formula in `lem:AddNode`: on
`G = (⊤ : SimpleGraph (Fin 1))` ($K_1$), $\mathcal{T}(G) = 1$, $\mathcal{T}(G - 0) = 0$, and the
sum over $k \in \{1, \dots, n - 1\}$ is empty (`0`), giving $1 \ne 0$. -/
theorem erratum_lem_AddNode_counterexample :
    let G : SimpleGraph (Fin 1) := ⊤
    let Gv := G.induce ({(0 : Fin 1)}ᶜ : Set (Fin 1))
    let Nv : Set ({(0 : Fin 1)}ᶜ : Set (Fin 1)) := Subtype.val ⁻¹' G.neighborSet 0
    let S := ∑ k ∈ Finset.Icc 1 (Nat.card (Fin 1) - 1),
      ∑ i ∈ Finset.range (Nat.card (G.neighborSet 0) + 1),
        (k * (k - i) + 1) * Gv.colorPartitionSubsetCount Nv i k
    G.graphicalTwoBell = 1 ∧ Gv.graphicalTwoBell = 0 ∧ S = 0 ∧
      G.graphicalTwoBell ≠ Gv.graphicalTwoBell + S := by
  intro G Gv Nv S
  have hemp : IsEmpty ({(0 : Fin 1)}ᶜ : Set (Fin 1)) := ⟨fun ⟨x, hx⟩ ↦ hx (Fin.eq_zero x)⟩
  have hG : G.graphicalTwoBell = 1 := by
    rw [show G = (⊤ : SimpleGraph (Fin 1)) from rfl, graphicalTwoBell_top, Nat.card_fin]
  have hGv : Gv.graphicalTwoBell = 0 := graphicalTwoBell_of_isEmpty
  have hIcc : Finset.Icc 1 (Nat.card (Fin 1) - 1) = ∅ := by
    rw [Nat.card_fin]
    decide
  have hS : S = 0 := by
    dsimp only [S]
    rw [hIcc, Finset.sum_empty]
  have hne : G.graphicalTwoBell ≠ Gv.graphicalTwoBell + S :=
    lem_AddNode_twoBell_one_counterexample
  exact ⟨hG, hGv, hS, hne⟩

/-- The repaired single-vertex $\mathcal{T}(G)$ identity (summing over $k = 0 \dots n - 1$) holds
on `G = (⊤ : SimpleGraph (Fin 1))`, where the `k = 0` term contributes `1`. -/
theorem erratum_lem_AddNode_repaired_fin_one :
    let G : SimpleGraph (Fin 1) := ⊤
    let Gv := G.induce ({(0 : Fin 1)}ᶜ : Set (Fin 1))
    let Nv : Set ({(0 : Fin 1)}ᶜ : Set (Fin 1)) := Subtype.val ⁻¹' G.neighborSet 0
    (∑ i ∈ Finset.range (Nat.card (G.neighborSet 0) + 1),
        (0 * (0 - i) + 1) * Gv.colorPartitionSubsetCount Nv i 0) = 1 ∧
      G.graphicalTwoBell =
        Gv.graphicalTwoBell +
          ∑ k ∈ Finset.range (Nat.card (Fin 1)),
            ∑ i ∈ Finset.range (Nat.card (G.neighborSet 0) + 1),
              (k * (k - i) + 1) * Gv.colorPartitionSubsetCount Nv i k := by
  intro G Gv Nv
  have hemp : IsEmpty ({(0 : Fin 1)}ᶜ : Set (Fin 1)) := ⟨fun ⟨x, hx⟩ ↦ hx (Fin.eq_zero x)⟩
  have hrep := lem_AddNode_twoBell G 0
  have hG : G.graphicalTwoBell = 1 := by
    rw [show G = (⊤ : SimpleGraph (Fin 1)) from rfl, graphicalTwoBell_top, Nat.card_fin]
  have hGv : Gv.graphicalTwoBell = 0 := graphicalTwoBell_of_isEmpty
  have hterm :
      (∑ i ∈ Finset.range (Nat.card (G.neighborSet 0) + 1),
        (0 * (0 - i) + 1) * Gv.colorPartitionSubsetCount Nv i 0) = 1 := by
    have hrep' := hrep
    rw [Nat.card_fin, Finset.sum_range_one] at hrep'
    change G.graphicalTwoBell = Gv.graphicalTwoBell + _ at hrep'
    rw [hG, hGv, zero_add] at hrep'
    exact hrep'.symm
  exact ⟨hterm, hrep⟩

end ErratumAddNode

section ErratumLem12

private lemma cycleGraph_four_graphicalBell : (cycleGraph 4).graphicalBell = 4 := by
  have hsum := graphicalBell_cycleGraph_sum_bot (W := Fin 0) (n := 4) (by omega)
  rw [(isoSumBotFinZero (cycleGraph 4)).graphicalBell_eq] at hsum
  have hIcc : Finset.Icc 1 (4 - 1) = {1, 2, 3} := by decide
  rw [hIcc, Nat.card_fin, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton] at hsum
  simp only [Finset.sum_range_one, Nat.choose_zero_right, add_zero, Nat.reduceSub, Nat.reduceAdd,
    bell_one_eq, bell_two_eq, bell_three_eq] at hsum
  omega

private lemma cycleGraph_four_graphicalTwoBell : (cycleGraph 4).graphicalTwoBell = 12 := by
  have hsum := graphicalTwoBell_cycleGraph_sum_bot (W := Fin 0) (n := 4) (by omega)
  rw [(isoSumBotFinZero (cycleGraph 4)).graphicalTwoBell_eq] at hsum
  have hIcc : Finset.Icc 1 (4 - 1) = {1, 2, 3} := by decide
  rw [hIcc, Nat.card_fin, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton] at hsum
  simp only [Finset.sum_range_one, Nat.choose_zero_right, add_zero, Nat.reduceSub, Nat.reduceAdd,
    bell_two_eq, bell_three_eq, bell_four_eq] at hsum
  omega

private lemma pathGraph_four_graphicalBell : (pathGraph 4).graphicalBell = 5 := by
  rw [graphicalBell_pathGraph (by omega)]
  exact bell_three_eq

private lemma cycleGraph_four_avgColorCount : (cycleGraph 4).avgColorCount = 3 := by
  rw [avgColorCount_def, cycleGraph_four_graphicalBell, cycleGraph_four_graphicalTwoBell]
  norm_num

private lemma pathGraph_four_avgColorCount : (pathGraph 4).avgColorCount = 3 := by
  rw [avgColorCount_pathGraph (by omega), show 4 - 1 = 3 by rfl, bell_three_eq, bell_four_eq]
  norm_num

/-- Counterexample to strict inequality in `lem:12` and to the strict-decrease edge-deletion
steps in the $\Delta(G) = 2$ proofs: for `G = (⊥ : SimpleGraph (Fin 0))` and `n = 4`, both
$\mathcal{A}(G \oplus_g C_4)$ and $\mathcal{A}(G \oplus_g P_4)$ equal `3`, and directly
$\mathcal{A}(C_4) = \mathcal{A}(P_4) = 3$. -/
theorem erratum_lem12_empty_four_counterexample :
    let G : SimpleGraph (Fin 0) := ⊥
    (G ⊕g cycleGraph 4).avgColorCount = 3 ∧
      (G ⊕g pathGraph 4).avgColorCount = 3 ∧
      ¬ (G ⊕g pathGraph 4).avgColorCount < (G ⊕g cycleGraph 4).avgColorCount ∧
      (cycleGraph 4).avgColorCount = 3 ∧
      (pathGraph 4).avgColorCount = 3 ∧
      ¬ (pathGraph 4).avgColorCount < (cycleGraph 4).avgColorCount := by
  intro G
  have hc4 : (cycleGraph 4).avgColorCount = 3 := cycleGraph_four_avgColorCount
  have hp4 : (pathGraph 4).avgColorCount = 3 := pathGraph_four_avgColorCount
  have hGc4 : (G ⊕g cycleGraph 4).avgColorCount = 3 := by
    rw [(isoBotFinZeroSum (cycleGraph 4)).avgColorCount_eq, hc4]
  have hGp4 : (G ⊕g pathGraph 4).avgColorCount = 3 := by
    rw [(isoBotFinZeroSum (pathGraph 4)).avgColorCount_eq, hp4]
  refine ⟨hGc4, hGp4, ?_, hc4, hp4, ?_⟩
  · rw [hGc4, hGp4]
    exact lt_irrefl 3
  · rw [hc4, hp4]
    exact lt_irrefl 3

/-- Witness for the $\Delta(G) = 2$ edge-deletion step on $C_4$: `cycleGraph 4` has maximum
degree `2`, deleting edge `{0, 3}` produces `pathGraph 4`, and $\mathcal{A}$ stays constant
(`3 = 3`) across that edge removal. -/
theorem erratum_delta2_cycle4_edge_deletion_witness :
    (cycleGraph 4).maxDegree = 2 ∧
      (cycleGraph 4).deleteEdges {s((0 : Fin 4), Fin.last 3)} = pathGraph 4 ∧
      ((cycleGraph 4).deleteEdges {s((0 : Fin 4), Fin.last 3)}).avgColorCount =
        (cycleGraph 4).avgColorCount := by
  have hdeg : ∀ v : Fin 4, (cycleGraph 4).degree v = 2 := by decide
  have hmax : (cycleGraph 4).maxDegree = 2 :=
    le_antisymm ((cycleGraph 4).maxDegree_le_of_forall_degree_le 2 (fun v ↦ (hdeg v).le))
      ((hdeg 0) ▸ (cycleGraph 4).degree_le_maxDegree 0)
  have hdel : (cycleGraph 4).deleteEdges {s((0 : Fin 4), Fin.last 3)} = pathGraph 4 := by
    simpa using deleteEdges_cycleGraph_zero_last 1
  refine ⟨hmax, hdel, ?_⟩
  rw [hdel, pathGraph_four_avgColorCount, cycleGraph_four_avgColorCount]

/-- Counterexamples to the reversed graphical-Bell inequality $\mathcal{B}(G \cup C_n) >
\mathcal{B}(G \cup P_n)$ in the proof of `lem:12`: both on `(G, n) = ((⊥ : SimpleGraph (Fin 0)), 4)`
($4 < 5$) and on `(G, n) = ((⊤ : SimpleGraph (Fin 1)), 3)` ($4 < 7$), we have
$\mathcal{B}(G \oplus_g C_n) < \mathcal{B}(G \oplus_g P_n)$. -/
theorem erratum_lem12_bell_direction_counterexample :
    let G₀ : SimpleGraph (Fin 0) := ⊥
    let G₁ : SimpleGraph (Fin 1) := ⊤
    (G₀ ⊕g cycleGraph 4).graphicalBell = 4 ∧
      (G₀ ⊕g pathGraph 4).graphicalBell = 5 ∧
      (G₀ ⊕g cycleGraph 4).graphicalBell < (G₀ ⊕g pathGraph 4).graphicalBell ∧
      (G₁ ⊕g cycleGraph 3).graphicalBell = 4 ∧
      (G₁ ⊕g pathGraph 3).graphicalBell = 7 ∧
      (G₁ ⊕g cycleGraph 3).graphicalBell < (G₁ ⊕g pathGraph 3).graphicalBell := by
  intro G₀ G₁
  have h0c : (G₀ ⊕g cycleGraph 4).graphicalBell = 4 := by
    rw [(isoBotFinZeroSum (cycleGraph 4)).graphicalBell_eq, cycleGraph_four_graphicalBell]
  have h0p : (G₀ ⊕g pathGraph 4).graphicalBell = 5 := by
    rw [(isoBotFinZeroSum (pathGraph 4)).graphicalBell_eq, pathGraph_four_graphicalBell]
  have h1c_iso : (G₁ ⊕g cycleGraph 3) ≃g (cycleGraph 3 ⊕g (⊥ : SimpleGraph (Fin 1))) := by
    dsimp only [G₁]
    rw [top_fin_one_eq_bot]
    exact isoSumComm (⊥ : SimpleGraph (Fin 1)) (cycleGraph 3)
  have h1p_iso : (G₁ ⊕g pathGraph 3) ≃g (pathGraph 3 ⊕g (⊥ : SimpleGraph (Fin 1))) := by
    dsimp only [G₁]
    rw [top_fin_one_eq_bot]
    exact isoSumComm (⊥ : SimpleGraph (Fin 1)) (pathGraph 3)
  have h1c : (G₁ ⊕g cycleGraph 3).graphicalBell = 4 := by
    rw [h1c_iso.graphicalBell_eq]
    have hsum := graphicalBell_cycleGraph_sum_bot (W := Fin 1) (n := 3) (by omega)
    have hIcc : Finset.Icc 1 (3 - 1) = {1, 2} := by decide
    rw [hIcc, Nat.card_fin, Finset.sum_pair (by decide)] at hsum
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.choose_zero_right,
      Nat.choose_self, Nat.reduceAdd, Nat.reduceSub, bell_one_eq, bell_two_eq,
      bell_three_eq] at hsum
    omega
  have h1p : (G₁ ⊕g pathGraph 3).graphicalBell = 7 := by
    rw [h1p_iso.graphicalBell_eq, graphicalBell_pathGraph_sum_bot (W := Fin 1) (n := 3) (by omega),
      Nat.card_fin, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
    simp [bell_three_eq]
  exact ⟨h0c, h0p, by omega, h1c, h1p, by omega⟩

/-- Corrected graphical-Bell direction for the proof of `lem:12`: for every finite graph `G`
and every `n ≥ 3`, $\mathcal{B}(G \oplus_g C_n) < \mathcal{B}(G \oplus_g P_n)$. -/
theorem repaired_lem12_bell_lt {V : Type*} [Finite V] (G : SimpleGraph V) {n : ℕ}
    (hn : 3 ≤ n) :
    (G ⊕g cycleGraph n).graphicalBell < (G ⊕g pathGraph n).graphicalBell := by
  rw [(isoSumComm G (cycleGraph n)).graphicalBell_eq,
    (isoSumComm G (pathGraph n)).graphicalBell_eq]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  cases m with
  | zero =>
    rw [zero_add]
    have hrec := graphicalBell_cycleGraph_three_sum G
    have hpos : 0 < (pathGraph 2 ⊕g G).graphicalBell := graphicalBell_pos
    omega
  | succ k =>
    rw [show k + 1 + 3 = k + 4 by omega]
    have hrec := graphicalBell_cycleGraph_add_four_sum k G
    have hpos : 0 < (cycleGraph (k + 3) ⊕g G).graphicalBell := graphicalBell_pos
    omega

private def isoPathGraphThreeSumInduceComplLast {V : Type*} (G : SimpleGraph V) :
    ((pathGraph 3 ⊕g G).induce ({Sum.inl (Fin.last 2)}ᶜ : Set (Fin 3 ⊕ V))) ≃g
      pathGraph 2 ⊕g G where
  toFun := fun
    | ⟨Sum.inl x, hx⟩ => Sum.inl ⟨x.val, by
        have hxlt : x.val < 3 := x.isLt
        have hx2 : x.val ≠ 2 := fun h ↦ hx (congrArg Sum.inl (Fin.ext h))
        omega⟩
    | ⟨Sum.inr v, _⟩ => Sum.inr v
  invFun := fun
    | Sum.inl y => ⟨Sum.inl y.castSucc, fun h ↦ (Fin.castSucc_lt_last y).ne (Sum.inl.inj h)⟩
    | Sum.inr v => ⟨Sum.inr v, Sum.inr_ne_inl⟩
  left_inv := by
    rintro ⟨x | v, h⟩
    · apply Subtype.ext; apply congrArg Sum.inl; ext; rfl
    · rfl
  right_inv := by
    rintro (y | v)
    · apply congrArg Sum.inl; ext; rfl
    · rfl
  map_rel_iff' {x y} := by
    rcases x with ⟨a | u, ha⟩ <;> rcases y with ⟨b | v, hb⟩
    · simp [pathGraph_adj]
    · simp
    · simp
    · simp

/-- For `n = 3`, strict inequality $\mathcal{A}(G \oplus_g P_3) < \mathcal{A}(G \oplus_g C_3)$
holds unconditionally for every finite graph `G`. -/
theorem repaired_lem12_three_avgColorCount_lt {V : Type*} [Finite V] (G : SimpleGraph V) :
    (G ⊕g pathGraph 3).avgColorCount < (G ⊕g cycleGraph 3).avgColorCount := by
  rw [(isoSumComm G (pathGraph 3)).avgColorCount_eq,
    (isoSumComm G (cycleGraph 3)).avgColorCount_eq]
  have hnb : (pathGraph 3 ⊕g G).neighborSet (Sum.inl (Fin.last 2)) = {Sum.inl 1} := by
    ext x
    rcases x with u | v
    · simp only [mem_neighborSet, sum_adj_inl, pathGraph_adj, Fin.val_last,
        Set.mem_singleton_iff, Sum.inl.injEq, Fin.ext_iff, Fin.val_one]
      have hu : u.val < 3 := u.isLt
      omega
    · simp only [mem_neighborSet, Set.mem_singleton_iff, Sum.inr_ne_inl, iff_false]
      exact fun h ↦ not_adj_sum_inl_inr (G := pathGraph 3) (H := G) (Fin.last 2) v h.symm
  have hcard : Nat.card ((pathGraph 3 ⊕g G).neighborSet (Sum.inl (Fin.last 2))) ≤ 4 := by
    rw [hnb, Nat.card_unique]
    omega
  have hlt := avgColorCount_induce_compl_lt_of_ncard_neighborSet_le_four
    (pathGraph 3 ⊕g G) (Sum.inl (Fin.last 2)) hcard
  rw [(isoPathGraphThreeSumInduceComplLast G).avgColorCount_eq] at hlt
  have hB := graphicalBell_cycleGraph_three_sum G
  have hT := graphicalTwoBell_cycleGraph_three_sum G
  rw [avgColorCount_lt_avgColorCount_iff] at hlt ⊢
  nlinarith

end ErratumLem12

section ErratumCorNcolk

/-- Literal $\alpha_i$ coefficient from `cor:ncolkC3K1` and the proof of `cor:avcolC3Cx`:
$\binom{x - 3}{i} - 1$ for even `i`, and $\binom{x - 3}{i}$ for odd `i`. -/
def paperAlpha (x i : ℕ) : ℕ :=
  if Even i then (x - 3).choose i - 1 else (x - 3).choose i

/-- Definitional expansion of `Papers.«arxiv-2104.14172».paperAlpha`. -/
lemma paperAlpha_def (x i : ℕ) :
    paperAlpha x i = if Even i then (x - 3).choose i - 1 else (x - 3).choose i := by rfl

/-- At `i = 0`, the literal formula `paperAlpha x 0` always vanishes (`0`), failing the strict
positivity condition needed when applying `thm:pro_avcolInfSum` in `cor:avcolC3Cx`. -/
theorem erratum_cor_avcolC3Cx_alpha_zero (x : ℕ) : paperAlpha x 0 = 0 := by
  simp [paperAlpha_def]

private lemma colorPartitionCount_cycle3_sum_bot2_three :
    (cycleGraph 3 ⊕g (⊥ : SimpleGraph (Fin 2))).colorPartitionCount 3 = 9 := by
  have he : (cycleGraph 3 ⊕g (⊥ : SimpleGraph (Fin 2))) ≃g
      ((⊤ : SimpleGraph (Fin 3)) ⊕g (⊥ : SimpleGraph (Fin 2))) :=
    isoSumCongr isoCycleThreeTop Iso.refl
  rw [he.colorPartitionCount_eq, colorPartitionCount_top_sum_bot_of_le (by simp),
    Nat.card_fin, Nat.card_fin]
  have hs0 : (2 : ℕ).stirlingSecond 0 = 0 := rfl
  have hs1 : (2 : ℕ).stirlingSecond 1 = 1 := rfl
  have hs2 : (2 : ℕ).stirlingSecond 2 = 1 := rfl
  have hs3 : (2 : ℕ).stirlingSecond 3 = 0 := rfl
  simp [Finset.sum_range_succ, hs0, hs1, hs2, hs3]

private lemma colorPartitionCount_cycle5_three :
    (cycleGraph 5).colorPartitionCount 3 = 5 := by
  have h5 := colorPartitionCount_cycleGraph_of_four_le (n := 5) (by omega) 3
  have h4 := colorPartitionCount_cycleGraph_of_four_le (n := 4) (by omega) 3
  rw [show 5 - 1 = 4 by rfl] at h5
  rw [show 4 - 1 = 3 by rfl] at h4
  have hc3 : (cycleGraph 3).colorPartitionCount 3 = 1 := by
    rw [isoCycleThreeTop.colorPartitionCount_eq, colorPartitionCount_top, Nat.card_fin]
    simp
  have hp4 : (pathGraph 4).colorPartitionCount 3 = 3 := by
    rw [colorPartitionCount_pathGraph (by omega)]
    decide
  have hp5 : (pathGraph 5).colorPartitionCount 3 = 7 := by
    rw [colorPartitionCount_pathGraph (by omega)]
    decide
  omega

/-- Counterexample to `cor:ncolkC3K1` at `(n, x, k) = (5, 5, 3)`: `paperAlpha 5 0 = 0`,
$S(C_3 \oplus_g 2 K_1, 3) = 9$, and $S(C_5 \oplus_g 0 K_1, 3) = 5$, so the literal RHS sum equals
`5` while the LHS equals `9` (`9 ≠ 5`). -/
theorem erratum_cor_ncolkC3K1_counterexample :
    paperAlpha 5 0 = 0 ∧
      (cycleGraph 3 ⊕g (⊥ : SimpleGraph (Fin 2))).colorPartitionCount 3 = 9 ∧
      (cycleGraph 5 ⊕g (⊥ : SimpleGraph (Fin 0))).colorPartitionCount 3 = 5 ∧
      (cycleGraph 5 ⊕g (⊥ : SimpleGraph (Fin 0))).colorPartitionCount 3 +
          ∑ i ∈ Finset.Icc 0 (5 - 5),
            paperAlpha 5 i *
              (tailTriangleGraph (i + 4) ⊕g (⊥ : SimpleGraph (Fin 0))).colorPartitionCount 3 =
          5 ∧
      (cycleGraph 3 ⊕g (⊥ : SimpleGraph (Fin 2))).colorPartitionCount 3 ≠
        (cycleGraph 5 ⊕g (⊥ : SimpleGraph (Fin 0))).colorPartitionCount 3 +
          ∑ i ∈ Finset.Icc 0 (5 - 5),
            paperAlpha 5 i *
              (tailTriangleGraph (i + 4) ⊕g
                (⊥ : SimpleGraph (Fin 0))).colorPartitionCount 3 := by
  have halpha : paperAlpha 5 0 = 0 := erratum_cor_avcolC3Cx_alpha_zero 5
  have hL : (cycleGraph 3 ⊕g (⊥ : SimpleGraph (Fin 2))).colorPartitionCount 3 = 9 :=
    colorPartitionCount_cycle3_sum_bot2_three
  have hR5 : (cycleGraph 5 ⊕g (⊥ : SimpleGraph (Fin 0))).colorPartitionCount 3 = 5 := by
    rw [(isoSumBotFinZero (cycleGraph 5)).colorPartitionCount_eq]
    exact colorPartitionCount_cycle5_three
  have hIcc : Finset.Icc 0 (5 - 5) = {0} := by decide
  have hRHS :
      (cycleGraph 5 ⊕g (⊥ : SimpleGraph (Fin 0))).colorPartitionCount 3 +
          ∑ i ∈ Finset.Icc 0 (5 - 5),
            paperAlpha 5 i *
              (tailTriangleGraph (i + 4) ⊕g (⊥ : SimpleGraph (Fin 0))).colorPartitionCount 3 =
          5 := by
    rw [hIcc, Finset.sum_singleton, halpha, zero_mul, add_zero, hR5]
  have hne :
      (cycleGraph 3 ⊕g (⊥ : SimpleGraph (Fin 2))).colorPartitionCount 3 ≠
        (cycleGraph 5 ⊕g (⊥ : SimpleGraph (Fin 0))).colorPartitionCount 3 +
          ∑ i ∈ Finset.Icc 0 (5 - 5),
            paperAlpha 5 i *
              (tailTriangleGraph (i + 4) ⊕g
                (⊥ : SimpleGraph (Fin 0))).colorPartitionCount 3 := by
    rw [hL, hRHS]
    decide
  exact ⟨halpha, hL, hR5, hRHS, hne⟩

/-- Repaired evaluation of `cor:ncolkC3K1` at `(n, x, k) = (5, 5, 3)` using
`tailTriangleDiffCoeff`: `tailTriangleDiffCoeff 5 0 = 2`, $S(Q_4, 3) = 2$, and `9 = 5 + 2 * 2`. -/
theorem erratum_cor_ncolkC3K1_repaired_five :
    tailTriangleDiffCoeff 5 0 = 2 ∧
      (tailTriangleGraph 4 ⊕g (⊥ : SimpleGraph (Fin 0))).colorPartitionCount 3 = 2 ∧
      (cycleGraph 3 ⊕g (⊥ : SimpleGraph (Fin (5 - 3)))).colorPartitionCount 3 =
        (cycleGraph 5 ⊕g (⊥ : SimpleGraph (Fin (5 - 5)))).colorPartitionCount 3 +
          ∑ i ∈ Finset.range (5 - 4),
            tailTriangleDiffCoeff 5 i *
              (tailTriangleGraph (i + 4) ⊕g
                (⊥ : SimpleGraph (Fin (5 - 5)))).colorPartitionCount 3 := by
  have hcoeff : tailTriangleDiffCoeff 5 0 = 2 := by
    rw [tailTriangleDiffCoeff_def]
    decide
  have hQ4 : (tailTriangleGraph 4 ⊕g (⊥ : SimpleGraph (Fin 0))).colorPartitionCount 3 = 2 := by
    have hp := colorPartitionCount_pathGraph_sum_eq_tailTriangleGraph_add (n := 4) (by omega)
      (⊥ : SimpleGraph (Fin 0)) 3
    rw [(isoSumBotFinZero (pathGraph 4)).colorPartitionCount_eq,
      (isoSumBotFinZero (pathGraph 3)).colorPartitionCount_eq,
      colorPartitionCount_pathGraph (by omega),
      colorPartitionCount_pathGraph (by omega)] at hp
    simp only [Nat.reduceEqDiff, ↓reduceIte, Nat.reduceSub] at hp
    have hs4 : (3 : ℕ).stirlingSecond 2 = 3 := by decide
    have hs3 : (2 : ℕ).stirlingSecond 2 = 1 := by decide
    omega
  exact ⟨hcoeff, hQ4,
    colorPartitionCount_cycleGraph_three_sum_bot_eq_add_sum_tailTriangleGraph
      (by omega) ⟨2, rfl⟩ (by omega) 3⟩

end ErratumCorNcolk

section ErratumChordalDelta

/-- Counterexample to the parenthetical claim "(since it is also a triangulated graph which is not
a clique)" in the chordal $\Delta(G)$ proof: on $G = K_3$ (`(⊤ : SimpleGraph (Fin 3))`) with
maximum-degree vertex `v₀ = 0`, `N₂ ∪ M₂` is nonempty, `S := insert 0 (N₂ ∪ M₂) = Set.univ`, and
`G.induce S = ⊤` (a clique), while `1 ∈ S \ {0}` is simplicial in `G.induce S`. -/
theorem erratum_chordal_delta_clique_counterexample :
    let G : SimpleGraph (Fin 3) := ⊤
    let N₂ : Set (Fin 3) := {x | G.Adj 0 x ∧ G.degree x ≠ 1}
    let M₂ : Set (Fin 3) := {x | x ≠ 0 ∧ ¬ G.Adj 0 x ∧ G.degree x ≠ 0}
    let S : Set (Fin 3) := insert 0 (N₂ ∪ M₂)
    G.IsChordal ∧ IsTriangulated G ∧ G.degree 0 = G.maxDegree ∧
      (N₂ ∪ M₂).Nonempty ∧ S = Set.univ ∧ G.induce S = ⊤ ∧
      (1 : Fin 3) ∈ S \ {0} ∧
      ∃ h1 : (1 : Fin 3) ∈ S, (G.induce S).IsSimplicial ⟨1, h1⟩ := by
  intro G N₂ M₂ S
  have hchord : G.IsChordal := isChordal_top
  have htri : IsTriangulated G := isTriangulated_iff_isChordal.mpr hchord
  have hdeg : ∀ v : Fin 3, G.degree v = 2 := by decide
  have hmax : G.degree 0 = G.maxDegree := by
    have hle := G.maxDegree_le_of_forall_degree_le 2 (fun v ↦ (hdeg v).le)
    have hge := (hdeg 0) ▸ G.degree_le_maxDegree 0
    rw [hdeg 0]
    omega
  have h1N₂ : (1 : Fin 3) ∈ N₂ := by
    refine ⟨by decide, ?_⟩
    rw [hdeg 1]
    decide
  have h2N₂ : (2 : Fin 3) ∈ N₂ := by
    refine ⟨by decide, ?_⟩
    rw [hdeg 2]
    decide
  have hne : (N₂ ∪ M₂).Nonempty := ⟨1, Or.inl h1N₂⟩
  have hS : S = Set.univ := by
    refine Set.eq_univ_iff_forall.mpr fun x ↦ ?_
    fin_cases x
    · exact Set.mem_insert 0 (N₂ ∪ M₂)
    · exact Set.mem_insert_of_mem 0 (Or.inl h1N₂)
    · exact Set.mem_insert_of_mem 0 (Or.inl h2N₂)
  have hStop : G.induce S = ⊤ := by
    ext ⟨x, _⟩ ⟨y, _⟩
    simp [G]
  have h1S : (1 : Fin 3) ∈ S := hS ▸ Set.mem_univ 1
  have h1sdiff : (1 : Fin 3) ∈ S \ {0} := ⟨h1S, by decide⟩
  have h1simp : (G.induce S).IsSimplicial ⟨1, h1S⟩ := by
    rw [hStop]
    exact isSimplicial_top _
  exact ⟨hchord, htri, hmax, hne, hS, hStop, h1sdiff, ⟨h1S, h1simp⟩⟩

end ErratumChordalDelta

end Papers.arxiv_2104_14172
