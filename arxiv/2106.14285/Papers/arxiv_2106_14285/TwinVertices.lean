module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Prabhu, V. Manimozhi, M. Arulperumjothi,
   Sandi Klavžar, "Twin Vertices in Fault-Tolerant Metric Sets and Fault-Tolerant Metric
   Dimension of Multistage Interconnection Networks", arXiv:2106.14285,
   https://arxiv.org/abs/2106.14285. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.FaultTolerantMetric
public import Mathlib.Combinatorics.SimpleGraph.Hasse

/-!
# Twin Vertices and Fault-Tolerant Metric Dimension

This module formalizes the general twin-vertex theory for fault-tolerant resolving sets from
Section 2 of S. Prabhu, V. Manimozhi, M. Arulperumjothi, and Sandi Klavžar, *"Twin Vertices in
Fault-Tolerant Metric Sets and Fault-Tolerant Metric Dimension of Multistage Interconnection
Networks"* (`arXiv:2106.14285`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2106_14285.mem_of_isTwinVertex_of_isFaultTolerantMetricGenerator`: every twin
  vertex of `G` belongs to every fault-tolerant metric generator of `G`.
* `Papers.arxiv_2106_14285.ncard_twinVertices_le_faultTolerantMetricDim`: on any finite simple
  graph `G`, `G.twinVertices.ncard ≤ G.faultTolerantMetricDim`.
* `Papers.arxiv_2106_14285.isFaultTolerantMetricGenerator_compl_singleton_of_not_isTwinVertex`:
  in a connected graph `G`, if `u` is not a twin vertex, then `{u}ᶜ` is a fault-tolerant metric
  generator of `G`.
* `Papers.arxiv_2106_14285.faultTolerantMetricDim_eq_card_iff`: on a finite connected graph `G`,
  `G.faultTolerantMetricDim = Fintype.card V` if and only if every vertex of `G` is a twin vertex.
* `Papers.arxiv_2106_14285.cycleGraph_four_connected_and_dim`,
  `Papers.arxiv_2106_14285.pathGraph_three_connected_and_dim_lt`: non-vacuity and sharpness
  witnesses on `cycleGraph 4` and `pathGraph 3`.

## Source correspondence

* Source `BBN-revised.tex` (``):
  * ``: `mem_of_isTwinVertex_of_isFaultTolerantMetricGenerator`,
    `ncard_twinVertices_le_faultTolerantMetricDim`.
  * ``: `isFaultTolerantMetricGenerator_compl_singleton_of_not_isTwinVertex`,
    `faultTolerantMetricDim_eq_card_iff`.
  * Non-vacuity and sharpness witnesses: `cycleGraph_four_connected_and_dim`,
    `pathGraph_three_connected_and_dim_lt`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2106_14285

/-- Every twin vertex of a simple graph `G` belongs to every fault-tolerant metric generator
of `G`. -/
theorem mem_of_isTwinVertex_of_isFaultTolerantMetricGenerator {V : Type*} {G : SimpleGraph V}
    {u : V} {S : Set V} (hu : G.IsTwinVertex u) (hS : G.IsFaultTolerantMetricGenerator S) :
    u ∈ S :=
  hS.twinVertices_subset ((G.mem_twinVertices u).mpr hu)

/-- On any finite simple graph `G`, the number of twin vertices is at most the fault-tolerant
metric dimension of `G`. -/
theorem ncard_twinVertices_le_faultTolerantMetricDim {V : Type*} [Finite V] (G : SimpleGraph V) :
    G.twinVertices.ncard ≤ G.faultTolerantMetricDim :=
  G.ncard_twinVertices_le_faultTolerantMetricDim

private lemma exists_dist_ne_of_not_isTwinVertex {V : Type*} {G : SimpleGraph V} {u v : V}
    (hu : ¬ G.IsTwinVertex u) (huv : u ≠ v) :
    ∃ y : V, y ≠ u ∧ y ≠ v ∧ G.dist y u ≠ G.dist y v := by
  rw [SimpleGraph.isTwinVertex_def] at hu
  push Not at hu
  have hnot := hu v
  rw [SimpleGraph.isTwin_iff_forall_adj_of_ne] at hnot
  push Not at hnot
  obtain ⟨y, hyu, hyv, hadj⟩ := hnot huv
  refine ⟨y, hyu, hyv, fun hdist ↦ ?_⟩
  have h1 : G.dist y u = 1 ↔ G.dist y v = 1 := by rw [hdist]
  rw [SimpleGraph.dist_eq_one_iff_adj, SimpleGraph.dist_eq_one_iff_adj,
    G.adj_comm y u, G.adj_comm y v] at h1
  tauto

/-- In a connected simple graph `G`, if `u` is not a twin vertex, then `{u}ᶜ` is a fault-tolerant
metric generator of `G`. -/
theorem isFaultTolerantMetricGenerator_compl_singleton_of_not_isTwinVertex {V : Type*}
    {G : SimpleGraph V} (hconn : G.Connected) {u : V} (hu : ¬ G.IsTwinVertex u) :
    G.IsFaultTolerantMetricGenerator ({u}ᶜ : Set V) := by
  rw [hconn.isFaultTolerantMetricGenerator_iff_exists_two_dist]
  intro a b hab
  by_cases hau : a = u
  · subst hau
    obtain ⟨y, hyu, hyb, hdist⟩ := exists_dist_ne_of_not_isTwinVertex hu hab
    refine ⟨b, hab.symm, y, hyu, hyb.symm, ?_, hdist⟩
    rw [SimpleGraph.dist_self]
    exact (hconn.pos_dist_of_ne hab.symm).ne.symm
  · by_cases hbu : b = u
    · subst hbu
      obtain ⟨y, hyu, hya, hdist⟩ := exists_dist_ne_of_not_isTwinVertex hu hab.symm
      refine ⟨a, hau, y, hyu, hya.symm, ?_, hdist.symm⟩
      rw [SimpleGraph.dist_self]
      exact (hconn.pos_dist_of_ne hab).ne
    · refine ⟨a, hau, b, hbu, hab, ?_, ?_⟩
      · rw [SimpleGraph.dist_self]
        exact (hconn.pos_dist_of_ne hab).ne
      · rw [SimpleGraph.dist_self]
        exact (hconn.pos_dist_of_ne hab.symm).ne.symm

/-- A finite connected simple graph has fault-tolerant metric dimension equal to its number of
vertices if and only if every vertex is a twin vertex. -/
theorem faultTolerantMetricDim_eq_card_iff {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) :
    G.faultTolerantMetricDim = Fintype.card V ↔ ∀ v : V, G.IsTwinVertex v := by
  classical
  refine ⟨fun hdim ↦ ?_, fun hall ↦ ?_⟩
  · by_contra hnot
    obtain ⟨u, hu⟩ := not_forall.mp hnot
    have hgen : G.IsFaultTolerantMetricGenerator ((Finset.univ.erase u : Finset V) : Set V) := by
      have hcoe : ((Finset.univ.erase u : Finset V) : Set V) = ({u}ᶜ : Set V) := by
        ext x; simp
      rw [hcoe]
      exact isFaultTolerantMetricGenerator_compl_singleton_of_not_isTwinVertex hconn hu
    have hle : G.faultTolerantMetricDim ≤ (Finset.univ.erase u).card :=
      G.faultTolerantMetricDim_le_of_isFaultTolerantMetricGenerator hgen
    have hcard : (Finset.univ.erase u).card = Fintype.card V - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ]
    have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨u⟩
    omega
  · apply le_antisymm G.faultTolerantMetricDim_le_card
    have huniv : G.twinVertices = Set.univ :=
      Set.eq_univ_iff_forall.mpr fun v ↦ (G.mem_twinVertices v).mpr (hall v)
    calc Fintype.card V = (Set.univ : Set V).ncard := by
          rw [Set.ncard_univ, Nat.card_eq_fintype_card]
      _ = G.twinVertices.ncard := by rw [huniv]
      _ ≤ G.faultTolerantMetricDim := ncard_twinVertices_le_faultTolerantMetricDim G

/-- Non-vacuity and sharpness witness on the 4-cycle `cycleGraph 4`: a connected non-complete
graph in which every vertex is a twin vertex and the fault-tolerant metric dimension equals `4`. -/
theorem cycleGraph_four_connected_and_dim :
    (SimpleGraph.cycleGraph 4).Connected ∧
      (SimpleGraph.cycleGraph 4).faultTolerantMetricDim = 4 := by
  have hconn : (SimpleGraph.cycleGraph 4).Connected :=
    SimpleGraph.connected_cycleGraph_add_one (n := 3)
  refine ⟨hconn, ?_⟩
  have hall : ∀ v : Fin 4, (SimpleGraph.cycleGraph 4).IsTwinVertex v := by
    intro v
    refine ⟨v + 2, Or.inl ⟨?_, Set.ext fun w ↦ ?_⟩⟩
    · fin_cases v <;> decide
    · simp only [SimpleGraph.mem_neighborSet, SimpleGraph.cycleGraph_adj]
      fin_cases v <;> fin_cases w <;> decide
  simpa using (faultTolerantMetricDim_eq_card_iff hconn).mpr hall

/-- Sharpness witness on the 3-vertex path `pathGraph 3`: a connected graph containing a non-twin
vertex has fault-tolerant metric dimension strictly less than `3`. -/
theorem pathGraph_three_connected_and_dim_lt :
    (SimpleGraph.pathGraph 3).Connected ∧
      (SimpleGraph.pathGraph 3).faultTolerantMetricDim < 3 := by
  have hconn : (SimpleGraph.pathGraph 3).Connected :=
    SimpleGraph.connected_pathGraph_add_one 2
  refine ⟨hconn, ?_⟩
  have hnot : ¬ (SimpleGraph.pathGraph 3).IsTwinVertex 1 := by
    rintro ⟨v, hfv | htv⟩
    · have hne : (1 : Fin 3) ≠ v := hfv.ne
      have heq : ∀ w : Fin 3,
          (SimpleGraph.pathGraph 3).Adj 1 w ↔ (SimpleGraph.pathGraph 3).Adj v w := fun w ↦ by
        simpa [SimpleGraph.mem_neighborSet] using Set.ext_iff.mp hfv.2 w
      fin_cases v
      · exact absurd ((heq 2).mp (by decide)) (by decide)
      · exact hne rfl
      · exact absurd ((heq 0).mp (by decide)) (by decide)
    · have hne : (1 : Fin 3) ≠ v := htv.ne
      have heq : ∀ w : Fin 3,
          (w = 1 ∨ (SimpleGraph.pathGraph 3).Adj 1 w) ↔
            (w = v ∨ (SimpleGraph.pathGraph 3).Adj v w) := fun w ↦ by
        simpa [SimpleGraph.mem_closedNeighborSet] using Set.ext_iff.mp htv.2 w
      fin_cases v
      · exact absurd ((heq 2).mp (Or.inr (by decide))) (by decide)
      · exact hne rfl
      · exact absurd ((heq 0).mp (Or.inr (by decide))) (by decide)
  have hle : (SimpleGraph.pathGraph 3).faultTolerantMetricDim ≤ 3 := by
    simpa using (SimpleGraph.pathGraph 3).faultTolerantMetricDim_le_card
  have hne : (SimpleGraph.pathGraph 3).faultTolerantMetricDim ≠ 3 := fun heq ↦
    hnot (((faultTolerantMetricDim_eq_card_iff hconn).mp (by simpa using heq)) 1)
  omega

end Papers.arxiv_2106_14285
