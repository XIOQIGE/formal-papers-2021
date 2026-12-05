module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alain Hertz, Hadrien Mélot, Sébastien
   Bonte, Gauvain Devillez, Pierre Hauweele, "Upper bounds on the average number of colors in
   the non-equivalent colorings of a graph", arXiv:2105.01120v1,
   https://arxiv.org/abs/2105.01120, DOI: https://doi.org/10.1007/s00373-023-02637-9. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_01120.Basic
public import Papers.arxiv_2105_01120.ComponentSplit

import PaperLib.Combinatorics.SimpleGraph.GraphicalBell.DisjointUnion
import PaperLib.Combinatorics.SimpleGraph.GraphicalBell.Families
import PaperLib.Combinatorics.SimpleGraph.GraphicalBell.Inequalities
import PaperLib.Combinatorics.SimpleGraph.GraphicalBell.Join
import PaperLib.Combinatorics.SimpleGraph.GraphicalBell.Operations
import TauCeti.Combinatorics.SimpleGraph.Sum

/-!
# Tight Upper Bounds on Average Color Count for General Graphs and $\Delta \in \{n - 1, n - 2, 1\}$

General complete-graph upper bound on `SimpleGraph.avgColorCount` (``), the
$\Delta(G) = n - 1$ corollary via universal-vertex peeling, the Hertz–Mélot (2016) lower bound
$\mathcal{B}(G) \ge n$ and tight $\Delta(G) = n - 2$ bound $\mathcal{A}(G) \le (n^2 - n + 1) / n$,
and the tight $\Delta(G) = 1$ bound (``) from `arXiv:2105.01120v1`.
All results are proved under the standard Lean axioms.

## Main declarations

- `avgColorCount_le_card_and_eq_iff_iso_top`, `maxDegree_top_fin`,
  `avgColorCount_le_card_of_maxDegree_eq_sub_one`.
- `graphicalTwoBell_le_sub_one_mul_graphicalBell_add_one`,
  `graphicalBell_ge_card_of_maxDegree_eq_sub_two`, `avgColorCount_le_of_maxDegree_eq_sub_two`.
- `avgColorCount_le_of_maxDegree_eq_one`, `maxDegreeBounds_witness`.

## Source correspondence

Corresponds to `avcolUB.tex` (`arXiv:2105.01120v1`, Section 4,
lines 508–555): `` (lines 508–518), $\Delta = n - 1$ corollary (lines 520–524),
$\Delta = n - 2$ bound (lines 528–543), and `` (lines 546–555).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2105_01120

open SimpleGraph

section GeneralAndSubOne

/-- For every finite simple graph `G` of order `n = Nat.card V`, `G.avgColorCount ≤ n`, with
equality if and only if `G` is isomorphic to the complete graph `⊤ : SimpleGraph (Fin n)`. -/
theorem avgColorCount_le_card_and_eq_iff_iso_top {V : Type*} [Finite V] (G : SimpleGraph V) :
    G.avgColorCount ≤ (Nat.card V : ℚ) ∧ (G.avgColorCount = (Nat.card V : ℚ) ↔
      Nonempty (G ≃g (⊤ : SimpleGraph (Fin (Nat.card V))))) := by
  refine ⟨G.avgColorCount_le_card, G.avgColorCount_eq_card_iff.trans ⟨?_, ?_⟩⟩
  · rintro rfl; exact ⟨{ toEquiv := Finite.equivFin V
                         map_rel_iff' := by simp [(Finite.equivFin V).injective.eq_iff] }⟩
  · rintro ⟨e⟩; ext u v; simp [← e.map_adj_iff, e.injective.eq_iff]

/-- The complete graph `⊤ : SimpleGraph (Fin n)` (`1 ≤ n`) has maximum degree `n - 1`. -/
theorem maxDegree_top_fin {n : ℕ} (hn : 1 ≤ n) :
    (⊤ : SimpleGraph (Fin n)).maxDegree = n - 1 := by
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  refine IsRegularOfDegree.maxDegree_eq (G := (⊤ : SimpleGraph (Fin n))) fun v ↦ ?_
  rw [← card_neighborFinset_eq_degree, show (⊤ : SimpleGraph (Fin n)).neighborFinset v =
    Finset.univ.erase v by ext w; simp [eq_comm],
    Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]

/-- For every nonempty finite simple graph `G` of order `n = Fintype.card V` and maximum degree
`G.maxDegree = n - 1`, `G.avgColorCount ≤ n`, with equality if and only if `G` is isomorphic to
`⊤ : SimpleGraph (Fin n)`. -/
theorem avgColorCount_le_card_of_maxDegree_eq_sub_one {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hmax : G.maxDegree = Fintype.card V - 1) :
    G.avgColorCount ≤ (Fintype.card V : ℚ) ∧ (G.avgColorCount = (Fintype.card V : ℚ) ↔
      Nonempty (G ≃g (⊤ : SimpleGraph (Fin (Fintype.card V))))) := by
  obtain ⟨v, hv_max⟩ := G.exists_maximal_degree_vertex
  classical
  have hv_deg : G.degree v = Fintype.card V - 1 := by convert hv_max.symm.trans hmax
  have hnbr_eq : G.neighborFinset v = Finset.univ.erase v := Finset.eq_of_subset_of_card_le
    (fun w hw ↦ Finset.mem_erase.2 ⟨((G.mem_neighborFinset v w).1 hw).ne', Finset.mem_univ w⟩)
    (by rw [card_neighborFinset_eq_degree, hv_deg,
      Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ])
  have hv_univ : G.IsUniversal v := fun w hvw ↦
    (G.mem_neighborFinset v w).1 (hnbr_eq ▸ Finset.mem_erase.2 ⟨hvw.symm, Finset.mem_univ w⟩)
  have hpeel := SimpleGraph.avgColorCount_of_isUniversal G hv_univ
  have hcard_compl : Nat.card ({v}ᶜ : Set V) = Fintype.card V - 1 := by
    rw [Nat.card_eq_fintype_card]; change Fintype.card {x : V // x ≠ v} = Fintype.card V - 1
    rw [Fintype.card_subtype_compl (fun x : V ↦ x = v), @Fintype.card_unique {x : V // x = v} _ _]
  have hcast : ((Nat.card ({v}ᶜ : Set V) : ℚ) + 1) = (Fintype.card V : ℚ) := by
    rw [hcard_compl, Nat.cast_sub Fintype.card_pos]; ring
  obtain ⟨hle_ind, heq_ind⟩ := avgColorCount_le_card_and_eq_iff_iso_top (G.induce ({v}ᶜ : Set V))
  refine ⟨by linarith, ⟨fun heq ↦ ?_, fun ⟨e⟩ ↦ ?_⟩⟩
  · obtain ⟨e₀⟩ := heq_ind.1 (by linarith)
    refine ⟨{ toEquiv := Fintype.equivFin V, map_rel_iff' := fun {x y} ↦ ?_ }⟩
    simp only [top_adj, ne_eq, (Fintype.equivFin V).injective.eq_iff]
    refine ⟨fun hxy ↦ ?_, fun hadj ↦ hadj.ne⟩
    by_cases hxv : x = v
    · exact hxv ▸ hv_univ (hxv ▸ hxy)
    · by_cases hyv : y = v
      · exact hyv ▸ (hv_univ (fun h ↦ hxy (hyv ▸ h.symm))).symm
      · let x' : ({v}ᶜ : Set V) := ⟨x, hxv⟩; let y' : ({v}ᶜ : Set V) := ⟨y, hyv⟩
        exact (e₀.map_adj_iff (v := x') (w := y')).1
          (e₀.injective.ne fun h ↦ hxy (Subtype.mk.inj h))
  · rw [e.avgColorCount_eq, SimpleGraph.avgColorCount_top, Nat.card_fin]

end GeneralAndSubOne

section MaxDegreeSubTwo

/-- For every nonempty finite simple graph `G` of order `n = Fintype.card V`,
`G.graphicalTwoBell ≤ (n - 1) * G.graphicalBell + 1`, with equality if and only if
`G.colorPartitionCount k = 0` for all `k < n - 1`. -/
theorem graphicalTwoBell_le_sub_one_mul_graphicalBell_add_one {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) :
    G.graphicalTwoBell ≤ (Fintype.card V - 1) * G.graphicalBell + 1 ∧
      (G.graphicalTwoBell = (Fintype.card V - 1) * G.graphicalBell + 1 ↔
        ∀ k < Fintype.card V - 1, G.colorPartitionCount k = 0) := by
  set n := Fintype.card V with hn_def
  have hident : G.graphicalTwoBell +
      ∑ k ∈ Finset.range (n - 1), (n - 1 - k) * G.colorPartitionCount k =
        (n - 1) * G.graphicalBell + 1 := by
    rw [G.graphicalTwoBell_eq_sum_mul_colorPartitionCount,
      G.graphicalBell_eq_sum_colorPartitionCount, Nat.card_eq_fintype_card, ← hn_def]
    have hSn : G.colorPartitionCount n = 1 := by
      simpa [Nat.card_eq_fintype_card, ← hn_def] using G.colorPartitionCount_card_self
    rcases eq_or_lt_of_le (show 1 ≤ n from Fintype.card_pos) with hn_eq | hn2
    · rw [← hn_eq] at hSn ⊢; rw [Finset.sum_range_succ, Finset.sum_range_one]; simp [hSn]
    · have hsplit : n = (n - 1) + 1 := by omega
      rw [Finset.sum_range_succ, Finset.sum_range_succ (n := n), hSn]
      conv_lhs => rw [hsplit, Finset.sum_range_succ]
      conv_rhs => rw [hsplit, Finset.sum_range_succ]
      rw [← hsplit, mul_add, mul_add]
      have hsum : (∑ k ∈ Finset.range (n - 1), k * G.colorPartitionCount k) +
          ∑ k ∈ Finset.range (n - 1), (n - 1 - k) * G.colorPartitionCount k =
            (n - 1) * ∑ k ∈ Finset.range (n - 1), G.colorPartitionCount k := by
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have := Finset.mem_range.1 hk; rw [← add_mul, show k + (n - 1 - k) = n - 1 by omega]
      linarith
  refine ⟨by omega, (show G.graphicalTwoBell = (n - 1) * G.graphicalBell + 1 ↔
      ∑ k ∈ Finset.range (n - 1), (n - 1 - k) * G.colorPartitionCount k = 0 by omega).trans ?_⟩
  rw [Finset.sum_eq_zero_iff]
  exact ⟨fun h k hk ↦ (mul_eq_zero.1 (h k (Finset.mem_range.2 hk))).resolve_left (by omega),
    fun h k hk ↦ by rw [h k (Finset.mem_range.1 hk), mul_zero]⟩

private lemma samePart_toPartition_iff {V α : Type*} {G : SimpleGraph V} (C : G.Coloring α)
    (u v : V) : C.toPartition.partOfVertex u = C.toPartition.partOfVertex v ↔ C u = C v := by
  rw [Partition.partOfVertex_eq_iff, C.toPartition.partOfVertex_eq_of_mem ⟨v, rfl⟩ rfl,
    Set.mem_ofPred_eq]; exact Iff.rfl

private def mergedPairs {V : Type*} {G : SimpleGraph V} (P : G.Partition) : Set (Sym2 V) :=
  {e : Sym2 V | ¬ e.IsDiag ∧ ∀ x ∈ e, ∀ y ∈ e, P.partOfVertex x = P.partOfVertex y}

private lemma mergedPairs_selfColoring {V : Type*} (G : SimpleGraph V) :
    mergedPairs G.selfColoring.toPartition = ∅ := by
  ext ⟨a, b⟩
  simp only [mergedPairs, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and,
    Sym2.mk_isDiag_iff]
  exact fun hab hall ↦ hab ((samePart_toPartition_iff G.selfColoring a b).1
    (hall a (Sym2.mem_mk_left a b) b (Sym2.mem_mk_right a b)))

private noncomputable def twoPairColoring {V : Type*} (G : SimpleGraph V) (e₁ e₂ : Sym2 V)
    (hind₁ : ∀ a ∈ e₁, ∀ b ∈ e₁, a ≠ b → ¬ G.Adj a b)
    (hind₂ : ∀ a ∈ e₂, ∀ b ∈ e₂, a ≠ b → ¬ G.Adj a b) : G.Coloring (Set V) := by
  classical
  refine Coloring.mk
    (fun x ↦ if x ∈ e₁ then {z : V | z ∈ e₁} else if x ∈ e₂ then {z : V | z ∈ e₂} else {x})
    fun {x y} hadj hcol ↦ ?_
  have hy := hcol ▸ (show y ∈ if y ∈ e₁ then {z : V | z ∈ e₁} else if y ∈ e₂ then
      {z : V | z ∈ e₂} else {y} by by_cases h1 : y ∈ e₁ <;> by_cases h2 : y ∈ e₂ <;> simp [h1, h2])
  split_ifs at hy with hx1 hx2
  exacts [hind₁ x hx1 y hy hadj.ne hadj, hind₂ x hx2 y hy hadj.ne hadj,
    hadj.ne (Set.mem_singleton_iff.1 hy).symm]

private lemma twoPairColoring_eq_iff {V : Type*} {G : SimpleGraph V} {e₁ e₂ : Sym2 V}
    (hrel : e₁ = e₂ ∨ ∀ z : V, ¬ (z ∈ e₁ ∧ z ∈ e₂))
    (hind₁ : ∀ a ∈ e₁, ∀ b ∈ e₁, a ≠ b → ¬ G.Adj a b)
    (hind₂ : ∀ a ∈ e₂, ∀ b ∈ e₂, a ≠ b → ¬ G.Adj a b) (x y : V) :
    twoPairColoring G e₁ e₂ hind₁ hind₂ x = twoPairColoring G e₁ e₂ hind₁ hind₂ y ↔
      x = y ∨ (x ∈ e₁ ∧ y ∈ e₁) ∨ (x ∈ e₂ ∧ y ∈ e₂) := by
  classical
  let f : V → Set V := fun u ↦
    if u ∈ e₁ then {z : V | z ∈ e₁} else if u ∈ e₂ then {z : V | z ∈ e₂} else {u}
  have hf_mem : ∀ u z : V, z ∈ f u ↔ z = u ∨ (u ∈ e₁ ∧ z ∈ e₁) ∨ (u ∈ e₂ ∧ z ∈ e₂) := by
    intro u z; dsimp only [f]
    by_cases hu1 : u ∈ e₁
    · simp only [hu1, ↓reduceIte, Set.mem_ofPred_eq, true_and]
      exact ⟨fun hz1 ↦ Or.inr (Or.inl hz1), fun h ↦ h.elim (fun hzu ↦ hzu ▸ hu1) fun h' ↦
        h'.elim id fun ⟨hu2, hz2⟩ ↦ hrel.elim (fun heq ↦ heq.symm ▸ hz2)
          fun hd ↦ (hd u ⟨hu1, hu2⟩).elim⟩
    · by_cases hu2 : u ∈ e₂
      · simp only [hu1, hu2, ↓reduceIte, Set.mem_ofPred_eq, false_and, true_and, false_or]
        exact ⟨Or.inr, fun h ↦ h.elim (fun hzu ↦ hzu ▸ hu2) id⟩
      · simp [hu1, hu2]
  change f x = f y ↔ _
  refine ⟨fun h ↦ by simpa [eq_comm] using (hf_mem x y).1 (h ▸ (hf_mem y y).2 (Or.inl rfl)), ?_⟩
  rintro (rfl | ⟨hx1, hy1⟩ | ⟨hx2, hy2⟩)
  exacts [rfl, by simp [f, hx1, hy1], hrel.elim (fun h ↦ by subst h; simp [f, hx2, hy2])
    fun hd ↦ by simp [f, show x ∉ e₁ from fun h ↦ hd x ⟨h, hx2⟩,
      show y ∉ e₁ from fun h ↦ hd y ⟨h, hy2⟩, hx2, hy2]]

private lemma mergedPairs_twoPairColoring {V : Type*} {G : SimpleGraph V} {d₁ d₂ : Sym2 V}
    (hd₁ : ¬ d₁.IsDiag) (hd₂ : ¬ d₂.IsDiag) (hrel : d₁ = d₂ ∨ ∀ z : V, ¬ (z ∈ d₁ ∧ z ∈ d₂))
    (hind₁ : ∀ a ∈ d₁, ∀ b ∈ d₁, a ≠ b → ¬ G.Adj a b)
    (hind₂ : ∀ a ∈ d₂, ∀ b ∈ d₂, a ≠ b → ¬ G.Adj a b) :
    mergedPairs (twoPairColoring G d₁ d₂ hind₁ hind₂).toPartition = {d₁, d₂} := by
  ext ⟨a, b⟩
  simp only [mergedPairs, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨hab_nd, hall⟩ ↦ ?_, ?_⟩
  · have hab : a ≠ b := by rwa [Sym2.mk_isDiag_iff] at hab_nd
    rcases (twoPairColoring_eq_iff hrel hind₁ hind₂ a b).1 ((samePart_toPartition_iff _ a b).1
        (hall a (Sym2.mem_mk_left a b) b (Sym2.mem_mk_right a b))) with
      rfl | ⟨ha1, hb1⟩ | ⟨ha2, hb2⟩
    · exact (hab rfl).elim
    · left; rcases d₁ with ⟨p, q⟩; rw [Sym2.eq_iff]; simp only [Sym2.mem_iff] at ha1 hb1
      rcases ha1 with rfl | rfl <;> rcases hb1 with rfl | rfl <;> tauto
    · right; rcases d₂ with ⟨p, q⟩; rw [Sym2.eq_iff]; simp only [Sym2.mem_iff] at ha2 hb2
      rcases ha2 with rfl | rfl <;> rcases hb2 with rfl | rfl <;> tauto
  · rintro (rfl | rfl)
    exacts [⟨hd₁, fun x hx y hy ↦ (samePart_toPartition_iff _ x y).2
      ((twoPairColoring_eq_iff hrel hind₁ hind₂ x y).2 (Or.inr (Or.inl ⟨hx, hy⟩)))⟩,
      ⟨hd₂, fun x hx y hy ↦ (samePart_toPartition_iff _ x y).2
        ((twoPairColoring_eq_iff hrel hind₁ hind₂ x y).2 (Or.inr (Or.inr ⟨hx, hy⟩)))⟩]

private def isolatedCliqueGraph {V : Type*} (w₀ : V) : SimpleGraph V where
  Adj x y := x ≠ y ∧ x ≠ w₀ ∧ y ≠ w₀
  symm.symm _ _ h := ⟨h.1.symm, h.2.2, h.2.1⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

private noncomputable def isolatedCliqueIso {V : Type*} [Fintype V] (w₀ : V) :
    isolatedCliqueGraph w₀ ≃g
      (⊤ : SimpleGraph (Fin (Fintype.card V - 1))) ⊕g (⊤ : SimpleGraph (Fin 1)) := by
  classical
  let eSub : {x : V // x ≠ w₀} ≃ Fin (Fintype.card V - 1) := Fintype.equivFinOfCardEq <| by
    rw [Fintype.card_subtype_compl (fun x : V ↦ x = w₀), @Fintype.card_unique {x : V // x = w₀} _ _]
  refine {
    toEquiv := {
      toFun := fun x ↦ if hx : x = w₀ then Sum.inr 0 else Sum.inl (eSub ⟨x, hx⟩)
      invFun := Sum.elim (fun i ↦ (eSub.symm i).1) (fun _ ↦ w₀)
      left_inv := fun x ↦ by by_cases hx : x = w₀ <;> simp [hx]
      right_inv := by rintro (i | j); exacts [by simp [(eSub.symm i).2], by fin_cases j; simp] }
    map_rel_iff' := fun {x y} ↦ by
      simp only [Equiv.coe_fn_mk]; by_cases hx : x = w₀ <;> by_cases hy : y = w₀ <;>
        simp [hx, hy, isolatedCliqueGraph, eSub.injective.eq_iff] }

private lemma graphicalBell_and_avg_top_sum_fin_one {n : ℕ} (hn : 2 ≤ n) :
    ((⊤ : SimpleGraph (Fin (n - 1))) ⊕g (⊤ : SimpleGraph (Fin 1))).graphicalBell = n ∧
      ((⊤ : SimpleGraph (Fin (n - 1))) ⊕g (⊤ : SimpleGraph (Fin 1))).avgColorCount =
        ((n : ℚ) ^ 2 - (n : ℚ) + 1) / (n : ℚ) := by
  let M := (⊤ : SimpleGraph (Fin (n - 1))) ⊕g (⊤ : SimpleGraph (Fin 1))
  have hBM : M.graphicalBell = n := by
    rw [SimpleGraph.graphicalBell_sum_unique, SimpleGraph.graphicalBell_top,
      SimpleGraph.graphicalTwoBell_top, Nat.card_fin]; omega
  have hzero : ∀ k < n - 1, M.colorPartitionCount k = 0 := fun k hk ↦
    SimpleGraph.colorPartitionCount_eq_zero_of_not_colorable fun ⟨c⟩ ↦ by
      have hle := Fintype.card_le_of_injective (fun i : Fin (n - 1) ↦ c (Sum.inl i)) fun i j hij ↦
        by by_contra hne; exact c.valid (sum_adj_inl.2 hne) hij
      simp only [Fintype.card_fin] at hle; omega
  have hcardM : Fintype.card (Fin (n - 1) ⊕ Fin 1) = n := by simp; omega
  have _ : Nonempty (Fin (n - 1) ⊕ Fin 1) := ⟨Sum.inr 0⟩
  have hTM : M.graphicalTwoBell = (n - 1) * n + 1 := by
    have heq := (graphicalTwoBell_le_sub_one_mul_graphicalBell_add_one M).2.2
      (by rw [hcardM]; exact hzero)
    rwa [hcardM, hBM] at heq
  refine ⟨hBM, ?_⟩
  rw [SimpleGraph.avgColorCount_def, hTM, hBM]
  have hn_cast : ((n - 1 : ℕ) : ℚ) = (n : ℚ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  push_cast [hn_cast]; ring

private lemma exists_nonNeighbor_pair_of_maxDegree_eq_sub_two {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hn : 2 ≤ Fintype.card V)
    (hmax : G.maxDegree = Fintype.card V - 2) :
    ∃ v₀ w₀ : V, w₀ ≠ v₀ ∧ ¬ G.Adj v₀ w₀ ∧ (∀ z : V, z ≠ v₀ → z ≠ w₀ → G.Adj v₀ z) := by
  have _ : Nonempty V := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨v₀, hv₀_max⟩ := G.exists_maximal_degree_vertex
  classical
  have hv₀_deg : G.degree v₀ = Fintype.card V - 2 := by convert hv₀_max.symm.trans hmax
  let nonNbrs : Finset V := (Finset.univ.erase v₀) \ G.neighborFinset v₀
  have hcard_one : nonNbrs.card = 1 := by
    rw [Finset.card_sdiff_of_subset (fun x hx ↦ Finset.mem_erase.2
        ⟨((G.mem_neighborFinset v₀ x).1 hx).ne', Finset.mem_univ x⟩),
      Finset.card_erase_of_mem (Finset.mem_univ v₀), Finset.card_univ,
      card_neighborFinset_eq_degree, hv₀_deg]; omega
  obtain ⟨w₀, hw₀_eq⟩ := Finset.card_eq_one.1 hcard_one
  rcases Finset.mem_sdiff.1 (hw₀_eq ▸ Finset.mem_singleton_self w₀) with ⟨hw₀_er, hw₀_nnbr⟩
  refine ⟨v₀, w₀, (Finset.mem_erase.1 hw₀_er).1,
    fun hadj ↦ hw₀_nnbr ((G.mem_neighborFinset v₀ w₀).2 hadj), fun z hzv hzw ↦ ?_⟩
  by_contra hnadj
  exact hzw <| Finset.mem_singleton.1 <| hw₀_eq ▸ Finset.mem_sdiff.2
    ⟨Finset.mem_erase.2 ⟨hzv, Finset.mem_univ z⟩, fun h ↦ hnadj ((G.mem_neighborFinset v₀ z).1 h)⟩

private lemma case_two_bell_and_count_sub_two {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hmax : G.maxDegree = Fintype.card V - 2) {v₀ w₀ x₁ : V}
    (hw₀_ne : w₀ ≠ v₀) (hvw₀ : ¬ G.Adj v₀ w₀)
    (hv₀_adj : ∀ z : V, z ≠ v₀ → z ≠ w₀ → G.Adj v₀ z) (hx₁w₀ : G.Adj x₁ w₀) :
    4 ≤ Fintype.card V ∧ Fintype.card V ≤ G.graphicalBell ∧
      1 ≤ G.colorPartitionCount (Fintype.card V - 2) := by
  have hdeg_le_all : ∀ u : V, G.degree u ≤ Fintype.card V - 2 :=
    fun u ↦ (G.degree_le_maxDegree u).trans hmax.le
  classical
  set n := Fintype.card V
  let U : Finset V := (Finset.univ.erase v₀).erase w₀
  have hU_mem : ∀ z : V, z ∈ U ↔ z ≠ w₀ ∧ z ≠ v₀ := fun z ↦ by simp [U, Finset.mem_erase]
  have hU_card : U.card = n - 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hw₀_ne, Finset.mem_univ w₀⟩),
      Finset.card_erase_of_mem (Finset.mem_univ v₀), Finset.card_univ]; omega
  let U₁ : Finset V := U.filter fun u ↦ G.Adj u w₀
  let U₀ : Finset V := U.filter fun u ↦ ¬ G.Adj u w₀
  have hU_split : U₁.card + U₀.card = n - 2 := by
    simpa [U₁, U₀, hU_card] using
      Finset.card_filter_add_card_filter_not (s := U) (fun u ↦ G.Adj u w₀)
  have hx₁_U₁ : x₁ ∈ U₁ := Finset.mem_filter.2
    ⟨(hU_mem x₁).2 ⟨hx₁w₀.ne, fun h ↦ hvw₀ (h ▸ hx₁w₀)⟩, hx₁w₀⟩
  have hex_nonNbr : ∀ u ∈ U₁, 4 ≤ n ∧ ∃ y ∈ U, y ≠ u ∧ ¬ G.Adj u y := fun u hu ↦ by
    rcases Finset.mem_filter.1 hu with ⟨huU, huw₀⟩
    rcases (hU_mem u).1 huU with ⟨hu_ne_w, hu_ne_v⟩
    have huv₀ : G.Adj u v₀ := (hv₀_adj u hu_ne_v hu_ne_w).symm
    have hdeg_le : G.degree u ≤ n - 2 := by convert hdeg_le_all u
    have hpair_sub : ({v₀, w₀} : Finset V) ⊆ G.neighborFinset u \ (U.erase u) := fun z hz ↦ by
      rcases Finset.mem_insert.1 hz with hzv | hzw
      · rw [hzv]
        exact Finset.mem_sdiff.2 ⟨(G.mem_neighborFinset u v₀).2 huv₀, by simp [hU_mem]⟩
      · rw [Finset.mem_singleton.1 hzw]
        exact Finset.mem_sdiff.2 ⟨(G.mem_neighborFinset u w₀).2 huw₀, by simp [hU_mem]⟩
    have hpair_card : 2 ≤ (G.neighborFinset u \ (U.erase u)).card :=
      (Finset.card_pair hw₀_ne.symm) ▸ Finset.card_le_card hpair_sub
    have hsum_nbr : (G.neighborFinset u ∩ (U.erase u)).card +
        (G.neighborFinset u \ (U.erase u)).card = G.degree u := by
      rw [Finset.card_inter_add_card_sdiff, card_neighborFinset_eq_degree]
    have hposU : 1 ≤ U.card := Finset.card_pos.2 ⟨u, huU⟩
    have hlt_er : (G.neighborFinset u ∩ (U.erase u)).card < (U.erase u).card := by
      rw [Finset.card_erase_of_mem huU, hU_card]; omega
    have hne_sdiff : ((U.erase u) \ G.neighborFinset u).Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
      exact not_le_of_gt hlt_er
        (Finset.card_le_card (Finset.subset_inter hemp Finset.Subset.rfl))
    obtain ⟨y, hy⟩ := hne_sdiff; rcases Finset.mem_sdiff.1 hy with ⟨hy_er, hy_nnbr⟩
    exact ⟨by omega, y, Finset.mem_of_mem_erase hy_er, (Finset.mem_erase.1 hy_er).1,
      fun hadj ↦ hy_nnbr ((G.mem_neighborFinset u y).2 hadj)⟩
  obtain ⟨hn4, y₁, hy₁U, hy₁_ne_x₁, _⟩ := hex_nonNbr x₁ hx₁_U₁
  let isIndepPair : Sym2 V → Prop := fun e ↦ ¬ e.IsDiag ∧ ∀ a ∈ e, ∀ b ∈ e, a ≠ b → ¬ G.Adj a b
  have hmk_indep : ∀ {a b : V}, a ≠ b → ¬ G.Adj a b → isIndepPair s(a, b) := fun hab hnadj ↦ by
    refine ⟨by rwa [Sym2.mk_isDiag_iff], fun x hx y hy hxy ↦ ?_⟩
    rcases Sym2.mem_iff.1 hx with rfl | rfl <;> rcases Sym2.mem_iff.1 hy with rfl | rfl
    exacts [(hxy rfl).elim, hnadj, fun h ↦ hnadj h.symm, (hxy rfl).elim]
  let E_out : Finset (Sym2 V) := Finset.univ.filter fun e ↦ isIndepPair e ∧ ∀ z ∈ e, z ∈ U
  have hU₁_le_two_E : U₁.card ≤ 2 * E_out.card := by
    have hsub_bi : U₁ ⊆ E_out.biUnion Sym2.toFinset := fun u hu ↦ by
      obtain ⟨_, y, hyU, hyu, hnuy⟩ := hex_nonNbr u hu
      exact Finset.mem_biUnion.2 ⟨s(u, y), Finset.mem_filter.2 ⟨Finset.mem_univ _,
        hmk_indep hyu.symm hnuy, fun z hz ↦ (Sym2.mem_iff.1 hz).elim
          (fun h ↦ h ▸ (Finset.mem_filter.1 hu).1) (fun h ↦ h ▸ hyU)⟩,
        Sym2.mem_toFinset.2 (Sym2.mem_mk_left u y)⟩
    have hle2 : ∀ e ∈ E_out, e.toFinset.card ≤ 2 := by
      rintro ⟨a, b⟩ _
      refine (Finset.card_le_card fun z hz ↦ ?_).trans (Finset.card_insert_le a {b})
      rcases Sym2.mem_iff.1 (Sym2.mem_toFinset.1 hz) with rfl | rfl <;> simp
    exact (Finset.card_le_card hsub_bi).trans <| Finset.card_biUnion_le.trans <|
      (Finset.sum_le_sum hle2).trans (by rw [Finset.sum_const, smul_eq_mul, mul_comm])
  let E_uw : Finset (Sym2 V) := U₀.image fun u ↦ s(u, w₀)
  let E₁ : Finset (Sym2 V) := insert s(v₀, w₀) (E_uw ∪ E_out)
  have hE₁_indep : ∀ d ∈ E₁, isIndepPair d := fun d hd ↦ by
    rcases Finset.mem_insert.1 hd with rfl | hrest
    · exact hmk_indep hw₀_ne.symm hvw₀
    · rcases Finset.mem_union.1 hrest with huw | hout
      · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 huw
        exact hmk_indep (((hU_mem u).1 (Finset.mem_filter.1 hu).1).1) (Finset.mem_filter.1 hu).2
      · exact (Finset.mem_filter.1 hout).2.1
  have hE₁_card : E₁.card = 1 + U₀.card + E_out.card := by
    have hnot_vw : s(v₀, w₀) ∉ E_uw ∪ E_out := fun hmem ↦ by
      rcases Finset.mem_union.1 hmem with huw | hout
      · obtain ⟨u, hu, heq⟩ := Finset.mem_image.1 huw
        rcases Sym2.eq_iff.1 heq with ⟨rfl, _⟩ | ⟨rfl, rfl⟩
        exacts [((hU_mem u).1 (Finset.mem_filter.1 hu).1).2 rfl, hw₀_ne rfl]
      · exact ((hU_mem v₀).1 ((Finset.mem_filter.1 hout).2.2 v₀ (Sym2.mem_mk_left v₀ w₀))).2 rfl
    have hdisj : Disjoint E_uw E_out := Finset.disjoint_left.2 fun d hduw hdout ↦ by
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.1 hduw
      exact ((hU_mem w₀).1 ((Finset.mem_filter.1 hdout).2.2 w₀ (Sym2.mem_mk_right u w₀))).1 rfl
    have hcard_uw : E_uw.card = U₀.card := Finset.card_image_of_injOn fun u₁ hu₁ u₂ _ heq ↦ by
      rcases Sym2.eq_iff.1 heq with ⟨rfl, _⟩ | ⟨rfl, rfl⟩
      exacts [rfl, (((hU_mem u₁).1 (Finset.mem_filter.1 hu₁).1).1 rfl).elim]
    rw [Finset.card_insert_of_notMem hnot_vw, Finset.card_union_of_disjoint hdisj, hcard_uw]; omega
  have hind_vw : isIndepPair s(v₀, w₀) := hmk_indep hw₀_ne.symm hvw₀
  let φ : Unit ⊕ (E₁ ⊕ E_out) → G.Partition := fun
    | .inl _ => G.selfColoring.toPartition
    | .inr (.inl d) =>
      (twoPairColoring G d.1 d.1 (hE₁_indep d.1 d.2).2 (hE₁_indep d.1 d.2).2).toPartition
    | .inr (.inr e) =>
      (twoPairColoring G s(v₀, w₀) e.1 hind_vw.2 (Finset.mem_filter.1 e.2).2.1.2).toPartition
  have hmp : ∀ idx, mergedPairs (φ idx) = match idx with
      | .inl _ => ∅ | .inr (.inl d) => {d.1} | .inr (.inr e) => {s(v₀, w₀), e.1} := by
    rintro (_ | (d | e))
    · exact mergedPairs_selfColoring G
    · rw [mergedPairs_twoPairColoring (hE₁_indep d.1 d.2).1 (hE₁_indep d.1 d.2).1 (Or.inl rfl)
        (hE₁_indep d.1 d.2).2 (hE₁_indep d.1 d.2).2, Set.pair_eq_singleton]
    · rcases (Finset.mem_filter.1 e.2).2 with ⟨he_ind, he_U⟩
      refine mergedPairs_twoPairColoring hind_vw.1 he_ind.1 (Or.inr fun z ⟨hz1, hz2⟩ ↦ ?_)
        hind_vw.2 he_ind.2
      rcases (hU_mem z).1 (he_U z hz2) with ⟨hzw, hzv⟩
      rcases Sym2.mem_iff.1 hz1 with rfl | rfl <;> contradiction
  have hne_vw_out : ∀ e : E_out, s(v₀, w₀) ≠ e.1 := fun e heq ↦
    ((hU_mem v₀).1 ((Finset.mem_filter.1 e.2).2.2 v₀ (heq ▸ Sym2.mem_mk_left v₀ w₀))).2 rfl
  have hpair_ne : ∀ (d : E₁) (e : E_out), ({s(v₀, w₀), e.1} : Set (Sym2 V)) ≠ {d.1} :=
    fun d e h ↦ hne_vw_out e <| (Set.mem_singleton_iff.1 (h ▸ Set.mem_insert _ _)).trans
      (Set.mem_singleton_iff.1 (h ▸ Set.mem_insert_of_mem _ (Set.mem_singleton _))).symm
  have hinj : Function.Injective φ := fun i₁ i₂ heq ↦ by
    have hm := (hmp i₁).symm.trans ((congrArg mergedPairs heq).trans (hmp i₂))
    rcases i₁ with _ | (d₁ | e₁) <;> rcases i₂ with _ | (d₂ | e₂) <;> dsimp only at hm
    exacts [rfl, (Set.singleton_ne_empty d₂.1 hm.symm).elim,
      ((Set.insert_nonempty s(v₀, w₀) {e₂.1}).ne_empty hm.symm).elim,
      (Set.singleton_ne_empty d₁.1 hm).elim,
      congrArg (Sum.inr ∘ Sum.inl) (Subtype.ext (Set.singleton_eq_singleton_iff.1 hm)),
      (hpair_ne d₁ e₂ hm.symm).elim, ((Set.insert_nonempty s(v₀, w₀) {e₁.1}).ne_empty hm).elim,
      (hpair_ne d₂ e₁ hm).elim,
      (Set.mem_insert_iff.1 (hm ▸ Set.mem_insert_of_mem _ (Set.mem_singleton _))).elim
        (fun hvw ↦ (hne_vw_out e₁ hvw.symm).elim)
        (fun he12 ↦ congrArg (Sum.inr ∘ Sum.inr) (Subtype.ext (Set.mem_singleton_iff.1 he12)))]
  have _ : Fintype G.Partition := Fintype.ofFinite G.Partition
  have hbell_ge : n ≤ G.graphicalBell := by
    have hcard_inj := Fintype.card_le_of_injective φ hinj
    simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_coe] at hcard_inj
    rw [SimpleGraph.graphicalBell_def, Nat.card_eq_fintype_card]; omega
  have hcount_pos : 1 ≤ G.colorPartitionCount (n - 2) := by
    rcases (hU_mem x₁).1 (Finset.mem_filter.1 hx₁_U₁).1 with ⟨hx₁_w, hx₁_v⟩
    rcases (hU_mem y₁).1 hy₁U with ⟨hy₁_w, hy₁_v⟩
    let G₁ := G.mergeVertices v₀ w₀
    have hx'y' : (⟨x₁, hx₁_w⟩ : {z : V // z ≠ w₀}) ≠ ⟨y₁, hy₁_w⟩ :=
      fun h ↦ hy₁_ne_x₁ (Subtype.mk.inj h).symm
    have hnx'y' : ¬ G₁.Adj ⟨x₁, hx₁_w⟩ ⟨y₁, hy₁_w⟩ := by
      rwa [mergeVertices_adj_of_ne (G := G) hx₁_v hy₁_v]
    have hstep1 := SimpleGraph.colorPartitionCount_eq_sup_edge_add_mergeVertices G
      hw₀_ne.symm hvw₀ (n - 2)
    have hstep2 := SimpleGraph.colorPartitionCount_eq_sup_edge_add_mergeVertices G₁
      hx'y' hnx'y' (n - 2)
    have hself2 := (G₁.mergeVertices ⟨x₁, hx₁_w⟩ ⟨y₁, hy₁_w⟩).colorPartitionCount_card_self
    rw [Nat.card_eq_fintype_card,
      Fintype.card_subtype_compl (fun u : {z : V // z ≠ w₀} ↦ u = ⟨y₁, hy₁_w⟩),
      @Fintype.card_unique {u : {z : V // z ≠ w₀} // u = ⟨y₁, hy₁_w⟩} _ _,
      Fintype.card_subtype_compl (fun z : V ↦ z = w₀),
      @Fintype.card_unique {z : V // z = w₀} _ _, show n - 1 - 1 = n - 2 by omega] at hself2
    change G.colorPartitionCount (n - 2) =
      (G ⊔ edge v₀ w₀).colorPartitionCount (n - 2) + G₁.colorPartitionCount (n - 2) at hstep1
    omega
  exact ⟨hn4, hbell_ge, hcount_pos⟩

/-- For every finite simple graph `G` of order `n = Fintype.card V ≥ 2` and maximum degree
`G.maxDegree = n - 2`, `n ≤ G.graphicalBell`. -/
theorem graphicalBell_ge_card_of_maxDegree_eq_sub_two {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hn : 2 ≤ Fintype.card V)
    (hmax : G.maxDegree = Fintype.card V - 2) : Fintype.card V ≤ G.graphicalBell := by
  obtain ⟨v₀, w₀, hw₀_ne, hvw₀, hv₀_adj⟩ := exists_nonNeighbor_pair_of_maxDegree_eq_sub_two hn hmax
  by_cases hiso : ∀ x : V, ¬ G.Adj x w₀
  · have hle_K : G ≤ isolatedCliqueGraph w₀ := fun x y hadj ↦
      ⟨hadj.ne, fun h ↦ hiso y (h ▸ hadj.symm), fun h ↦ hiso x (h ▸ hadj)⟩
    have hBK : (isolatedCliqueGraph w₀).graphicalBell = Fintype.card V :=
      (isolatedCliqueIso w₀).graphicalBell_eq.trans (graphicalBell_and_avg_top_sum_fin_one hn).1
    exact hBK ▸ SimpleGraph.graphicalBell_le_of_le hle_K
  · push Not at hiso; obtain ⟨x₁, hx₁⟩ := hiso
    exact (case_two_bell_and_count_sub_two hmax hw₀_ne hvw₀ hv₀_adj hx₁).2.1

/-- For every finite simple graph `G` of order `n = Fintype.card V ≥ 2` and maximum degree
`G.maxDegree = n - 2`, `G.avgColorCount ≤ (n^2 - n + 1) / n`, with equality if and only if `G` is
isomorphic to `(⊤ : SimpleGraph (Fin (n - 1))) ⊕g (⊤ : SimpleGraph (Fin 1))`. -/
theorem avgColorCount_le_of_maxDegree_eq_sub_two {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hn : 2 ≤ Fintype.card V)
    (hmax : G.maxDegree = Fintype.card V - 2) :
    G.avgColorCount ≤
        ((Fintype.card V : ℚ) ^ 2 - (Fintype.card V : ℚ) + 1) / (Fintype.card V : ℚ) ∧
      (G.avgColorCount =
          ((Fintype.card V : ℚ) ^ 2 - (Fintype.card V : ℚ) + 1) / (Fintype.card V : ℚ) ↔
        Nonempty (G ≃g
          (⊤ : SimpleGraph (Fin (Fintype.card V - 1))) ⊕g (⊤ : SimpleGraph (Fin 1)))) := by
  have _ : Nonempty V := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨htwo_le, htwo_eq_iff⟩ := graphicalTwoBell_le_sub_one_mul_graphicalBell_add_one G
  have hB_ge := graphicalBell_ge_card_of_maxDegree_eq_sub_two hn hmax
  set n := Fintype.card V
  have hn_pos : (0 : ℚ) < (n : ℚ) := Nat.cast_pos.2 (by omega)
  have hB_pos : (0 : ℚ) < (G.graphicalBell : ℚ) := Nat.cast_pos.2 G.graphicalBell_pos
  have hn_sub : ((n - 1 : ℕ) : ℚ) = (n : ℚ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hstep1 : G.avgColorCount ≤ ((n : ℚ) - 1) + 1 / (G.graphicalBell : ℚ) := by
    rw [SimpleGraph.avgColorCount_def, div_le_iff₀ hB_pos]
    have hcast : (G.graphicalTwoBell : ℚ) ≤ ((n : ℚ) - 1) * (G.graphicalBell : ℚ) + 1 := by
      rw [← hn_sub]; exact_mod_cast htwo_le
    linarith [div_mul_cancel₀ (1 : ℚ) hB_pos.ne']
  have hinv_le : 1 / (G.graphicalBell : ℚ) ≤ 1 / (n : ℚ) :=
    one_div_le_one_div_of_le hn_pos (by exact_mod_cast hB_ge)
  have hrhs_eq : ((n : ℚ) - 1) + 1 / (n : ℚ) = ((n : ℚ) ^ 2 - (n : ℚ) + 1) / (n : ℚ) := by
    field_simp
  refine ⟨by linarith, ⟨fun heq ↦ ?_, fun ⟨e⟩ ↦
    e.avgColorCount_eq.trans (graphicalBell_and_avg_top_sum_fin_one hn).2⟩⟩
  have hinv_eq : 1 / (G.graphicalBell : ℚ) = 1 / (n : ℚ) := by linarith
  have hB_eq : G.graphicalBell = n := by
    exact_mod_cast (show (G.graphicalBell : ℚ) = (n : ℚ) by field_simp at hinv_eq; linarith)
  have hstep1_eq : G.avgColorCount = ((n : ℚ) - 1) + 1 / (G.graphicalBell : ℚ) := by linarith
  have htwo_eq : G.graphicalTwoBell = (n - 1) * G.graphicalBell + 1 := by
    rw [SimpleGraph.avgColorCount_def, div_eq_iff hB_pos.ne'] at hstep1_eq
    exact_mod_cast (show (G.graphicalTwoBell : ℚ) = ((n - 1 : ℕ) : ℚ) * (G.graphicalBell : ℚ) + 1
      by rw [hn_sub]; linarith [div_mul_cancel₀ (1 : ℚ) hB_pos.ne'])
  have hzero_lt := htwo_eq_iff.1 htwo_eq
  obtain ⟨v₀, w₀, hw₀_ne, hvw₀, hv₀_adj⟩ := exists_nonNeighbor_pair_of_maxDegree_eq_sub_two hn hmax
  by_cases hiso : ∀ x : V, ¬ G.Adj x w₀
  · have hle_K : G ≤ isolatedCliqueGraph w₀ := fun x y hadj ↦
      ⟨hadj.ne, fun h ↦ hiso y (h ▸ hadj.symm), fun h ↦ hiso x (h ▸ hadj)⟩
    have hGK : G = isolatedCliqueGraph w₀ := by
      by_contra hne
      have hex : ∃ a b : V, (isolatedCliqueGraph w₀).Adj a b ∧ ¬ G.Adj a b := by
        by_contra hall; push Not at hall
        exact hne (SimpleGraph.ext <| funext fun a ↦ funext fun b ↦ propext ⟨@hle_K a b, hall a b⟩)
      obtain ⟨a, b, habK, hnab⟩ := hex
      have hsup_le : G ⊔ edge a b ≤ isolatedCliqueGraph w₀ := sup_le hle_K fun x y hxy ↦ by
        rcases (edge_adj a b x y).1 hxy with ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, _⟩
        exacts [habK, (isolatedCliqueGraph w₀).adj_symm habK]
      have hBK : (isolatedCliqueGraph w₀).graphicalBell = n :=
        (isolatedCliqueIso w₀).graphicalBell_eq.trans (graphicalBell_and_avg_top_sum_fin_one hn).1
      have := SimpleGraph.graphicalBell_le_of_le hsup_le
      have := SimpleGraph.graphicalBell_sup_edge_lt G habK.1 hnab
      omega
    exact hGK ▸ ⟨isolatedCliqueIso w₀⟩
  · push Not at hiso; obtain ⟨x₁, hx₁⟩ := hiso
    obtain ⟨hn4, _, hpos⟩ := case_two_bell_and_count_sub_two hmax hw₀_ne hvw₀ hv₀_adj hx₁
    have h0 := hzero_lt (n - 2) (by omega)
    dsimp only [n] at h0
    omega

end MaxDegreeSubTwo

section MaxDegreeOne

private def sumRightEmptyIso {U W : Type*} [IsEmpty W] (G : SimpleGraph U) (H : SimpleGraph W) :
    G ⊕g H ≃g G where
  toEquiv := Equiv.sumEmpty U W
  map_rel_iff' := by
    rintro (a | x) (b | y) <;> first | exact isEmptyElim x | exact isEmptyElim y | simp

private lemma maxDegree_deltaOneModel {n : ℕ} (hn : 2 ≤ n) :
    (replicateGraph (n / 2) (⊤ : SimpleGraph (Fin 2)) ⊕g
      replicateGraph (n % 2) (⊤ : SimpleGraph (Fin 1))).maxDegree = 1 := by
  rw [maxDegree_sum, maxDegree_replicateGraph (by omega), SimpleGraph.maxDegree_top,
    Fintype.card_fin]
  have hr : (replicateGraph (n % 2) (⊤ : SimpleGraph (Fin 1))).maxDegree = 0 :=
    le_antisymm (maxDegree_le_of_forall_degree_le _ 0 fun x ↦ by
      rw [← card_neighborFinset_eq_degree]
      have hemp : (replicateGraph (n % 2) (⊤ : SimpleGraph (Fin 1))).neighborFinset x = ∅ := by
        ext y; simp [Subsingleton.elim x.2 y.2]
      simp [hemp]) (Nat.zero_le _)
  rw [hr]; decide

private lemma card_deltaOneModel (n : ℕ) :
    Fintype.card ((Fin (n / 2) × Fin 2) ⊕ (Fin (n % 2) × Fin 1)) = n := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; omega

private lemma uniq_nbr_of_maxDegree_le_one {n : ℕ} {H : SimpleGraph (Fin n)} [DecidableRel H.Adj]
    (hmax : H.maxDegree ≤ 1) {x y z : Fin n} (hxy : H.Adj x y) (hxz : H.Adj x z) : y = z := by
  by_contra hyz
  have hsub : ({y, z} : Finset (Fin n)) ⊆ H.neighborFinset x := fun w hw ↦ by
    rcases Finset.mem_insert.1 hw with hwy | hwz
    exacts [hwy ▸ (H.mem_neighborFinset x y).2 hxy,
      (Finset.mem_singleton.1 hwz) ▸ (H.mem_neighborFinset x z).2 hxz]
  have h2 : 2 ≤ H.degree x := by
    rw [← card_neighborFinset_eq_degree]; exact (Finset.card_pair hyz) ▸ Finset.card_le_card hsub
  exact absurd (h2.trans ((H.degree_le_maxDegree x).trans hmax)) (by decide)

private lemma add_edge_between_isolated_lt {n : ℕ} {H : SimpleGraph (Fin n)} [DecidableRel H.Adj]
    {u v : Fin n} (huv : u ≠ v) (hmax : H.maxDegree ≤ 1) (hu0 : ∀ z, ¬ H.Adj u z)
    (hv0 : ∀ z, ¬ H.Adj v z) : (by classical exact (H ⊔ edge u v).maxDegree) = 1 ∧
      H.avgColorCount < (H ⊔ edge u v).avgColorCount := by
  have huniq_H : ∀ {x y z : Fin n}, H.Adj x y → H.Adj x z → y = z :=
    fun hxy hxz ↦ uniq_nbr_of_maxDegree_le_one hmax hxy hxz
  classical
  let H' := H ⊔ edge u v
  have hadj' : H'.Adj u v := Or.inr ((edge_adj u v u v).2 ⟨Or.inl ⟨rfl, rfl⟩, huv⟩)
  have huniq_H' : ∀ {z a b : Fin n}, H'.Adj z a → H'.Adj z b → a = b := by
    intro z a b hza hzb; simp only [H', sup_adj, edge_adj] at hza hzb
    rcases hza with hza | ⟨(⟨rfl, rfl⟩ | ⟨rfl, rfl⟩), _⟩ <;>
      rcases hzb with hzb | ⟨(⟨h1, h2⟩ | ⟨h1, h2⟩), _⟩
    exacts [huniq_H hza hzb, (hu0 a (h1 ▸ hza)).elim, (hv0 a (h1 ▸ hza)).elim,
      (hu0 b hzb).elim, h2.symm, (huv h1).elim, (hv0 b hzb).elim, (huv h1.symm).elim, h2.symm]
  have hdeg_le : ∀ z : Fin n, H'.degree z ≤ 1 := fun z ↦ by
    rw [← card_neighborFinset_eq_degree]
    exact Finset.card_le_one.2 fun a ha b hb ↦
      huniq_H' ((H'.mem_neighborFinset z a).1 ha) ((H'.mem_neighborFinset z b).1 hb)
  have hdeg_u : 1 ≤ H'.degree u := by
    rw [← card_neighborFinset_eq_degree]
    exact Finset.one_le_card.2 ⟨v, (H'.mem_neighborFinset u v).2 hadj'⟩
  have hH'_max : H'.maxDegree = 1 := le_antisymm
    (H'.maxDegree_le_of_forall_degree_le 1 hdeg_le) (hdeg_u.trans (H'.degree_le_maxDegree u))
  have hsimp_u : H'.IsSimplicial u :=
    isSimplicial_iff.2 fun a ha b hb hab ↦ (hab (huniq_H' ha hb)).elim
  have hdel_eq : H'.deleteEdges {s(u, v)} = H := by
    ext x y; simp only [H', deleteEdges_adj, sup_adj, edge_adj, Set.mem_singleton_iff, Sym2.eq_iff]
    refine ⟨fun ⟨h, hne⟩ ↦ h.resolve_right fun ⟨hp, _⟩ ↦ hne <| by tauto,
      fun hxy ↦ ⟨Or.inl hxy, fun h ↦ h.elim (fun hx ↦ hu0 y (hx.1 ▸ hxy))
        (fun hx ↦ hv0 y (hx.1 ▸ hxy))⟩⟩
  have hlt := avgColorCount_deleteEdges_lt_of_isSimplicial hsimp_u hadj'
  rw [hdel_eq] at hlt; exact ⟨hH'_max, hlt⟩

private lemma iso_deltaOneModel_of_isMax_on_fin {n : ℕ} {H : SimpleGraph (Fin n)}
    [DecidableRel H.Adj] (hmax : H.maxDegree = 1) (hopt : ∀ K : SimpleGraph (Fin n),
      ∀ [DecidableRel K.Adj], K.maxDegree = 1 → K.avgColorCount ≤ H.avgColorCount) :
    Nonempty (H ≃g replicateGraph (n / 2) (⊤ : SimpleGraph (Fin 2)) ⊕g
      replicateGraph (n % 2) (⊤ : SimpleGraph (Fin 1))) := by
  have hno_two_iso : ∀ {u v : Fin n}, u ≠ v →
      (∀ z, ¬ H.Adj u z) → (∀ z, ¬ H.Adj v z) → False := fun huv hu0 hv0 ↦ by
    obtain ⟨hmax', hlt'⟩ := add_edge_between_isolated_lt huv hmax.le hu0 hv0
    classical exact not_lt_of_ge (hopt (H ⊔ edge _ _) hmax') hlt'
  have hreach : ∀ {C : H.ConnectedComponent} (x y : C.supp), H.Reachable x.1 y.1 := fun x y ↦
    ConnectedComponent.exact (((ConnectedComponent.mem_supp_iff _ x.1).1 x.2).trans
      ((ConnectedComponent.mem_supp_iff _ y.1).1 y.2).symm)
  have hcomp : ∀ C : H.ConnectedComponent,
      ((∀ x : C.supp, ∀ z, ¬ H.Adj x.1 z) ∧
        Nonempty (H.induce C.supp ≃g (⊤ : SimpleGraph (Fin 1)))) ∨
      Nonempty (H.induce C.supp ≃g (⊤ : SimpleGraph (Fin 2))) := fun C ↦ by
    obtain ⟨u₀⟩ := C.connected_toSimpleGraph.nonempty
    by_cases hiso : ∀ y : Fin n, ¬ H.Adj u₀.1 y
    · have hsupp_val : ∀ y : Fin n, H.Reachable u₀.1 y → y = u₀.1 := by
        intro y ⟨p⟩
        cases p with
        | nil => rfl
        | cons hadj _ => exact (hiso _ hadj).elim
      have hsupp : ∀ x : C.supp, x = u₀ := fun x ↦ Subtype.ext (hsupp_val x.1 (hreach u₀ x))
      exact Or.inl ⟨fun x z ↦ hsupp x ▸ hiso z, ⟨{
        toEquiv := { toFun := fun _ ↦ 0, invFun := fun _ ↦ u₀, left_inv := fun x ↦ (hsupp x).symm,
                     right_inv := fun i ↦ Subsingleton.elim 0 i }
        map_rel_iff' := fun {a b} ↦ by rw [hsupp a, hsupp b]; simp }⟩⟩
    · push Not at hiso
      obtain ⟨v₀, huv₀⟩ := hiso
      have hv₀C : v₀ ∈ C.supp := C.mem_supp_of_adj_mem_supp u₀.2 huv₀
      have hwalk : ∀ {a b : Fin n}, H.Walk a b → (a = u₀.1 ∨ a = v₀) → b = u₀.1 ∨ b = v₀ := by
        intro a b q ha
        induction q with
        | nil => exact ha
        | cons hadj _ ih =>
          exact ih (ha.elim
            (fun h ↦ Or.inr (uniq_nbr_of_maxDegree_le_one hmax.le huv₀ (h ▸ hadj)).symm)
            (fun h ↦ Or.inl (uniq_nbr_of_maxDegree_le_one hmax.le huv₀.symm (h ▸ hadj)).symm))
      have hmem2 : ∀ x : C.supp, x.1 = u₀.1 ∨ x.1 = v₀ :=
        fun x ↦ hwalk (hreach u₀ x).some (Or.inl rfl)
      refine Or.inr ⟨{
        toEquiv := { toFun := fun x ↦ if x.1 = u₀.1 then 0 else 1
                     invFun := fun i ↦ if i = 0 then u₀ else ⟨v₀, hv₀C⟩
                     left_inv := fun x ↦ Subtype.ext <| by
                       rcases hmem2 x with hx | hx <;> simp [hx, huv₀.ne.symm]
                     right_inv := fun i ↦ by fin_cases i <;> simp [huv₀.ne.symm] }
        map_rel_iff' := fun {a b} ↦ by
          change (if a.1 = u₀.1 then (0 : Fin 2) else 1) ≠
            (if b.1 = u₀.1 then 0 else 1) ↔ H.Adj a.1 b.1
          rcases hmem2 a with ha | ha <;> rcases hmem2 b with hb | hb <;>
            simp [ha, hb, huv₀, huv₀.symm, huv₀.ne.symm] }⟩
  classical
  by_cases hex1 : ∃ C₀ : H.ConnectedComponent,
      (∀ x : C₀.supp, ∀ z, ¬ H.Adj x.1 z) ∧
        Nonempty (H.induce C₀.supp ≃g (⊤ : SimpleGraph (Fin 1)))
  · obtain ⟨C₀, hC₀_iso0, hC₀_iso⟩ := hex1
    have hother : ∀ C : H.ConnectedComponent, C ≠ C₀ →
        Nonempty (H.induce C.supp ≃g (⊤ : SimpleGraph (Fin 2))) := fun C hne ↦
      (hcomp C).resolve_left fun ⟨hd0, _⟩ ↦ by
        obtain ⟨u⟩ := C.connected_toSimpleGraph.nonempty
        obtain ⟨v⟩ := C₀.connected_toSimpleGraph.nonempty
        exact hno_two_iso (fun h ↦ hne <| ((ConnectedComponent.mem_supp_iff C u.1).1 u.2).symm.trans
          ((congrArg H.connectedComponentMk h).trans
            ((ConnectedComponent.mem_supp_iff C₀ v.1).1 v.2))) (hd0 u) (hC₀_iso0 v)
    obtain ⟨eSum⟩ := nonempty_iso_replicateGraph_sum_of_forall_ne_component_iso H
      (⊤ : SimpleGraph (Fin 2)) (⊤ : SimpleGraph (Fin 1)) C₀ hC₀_iso hother
    have hcard_eq : n = Nat.card {C : H.ConnectedComponent // C ≠ C₀} * 2 + 1 := by
      simpa using Fintype.card_congr eSum.toEquiv
    refine ⟨eSum.trans ?_⟩
    rw [show Nat.card {C : H.ConnectedComponent // C ≠ C₀} = n / 2 by omega,
      show n % 2 = 1 by omega]
    exact Iso.sumCongr Iso.refl (replicateGraphOneIso (⊤ : SimpleGraph (Fin 1))).symm
  · obtain ⟨eRep⟩ := nonempty_iso_replicateGraph_of_forall_component_iso H
      (⊤ : SimpleGraph (Fin 2)) fun C ↦ (hcomp C).resolve_left fun h1 ↦ hex1 ⟨C, h1⟩
    have hcard_eq : n = Nat.card H.ConnectedComponent * 2 := by
      simpa using Fintype.card_congr eRep.toEquiv
    refine ⟨eRep.trans ?_⟩
    rw [show Nat.card H.ConnectedComponent = n / 2 by omega, show n % 2 = 0 by omega]
    have _ : IsEmpty (Fin 0 × Fin 1) := replicateGraph_zero_isEmpty (Fin 1)
    exact (sumRightEmptyIso _ _).symm

/-- For every finite simple graph `G` of order `n = Fintype.card V` and maximum degree
`G.maxDegree = 1`, `G.avgColorCount` is bounded above by the average color count of
`⌊n / 2⌋ K₂ ⊕g (n mod 2) K₁`, with equality if and only if `G` is isomorphic to
`⌊n / 2⌋ K₂ ⊕g (n mod 2) K₁`. -/
theorem avgColorCount_le_of_maxDegree_eq_one {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hmax : G.maxDegree = 1) :
    G.avgColorCount ≤
        (replicateGraph (Fintype.card V / 2) (⊤ : SimpleGraph (Fin 2)) ⊕g
          replicateGraph (Fintype.card V % 2) (⊤ : SimpleGraph (Fin 1))).avgColorCount ∧
      (G.avgColorCount =
          (replicateGraph (Fintype.card V / 2) (⊤ : SimpleGraph (Fin 2)) ⊕g
            replicateGraph (Fintype.card V % 2) (⊤ : SimpleGraph (Fin 1))).avgColorCount ↔
        Nonempty (G ≃g
          replicateGraph (Fintype.card V / 2) (⊤ : SimpleGraph (Fin 2)) ⊕g
            replicateGraph (Fintype.card V % 2) (⊤ : SimpleGraph (Fin 1)))) := by
  have _ : Nonempty V := not_isEmpty_iff.1 fun hemp ↦ by
    have := G.maxDegree_le_of_forall_degree_le 0 fun v ↦ isEmptyElim v
    omega
  obtain ⟨v₀, hv₀⟩ := G.exists_maximal_degree_vertex
  have hn : 2 ≤ Fintype.card V := by
    let _ : DecidableEq V := Classical.decEq V
    obtain ⟨w₀, hw₀⟩ := Finset.card_pos.1 (show 0 < (G.neighborFinset v₀).card by
      rw [G.card_neighborFinset_eq_degree, hv₀.symm.trans hmax]; decide)
    exact (Finset.card_pair ((G.mem_neighborFinset v₀ w₀).1 hw₀).ne) ▸
      Finset.card_le_univ ({v₀, w₀} : Finset V)
  classical
  let n := Fintype.card V
  let M₁ := replicateGraph (n / 2) (⊤ : SimpleGraph (Fin 2)) ⊕g
    replicateGraph (n % 2) (⊤ : SimpleGraph (Fin 1))
  let eGG₀ : G ≃g G.comap (Fintype.equivFin V).symm.toEmbedding :=
    { toEquiv := Fintype.equivFin V, map_rel_iff' := by simp }
  have hG₀_deg : (G.comap (Fintype.equivFin V).symm.toEmbedding).maxDegree = 1 :=
    (Iso.maxDegree_eq eGG₀).symm.trans hmax
  let eM := Fintype.equivFinOfCardEq (card_deltaOneModel n)
  let eMM₀ : M₁ ≃g M₁.comap eM.symm.toEmbedding := { toEquiv := eM, map_rel_iff' := by simp }
  have hM₀_deg : (M₁.comap eM.symm.toEmbedding).maxDegree = 1 :=
    (Iso.maxDegree_eq eMM₀).symm.trans (maxDegree_deltaOneModel hn)
  let S : Finset (SimpleGraph (Fin n)) := Finset.univ.filter fun K ↦ K.maxDegree = 1
  obtain ⟨H_star, hH_mem, hH_max⟩ := Finset.exists_max_image S (fun K ↦ K.avgColorCount)
    ⟨_, Finset.mem_filter.2 ⟨Finset.mem_univ _, by convert hM₀_deg⟩⟩
  have hH_opt : ∀ K : SimpleGraph (Fin n), ∀ [DecidableRel K.Adj],
      K.maxDegree = 1 → K.avgColorCount ≤ H_star.avgColorCount := fun K _ hK ↦
    hH_max K (Finset.mem_filter.2 ⟨Finset.mem_univ K, by convert hK⟩)
  obtain ⟨eStar⟩ := iso_deltaOneModel_of_isMax_on_fin (Finset.mem_filter.1 hH_mem).2 hH_opt
  refine ⟨by rw [eGG₀.avgColorCount_eq, ← eStar.avgColorCount_eq]; exact hH_opt _ hG₀_deg,
    ⟨fun heq ↦ ?_, fun ⟨e⟩ ↦ e.avgColorCount_eq⟩⟩
  obtain ⟨e₀⟩ := iso_deltaOneModel_of_isMax_on_fin hG₀_deg fun K _ hK ↦ by
    rw [← eGG₀.avgColorCount_eq, heq, ← eStar.avgColorCount_eq]; exact hH_opt K hK
  exact ⟨eGG₀.trans e₀⟩

end MaxDegreeOne

section Witness

/-- Concrete non-vacuity and sharpness witnesses at order `n = 4` for the general bound,
`Δ = n - 1`, `Δ = n - 2` (`C₄ < K₃ ⊕g K₁`), and `Δ = 1` (`K₂ ⊕g 2 K₁ < 2 K₂`). -/
theorem maxDegreeBounds_witness :
    (⊤ : SimpleGraph (Fin 4)).maxDegree = 3 ∧
      (⊤ : SimpleGraph (Fin 4)).avgColorCount = 4 ∧
      4 ≤ (cycleGraph 4).graphicalBell ∧
      (cycleGraph 4).avgColorCount < ((4 : ℚ) ^ 2 - (4 : ℚ) + 1) / (4 : ℚ) ∧
      ((⊤ : SimpleGraph (Fin 3)) ⊕g (⊤ : SimpleGraph (Fin 1))).avgColorCount = 13 / 4 ∧
      ((⊤ : SimpleGraph (Fin 2)) ⊕g replicateGraph 2 (⊤ : SimpleGraph (Fin 1))).avgColorCount <
        (replicateGraph 2 (⊤ : SimpleGraph (Fin 2)) ⊕g
          replicateGraph 0 (⊤ : SimpleGraph (Fin 1))).avgColorCount := by
  have hK4_deg : (⊤ : SimpleGraph (Fin 4)).maxDegree = 3 := maxDegree_top_fin (by decide)
  have hC4_deg : (cycleGraph 4).maxDegree = 2 :=
    IsRegularOfDegree.maxDegree_eq (G := cycleGraph 4) fun _ ↦ cycleGraph_degree_three_le
  let G₁ := (⊤ : SimpleGraph (Fin 2)) ⊕g replicateGraph 2 (⊤ : SimpleGraph (Fin 1))
  obtain ⟨hle1, heq1⟩ := avgColorCount_le_of_maxDegree_eq_one (G := G₁) (by decide)
  rw [show Fintype.card (Fin 2 ⊕ (Fin 2 × Fin 1)) = 4 by decide] at hle1 heq1
  refine ⟨hK4_deg, (avgColorCount_le_card_of_maxDegree_eq_sub_one hK4_deg).2.2 ⟨Iso.refl⟩,
    graphicalBell_ge_card_of_maxDegree_eq_sub_two (by decide) hC4_deg,
    by rw [SimpleGraph.avgColorCount_cycleGraph_four]; norm_num,
    by have h := (graphicalBell_and_avg_top_sum_fin_one (n := 4) (by decide)).2
       norm_num at h; exact h,
    lt_of_le_of_ne hle1 fun h ↦ ?_⟩
  obtain ⟨e⟩ := heq1.1 h
  rcases hx : e (Sum.inr (0, 0)) with ⟨i, b⟩ | ⟨j, _⟩
  · have hb' : b ≠ (if b = 0 then 1 else 0) := by fin_cases b <;> decide
    have hadj : (replicateGraph 2 (⊤ : SimpleGraph (Fin 2)) ⊕g
        replicateGraph 0 (⊤ : SimpleGraph (Fin 1))).Adj
        (Sum.inl (i, b)) (Sum.inl (i, if b = 0 then 1 else 0)) := by simp [hb']
    rw [← hx, ← e.apply_symm_apply (Sum.inl (i, if b = 0 then 1 else 0)), e.map_adj_iff] at hadj
    rcases hsym : e.symm (Sum.inl (i, if b = 0 then 1 else 0)) with a | ⟨_, u⟩
    · rw [hsym] at hadj; simp [G₁] at hadj
    · rw [hsym] at hadj; simp [G₁, Subsingleton.elim (0 : Fin 1) u] at hadj
  · exact Fin.elim0 j

end Witness

end Papers.arxiv_2105_01120
