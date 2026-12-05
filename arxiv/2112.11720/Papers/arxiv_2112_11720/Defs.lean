module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eun-Kyung Cho, Ilkyoo Choi, Hyemin Kwon,
   Boram Park, "Tight bound for independent domination of cubic graphs without $4$-cycles",
   arXiv:2112.11720, https://arxiv.org/abs/2112.11720, DOI: https://doi.org/10.1002/jgt.22968.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Domination.PrivateNeighbor
public import PaperLib.Combinatorics.ExtremalGraphTheory.FourCycleExtremal

import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# Core Definitions for Independent Domination of $C_4$-Free Subcubic Graphs

Core predicates, vertex weight assignments, graph weight decompositions, boundary weight-change
quantities, and near independent dominating sets from Sections 1, 2, and 3 of Cho, Choi, Kwon,
and Park (`arXiv:2112.11720`).

## Main declarations

- **Graph classes**: `Papers.arxiv_2112_11720.IsSubcubic`, `Papers.arxiv_2112_11720.IsCubic`,
  `Papers.arxiv_2112_11720.IsC4Free`, and $C_4$-free common-neighbor / closed-neighborhood
  separation lemmas (`isC4Free_iff_card_commonNeighbors_le_one`,
  `not_two_common_neighbors_of_isC4Free`, `not_two_neighbors_in_closedNeighborSet`).
- **Vertex weights and weight change**: `Papers.arxiv_2112_11720.vertexWeightOfDegree`,
  `Papers.arxiv_2112_11720.vertexWeight`, `Papers.arxiv_2112_11720.setWeight`,
  `Papers.arxiv_2112_11720.graphWeight`,
  `Papers.arxiv_2112_11720.graphWeight_eq_sum_countDegree`,
  `Papers.arxiv_2112_11720.weightChange`, and
  `Papers.arxiv_2112_11720.graphWeight_induce_compl_add_setWeight`.
- **Degree-filtered neighbors, $2$-step neighbors, and $A_i / B_i$ classes**:
  `Papers.arxiv_2112_11720.degreeNeighborFinset`,
  `Papers.arxiv_2112_11720.degreeNeighborCount`,
  `Papers.arxiv_2112_11720.sum_degreeNeighborCount_eq_degree`,
  `Papers.arxiv_2112_11720.setWeight_closedNeighborFinset_eq`,
  `Papers.arxiv_2112_11720.IsTwoStepNeighbor`,
  `Papers.arxiv_2112_11720.twoStepDegreeTwoFinset`,
  `Papers.arxiv_2112_11720.setA`, `Papers.arxiv_2112_11720.setB`.
- **Near independent dominating sets**: `Papers.arxiv_2112_11720.IsNearIndepDominatingSet`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2112.11720`):
- Section 1 (`\section{Introduction}`): subcubic, cubic, $C_4$-free, degree counts $n_k(G)$,
  $k$-neighbors, and $2$-step $k$-neighbors.
- Section 2: vertex weights $w_G(v)$, set weights $w_G(X)$, graph weight
  $w(G)$, weight change $c_G(X)$, and degree-partition sets $A_i, B_i$.
- Section 3: near independent dominating sets.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2112_11720

open SimpleGraph

/-! ### 1. Subcubic, Cubic, and $C_4$-Free Simple Graphs -/

section GraphClasses

variable {V W : Type*}

/-- A simple graph `G` is **subcubic** if every vertex has degree at most `3`. -/
def IsSubcubic (G : SimpleGraph V) [G.LocallyFinite] : Prop :=
  ∀ v : V, G.degree v ≤ 3

lemma isSubcubic_def (G : SimpleGraph V) [G.LocallyFinite] :
    IsSubcubic G ↔ ∀ v : V, G.degree v ≤ 3 := Iff.rfl

/-- Every `3`-regular graph is subcubic. -/
lemma IsRegularOfDegree.isSubcubic {G : SimpleGraph V} [G.LocallyFinite]
    (hreg : G.IsRegularOfDegree 3) : IsSubcubic G :=
  fun v ↦ by rw [hreg.degree_eq v]

/-- A simple graph `G` is **cubic** if it is `3`-regular. -/
def IsCubic (G : SimpleGraph V) [G.LocallyFinite] : Prop :=
  G.IsRegularOfDegree 3

lemma isCubic_def (G : SimpleGraph V) [G.LocallyFinite] :
    IsCubic G ↔ G.IsRegularOfDegree 3 := Iff.rfl

lemma IsCubic.isRegularOfDegree {G : SimpleGraph V} [G.LocallyFinite]
    (hcubic : IsCubic G) : G.IsRegularOfDegree 3 := hcubic

lemma IsCubic.isSubcubic {G : SimpleGraph V} [G.LocallyFinite]
    (hcubic : IsCubic G) : IsSubcubic G :=
  fun v ↦ by rw [hcubic.degree_eq v]

/-- Every induced subgraph of a subcubic graph is subcubic. -/
lemma IsSubcubic.induce {G : SimpleGraph V} [G.LocallyFinite] (hsub : IsSubcubic G)
    (S : Set V) [(G.induce S).LocallyFinite] : IsSubcubic (G.induce S) := by
  intro ⟨v, hv⟩
  classical
  have hle : (G.induce S).degree ⟨v, hv⟩ ≤ G.degree v := by
    rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
    refine Finset.card_le_card_of_injOn Subtype.val ?_ Subtype.val_injective.injOn
    intro ⟨u, hu⟩ hadj
    rw [Finset.mem_coe, mem_neighborFinset] at hadj ⊢
    exact hadj
  exact hle.trans (hsub v)

/-- Subcubicness is preserved under graph isomorphism. -/
lemma isSubcubic_iff_of_iso {G : SimpleGraph V} {H : SimpleGraph W}
    [G.LocallyFinite] [H.LocallyFinite] (e : G ≃g H) :
    IsSubcubic G ↔ IsSubcubic H := by
  refine ⟨fun hG w ↦ ?_, fun hH v ↦ ?_⟩
  · have := e.degree_eq (e.symm w)
    rw [e.apply_symm_apply] at this
    rw [this]
    exact hG (e.symm w)
  · rw [← e.degree_eq v]
    exact hH (e v)

/-- A simple graph `G` is **$4$-cycle-free** ($C_4$-free) if `cycleGraph 4` does not embed into
`G`. -/
abbrev IsC4Free (G : SimpleGraph V) : Prop :=
  (cycleGraph 4).Free G

/-- Every induced subgraph of a $C_4$-free graph is $C_4$-free. -/
lemma IsC4Free.induce {G : SimpleGraph V} (hfree : IsC4Free G) (S : Set V) :
    IsC4Free (G.induce S) := by
  rintro ⟨c⟩
  exact hfree ⟨⟨(@Embedding.induce V G S).toHom.comp c.toHom,
    (@Embedding.induce V G S).injective.comp c.injective⟩⟩

/-- $C_4$-freeness is preserved under graph isomorphism. -/
lemma isC4Free_iff_of_iso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    IsC4Free G ↔ IsC4Free H :=
  free_congr_right e

/-- Common-neighbor characterization of $C_4$-freeness: `G` is $C_4$-free iff every two distinct
vertices have at most one common neighbor. -/
theorem isC4Free_iff_card_commonNeighbors_le_one [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] :
    IsC4Free G ↔ ∀ ⦃u v : V⦄, u ≠ v → (G.neighborFinset u ∩ G.neighborFinset v).card ≤ 1 :=
  free_cycleGraph_four_iff_card_commonNeighbors_le_one

/-- In a $C_4$-free graph, two distinct vertices cannot have two distinct common neighbors. -/
theorem not_two_common_neighbors_of_isC4Free {G : SimpleGraph V}
    (hfree : IsC4Free G) {u v a b : V} (huv : u ≠ v) (hab : a ≠ b)
    (hua : G.Adj u a) (hva : G.Adj v a) (hub : G.Adj u b) (hvb : G.Adj v b) : False := by
  classical
  let S : Finset V := {u, v, a, b}
  have hfreeS : IsC4Free (G.induce (S : Set V)) := hfree.induce (S : Set V)
  have hle := (isC4Free_iff_card_commonNeighbors_le_one.mp hfreeS)
    (u := ⟨u, by simp [S]⟩) (v := ⟨v, by simp [S]⟩) (fun h ↦ huv (congrArg Subtype.val h))
  have hsub :
      ({⟨a, by simp [S]⟩, ⟨b, by simp [S]⟩} : Finset ↑(S : Set V)) ⊆
        (G.induce (S : Set V)).neighborFinset ⟨u, by simp [S]⟩ ∩
          (G.induce (S : Set V)).neighborFinset ⟨v, by simp [S]⟩ := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · simp [hua, hva]
    · simp [hub, hvb]
  have hpair :
      ({⟨a, by simp [S]⟩, ⟨b, by simp [S]⟩} : Finset ↑(S : Set V)).card = 2 :=
    Finset.card_pair fun h ↦ hab (congrArg Subtype.val h)
  have := Finset.card_le_card hsub
  omega

/-- In a $C_4$-free graph, no vertex `w` outside `N[v]` is adjacent to two distinct vertices in
`N[v]`. -/
theorem not_two_neighbors_in_closedNeighborSet {G : SimpleGraph V}
    (hfree : IsC4Free G) {v w a b : V} (hw : w ∉ G.closedNeighborSet v)
    (hab : a ≠ b) (ha : a ∈ G.closedNeighborSet v) (hb : b ∈ G.closedNeighborSet v)
    (hwa : G.Adj w a) (hwb : G.Adj w b) : False := by
  have hwv : w ≠ v := fun h ↦ hw (h ▸ G.self_mem_closedNeighborSet v)
  have hav : G.Adj v a := by
    rcases (G.mem_closedNeighborSet v a).mp ha with haeq | hadj
    · exact absurd (haeq ▸ hwa.symm) fun h ↦ hw ((G.mem_closedNeighborSet v w).mpr (Or.inr h))
    · exact hadj
  have hbv : G.Adj v b := by
    rcases (G.mem_closedNeighborSet v b).mp hb with hbeq | hadj
    · exact absurd (hbeq ▸ hwb.symm) fun h ↦ hw ((G.mem_closedNeighborSet v w).mpr (Or.inr h))
    · exact hadj
  exact not_two_common_neighbors_of_isC4Free hfree hwv hab hwa hav hwb hbv

end GraphClasses

/-! ### 2. Vertex Weights, Graph Weight, and Boundary Weight Change -/

section Weights

variable {V W : Type*}

/-- Subcubic degree weight function: `14` at `0`, `9` at `1`, `6` at `2`, `5` at `3` (`0` for
`≥ 4`). -/
def vertexWeightOfDegree : ℕ → ℕ
  | 0 => 14
  | 1 => 9
  | 2 => 6
  | 3 => 5
  | _ => 0

@[simp] lemma vertexWeightOfDegree_zero : vertexWeightOfDegree 0 = 14 := by rfl
@[simp] lemma vertexWeightOfDegree_one : vertexWeightOfDegree 1 = 9 := by rfl
@[simp] lemma vertexWeightOfDegree_two : vertexWeightOfDegree 2 = 6 := by rfl
@[simp] lemma vertexWeightOfDegree_three : vertexWeightOfDegree 3 = 5 := by rfl

@[simp]
lemma vertexWeightOfDegree_of_four_le {n : ℕ} (h : 4 ≤ n) : vertexWeightOfDegree n = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_comm]
  rfl

lemma vertexWeightOfDegree_anti {d₁ d₂ : ℕ} (hd₂ : d₂ ≤ 3) (h : d₁ ≤ d₂) :
    vertexWeightOfDegree d₂ ≤ vertexWeightOfDegree d₁ := by
  interval_cases d₂ <;> interval_cases d₁ <;> simp

/-- Vertex weight $w_G(v)$ for a subcubic graph: `14` at degree `0`, `9` at degree `1`, `6` at
degree `2`, and `5` at degree `3` (and `0` for degrees `≥ 4`). -/
noncomputable def vertexWeight (G : SimpleGraph V) [G.LocallyFinite] (v : V) : ℕ :=
  vertexWeightOfDegree (G.degree v)

lemma vertexWeight_def (G : SimpleGraph V) [G.LocallyFinite] (v : V) :
    vertexWeight G v = vertexWeightOfDegree (G.degree v) := by rfl

@[simp]
lemma vertexWeight_of_degree_zero {G : SimpleGraph V} [G.LocallyFinite] {v : V}
    (hd : G.degree v = 0) : vertexWeight G v = 14 := by
  simp [vertexWeight_def, hd]

@[simp]
lemma vertexWeight_of_degree_one {G : SimpleGraph V} [G.LocallyFinite] {v : V}
    (hd : G.degree v = 1) : vertexWeight G v = 9 := by
  simp [vertexWeight_def, hd]

@[simp]
lemma vertexWeight_of_degree_two {G : SimpleGraph V} [G.LocallyFinite] {v : V}
    (hd : G.degree v = 2) : vertexWeight G v = 6 := by
  simp [vertexWeight_def, hd]

@[simp]
lemma vertexWeight_of_degree_three {G : SimpleGraph V} [G.LocallyFinite] {v : V}
    (hd : G.degree v = 3) : vertexWeight G v = 5 := by
  simp [vertexWeight_def, hd]

/-- Isomorphism invariance of vertex weight. -/
lemma vertexWeight_eq_of_iso {G : SimpleGraph V} {H : SimpleGraph W}
    [G.LocallyFinite] [H.LocallyFinite] (e : G ≃g H) (v : V) :
    vertexWeight H (e v) = vertexWeight G v := by
  simp [vertexWeight_def, e.degree_eq v]

/-- Weight $w_G(X) = \sum_{v \in X} w_G(v)$ of a vertex finset `X`. -/
noncomputable def setWeight (G : SimpleGraph V) [G.LocallyFinite] (X : Finset V) : ℕ :=
  ∑ v ∈ X, vertexWeight G v

lemma setWeight_def (G : SimpleGraph V) [G.LocallyFinite] (X : Finset V) :
    setWeight G X = ∑ v ∈ X, vertexWeight G v := by rfl

@[simp]
lemma setWeight_empty (G : SimpleGraph V) [G.LocallyFinite] :
    setWeight G ∅ = 0 := by simp [setWeight]

@[simp]
lemma setWeight_singleton (G : SimpleGraph V) [G.LocallyFinite] (v : V) :
    setWeight G {v} = vertexWeight G v := by simp [setWeight]

lemma setWeight_union_of_disjoint [DecidableEq V] (G : SimpleGraph V) [G.LocallyFinite]
    {A B : Finset V} (h : Disjoint A B) :
    setWeight G (A ∪ B) = setWeight G A + setWeight G B :=
  Finset.sum_union h

lemma setWeight_insert_of_notMem [DecidableEq V] (G : SimpleGraph V) [G.LocallyFinite]
    {v : V} {A : Finset V} (hv : v ∉ A) :
    setWeight G (insert v A) = vertexWeight G v + setWeight G A :=
  Finset.sum_insert hv

/-- Total weight $w(G) = \sum_{v \in V(G)} w_G(v)$ of a finite graph `G`. -/
noncomputable def graphWeight [Fintype V] (G : SimpleGraph V) [G.LocallyFinite] : ℕ :=
  setWeight G Finset.univ

lemma graphWeight_def [Fintype V] (G : SimpleGraph V) [G.LocallyFinite] :
    graphWeight G = ∑ v : V, vertexWeight G v := by rfl

/-- Isomorphism invariance of total graph weight. -/
lemma graphWeight_eq_of_iso [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    [G.LocallyFinite] [H.LocallyFinite] (e : G ≃g H) :
    graphWeight G = graphWeight H := by
  simp only [graphWeight_def]
  refine Finset.sum_bij (fun v _ ↦ e v) (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ e.injective h) (fun w _ ↦ ⟨e.symm w, Finset.mem_univ _, e.apply_symm_apply w⟩)
    (fun v _ ↦ (vertexWeight_eq_of_iso e v).symm)

/-- Expansion of $w(G)$ in terms of degree-class vertex counts for any subcubic graph:
$w(G) = 14 n_0(G) + 9 n_1(G) + 6 n_2(G) + 5 n_3(G)$. -/
theorem graphWeight_eq_sum_countDegree [Fintype V] (G : SimpleGraph V) [G.LocallyFinite]
    (hsub : IsSubcubic G) :
    graphWeight G =
      14 * G.countDegree 0 + 9 * G.countDegree 1 + 6 * G.countDegree 2 + 5 * G.countDegree 3 := by
  classical
  rw [graphWeight_def]
  have hpart : (Finset.univ : Finset V) =
      (Finset.range 4).biUnion fun k ↦ G.degreeEqFinset k := by
    ext v
    simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_range, mem_degreeEqFinset,
      true_iff]
    exact ⟨G.degree v, Nat.lt_succ_of_le (hsub v), rfl⟩
  have hdisj : ((Finset.range 4 : Finset ℕ) : Set ℕ).PairwiseDisjoint
      fun k ↦ G.degreeEqFinset k := by
    intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro v hvi hvj
    simp only [mem_degreeEqFinset] at hvi hvj
    exact hij (hvi.symm.trans hvj)
  rw [hpart, Finset.sum_biUnion hdisj]
  have hterm : ∀ k ∈ Finset.range 4,
      ∑ v ∈ G.degreeEqFinset k, vertexWeight G v = vertexWeightOfDegree k * G.countDegree k := by
    intro k _
    have hcongr : ∑ v ∈ G.degreeEqFinset k, vertexWeight G v =
        ∑ _v ∈ G.degreeEqFinset k, vertexWeightOfDegree k := by
      refine Finset.sum_congr rfl fun v hv ↦ ?_
      rw [mem_degreeEqFinset] at hv
      simp [vertexWeight_def, hv]
    rw [hcongr, Finset.sum_const, countDegree_def, smul_eq_mul, mul_comm]
  rw [Finset.sum_congr rfl hterm]
  simp [Finset.sum_range_succ]

/-- For a cubic graph, $w(G) = 5 |V(G)|$. -/
theorem graphWeight_eq_five_mul_card_of_isCubic [Fintype V] (G : SimpleGraph V) [G.LocallyFinite]
    (hcubic : IsCubic G) :
    graphWeight G = 5 * Fintype.card V := by
  rw [graphWeight_eq_sum_countDegree G hcubic.isSubcubic,
    countDegree_eq_zero_of_isRegularOfDegree_of_ne hcubic (by omega : 0 ≠ 3),
    countDegree_eq_zero_of_isRegularOfDegree_of_ne hcubic (by omega : 1 ≠ 3),
    countDegree_eq_zero_of_isRegularOfDegree_of_ne hcubic (by omega : 2 ≠ 3),
    countDegree_eq_card_of_isRegularOfDegree hcubic]
  ring

/-- Additivity of `graphWeight` over a vertex partition `(A, Aᶜ)` with no crossing edges. -/
theorem graphWeight_eq_induce_add_induce_compl [Fintype V] (G : SimpleGraph V) [G.LocallyFinite]
    (A : Finset V) [Fintype ↑(A : Set V)] [Fintype ↑(A : Set V)ᶜ]
    [(G.induce (A : Set V)).LocallyFinite] [(G.induce (A : Set V)ᶜ).LocallyFinite]
    (hcut : ∀ u ∈ A, ∀ v ∉ A, ¬ G.Adj u v) :
    graphWeight G =
      graphWeight (G.induce (A : Set V)) + graphWeight (G.induce (A : Set V)ᶜ) := by
  classical
  have hdegA : ∀ u : ↑(A : Set V), (G.induce (A : Set V)).degree u = G.degree u.1 := by
    intro ⟨u, hu⟩
    rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun x _ ↦ x.1) (fun x hx ↦ ?_) (fun _ _ _ _ h ↦ Subtype.ext h) ?_
    · rw [mem_neighborFinset] at hx ⊢; exact hx
    · intro w hw
      rw [mem_neighborFinset] at hw
      have hwA : w ∈ A := by
        by_contra hnot
        exact hcut u hu w hnot hw
      exact ⟨⟨w, hwA⟩, by rw [mem_neighborFinset]; exact hw, rfl⟩
  have hdegAc : ∀ u : ↑(A : Set V)ᶜ, (G.induce (A : Set V)ᶜ).degree u = G.degree u.1 := by
    intro ⟨u, hu⟩
    rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun x _ ↦ x.1) (fun x hx ↦ ?_) (fun _ _ _ _ h ↦ Subtype.ext h) ?_
    · rw [mem_neighborFinset] at hx ⊢; exact hx
    · intro w hw
      rw [mem_neighborFinset] at hw
      have hwAc : w ∉ A := fun hwA ↦ hcut w hwA u hu hw.symm
      exact ⟨⟨w, hwAc⟩, by rw [mem_neighborFinset]; exact hw, rfl⟩
  rw [graphWeight_def, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun v ↦ v ∈ A)]
  congr 1
  · rw [graphWeight_def]
    refine Finset.sum_bij (fun v hv ↦ (⟨v, (Finset.mem_filter.mp hv).2⟩ : ↑(A : Set V)))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun ⟨v, hv⟩ _ ↦ ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩, rfl⟩)
      (fun v hv ↦ by simp [vertexWeight_def, hdegA ⟨v, (Finset.mem_filter.mp hv).2⟩])
  · rw [graphWeight_def]
    refine Finset.sum_bij (fun v hv ↦ (⟨v, (Finset.mem_filter.mp hv).2⟩ : ↑(A : Set V)ᶜ))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun ⟨v, hv⟩ _ ↦ ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩, rfl⟩)
      (fun v hv ↦ by simp [vertexWeight_def, hdegAc ⟨v, (Finset.mem_filter.mp hv).2⟩])

/-- The weight change $c_G(X) = \sum_{v \in V(G) \setminus X} (w_{G-X}(v) - w_G(v))$ induced by
deleting a vertex finset `X`. -/
noncomputable def weightChange [Fintype V] (G : SimpleGraph V) [G.LocallyFinite]
    (X : Finset V) : ℕ := by
  classical
  exact ∑ v : ↑(X : Set V)ᶜ, (vertexWeight (G.induce (X : Set V)ᶜ) v - vertexWeight G v.1)

lemma weightChange_eq_sum_induce_compl [Fintype V] (G : SimpleGraph V) [G.LocallyFinite]
    (X : Finset V) [Fintype ↑(X : Set V)ᶜ] [(G.induce (X : Set V)ᶜ).LocallyFinite] :
    weightChange G X =
      ∑ v : ↑(X : Set V)ᶜ, (vertexWeight (G.induce (X : Set V)ᶜ) v - vertexWeight G v.1) := by
  classical
  rw [weightChange]
  congr!

@[simp]
lemma weightChange_empty [Fintype V] (G : SimpleGraph V) [G.LocallyFinite] :
    weightChange G ∅ = 0 := by
  classical
  rw [weightChange]
  refine Finset.sum_eq_zero fun ⟨v, _⟩ _ ↦ ?_
  have hdeg : (G.induce ((∅ : Finset V) : Set V)ᶜ).degree ⟨v, by simp⟩ = G.degree v := by
    rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun u _ ↦ u.1) (fun u hu ↦ by simpa using hu)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun u hu ↦ ⟨⟨u, by simp⟩, by simpa using hu, rfl⟩)
  simp [vertexWeight_def, hdeg]

/-- Fundamental weight conservation identity:
$w(G - X) + w_G(X) = w(G) + c_G(X)$ whenever `G` is subcubic. -/
theorem graphWeight_induce_compl_add_setWeight [Fintype V] (G : SimpleGraph V) [G.LocallyFinite]
    (hsub : IsSubcubic G) (X : Finset V) [Fintype ↑(X : Set V)ᶜ]
    [(G.induce (X : Set V)ᶜ).LocallyFinite] :
    graphWeight (G.induce (X : Set V)ᶜ) + setWeight G X =
      graphWeight G + weightChange G X := by
  classical
  have hle : ∀ v : ↑(X : Set V)ᶜ, vertexWeight G v.1 ≤ vertexWeight (G.induce (X : Set V)ᶜ) v := by
    intro ⟨v, hv⟩
    simp only [vertexWeight_def]
    refine vertexWeightOfDegree_anti (hsub v) ?_
    rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
    refine Finset.card_le_card_of_injOn Subtype.val ?_ Subtype.val_injective.injOn
    intro ⟨u, hu⟩ hadj
    rw [Finset.mem_coe, mem_neighborFinset] at hadj ⊢
    exact hadj
  have hsplit : graphWeight G =
      setWeight G X + ∑ v : ↑(X : Set V)ᶜ, vertexWeight G v.1 := by
    rw [graphWeight_def, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun v ↦ v ∈ X)]
    congr 1
    · simp [setWeight]
    · refine Finset.sum_bij (fun v hv ↦ (⟨v, (Finset.mem_filter.mp hv).2⟩ : ↑(X : Set V)ᶜ))
        (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ congrArg Subtype.val h)
        (fun ⟨v, hv⟩ _ ↦ ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩, rfl⟩)
        (fun _ _ ↦ rfl)
  rw [hsplit, graphWeight_def, weightChange_eq_sum_induce_compl]
  have hsum : ∑ v : ↑(X : Set V)ᶜ, vertexWeight (G.induce (X : Set V)ᶜ) v =
      ∑ v : ↑(X : Set V)ᶜ,
        (vertexWeight G v.1 + (vertexWeight (G.induce (X : Set V)ᶜ) v - vertexWeight G v.1)) := by
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    exact (Nat.add_sub_of_le (hle v)).symm
  rw [hsum, Finset.sum_add_distrib]
  omega

end Weights

/-! ### 3. Degree-Filtered Neighbors, $2$-Step Neighbors, and Classes $A_i, B_i$ -/

section DegreeNeighbors

variable {V : Type*}

/-- Finset of $k$-neighbors of `v` in `G` (neighbors `u` of `v` with `G.degree u = k`). -/
noncomputable def degreeNeighborFinset (G : SimpleGraph V) [G.LocallyFinite] (k : ℕ)
    (v : V) : Finset V :=
  (G.neighborFinset v).filter fun u ↦ G.degree u = k

@[simp, grind =]
lemma mem_degreeNeighborFinset (G : SimpleGraph V) [G.LocallyFinite] (k : ℕ) (v u : V) :
    u ∈ degreeNeighborFinset G k v ↔ G.Adj v u ∧ G.degree u = k := by
  simp [degreeNeighborFinset]

/-- Number $t_k(v)$ of $k$-neighbors of `v` in `G`. -/
noncomputable def degreeNeighborCount (G : SimpleGraph V) [G.LocallyFinite] (k : ℕ)
    (v : V) : ℕ :=
  (degreeNeighborFinset G k v).card

lemma degreeNeighborCount_def (G : SimpleGraph V) [G.LocallyFinite] (k : ℕ) (v : V) :
    degreeNeighborCount G k v = (degreeNeighborFinset G k v).card := by rfl

@[simp]
lemma degreeNeighborCount_zero (G : SimpleGraph V) [G.LocallyFinite] (v : V) :
    degreeNeighborCount G 0 v = 0 := by
  rw [degreeNeighborCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro u hu
  rw [mem_degreeNeighborFinset] at hu
  have hpos : 0 < G.degree u :=
    Finset.card_pos.mpr ⟨v, (mem_neighborFinset _ _ _).mpr hu.1.symm⟩
  omega

/-- In a subcubic graph, $t_1(v) + t_2(v) + t_3(v) = d_G(v)$. -/
theorem sum_degreeNeighborCount_eq_degree {G : SimpleGraph V} [G.LocallyFinite]
    (hsub : IsSubcubic G) (v : V) :
    degreeNeighborCount G 1 v + degreeNeighborCount G 2 v + degreeNeighborCount G 3 v =
      G.degree v := by
  classical
  have hpart : G.neighborFinset v =
      degreeNeighborFinset G 1 v ∪ degreeNeighborFinset G 2 v ∪ degreeNeighborFinset G 3 v := by
    ext u
    simp only [Finset.mem_union, mem_degreeNeighborFinset, mem_neighborFinset]
    refine ⟨fun hadj ↦ ?_, fun h ↦ by rcases h with (⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩ <;> exact h⟩
    have hpos : 0 < G.degree u :=
      Finset.card_pos.mpr ⟨v, (mem_neighborFinset _ _ _).mpr hadj.symm⟩
    have hle := hsub u
    rcases (by omega : G.degree u = 1 ∨ G.degree u = 2 ∨ G.degree u = 3) with h1 | h2 | h3
    · exact Or.inl (Or.inl ⟨hadj, h1⟩)
    · exact Or.inl (Or.inr ⟨hadj, h2⟩)
    · exact Or.inr ⟨hadj, h3⟩
  have hd12 : Disjoint (degreeNeighborFinset G 1 v) (degreeNeighborFinset G 2 v) := by
    rw [Finset.disjoint_left]
    intro u h1 h2; rw [mem_degreeNeighborFinset] at h1 h2; omega
  have hd123 : Disjoint (degreeNeighborFinset G 1 v ∪ degreeNeighborFinset G 2 v)
      (degreeNeighborFinset G 3 v) := by
    rw [Finset.disjoint_left]
    intro u h12 h3
    simp only [Finset.mem_union, mem_degreeNeighborFinset] at h12 h3
    rcases h12 with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
  rw [← card_neighborFinset_eq_degree, hpart, Finset.card_union_of_disjoint hd123,
    Finset.card_union_of_disjoint hd12]
  rfl

/-- Closed-neighborhood weight formula $w_G(N[v]) = 9 t_1 + 6 t_2 + 5 t_3 + w_G(v)$ in a subcubic
graph. -/
theorem setWeight_closedNeighborFinset_eq [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [G.LocallyFinite] (hsub : IsSubcubic G) (v : V) :
    setWeight G (G.closedNeighborFinset v) =
      9 * degreeNeighborCount G 1 v + 6 * degreeNeighborCount G 2 v +
        5 * degreeNeighborCount G 3 v + vertexWeight G v := by
  rw [closedNeighborFinset_def, setWeight_insert_of_notMem G (by simp)]
  have hpart : G.neighborFinset v =
      degreeNeighborFinset G 1 v ∪ degreeNeighborFinset G 2 v ∪ degreeNeighborFinset G 3 v := by
    ext u
    simp only [Finset.mem_union, mem_degreeNeighborFinset, mem_neighborFinset]
    refine ⟨fun hadj ↦ ?_, fun h ↦ by rcases h with (⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩ <;> exact h⟩
    have hpos : 0 < G.degree u :=
      Finset.card_pos.mpr ⟨v, (mem_neighborFinset _ _ _).mpr hadj.symm⟩
    have hle := hsub u
    rcases (by omega : G.degree u = 1 ∨ G.degree u = 2 ∨ G.degree u = 3) with h1 | h2 | h3
    · exact Or.inl (Or.inl ⟨hadj, h1⟩)
    · exact Or.inl (Or.inr ⟨hadj, h2⟩)
    · exact Or.inr ⟨hadj, h3⟩
  have hd12 : Disjoint (degreeNeighborFinset G 1 v) (degreeNeighborFinset G 2 v) := by
    rw [Finset.disjoint_left]
    intro u h1 h2; rw [mem_degreeNeighborFinset] at h1 h2; omega
  have hd123 : Disjoint (degreeNeighborFinset G 1 v ∪ degreeNeighborFinset G 2 v)
      (degreeNeighborFinset G 3 v) := by
    rw [Finset.disjoint_left]
    intro u h12 h3
    simp only [Finset.mem_union, mem_degreeNeighborFinset] at h12 h3
    rcases h12 with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
  have hsum : ∀ k, setWeight G (degreeNeighborFinset G k v) =
      vertexWeightOfDegree k * degreeNeighborCount G k v := by
    intro k
    rw [setWeight_def, degreeNeighborCount_def]
    have hc : ∑ u ∈ degreeNeighborFinset G k v, vertexWeight G u =
        ∑ _u ∈ degreeNeighborFinset G k v, vertexWeightOfDegree k :=
      Finset.sum_congr rfl fun u hu ↦ by
        rw [mem_degreeNeighborFinset] at hu
        simp [vertexWeight_def, hu.2]
    rw [hc, Finset.sum_const, smul_eq_mul, mul_comm]
  rw [hpart, setWeight_union_of_disjoint G hd123, setWeight_union_of_disjoint G hd12,
    hsum 1, hsum 2, hsum 3]
  simp only [vertexWeightOfDegree_one, vertexWeightOfDegree_two, vertexWeightOfDegree_three]
  omega

/-- A vertex `w` is a **$2$-step neighbor** of `v` in `G` if `w ≠ v` and `v, w` are joined by a
path `v - u - w` of length `2`. -/
def IsTwoStepNeighbor (G : SimpleGraph V) (v w : V) : Prop :=
  w ≠ v ∧ ∃ u : V, G.Adj v u ∧ G.Adj u w

@[simp, grind =]
lemma isTwoStepNeighbor_iff (G : SimpleGraph V) (v w : V) :
    IsTwoStepNeighbor G v w ↔ w ≠ v ∧ ∃ u : V, G.Adj v u ∧ G.Adj u w := Iff.rfl

/-- Finset of $2$-step $2$-neighbors of `v` in a finite graph `G`. -/
noncomputable def twoStepDegreeTwoFinset [Fintype V] (G : SimpleGraph V) [G.LocallyFinite]
    (v : V) : Finset V := by
  classical
  exact Finset.univ.filter fun w ↦ IsTwoStepNeighbor G v w ∧ G.degree w = 2

@[simp, grind =]
lemma mem_twoStepDegreeTwoFinset [Fintype V] (G : SimpleGraph V) [G.LocallyFinite] (v w : V) :
    w ∈ twoStepDegreeTwoFinset G v ↔ IsTwoStepNeighbor G v w ∧ G.degree w = 2 := by
  classical simp [twoStepDegreeTwoFinset]

/-- The class $A_i$ of $3$-vertices in `G` with exactly `i` $2$-neighbors. -/
noncomputable def setA [Fintype V] (G : SimpleGraph V) [G.LocallyFinite] (i : ℕ) : Finset V := by
  classical
  exact Finset.univ.filter fun v ↦ G.degree v = 3 ∧ degreeNeighborCount G 2 v = i

@[simp, grind =]
lemma mem_setA [Fintype V] (G : SimpleGraph V) [G.LocallyFinite] (i : ℕ) (v : V) :
    v ∈ setA G i ↔ G.degree v = 3 ∧ degreeNeighborCount G 2 v = i := by
  classical simp [setA]

/-- The class $B_i$ of $2$-vertices in `G` with exactly `i` $2$-neighbors. -/
noncomputable def setB [Fintype V] (G : SimpleGraph V) [G.LocallyFinite] (i : ℕ) : Finset V := by
  classical
  exact Finset.univ.filter fun v ↦ G.degree v = 2 ∧ degreeNeighborCount G 2 v = i

@[simp, grind =]
lemma mem_setB [Fintype V] (G : SimpleGraph V) [G.LocallyFinite] (i : ℕ) (v : V) :
    v ∈ setB G i ↔ G.degree v = 2 ∧ degreeNeighborCount G 2 v = i := by
  classical simp [setB]

end DegreeNeighbors

/-! ### 4. Near Independent Dominating Sets -/

section NearIndepDomination

variable {V : Type*}

/-- A vertex subset `X` of `G` is a **near independent dominating set** if `X` dominates `G` and
the induced subgraph `G[X]` has maximum degree at most `1`. -/
def IsNearIndepDominatingSet (G : SimpleGraph V) (X : Set V) [(G.induce X).LocallyFinite] : Prop :=
  G.IsDominatingSet X ∧ ∀ v : X, (G.induce X).degree v ≤ 1

lemma isNearIndepDominatingSet_def (G : SimpleGraph V) (X : Set V)
    [(G.induce X).LocallyFinite] :
    IsNearIndepDominatingSet G X ↔
      G.IsDominatingSet X ∧ ∀ v : X, (G.induce X).degree v ≤ 1 := Iff.rfl

/-- Every independent dominating set is a near independent dominating set. -/
lemma IsIndepDominatingSet.isNearIndepDominatingSet {G : SimpleGraph V} {X : Set V}
    [(G.induce X).LocallyFinite] (hX : G.IsIndepDominatingSet X) :
    IsNearIndepDominatingSet G X := by
  refine ⟨hX.isDominatingSet, fun ⟨v, hv⟩ ↦ ?_⟩
  classical
  have hemp : (G.induce X).neighborFinset ⟨v, hv⟩ = ∅ := by
    ext ⟨u, hu⟩
    simp only [mem_neighborFinset, comap_adj, Function.Embedding.coe_subtype,
      Finset.notMem_empty, iff_false]
    intro hadj
    exact hX.isIndepSet hv hu (fun h ↦ hadj.ne h) hadj
  rw [← card_neighborFinset_eq_degree, hemp, Finset.card_empty]
  exact Nat.zero_le 1

end NearIndepDomination

end Papers.arxiv_2112_11720
