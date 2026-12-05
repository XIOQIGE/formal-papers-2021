module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yongtao Li and Yuejian Peng,
   "Sufficient spectral conditions for graphs being k-edge-Hamiltonian or k-Hamiltonian",
   arXiv:2109.01973 (https://arxiv.org/abs/2109.01973; final revised version 2021-12-20;
   published in Linear and Multilinear Algebra 71 (13) (2023), 2093-2113,
   DOI: 10.1080/03081087.2022.2093321). Original paper copyright (c) 2021 the authors,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4 (licensed under
   Apache-2.0); no endorsement by the original authors is implied.
   See README.md. -/

public import Papers.arxiv_2109_01973.ExtremalFamilies
public import Papers.arxiv_2109_01973.HamiltonianClosure

import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.SimpleGraph.Acyclic
import TauCeti.Combinatorics.SimpleGraph.Paths

/-!
# Edge-Count Stability for $k$-Edge-Hamiltonian and $k$-Hamiltonian Graphs

This module formalizes the closure-based edge-count stability theorems in Section 3 of Yongtao Li
and Yuejian Peng, *Sufficient spectral conditions for graphs being $k$-edge-Hamiltonian or
$k$-Hamiltonian* (`arXiv:2109.01973`, final revised version 2021-12-20):

1. The shared $(n + k)$-closure clique and frontier decomposition (`Claim 3.1` and `Claim 3.2`
   together with canonical graph isomorphisms to `HGraph n k δ` and `LGraph n k δ` at the two
   boundary frontier sizes `s = δ` and `s = k + 1`).
2. Theorem 3.5 (`\label{thmFKL}`, Füredi–Kostochka–Luo 2019), proved via a virtual linear-forest
   contraction and greedy bridging reduction inside the $(n + k)$-closure.
3. Theorem 3.6 and Corollary 3.7, together with reusable `k = 0` closure-stability
   bridges for Erdős's corollary and Nikiforov's theorem.

## Main declarations

* `Papers.arxiv_2109_01973.LGraph_succ_iso_HGraph_succ`: canonical graph isomorphism
  `LGraph n k (k + 1) ≃g HGraph n k (k + 1)`.
* `Papers.arxiv_2109_01973.sClosed_structure_of_bounds`: structural decomposition of the
  `(n + k)`-closure of `G` under clique-size edge bounds into `⊤`, `HGraph n k δ`, `LGraph n k δ`,
  or a universal-frontier clique configuration with `k + 2 ≤ F.card ≤ δ - 1`.
* `Papers.arxiv_2109_01973.isKHamiltonian_or_isSpanningSubgraphOf_of_sClosure_bounds`:
  general $k$-Hamiltonian closure-stability criterion parameterized by the clique-size edge
  bounds.
* `Papers.arxiv_2109_01973.isHamiltonian_or_isSpanningSubgraphOf_of_sClosure_bounds`:
  general `k = 0` closure-stability criterion parameterized by the clique-size edge bounds.

## Source correspondence

Corresponds to `Final-Revised-Li-Peng-k-Hamiltonian-2021-12-20.tex`
(`arXiv:2109.01973`, Section 3).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2109_01973

open Finset Function SimpleGraph

/-! ### 1. Boundary Isomorphism and Closed-Graph Clique Decomposition -/

section BoundaryIso

/-- At `δ = k + 1`, `SimpleGraph.LGraph n k (k + 1)` is canonically isomorphic to
`SimpleGraph.HGraph n k (k + 1)` (exchanging the single vertex of `X` with an independent vertex
and matching the two `(n - k - 2)`-cliques `Z`). -/
def LGraph_succ_iso_HGraph_succ (n k : ℕ) : LGraph n k (k + 1) ≃g HGraph n k (k + 1) where
  toEquiv :=
    { toFun := fun v ↦ match v with
        | .inl y => .inl y
        | .inr (.inl z) => .inr (.inl (Fin.cast (by omega) z))
        | .inr (.inr x) => .inr (.inr (Fin.cast (by omega) x))
      invFun := fun v ↦ match v with
        | .inl y => .inl y
        | .inr (.inl z) => .inr (.inl (Fin.cast (by omega) z))
        | .inr (.inr x) => .inr (.inr (Fin.cast (by omega) x))
      left_inv := fun v ↦ by rcases v with y | (z | x) <;> simp
      right_inv := fun v ↦ by rcases v with y | (z | x) <;> simp }
  map_rel_iff' := fun {a b} ↦ by
    rcases a with y₁ | (z₁ | x₁) <;> rcases b with y₂ | (z₂ | x₂)
    · simp [Fin.ext_iff]
    · simp
    · simp
    · simp
    · simp [Fin.ext_iff]
    · simp
    · simp
    · simp
    · simp only [Equiv.coe_fn_mk, LGraph_adj_inr_inr_inr_inr, HGraph_adj_inr_inr_inr_inr, ne_eq]
      have h1 : x₁.val = 0 := by have := x₁.isLt; omega
      have h2 : x₂.val = 0 := by have := x₂.isLt; omega
      simp [Fin.ext_iff, h1, h2]

end BoundaryIso

section ClosureDecomposition

private lemma two_mul_card_edgeFinset_split {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (C : Finset V) :
    2 * G.edgeFinset.card =
      (∑ v ∈ C, (G.neighborFinset v ∩ C).card) +
        ∑ v ∈ Cᶜ, (G.degree v + (G.neighborFinset v ∩ C).card) := by
  have hsum := G.sum_degrees_eq_twice_card_edges
  rw [← Finset.sum_add_sum_compl C] at hsum
  have hC : ∑ v ∈ C, G.degree v =
      (∑ v ∈ C, (G.neighborFinset v ∩ C).card) +
        ∑ v ∈ C, (G.neighborFinset v ∩ Cᶜ).card := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [← G.card_neighborFinset_eq_degree, ← Finset.card_union_of_disjoint
      (Finset.disjoint_left.mpr fun w hw1 hw2 ↦
        (Finset.mem_compl.mp (Finset.mem_inter.mp hw2).2) (Finset.mem_inter.mp hw1).2)]
    congr 1; ext w; simp
  have hcross : ∑ v ∈ C, (G.neighborFinset v ∩ Cᶜ).card =
      ∑ v ∈ Cᶜ, (G.neighborFinset v ∩ C).card := by
    have lhs_eq : ∑ v ∈ C, (G.neighborFinset v ∩ Cᶜ).card =
        ∑ v ∈ C, ∑ w ∈ Cᶜ, if G.Adj v w then 1 else 0 := by
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      have heq : Cᶜ.filter (fun w ↦ G.Adj v w) = G.neighborFinset v ∩ Cᶜ := by
        ext w; simp [mem_neighborFinset, and_comm]
      rw [← heq, Finset.card_filter]
    have rhs_eq : ∑ v ∈ Cᶜ, (G.neighborFinset v ∩ C).card =
        ∑ v ∈ Cᶜ, ∑ w ∈ C, if G.Adj w v then 1 else 0 := by
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      have heq : C.filter (fun w ↦ G.Adj w v) = G.neighborFinset v ∩ C := by
        ext w; simp [mem_neighborFinset, adj_comm, and_comm]
      rw [← heq, Finset.card_filter]
    rw [lhs_eq, rhs_eq, Finset.sum_comm]
  rw [hC, hcross, add_assoc, ← Finset.sum_add_distrib] at hsum
  calc 2 * G.edgeFinset.card
      = ∑ v ∈ C, (G.neighborFinset v ∩ C).card +
          ∑ v ∈ Cᶜ, ((G.neighborFinset v ∩ C).card + G.degree v) := hsum.symm
    _ = ∑ v ∈ C, (G.neighborFinset v ∩ C).card +
          ∑ v ∈ Cᶜ, (G.degree v + (G.neighborFinset v ∩ C).card) := by
        congr 1; refine Finset.sum_congr rfl fun _ _ ↦ add_comm _ _

private lemma sClosed_clique_card_ge_of_bounds {V : Type*} [Fintype V]
    {G' : SimpleGraph V} [DecidableRel G'.Adj] {k δ : ℕ}
    (hclosed : IsSClosed (Fintype.card V + k) G') (hne_top : G' ≠ ⊤)
    (hk : k < δ) (hn2δ : 2 * δ ≤ Fintype.card V + k)
    (hmin : δ ≤ G'.minDegree)
    (hCase1 : ∀ t : ℕ, 1 ≤ t → t ≤ Fintype.card V - δ + k - 1 →
      4 * G'.edgeFinset.card ≤ 2 * t * (t - 1) +
        (Fintype.card V - t) * (Fintype.card V + k - 1 + 2 * (t - 1)) →
      2 * G'.edgeFinset.card ≤ t * (t - 1) +
        2 * (Fintype.card V - t) * (Fintype.card V + k - t) →
      False) :
    ∃ C : Finset V, G'.IsClique (C : Set V) ∧ C.card = Fintype.card V - δ + k ∧
      (∀ v ∉ C, G'.degree v ≤ Fintype.card V + k - C.card) := by
  classical
  set n := Fintype.card V
  let heavy : Finset V := Finset.univ.filter fun v ↦ n + k ≤ 2 * G'.degree v
  have hheavy_cl : G'.IsClique (heavy : Set V) := fun u hu v hv huv ↦ by
    simp only [heavy, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
    exact (isSClosed_iff_degree (n + k) G').mp hclosed huv (by omega)
  let cands : Finset (Finset V) := Finset.univ.filter fun S ↦ heavy ⊆ S ∧ G'.IsClique (S : Set V)
  have hcands_ne : cands.Nonempty :=
    ⟨heavy, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Subset.rfl, hheavy_cl⟩⟩
  obtain ⟨C, hC_mem, hC_max⟩ := cands.exists_max_image Finset.card hcands_ne
  rw [Finset.mem_filter] at hC_mem
  obtain ⟨_, hheavy_C, hC_cl⟩ := hC_mem
  have hC_ne : C.Nonempty := by
    by_contra hC_emp
    rw [Finset.not_nonempty_iff_eq_empty] at hC_emp
    obtain ⟨v₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < n)
    have hsing_mem : ({v₀} : Finset V) ∈ cands := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, by simp [IsClique]⟩
      rw [hC_emp] at hheavy_C
      exact hheavy_C.trans (Finset.empty_subset _)
    have hle := hC_max {v₀} hsing_mem
    simp [hC_emp] at hle
  have hnot_heavy : ∀ v ∉ C, 2 * G'.degree v ≤ n + k - 1 := fun v hvC ↦ by
    have hvh : v ∉ heavy := fun h ↦ hvC (hheavy_C h)
    simp only [heavy, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hvh
    omega
  have hdegC_le : ∀ v ∉ C, (G'.neighborFinset v ∩ C).card ≤ C.card - 1 := fun v hvC ↦ by
    by_contra! hgt
    have heq : G'.neighborFinset v ∩ C = C :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
    have hins_cl : G'.IsClique ((insert v C : Finset V) : Set V) := by
      rw [Finset.coe_insert]
      exact hC_cl.insert fun u hu _ ↦
        (mem_neighborFinset G' v u).mp (Finset.mem_inter.mp (heq.symm ▸ hu)).1
    have hle := hC_max (insert v C) (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hheavy_C.trans (Finset.subset_insert v C), hins_cl⟩)
    rw [Finset.card_insert_of_notMem hvC] at hle; omega
  have hdeg_compl_le : ∀ v ∉ C, G'.degree v ≤ n + k - C.card := fun v hvC ↦ by
    by_contra! hgt
    have hins_cl : G'.IsClique ((insert v C : Finset V) : Set V) := by
      rw [Finset.coe_insert]
      refine hC_cl.insert fun u hu _ ↦ ?_
      have hu_deg : C.card - 1 ≤ G'.degree u := by
        rw [← G'.card_neighborFinset_eq_degree]
        have hsub : C.erase u ⊆ G'.neighborFinset u := fun w hw ↦ by
          rw [Finset.mem_erase] at hw
          exact (mem_neighborFinset G' u w).mpr (hC_cl hu hw.2 hw.1.symm)
        exact (Finset.card_erase_of_mem hu).symm.le.trans (Finset.card_le_card hsub)
      exact (isSClosed_iff_degree (n + k) G').mp hclosed (fun h ↦ hvC (h.symm ▸ hu)) (by omega)
    have hle := hC_max (insert v C) (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hheavy_C.trans (Finset.subset_insert v C), hins_cl⟩)
    rw [Finset.card_insert_of_notMem hvC] at hle; omega
  have hC_ge : n - δ + k ≤ C.card := by
    by_contra! hlt
    have hsplit := two_mul_card_edgeFinset_split G' C
    have hsumC : ∑ v ∈ C, (G'.neighborFinset v ∩ C).card ≤ C.card * (C.card - 1) := by
      calc ∑ v ∈ C, (G'.neighborFinset v ∩ C).card
          ≤ ∑ _v ∈ C, (C.card - 1) := Finset.sum_le_sum fun v hv ↦ by
            have hsub : G'.neighborFinset v ∩ C ⊆ C.erase v := fun w hw ↦ by
              rw [Finset.mem_inter, mem_neighborFinset] at hw
              exact Finset.mem_erase.mpr ⟨hw.1.ne', hw.2⟩
            exact (Finset.card_le_card hsub).trans_eq (Finset.card_erase_of_mem hv)
        _ = C.card * (C.card - 1) := by rw [Finset.sum_const, smul_eq_mul]
    have hcompl_card : Cᶜ.card = n - C.card := Finset.card_compl C
    have h4 : 4 * G'.edgeFinset.card ≤ 2 * C.card * (C.card - 1) +
        (n - C.card) * (n + k - 1 + 2 * (C.card - 1)) := by
      have hsum_compl : ∑ v ∈ Cᶜ, (2 * G'.degree v + 2 * (G'.neighborFinset v ∩ C).card) ≤
          (n - C.card) * (n + k - 1 + 2 * (C.card - 1)) := by
        calc ∑ v ∈ Cᶜ, (2 * G'.degree v + 2 * (G'.neighborFinset v ∩ C).card)
            ≤ ∑ _v ∈ Cᶜ, (n + k - 1 + 2 * (C.card - 1)) := Finset.sum_le_sum fun v hv ↦ by
              rw [Finset.mem_compl] at hv
              have h1 := hnot_heavy v hv; have h2 := hdegC_le v hv; omega
          _ = Cᶜ.card * (n + k - 1 + 2 * (C.card - 1)) := by rw [Finset.sum_const, smul_eq_mul]
          _ = (n - C.card) * (n + k - 1 + 2 * (C.card - 1)) := by rw [hcompl_card]
      have hdoub : 2 * ∑ v ∈ Cᶜ, (G'.degree v + (G'.neighborFinset v ∩ C).card) =
          ∑ v ∈ Cᶜ, (2 * G'.degree v + 2 * (G'.neighborFinset v ∩ C).card) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
      have hmul : 2 * (C.card * (C.card - 1)) = 2 * C.card * (C.card - 1) := by ring
      omega
    have h2 : 2 * G'.edgeFinset.card ≤ C.card * (C.card - 1) +
        2 * (n - C.card) * (n + k - C.card) := by
      have hsum_compl : ∑ v ∈ Cᶜ, (G'.degree v + (G'.neighborFinset v ∩ C).card) ≤
          2 * (n - C.card) * (n + k - C.card) := by
        calc ∑ v ∈ Cᶜ, (G'.degree v + (G'.neighborFinset v ∩ C).card)
            ≤ ∑ _v ∈ Cᶜ, (2 * (n + k - C.card)) := Finset.sum_le_sum fun v hv ↦ by
              rw [Finset.mem_compl] at hv
              have h1 := hdeg_compl_le v hv
              have h2 : (G'.neighborFinset v ∩ C).card ≤ G'.degree v := by
                rw [← G'.card_neighborFinset_eq_degree]
                exact Finset.card_le_card Finset.inter_subset_left
              omega
          _ = Cᶜ.card * (2 * (n + k - C.card)) := by rw [Finset.sum_const, smul_eq_mul]
          _ = 2 * (n - C.card) * (n + k - C.card) := by rw [hcompl_card]; ring
      omega
    exact hCase1 C.card hC_ne.card_pos (by omega) h4 h2
  have hC_le : C.card ≤ n - δ + k := by
    by_contra! hgt
    have hC_lt_univ : C.card < n := by
      by_contra! hge
      have hC_univ : C = Finset.univ :=
        Finset.eq_univ_of_card C (le_antisymm (Finset.card_le_univ C) hge)
      apply hne_top
      rw [eq_top_iff_forall_ne_adj]
      intro u v huv
      exact hC_cl (hC_univ ▸ Finset.mem_univ u) (hC_univ ▸ Finset.mem_univ v) huv
    obtain ⟨v, hvC⟩ : ∃ v : V, v ∉ C := by
      by_contra! hall
      have huc : C.card = n := by rw [Finset.eq_univ_iff_forall.mpr hall, Finset.card_univ]
      omega
    have hins_cl : G'.IsClique ((insert v C : Finset V) : Set V) := by
      rw [Finset.coe_insert]
      refine hC_cl.insert fun u hu _ ↦ ?_
      have hu_deg : C.card - 1 ≤ G'.degree u := by
        rw [← G'.card_neighborFinset_eq_degree]
        have hsub : C.erase u ⊆ G'.neighborFinset u := fun w hw ↦ by
          rw [Finset.mem_erase] at hw
          exact (mem_neighborFinset G' u w).mpr (hC_cl hu hw.2 hw.1.symm)
        exact (Finset.card_erase_of_mem hu).symm.le.trans (Finset.card_le_card hsub)
      have hv_deg : δ ≤ G'.degree v := hmin.trans (G'.minDegree_le_degree v)
      have h1 : n - δ + k ≤ C.card - 1 := by omega
      exact (isSClosed_iff_degree (n + k) G').mp hclosed (fun h ↦ hvC (h ▸ hu)) (by omega)
    have hle := hC_max (insert v C) (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hheavy_C.trans (Finset.subset_insert v C), hins_cl⟩)
    rw [Finset.card_insert_of_notMem hvC] at hle; omega
  exact ⟨C, hC_cl, le_antisymm hC_le hC_ge, hdeg_compl_le⟩

private lemma three_part_sum_injective {V : Type*} {A B C : Finset V}
    {a b c : ℕ} (eA : Fin a ≃ A) (eB : Fin b ≃ B) (eC : Fin c ≃ C)
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C) :
    Function.Injective (Sum.elim (fun y : Fin a ↦ (eA y).1)
      (Sum.elim (fun z : Fin b ↦ (eB z).1) (fun w : Fin c ↦ (eC w).1))) := fun x₁ x₂ hx ↦ by
  rcases x₁ with y₁ | (z₁ | w₁) <;> rcases x₂ with y₂ | (z₂ | w₂) <;> dsimp at hx
  · exact congrArg Sum.inl (eA.injective (Subtype.ext hx))
  · exact absurd (hx ▸ (eA y₁).2) (Finset.disjoint_right.mp hAB (eB z₂).2)
  · exact absurd (hx ▸ (eA y₁).2) (Finset.disjoint_right.mp hAC (eC w₂).2)
  · exact absurd (hx.symm ▸ (eA y₂).2) (Finset.disjoint_right.mp hAB (eB z₁).2)
  · exact congrArg (Sum.inr ∘ Sum.inl) (eB.injective (Subtype.ext hx))
  · exact absurd (hx ▸ (eB z₁).2) (Finset.disjoint_right.mp hBC (eC w₂).2)
  · exact absurd (hx.symm ▸ (eA y₂).2) (Finset.disjoint_right.mp hAC (eC w₁).2)
  · exact absurd (hx.symm ▸ (eB z₂).2) (Finset.disjoint_right.mp hBC (eC w₁).2)
  · exact congrArg (Sum.inr ∘ Sum.inr) (eC.injective (Subtype.ext hx))

/-- Structural frontier characterization of an `(n + k)`-closed non-complete graph `G'` whose
largest clique `C` has size `n - δ + k` and whose non-clique vertices have degree at most `δ`. -/
private lemma frontier_dichotomy_of_sClosed {V : Type*} [Fintype V] [DecidableEq V]
    {G' : SimpleGraph V} [DecidableRel G'.Adj] {k δ : ℕ}
    (hclosed : IsSClosed (Fintype.card V + k) G')
    (hk : k < δ) (hn2δ : 2 * δ ≤ Fintype.card V + k) (hmin : δ ≤ G'.minDegree)
    {C : Finset V} (hC_cl : G'.IsClique (C : Set V)) (hC_card : C.card = Fintype.card V - δ + k)
    (hdeg_H : ∀ v ∉ C, G'.degree v ≤ Fintype.card V + k - C.card) :
    Nonempty (G' ≃g HGraph (Fintype.card V) k δ) ∨
    Nonempty (G' ≃g LGraph (Fintype.card V) k δ) ∨
    ∃ F : Finset V, F ⊆ C ∧ k + 2 ≤ F.card ∧ F.card ≤ δ - 1 ∧
      (∀ u ∈ F, ∀ w : V, w ≠ u → G'.Adj u w) ∧
      (∀ v ∈ Cᶜ, G'.degree v = δ ∧ G'.neighborFinset v ∩ C = F) ∧
      (∀ u ∈ C \ F, ∀ v ∈ Cᶜ, ¬ G'.Adj u v) := by
  set n := Fintype.card V
  let H : Finset V := Cᶜ
  let F : Finset V := C.filter fun u ↦ ∃ v ∈ H, G'.Adj u v
  have hH_card : H.card = δ - k := by rw [Finset.card_compl, hC_card]; omega
  have hdeg_H_eq : ∀ v ∈ H, G'.degree v = δ := fun v hv ↦ by
    have h1 := hdeg_H v (Finset.mem_compl.mp hv)
    have h2 : δ ≤ G'.degree v := hmin.trans (G'.minDegree_le_degree v)
    rw [hC_card] at h1; omega
  have hF_univ : ∀ u ∈ F, ∀ w : V, w ≠ u → G'.Adj u w := fun u hu w hwu ↦ by
    rw [Finset.mem_filter] at hu
    obtain ⟨huC, ⟨v₀, hv₀H, huv₀⟩⟩ := hu
    by_cases hwC : w ∈ C
    · exact hC_cl huC hwC hwu.symm
    · have hu_deg : n - δ + k ≤ G'.degree u := by
        rw [← G'.card_neighborFinset_eq_degree]
        have hsub : insert v₀ (C.erase u) ⊆ G'.neighborFinset u := fun z hz ↦ by
          rw [mem_neighborFinset]
          rcases Finset.mem_insert.mp hz with rfl | hz'
          · exact huv₀
          · rw [Finset.mem_erase] at hz'; exact hC_cl huC hz'.2 hz'.1.symm
        have hv₀_not : v₀ ∉ C.erase u := fun h ↦
          (Finset.mem_compl.mp hv₀H) (Finset.mem_erase.mp h).2
        calc n - δ + k = (C.card - 1) + 1 := by omega
          _ = (C.erase u).card + 1 := by rw [Finset.card_erase_of_mem huC]
          _ = (insert v₀ (C.erase u)).card := (Finset.card_insert_of_notMem hv₀_not).symm
          _ ≤ (G'.neighborFinset u).card := Finset.card_le_card hsub
      have hw_deg : G'.degree w = δ := hdeg_H_eq w (Finset.mem_compl.mpr hwC)
      exact (isSClosed_iff_degree (n + k) G').mp hclosed hwu.symm (by omega)
  have hnbr_H : ∀ v ∈ H, G'.neighborFinset v ∩ C = F := fun v hv ↦ by
    ext u; simp only [Finset.mem_inter, mem_neighborFinset, F, Finset.mem_filter]
    exact ⟨fun ⟨hvu, huC⟩ ↦ ⟨huC, v, hv, hvu.symm⟩,
      fun ⟨huC, v', hv', huv'⟩ ↦
        ⟨(hF_univ u (Finset.mem_filter.mpr ⟨huC, v', hv', huv'⟩) v
          (fun h ↦ (Finset.mem_compl.mp hv) (h ▸ huC))).symm, huC⟩⟩
  have hF_le : F.card ≤ δ := by
    obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp (by rw [hH_card]; omega : 0 < H.card)
    calc F.card = (G'.neighborFinset v₀ ∩ C).card := by rw [hnbr_H v₀ hv₀]
      _ ≤ (G'.neighborFinset v₀).card := Finset.card_le_card Finset.inter_subset_left
      _ = G'.degree v₀ := G'.card_neighborFinset_eq_degree v₀
      _ = δ := hdeg_H_eq v₀ hv₀
  have hF_ge : k + 1 ≤ F.card := by
    obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp (by rw [hH_card]; omega : 0 < H.card)
    have hsub : G'.neighborFinset v₀ ⊆ F ∪ H.erase v₀ := fun u hu ↦ by
      rw [mem_neighborFinset] at hu
      by_cases huC : u ∈ C
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨huC, v₀, hv₀, hu.symm⟩)
      · exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hu.ne', Finset.mem_compl.mpr huC⟩)
    have hcard := Finset.card_le_card hsub
    have hunion := Finset.card_union_le F (H.erase v₀)
    rw [G'.card_neighborFinset_eq_degree, hdeg_H_eq v₀ hv₀] at hcard
    rw [Finset.card_erase_of_mem hv₀, hH_card] at hunion
    omega
  have hUF_nadj : ∀ u ∈ C \ F, ∀ v ∈ H, ¬ G'.Adj u v := fun u hu v hv huv ↦ by
    rw [Finset.mem_sdiff] at hu
    exact hu.2 (Finset.mem_filter.mpr ⟨hu.1, v, hv, huv⟩)
  have hFU_disj : Disjoint F (C \ F) := disjoint_sdiff_self_right
  have hFH_disj : Disjoint F H :=
    Finset.disjoint_left.mpr fun u huF huH ↦
      (Finset.mem_compl.mp huH) (Finset.filter_subset _ _ huF)
  have hUH_disj : Disjoint (C \ F) H :=
    Finset.disjoint_left.mpr fun u huU huH ↦ (Finset.mem_compl.mp huH) (Finset.mem_sdiff.mp huU).1
  by_cases hs_min : F.card = k + 1
  · right; left
    have hH_cl : G'.IsClique (H : Set V) := fun v₁ hv₁ v₂ hv₂ hne ↦ by
      have hsub : G'.neighborFinset v₁ ⊆ F ∪ H.erase v₁ := fun u hu ↦ by
        rw [mem_neighborFinset] at hu
        by_cases huC : u ∈ C
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨huC, v₁, hv₁, hu.symm⟩)
        · exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hu.ne', Finset.mem_compl.mpr huC⟩)
      have hdisj : Disjoint F (H.erase v₁) := Finset.disjoint_left.mpr fun u huF huH ↦
        (Finset.mem_compl.mp (Finset.mem_erase.mp huH).2) (Finset.filter_subset _ _ huF)
      have heq_card : (G'.neighborFinset v₁).card = (F ∪ H.erase v₁).card := by
        rw [G'.card_neighborFinset_eq_degree, hdeg_H_eq v₁ hv₁,
          Finset.card_union_of_disjoint hdisj, hs_min, Finset.card_erase_of_mem hv₁, hH_card]
        omega
      have heq := Finset.eq_of_subset_of_card_le hsub heq_card.ge
      exact (mem_neighborFinset G' v₁ v₂).mp
        (heq ▸ Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hne.symm, hv₂⟩))
    let eF : Fin (k + 1) ≃ F := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hs_min])).symm
    let eU : Fin (n - δ - 1) ≃ ↥(C \ F : Finset V) :=
      (Fintype.equivFinOfCardEq (by
        rw [Fintype.card_coe, Finset.card_sdiff_of_subset (Finset.filter_subset _ _),
          hC_card, hs_min]; omega)).symm
    let eH : Fin (δ - k) ≃ H :=
      (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hH_card])).symm
    let φ_to : LGraphVert n k δ → V := Sum.elim (fun y ↦ (eF y).1)
      (Sum.elim (fun z ↦ (eU z).1) (fun w ↦ (eH w).1))
    have hinj : Function.Injective φ_to :=
      three_part_sum_injective eF eU eH hFU_disj hFH_disj hUH_disj
    have hbij : Function.Bijective φ_to :=
      (Fintype.bijective_iff_injective_and_card φ_to).mpr
        ⟨hinj, by rw [card_LGraphVert (by omega) (by omega)]⟩
    let eqv := Equiv.ofBijective φ_to hbij
    have hdir : ∀ a₁ a₂ : LGraphVert n k δ,
        (LGraph n k δ).Adj a₁ a₂ ↔ G'.Adj (φ_to a₁) (φ_to a₂) := by
      intro a₁ a₂
      rcases a₁ with y₁ | (z₁ | x₁) <;> rcases a₂ with y₂ | (z₂ | x₂) <;> dsimp [φ_to]
      · simp only [LGraph_adj_inl, ne_eq]
        exact ⟨fun hne ↦ hC_cl (Finset.filter_subset _ _ (eF y₁).2)
          (Finset.filter_subset _ _ (eF y₂).2) (fun h ↦ hne (eF.injective (Subtype.ext h))),
          fun hadj heq ↦ G'.irrefl (heq ▸ hadj)⟩
      · simp only [LGraph_adj_inl_inr, true_iff]
        exact hF_univ _ (eF y₁).2 _ fun h ↦ (Finset.mem_sdiff.mp (eU z₂).2).2 (h ▸ (eF y₁).2)
      · simp only [LGraph_adj_inl_inr, true_iff]
        exact hF_univ _ (eF y₁).2 _ fun h ↦
          (Finset.mem_compl.mp (eH x₂).2) (h ▸ Finset.filter_subset _ _ (eF y₁).2)
      · simp only [LGraph_adj_inr_inl, true_iff]
        exact (hF_univ _ (eF y₂).2 _ fun (h : (eU z₁ : V) = (eF y₂ : V)) ↦
          (Finset.mem_sdiff.mp (eU z₁).2).2 (h ▸ (eF y₂).2)).symm
      · simp only [LGraph_adj_inr_inl_inr_inl, ne_eq]
        exact ⟨fun hne ↦ hC_cl (Finset.mem_sdiff.mp (eU z₁).2).1
          (Finset.mem_sdiff.mp (eU z₂).2).1 (fun h ↦ hne (eU.injective (Subtype.ext h))),
          fun hadj heq ↦ G'.irrefl (heq ▸ hadj)⟩
      · simp only [LGraph_adj_inr_inl_inr_inr, false_iff]
        exact hUF_nadj _ (eU z₁).2 _ (eH x₂).2
      · simp only [LGraph_adj_inr_inl, true_iff]
        exact (hF_univ _ (eF y₂).2 _ fun h ↦
          (Finset.mem_compl.mp (eH x₁).2)
            (by rw [h]; exact Finset.filter_subset _ _ (eF y₂).2)).symm
      · simp only [LGraph_adj_inr_inr_inr_inl, false_iff]
        exact fun h ↦ hUF_nadj _ (eU z₂).2 _ (eH x₁).2 h.symm
      · simp only [LGraph_adj_inr_inr_inr_inr, ne_eq]
        exact ⟨fun hne ↦ hH_cl (eH x₁).2 (eH x₂).2 (fun h ↦ hne (eH.injective (Subtype.ext h))),
          fun hadj heq ↦ G'.irrefl (heq ▸ hadj)⟩
    have hdir_symm : ∀ a b : V, G'.Adj a b ↔ (LGraph n k δ).Adj (eqv.symm a) (eqv.symm b) := by
      intro a b
      rw [(hdir (eqv.symm a) (eqv.symm b))]
      have ha : eqv (eqv.symm a) = a := eqv.apply_symm_apply a
      have hb : eqv (eqv.symm b) = b := eqv.apply_symm_apply b
      change G'.Adj a b ↔ G'.Adj (eqv (eqv.symm a)) (eqv (eqv.symm b))
      rw [ha, hb]
    exact ⟨({ toEquiv := eqv.symm, map_rel_iff' := fun {a b} ↦ (hdir_symm a b).symm } :
      G' ≃g LGraph n k δ)⟩
  · by_cases hs_max : F.card = δ
    · left
      have hH_ind : ∀ v₁ ∈ H, ∀ v₂ ∈ H, ¬ G'.Adj v₁ v₂ := fun v₁ hv₁ v₂ hv₂ hadj ↦ by
        have hsub : F ⊆ G'.neighborFinset v₁ := fun u hu ↦ (mem_neighborFinset G' v₁ u).mpr
          (hF_univ u hu v₁ fun h ↦ (Finset.mem_compl.mp hv₁) (h ▸ Finset.filter_subset _ _ hu)).symm
        have heq_card : F.card = (G'.neighborFinset v₁).card := by
          rw [hs_max, G'.card_neighborFinset_eq_degree, hdeg_H_eq v₁ hv₁]
        have heq := Finset.eq_of_subset_of_card_le hsub heq_card.ge
        exact (Finset.mem_compl.mp hv₂)
          (Finset.filter_subset _ _ (heq ▸ (mem_neighborFinset G' v₁ v₂).mpr hadj))
      let eF : Fin δ ≃ F := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hs_max])).symm
      let eU : Fin (n + k - 2 * δ) ≃ ↥(C \ F : Finset V) :=
        (Fintype.equivFinOfCardEq (by
          rw [Fintype.card_coe, Finset.card_sdiff_of_subset (Finset.filter_subset _ _),
            hC_card, hs_max]; omega)).symm
      let eH : Fin (δ - k) ≃ H :=
        (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hH_card])).symm
      let φ_to : HGraphVert n k δ → V := Sum.elim (fun y ↦ (eF y).1)
        (Sum.elim (fun z ↦ (eU z).1) (fun w ↦ (eH w).1))
      have hinj : Function.Injective φ_to :=
        three_part_sum_injective eF eU eH hFU_disj hFH_disj hUH_disj
      have hbij : Function.Bijective φ_to :=
        (Fintype.bijective_iff_injective_and_card φ_to).mpr
          ⟨hinj, by rw [card_HGraphVert (by omega) hn2δ]⟩
      let eqv := Equiv.ofBijective φ_to hbij
      have hdir : ∀ a₁ a₂ : HGraphVert n k δ,
          (HGraph n k δ).Adj a₁ a₂ ↔ G'.Adj (φ_to a₁) (φ_to a₂) := by
        intro a₁ a₂
        rcases a₁ with y₁ | (z₁ | x₁) <;> rcases a₂ with y₂ | (z₂ | x₂) <;> dsimp [φ_to]
        · simp only [HGraph_adj_inl, ne_eq]
          exact ⟨fun hne ↦ hC_cl (Finset.filter_subset _ _ (eF y₁).2)
            (Finset.filter_subset _ _ (eF y₂).2) (fun h ↦ hne (eF.injective (Subtype.ext h))),
            fun hadj heq ↦ G'.irrefl (heq ▸ hadj)⟩
        · simp only [HGraph_adj_inl_inr, true_iff]
          exact hF_univ _ (eF y₁).2 _ fun h ↦ (Finset.mem_sdiff.mp (eU z₂).2).2 (h ▸ (eF y₁).2)
        · simp only [HGraph_adj_inl_inr, true_iff]
          exact hF_univ _ (eF y₁).2 _ fun h ↦
            (Finset.mem_compl.mp (eH x₂).2) (h ▸ Finset.filter_subset _ _ (eF y₁).2)
        · simp only [HGraph_adj_inr_inl, true_iff]
          exact (hF_univ _ (eF y₂).2 _ fun h ↦
            (Finset.mem_sdiff.mp (eU z₁).2).2 (by rw [h]; exact (eF y₂).2)).symm
        · simp only [HGraph_adj_inr_inl_inr_inl, ne_eq]
          exact ⟨fun hne ↦ hC_cl (Finset.mem_sdiff.mp (eU z₁).2).1
            (Finset.mem_sdiff.mp (eU z₂).2).1 (fun h ↦ hne (eU.injective (Subtype.ext h))),
            fun hadj heq ↦ G'.irrefl (heq ▸ hadj)⟩
        · simp only [HGraph_adj_inr_inl_inr_inr, false_iff]
          exact hUF_nadj _ (eU z₁).2 _ (eH x₂).2
        · simp only [HGraph_adj_inr_inl, true_iff]
          exact (hF_univ _ (eF y₂).2 _ fun h ↦
            (Finset.mem_compl.mp (eH x₁).2)
              (by rw [h]; exact Finset.filter_subset _ _ (eF y₂).2)).symm
        · simp only [HGraph_adj_inr_inr_inr_inl, false_iff]
          exact fun h ↦ hUF_nadj _ (eU z₂).2 _ (eH x₁).2 h.symm
        · simp only [HGraph_adj_inr_inr_inr_inr, false_iff]
          exact hH_ind _ (eH x₁).2 _ (eH x₂).2
      have hdir_symm : ∀ a b : V, G'.Adj a b ↔ (HGraph n k δ).Adj (eqv.symm a) (eqv.symm b) := by
        intro a b
        rw [(hdir (eqv.symm a) (eqv.symm b))]
        have ha : eqv (eqv.symm a) = a := eqv.apply_symm_apply a
        have hb : eqv (eqv.symm b) = b := eqv.apply_symm_apply b
        change G'.Adj a b ↔ G'.Adj (eqv (eqv.symm a)) (eqv (eqv.symm b))
        rw [ha, hb]
      exact ⟨({ toEquiv := eqv.symm, map_rel_iff' := fun {a b} ↦ (hdir_symm a b).symm } :
        G' ≃g HGraph n k δ)⟩
    · right; right
      exact ⟨F, Finset.filter_subset _ _, by omega, by omega, hF_univ,
        fun v hv ↦ ⟨hdeg_H_eq v hv, hnbr_H v hv⟩, hUF_nadj⟩

end ClosureDecomposition

/-! ### 2. k-Hamiltonian Middle Frontier Case and Closure Stability Bridges -/

section KHamiltonianFrontier

private lemma exists_isPath_clique_list {V : Type*} {G' : SimpleGraph V} {C : Finset V}
    (hC_cl : G'.IsClique (C : Set V)) {u v : V} (huC : u ∈ C) (hvC : v ∈ C) (huv : u ≠ v)
    (l : List V) (hl_nd : l.Nodup) (hl_C : ∀ x ∈ l, x ∈ C) (hu_l : u ∉ l) (hv_l : v ∉ l) :
    ∃ p : G'.Walk u v, p.IsPath ∧ p.support = u :: (l ++ [v]) := by
  induction l generalizing u with
  | nil =>
    exact ⟨Walk.cons (hC_cl huC hvC huv) .nil, Walk.IsPath.mk' (by simp [huv]), rfl⟩
  | cons r t ih =>
    rw [List.nodup_cons] at hl_nd
    rw [List.mem_cons] at hu_l hv_l
    push Not at hu_l hv_l
    have hrC : r ∈ C := hl_C r (by simp)
    have hrv : r ≠ v := fun h ↦ hv_l.1 h.symm
    obtain ⟨q, hq_path, hq_supp⟩ :=
      ih hrC hrv hl_nd.2 (fun x hx ↦ hl_C x (by simp [hx])) hl_nd.1 hv_l.2
    have hu_not_q : u ∉ q.support := by
      rw [hq_supp, List.mem_cons, List.mem_append, List.mem_singleton]
      push Not; exact ⟨hu_l.1, hu_l.2, huv⟩
    exact ⟨Walk.cons (hC_cl huC hrC hu_l.1) q, hq_path.cons hu_not_q,
      by simp [Walk.support_cons, hq_supp]⟩

private lemma induce_isHamiltonian_of_walk_cycle {V : Type*} [DecidableEq V]
    {G' : SimpleGraph V} {S : Set V} [Fintype ↥Sᶜ] {a : V} (ha : a ∈ Sᶜ)
    (c : G'.Walk a a) (hc_cyc : c.IsCycle) (hc_supp : ∀ x, x ∈ c.support ↔ x ∈ Sᶜ) :
    (G'.induce Sᶜ).IsHamiltonian := by
  intro _
  have hc_sub : ∀ x ∈ c.support, x ∈ Sᶜ := fun x hx ↦ (hc_supp x).mp hx
  let c' : (G'.induce Sᶜ).Walk ⟨a, ha⟩ ⟨a, ha⟩ := c.induce Sᶜ hc_sub
  have hc'_cyc : c'.IsCycle := by
    refine Walk.IsCycle.of_map (f := (Embedding.induce Sᶜ).toHom) ?_
    rwa [Walk.map_induce]
  have hlen : c'.length = Fintype.card ↥Sᶜ := by
    have hsupp_eq : c'.support = c.support.attachWith _ hc_sub := Walk.support_induce c hc_sub
    have hc'_len : c'.length + 1 = c'.support.length := (Walk.length_support c').symm
    have hc'_tail : c'.support.tail.Nodup := hc'_cyc.support_nodup
    have hcons := List.toFinset_card_of_nodup hc'_tail
    have hcard_univ : c'.support.tail.toFinset = Finset.univ := by
      ext ⟨x, hx⟩
      simp only [List.mem_toFinset, Finset.mem_univ, iff_true]
      have hx_mem : (⟨x, hx⟩ : ↥Sᶜ) ∈ c'.support := by
        simpa [hsupp_eq] using (hc_supp x).mpr hx
      by_cases hxa : (⟨x, hx⟩ : ↥Sᶜ) = ⟨a, ha⟩
      · rw [hxa]; exact c'.end_mem_tail_support hc'_cyc.not_nil
      · have hcons_mem : (⟨x, hx⟩ : ↥Sᶜ) ∈ ⟨a, ha⟩ :: c'.support.tail := by
          simpa [Walk.cons_support_tail hc'_cyc.not_nil] using hx_mem
        exact (List.mem_cons.mp hcons_mem).resolve_left hxa
    rw [hcard_univ, Finset.card_univ] at hcons
    have htl : c'.support.tail.length + 1 = c'.support.length := by
      rw [List.length_tail]
      have hpos : 0 < c'.support.length := by omega
      omega
    omega
  exact ⟨⟨a, ha⟩, c', Walk.isHamiltonianCycle_iff_isCycle_and_length_eq.mpr ⟨hc'_cyc, hlen⟩⟩

private lemma isKHamiltonian_of_sClosed_middle_frontier {V : Type*} [Fintype V] [DecidableEq V]
    {G' : SimpleGraph V} [DecidableRel G'.Adj] {k δ : ℕ}
    (hk : k < δ) {C F : Finset V}
    (hC_cl : G'.IsClique (C : Set V)) (hFC : F ⊆ C) (hF_ge : k + 2 ≤ F.card)
    (hF_le : F.card ≤ δ - 1) (hH_card : Cᶜ.card = δ - k)
    (hF_univ : ∀ u ∈ F, ∀ w : V, w ≠ u → G'.Adj u w)
    (hdeg_H : ∀ v ∈ Cᶜ, G'.degree v = δ)
    (hUF_nadj : ∀ u ∈ C \ F, ∀ v ∈ Cᶜ, ¬ G'.Adj u v) :
    IsKHamiltonian G' k := by
  classical
  let H : Finset V := Cᶜ
  let FH : Finset V := F ∪ H
  have hFH_disj : Disjoint F H :=
    Finset.disjoint_left.mpr fun u huF huH ↦ (Finset.mem_compl.mp huH) (hFC huF)
  have hcard_FH : Fintype.card ↥(FH : Set V) = F.card + H.card := by
    change Fintype.card FH = F.card + H.card
    rw [Fintype.card_coe, Finset.card_union_of_disjoint hFH_disj]
  have hH_le : H.card = δ - k := hH_card
  have hFH_ge : (k + 1) + 3 ≤ Fintype.card ↥(FH : Set V) := by omega
  let Gstar := G'.induce (FH : Set V)
  have hsub_H : ∀ z ∈ H, G'.neighborFinset z ⊆ FH := fun z hz w hw ↦ by
    rw [mem_neighborFinset] at hw
    by_cases hwC : w ∈ C
    · by_cases hwF : w ∈ F
      · exact Finset.mem_union_left _ hwF
      · exact (hUF_nadj w (Finset.mem_sdiff.mpr ⟨hwC, hwF⟩) z hz hw.symm).elim
    · exact Finset.mem_union_right _ (Finset.mem_compl.mpr hwC)
  have hGstar_deg_sum : ∀ ⦃x y : ↥(FH : Set V)⦄, x ≠ y → ¬ Gstar.Adj x y →
      Fintype.card ↥(FH : Set V) + (k + 1) ≤ Gstar.degree x + Gstar.degree y := by
    intro x y hne hnot
    have hxH : x.1 ∈ H := by
      by_contra hxnH
      have hxF : x.1 ∈ F := (Finset.mem_union.mp x.2).resolve_right hxnH
      exact hnot (hF_univ x.1 hxF y.1 (Subtype.coe_ne_coe.mpr hne).symm)
    have hyH : y.1 ∈ H := by
      by_contra hynH
      have hyF : y.1 ∈ F := (Finset.mem_union.mp y.2).resolve_right hynH
      exact hnot (hF_univ y.1 hyF x.1 (Subtype.coe_ne_coe.mpr hne)).symm
    have hdeg_eq : ∀ z : ↥(FH : Set V), z.1 ∈ H → Gstar.degree z = G'.degree z.1 := fun z hz ↦ by
      rw [← Gstar.card_neighborFinset_eq_degree, ← G'.card_neighborFinset_eq_degree]
      refine Finset.card_bij (fun w _ ↦ w.1)
        (fun w hw ↦ (mem_neighborFinset G' z.1 w.1).mpr ((mem_neighborFinset Gstar z w).mp hw))
        (fun _ _ _ _ h ↦ Subtype.ext h) fun w hw ↦ ?_
      have hwFH := hsub_H z.1 hz hw
      exact ⟨⟨w, hwFH⟩, (mem_neighborFinset Gstar z ⟨w, hwFH⟩).mpr
        ((mem_neighborFinset G' z.1 w).mp hw), rfl⟩
    have hx_d := hdeg_eq x hxH ▸ hdeg_H x.1 hxH
    have hy_d := hdeg_eq y hyH ▸ hdeg_H y.1 hyH
    omega
  have hGstar_kH : IsKHamiltonian Gstar (k + 1) :=
    (isKEdgeHamiltonian_and_isKHamiltonian_of_add_degree_ge hFH_ge hGstar_deg_sum).2
  rw [isKHamiltonian_iff]
  intro S _ hSk
  let Sfin : Finset V := S.toFinset
  have hSfin_eq : (Sfin : Set V) = S := Set.coe_toFinset S
  have hSfin_card : Sfin.card ≤ k := by
    simpa [Sfin, Set.ncard_eq_toFinset_card'] using hSk
  have hFS_ge : 2 ≤ (F \ Sfin).card := by
    have h1 := Finset.card_sdiff_add_card_inter F Sfin
    have h2 : (F ∩ Sfin).card ≤ Sfin.card := Finset.card_le_card Finset.inter_subset_right
    omega
  obtain ⟨u, huFS, v, hvFS, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < (F \ Sfin).card)
  obtain ⟨huF, huS⟩ := Finset.mem_sdiff.mp huFS
  obtain ⟨hvF, hvS⟩ := Finset.mem_sdiff.mp hvFS
  have huFH : u ∈ FH := Finset.mem_union_left _ huF
  have hvFH : v ∈ FH := Finset.mem_union_left _ hvF
  let u' : ↥(FH : Set V) := ⟨u, huFH⟩
  let v' : ↥(FH : Set V) := ⟨v, hvFH⟩
  let S_star : Set ↥(FH : Set V) := {x | x.1 = u ∨ x.1 ∈ Sfin}
  have hS_star_card : S_star.ncard ≤ k + 1 := by
    let T : Finset ↥(FH : Set V) := Finset.univ.filter fun x ↦ x.1 = u ∨ x.1 ∈ Sfin
    have hT_eq : (T : Set ↥(FH : Set V)) = S_star := by ext x; simp [T, S_star]
    have hT_sub : T.image Subtype.val ⊆ insert u Sfin := by
      intro w hw; obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hw
      simpa using (Finset.mem_filter.mp hx).2
    have hT_le : T.card ≤ (insert u Sfin).card := by
      rw [← Finset.card_image_of_injective T Subtype.val_injective]
      exact Finset.card_le_card hT_sub
    rw [← hT_eq, Set.ncard_coe_finset]
    exact hT_le.trans ((Finset.card_insert_le u Sfin).trans (by omega))
  let _ : Fintype ↥S_starᶜ := Fintype.ofFinite _
  have hS_star_compl_ge : 3 ≤ Fintype.card ↥S_starᶜ := by
    have h1 : S_star.ncard + (S_starᶜ : Set ↥(FH : Set V)).ncard = Fintype.card ↥(FH : Set V) := by
      rw [Set.ncard_add_ncard_compl, Nat.card_eq_fintype_card]
    have h2 : (S_starᶜ : Set ↥(FH : Set V)).ncard = Fintype.card ↥S_starᶜ :=
      (Set.fintypeCard_eq_ncard _).symm
    omega
  obtain ⟨_, c, hc⟩ := ((isKHamiltonian_iff Gstar (k + 1)).mp hGstar_kH) S_star hS_star_card
    (by omega)
  have hv_mem_compl : v' ∈ S_starᶜ := fun h ↦ by
    rcases h with hvu | hvS'
    · exact huv.symm (by simpa [v'] using hvu)
    · exact hvS hvS'
  let v'' : ↥S_starᶜ := ⟨v', hv_mem_compl⟩
  let c_rot := c.rotate v'' (hc.mem_support v'')
  have hc_rot : c_rot.IsHamiltonianCycle := hc.rotate (hc.mem_support v'')
  let p_tail := c_rot.tail
  have hp_tail : p_tail.IsHamiltonian := hc_rot.isHamiltonian_tail
  let φ : (Gstar.induce S_starᶜ) →g G' :=
    (Embedding.induce (FH : Set V)).toHom.comp (Embedding.induce S_starᶜ).toHom
  have hφ_inj : Function.Injective φ :=
    Subtype.val_injective.comp Subtype.val_injective
  let q_mid := p_tail.map φ
  have hq_mid_path : q_mid.IsPath := hp_tail.isPath.map hφ_inj
  have hq_mid_supp : ∀ x : V, x ∈ q_mid.support ↔ x ∈ (FH \ Sfin) ∧ x ≠ u := fun x ↦ by
    rw [Walk.support_map, List.mem_map]
    constructor
    · rintro ⟨⟨⟨y, hyFH⟩, hySc⟩, _, rfl⟩
      have hyS : y ∉ Sfin ∧ y ≠ u := by
        simp only [Set.mem_compl_iff, S_star, Set.mem_ofPred_eq, not_or] at hySc
        exact ⟨hySc.2, hySc.1⟩
      exact ⟨Finset.mem_sdiff.mpr ⟨hyFH, hyS.1⟩, hyS.2⟩
    · rintro ⟨hxFH, hxu⟩
      obtain ⟨hxF, hxS⟩ := Finset.mem_sdiff.mp hxFH
      have hxSc : (⟨x, hxF⟩ : ↥(FH : Set V)) ∈ S_starᶜ := by
        simp [S_star, hxu, hxS]
      exact ⟨⟨⟨x, hxF⟩, hxSc⟩, hp_tail.mem_support _, rfl⟩
  let v₁ : V := φ c_rot.snd
  have huv₁_ne : u ≠ v₁ := fun h ↦ by
    have hmem : v₁ ∈ q_mid.support := q_mid.start_mem_support
    rw [← h] at hmem
    exact ((hq_mid_supp u).mp hmem).2 rfl
  have huv₁_adj : G'.Adj u v₁ := hF_univ u huF v₁ huv₁_ne.symm
  have hφ_end : φ v'' = v := rfl
  let P₁ : G'.Walk u v := Walk.cons huv₁_adj (q_mid.copy rfl hφ_end)
  have hP₁_path : P₁.IsPath := by
    have hq_copy_path : (q_mid.copy rfl hφ_end).IsPath := by simpa using hq_mid_path
    exact hq_copy_path.cons fun hmem ↦ by
      rw [Walk.support_copy] at hmem
      exact ((hq_mid_supp u).mp hmem).2 rfl
  have hP₁_supp : ∀ x : V, x ∈ P₁.support ↔ x ∈ FH \ Sfin := fun x ↦ by
    have hP₁_eq : P₁ = Walk.cons huv₁_adj (q_mid.copy rfl hφ_end) := rfl
    rw [hP₁_eq, Walk.support_cons, Walk.support_copy, List.mem_cons, hq_mid_supp]
    constructor
    · rintro (rfl | ⟨hx, _⟩)
      · exact Finset.mem_sdiff.mpr ⟨huFH, huS⟩
      · exact hx
    · intro hx
      by_cases hxu : x = u
      · exact .inl hxu
      · exact .inr ⟨hx, hxu⟩
  let R : Finset V := (C \ F) \ Sfin
  have hSc_eq : ∀ x : V, x ∈ Sᶜ ↔ x ∈ (FH \ Sfin) ∪ R := fun x ↦ by
    rw [Set.mem_compl_iff, ← hSfin_eq, Finset.mem_coe, Finset.mem_union, Finset.mem_sdiff,
      Finset.mem_sdiff, Finset.mem_sdiff]
    by_cases hxS : x ∈ Sfin
    · simp [hxS]
    · by_cases hxC : x ∈ C
      · by_cases hxF : x ∈ F
        · simp [FH, hxS, hxF]
        · simp [FH, H, hxS, hxC, hxF]
      · simp [FH, H, hxS, hxC]
  by_cases hR_empty : R = ∅
  · have hP₁_len : 3 ≤ P₁.length := by
      have h3 := hc_rot.isCycle.three_le_length
      have hlen_eq : P₁.length = c_rot.length := by
        have hP₁_eq : P₁ = Walk.cons huv₁_adj (q_mid.copy rfl hφ_end) := rfl
        rw [hP₁_eq, Walk.length_cons, Walk.length_copy]
        change q_mid.length + 1 = c_rot.length
        rw [Walk.length_map]
        have hlen_tail : c_rot.tail.length + 1 = c_rot.length := by
          have := congrArg Walk.length (Walk.cons_tail_eq c_rot hc_rot.not_nil)
          rw [Walk.length_cons] at this
          exact this
        exact hlen_tail
      omega
    let cyc : G'.Walk u u := Walk.cons (hF_univ u huF v huv.symm) P₁.reverse
    have hcyc_is : cyc.IsCycle := by
      rw [Walk.cons_isCycle_iff]
      refine ⟨hP₁_path.reverse, fun hmem ↦ ?_⟩
      rw [Walk.edges_reverse, List.mem_reverse] at hmem
      have hsnd := hP₁_path.eq_snd_of_mem_edges hmem
      have hlen1 := hP₁_path.getVert_injOn (by omega : 1 ≤ P₁.length) (le_refl P₁.length)
        (by simpa [Walk.snd] using hsnd.symm.trans (Walk.getVert_length P₁).symm)
      omega
    refine induce_isHamiltonian_of_walk_cycle (fun h ↦ huS (Set.mem_toFinset.mpr h)) cyc
        hcyc_is fun x ↦ ?_
    rw [Walk.support_cons, List.mem_cons, Walk.support_reverse, List.mem_reverse, hP₁_supp, hSc_eq,
      hR_empty, Finset.union_empty]
    exact ⟨fun h ↦ h.elim (fun hxu ↦ hxu ▸ Finset.mem_sdiff.mpr ⟨huFH, huS⟩) id, .inr⟩
  · have hR_ne : R.Nonempty := Finset.nonempty_iff_ne_empty.mpr hR_empty
    have hRC : ∀ x ∈ R.toList, x ∈ C := fun x hx ↦
      (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (Finset.mem_toList.mp hx)).1).1
    have hu_R : u ∉ R.toList := fun h ↦
      (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (Finset.mem_toList.mp h)).1).2 huF
    have hv_R : v ∉ R.toList := fun h ↦
      (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (Finset.mem_toList.mp h)).1).2 hvF
    obtain ⟨P₂, hP₂_path, hP₂_supp⟩ := exists_isPath_clique_list hC_cl (hFC hvF) (hFC huF) huv.symm
      R.toList R.nodup_toList hRC hv_R hu_R
    have hdisj_tail : P₁.support.tail.Disjoint P₂.support.tail := by
      rw [List.disjoint_left]
      intro w hw1 hw2
      have hwP₁ : w ∈ FH \ Sfin := (hP₁_supp w).mp (List.mem_of_mem_tail hw1)
      have hw_ne_u : w ≠ u := fun h ↦ hP₁_path.start_notMem_tail_support (h ▸ hw1)
      have hwR : w ∈ R := by
        rw [hP₂_supp, List.tail_cons, List.mem_append, List.mem_singleton] at hw2
        exact Finset.mem_toList.mp (hw2.resolve_right hw_ne_u)
      have hw_not_F : w ∉ F := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hwR).1).2
      have hw_C : w ∈ C := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hwR).1).1
      rcases Finset.mem_union.mp (Finset.mem_sdiff.mp hwP₁).1 with hwF | hwH
      · exact hw_not_F hwF
      · exact (Finset.mem_compl.mp hwH) hw_C
    have hP₂_len : 1 < P₂.length := by
      have hlen_eq : P₂.length + 1 = P₂.support.length := (Walk.length_support P₂).symm
      rw [hP₂_supp, List.length_cons, List.length_append, List.length_singleton] at hlen_eq
      have hR_pos : 0 < R.toList.length := by
        rw [Finset.length_toList]; exact hR_ne.card_pos
      omega
    let cyc : G'.Walk u u := P₁.append P₂
    have hcyc_is : cyc.IsCycle := hP₁_path.isCycle_append hP₂_path hdisj_tail (.inr hP₂_len)
    refine induce_isHamiltonian_of_walk_cycle (fun h ↦ huS (Set.mem_toFinset.mpr h)) cyc
        hcyc_is fun x ↦ ?_
    rw [Walk.mem_support_append_iff, hP₁_supp, hSc_eq, hP₂_supp, List.mem_cons,
      List.mem_append, List.mem_singleton, Finset.mem_toList, Finset.mem_union]
    constructor
    · rintro (hx | (rfl | hxR | rfl))
      · exact .inl hx
      · exact .inl (Finset.mem_sdiff.mpr ⟨hvFH, hvS⟩)
      · exact .inr hxR
      · exact .inl (Finset.mem_sdiff.mpr ⟨huFH, huS⟩)
    · rintro (hx | hxR)
      · exact .inl hx
      · exact .inr (.inr (.inl hxR))

/-- **Structural decomposition of `(n + k)`-closures under clique-size edge bounds**: if the
`(n + k)`-closure `G' = sClosure (n + k) G` has minimum degree at least `δ` (`k < δ`,
`2 * δ ≤ n + k`) and satisfies the two clique-size edge-count bounds forbidding
`1 ≤ t ≤ n - δ + k - 1`, then either `G' = ⊤`, `G` is a spanning subgraph of `HGraph n k δ` or
`LGraph n k δ`, or `G'` has a clique `C` of size `n - δ + k` and a universal frontier `F ⊆ C`
with `k + 2 ≤ F.card ≤ δ - 1`. -/
theorem sClosed_structure_of_bounds {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} {k δ : ℕ}
    (hk : k < δ) (hn2δ : 2 * δ ≤ Fintype.card V + k)
    (hmin : δ ≤ let _ := Classical.decRel (sClosure (Fintype.card V + k) G).Adj
      (sClosure (Fintype.card V + k) G).minDegree)
    (hCase1 : let G' := sClosure (Fintype.card V + k) G
      let _ := Classical.decRel G'.Adj
      ∀ t : ℕ, 1 ≤ t → t ≤ Fintype.card V - δ + k - 1 →
        4 * G'.edgeFinset.card ≤ 2 * t * (t - 1) +
          (Fintype.card V - t) * (Fintype.card V + k - 1 + 2 * (t - 1)) →
        2 * G'.edgeFinset.card ≤ t * (t - 1) +
          2 * (Fintype.card V - t) * (Fintype.card V + k - t) →
        False) :
    sClosure (Fintype.card V + k) G = ⊤ ∨
      IsSpanningSubgraphOf G (HGraph (Fintype.card V) k δ) ∨
      IsSpanningSubgraphOf G (LGraph (Fintype.card V) k δ) ∨
      let G' := sClosure (Fintype.card V + k) G
      let _ := Classical.decRel G'.Adj
      ∃ (C F : Finset V), G'.IsClique (C : Set V) ∧ C.card = Fintype.card V - δ + k ∧
        F ⊆ C ∧ k + 2 ≤ F.card ∧ F.card ≤ δ - 1 ∧
        (∀ u ∈ F, ∀ w : V, w ≠ u → G'.Adj u w) ∧
        (∀ v ∈ Cᶜ, G'.degree v = δ ∧ G'.neighborFinset v ∩ C = F) ∧
        (∀ u ∈ C \ F, ∀ v ∈ Cᶜ, ¬ G'.Adj u v) := by
  classical
  set n := Fintype.card V
  let G' := sClosure (n + k) G
  by_cases htop : G' = ⊤
  · exact .inl htop
  · right
    obtain ⟨C, hC_cl, hC_card, hdeg_H⟩ := sClosed_clique_card_ge_of_bounds
      (isSClosed_sClosure (n + k) G) htop hk hn2δ hmin hCase1
    rcases frontier_dichotomy_of_sClosed (isSClosed_sClosure (n + k) G) hk hn2δ hmin hC_cl
        hC_card hdeg_H with eH | eL | ⟨F, hFC, hF_ge, hF_le, hF_univ, hdeg_nbr, hUF_nadj⟩
    · exact .inl ((IsSpanningSubgraphOf.of_le (le_sClosure (n + k) G)).trans
        (isSpanningSubgraphOf_of_iso eH))
    · exact .inr (.inl ((IsSpanningSubgraphOf.of_le (le_sClosure (n + k) G)).trans
        (isSpanningSubgraphOf_of_iso eL)))
    · exact .inr (.inr ⟨C, F, hC_cl, hC_card, hFC, hF_ge, hF_le, hF_univ, hdeg_nbr, hUF_nadj⟩)

/-- **General $k$-Hamiltonian closure-stability criterion**: if the $(n + k)$-closure of `G` has
minimum degree at least `δ` (`k < δ`, `2 * δ ≤ n + k`) and satisfies the two clique-size edge-count
bounds forbidding `1 ≤ t ≤ n - δ + k - 1`, then either `G` is `k`-Hamiltonian or `G` is a spanning
subgraph of `HGraph n k δ` or `LGraph n k δ`. -/
theorem isKHamiltonian_or_isSpanningSubgraphOf_of_sClosure_bounds {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} {k δ : ℕ}
    (hk : k < δ) (hn2δ : 2 * δ ≤ Fintype.card V + k)
    (hmin : δ ≤ let _ := Classical.decRel (sClosure (Fintype.card V + k) G).Adj
      (sClosure (Fintype.card V + k) G).minDegree)
    (hCase1 : let G' := sClosure (Fintype.card V + k) G
      let _ := Classical.decRel G'.Adj
      ∀ t : ℕ, 1 ≤ t → t ≤ Fintype.card V - δ + k - 1 →
        4 * G'.edgeFinset.card ≤ 2 * t * (t - 1) +
          (Fintype.card V - t) * (Fintype.card V + k - 1 + 2 * (t - 1)) →
        2 * G'.edgeFinset.card ≤ t * (t - 1) +
          2 * (Fintype.card V - t) * (Fintype.card V + k - t) →
        False) :
    IsKHamiltonian G k ∨ IsSpanningSubgraphOf G (HGraph (Fintype.card V) k δ) ∨
      IsSpanningSubgraphOf G (LGraph (Fintype.card V) k δ) := by
  classical
  set n := Fintype.card V
  let G' := sClosure (n + k) G
  rcases sClosed_structure_of_bounds hk hn2δ hmin hCase1 with
    htop | hH | hL | ⟨C, F, hC_cl, hC_card, hFC, hF_ge, hF_le, hF_univ, hdeg_nbr, hUF_nadj⟩
  · by_cases hhn : k + 3 ≤ n
    · left
      exact (isKHamiltonian_sClosure_iff G k).mp (by
        change IsKHamiltonian G' k
        dsimp [G'] at htop ⊢
        rw [htop]
        exact isKHamiltonian_top hhn)
    · right; left
      have hn_eq : n = k + 2 := by omega
      have hδ_eq : δ = k + 1 := by omega
      let e : V ≃ HGraphVert n k δ :=
        (Fintype.equivFinOfCardEq rfl).trans
          (Fintype.equivFinOfCardEq (card_HGraphVert (by omega) hn2δ)).symm
      exact ⟨e, fun {u v} huv ↦ by
        rcases h1 : e u with y₁ | (z₁ | x₁) <;> rcases h2 : e v with y₂ | (z₂ | x₂)
        · simp only [comap_adj, h1, h2, HGraph_adj_inl, ne_eq]
          exact fun heq ↦ G.ne_of_adj huv
            (e.injective (h1.trans ((congrArg Sum.inl heq).trans h2.symm)))
        · simp [comap_adj, h1, h2]
        · simp [comap_adj, h1, h2]
        · simp [comap_adj, h1, h2]
        · exact absurd z₁.isLt (by omega)
        · exact absurd z₁.isLt (by omega)
        · simp [comap_adj, h1, h2]
        · exact absurd z₂.isLt (by omega)
        · exact G.ne_of_adj huv (e.injective (h1.trans (congrArg (Sum.inr ∘ Sum.inr)
            (Fin.ext (by have := x₁.isLt; have := x₂.isLt; omega)) |>.trans h2.symm))) |>.elim⟩
  · exact .inr (.inl hH)
  · exact .inr (.inr hL)
  · left
    rw [← isKHamiltonian_sClosure_iff G k]
    have hH_card : Cᶜ.card = δ - k := by rw [Finset.card_compl, hC_card]; omega
    exact isKHamiltonian_of_sClosed_middle_frontier hk hC_cl hFC hF_ge hF_le hH_card hF_univ
      (fun v hv ↦ (hdeg_nbr v hv).1) hUF_nadj

/-- **General `k = 0` Hamiltonian closure-stability criterion**: if the $n$-closure of `G` has
minimum degree at least `δ` (`1 ≤ δ`, `2 * δ ≤ n`) and satisfies the two clique-size edge-count
bounds forbidding `1 ≤ t ≤ n - δ - 1`, then either `G` is Hamiltonian or `G` is a spanning
subgraph of `HGraph n 0 δ` or `LGraph n 0 δ`. -/
theorem isHamiltonian_or_isSpanningSubgraphOf_of_sClosure_bounds {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} {δ : ℕ}
    (hδ : 1 ≤ δ) (hn2δ : 2 * δ ≤ Fintype.card V)
    (hmin : δ ≤ let _ := Classical.decRel (sClosure (Fintype.card V) G).Adj
      (sClosure (Fintype.card V) G).minDegree)
    (hCase1 : let G' := sClosure (Fintype.card V) G
      let _ := Classical.decRel G'.Adj
      ∀ t : ℕ, 1 ≤ t → t ≤ Fintype.card V - δ - 1 →
        4 * G'.edgeFinset.card ≤ 2 * t * (t - 1) +
          (Fintype.card V - t) * (Fintype.card V - 1 + 2 * (t - 1)) →
        2 * G'.edgeFinset.card ≤ t * (t - 1) +
          2 * (Fintype.card V - t) * (Fintype.card V - t) →
        False) :
    G.IsHamiltonian ∨ IsSpanningSubgraphOf G (HGraph (Fintype.card V) 0 δ) ∨
      IsSpanningSubgraphOf G (LGraph (Fintype.card V) 0 δ) := by
  have hres := isKHamiltonian_or_isSpanningSubgraphOf_of_sClosure_bounds (G := G) (k := 0) (δ := δ)
    hδ (by simpa using hn2δ) (by simpa using hmin) fun t ht1 ht2 h4 h2 ↦
      hCase1 t ht1 (by simpa using ht2) (by simpa using h4) (by simpa using h2)
  simpa only [isKHamiltonian_zero_iff_isHamiltonian] using hres

end KHamiltonianFrontier

end Papers.arxiv_2109_01973
