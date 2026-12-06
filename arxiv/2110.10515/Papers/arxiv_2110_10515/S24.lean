module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Debarun Ghosh, Ervin Győri, Addisu Paulos,
   Chuanqi Xiao, "Planar Tur\'an Number of Double Stars", arXiv:2110.10515,
   https://arxiv.org/abs/2110.10515. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_10515.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Planar Turán Number of $S_{2,4}$ (`arXiv:2110.10515`, Section 4)

Formalizes Section 4 (`\section{Planar Tur\'an number of $S_{2,4}$}`) and Theorem 1(iii) of
Ghosh–Győri–Paulos–Xiao (`arXiv:2110.10515`) under standard Lean axioms on canonical
`SimpleGraph`, `SimpleGraph.doubleStar`, `SimpleGraph.IsTopologicallyPlanar`, and
`SimpleGraph.planarExtremalNumber` carriers.

## Main declarations

* `Papers.«arxiv-2110.10515».theorem_2_4_upper_all`: sharp-for-induction upper bound
  `(G.edgeFinset.card : ℝ) ≤ 17 / 7 * Fintype.card V - 2` for every nonempty
  $(S_{2,4})$-free topologically planar simple graph `G` (`1 ≤ Fintype.card V`).
* `Papers.«arxiv-2110.10515».lemma_two_cut_s24`: bridge and 2-edge-cut reduction
  (`Lemma \ref{2-cut-2,4}`).
* `Papers.«arxiv-2110.10515».claim_deg7_s24`: vertex of degree at least `7` reduction
  (`Claim \ref{deg7_S_2,4}`).
* `Papers.«arxiv-2110.10515».claim_deg6_s24`: degree-`6` vertex reduction
  (`Claim \ref{deg6_S_2,4}`).
* `Papers.«arxiv-2110.10515».claim_5_5_s24`: $5$-$5$ edge reduction.
* `Papers.«arxiv-2110.10515».theorem_doublestarsmain_iii`: Theorem 1(iii),
  `(planarExtremalNumber n (doubleStar 2 4) : ℝ) ≤ 17 / 7 * n - 2` for `12 ≤ n`.

## Source correspondence

Corresponds to `main.tex` line 162 (`Theorem \ref{doublestarsmain}`
(iii)) and lines 285–626 (`\section{Planar Tur\'an number of $S_{2,4}$}`).

## Formalization notes

None in Section 4.
-/

@[expose] public section

namespace Papers.arxiv_2110_10515

open SimpleGraph Finset

section Helpers

private lemma bound_real_of_nat_s24 {e n : ℕ} (h : 7 * e + 14 ≤ 17 * n) :
    (e : ℝ) ≤ 17 / 7 * (n : ℝ) - 2 := by
  have hR : (7 * e + 14 : ℝ) ≤ 17 * (n : ℝ) := by exact_mod_cast h
  linarith

private lemma nat_of_bound_real_s24 {e n : ℕ} (h : (e : ℝ) ≤ 17 / 7 * (n : ℝ) - 2) :
    7 * e + 14 ≤ 17 * n := by
  have hR : ((7 * e + 14 : ℕ) : ℝ) ≤ ((17 * n : ℕ) : ℝ) := by
    push_cast
    linarith
  exact_mod_cast hR

private lemma card_coe_set_finset_s24 {V : Type*} (S : Finset V) [Fintype ↥(S : Set V)] :
    Fintype.card ↥(S : Set V) = S.card := by
  rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, Set.ncard_coe_finset]

private lemma edgeFinset_card_eq_ncard_s24 {V : Type*} (G : SimpleGraph V)
    [Fintype ↑G.edgeSet] : G.edgeFinset.card = G.edgeSet.ncard := by
  rw [← Set.ncard_coe_finset, SimpleGraph.coe_edgeFinset]

private lemma degree_induce_eq_card_inter_s24 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) (v : ↥(A : Set V)) :
    (G.induce (A : Set V)).degree v = (G.neighborFinset v.1 ∩ A).card := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun w _ ↦ w.1) ?_ ?_ ?_
  · rintro ⟨w, hw⟩ hmem
    rw [SimpleGraph.mem_neighborFinset, SimpleGraph.induce_adj] at hmem
    exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr hmem, hw⟩
  · rintro ⟨w₁, _⟩ _ ⟨w₂, _⟩ _ h
    exact Subtype.ext h
  · intro w hw
    rcases Finset.mem_inter.mp hw with ⟨hvw, hwA⟩
    exact ⟨⟨w, hwA⟩, (SimpleGraph.mem_neighborFinset _ _ _).mpr
      ((G.mem_neighborFinset _ _).mp hvw), rfl⟩

private lemma small_order_bound_s24 {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hpl : G.IsTopologicallyPlanar)
    (h1 : 1 ≤ Fintype.card V) (h7 : Fintype.card V ≤ 7) :
    7 * G.edgeFinset.card + 14 ≤ 17 * Fintype.card V := by
  by_cases h2 : Fintype.card V ≤ 2
  · have hle := card_edgeFinset_le_of_card_le_two G h2
    omega
  · have h3 : 3 ≤ Fintype.card V := by omega
    have hle := card_edgeFinset_le_three_mul_sub_six hpl h3
    omega

private lemma no_five_five_deg_le_five_bound_s24 {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hpl : G.IsTopologicallyPlanar)
    (h8 : 8 ≤ Fintype.card V) (hmax : ∀ v : V, G.degree v ≤ 5)
    (hdeg : ∀ u v : V, G.Adj u v → G.degree u + G.degree v ≤ 9) :
    7 * G.edgeFinset.card + 14 ≤ 17 * Fintype.card V := by
  classical
  by_cases h12 : 12 ≤ Fintype.card V
  · have hcs := cauchy_schwarz_edge_bound G (M := 9) hdeg
    omega
  · let A : Finset V := Finset.univ.filter fun v ↦ G.degree v = 5
    have hcut_eq : cutEdgeCount G A Aᶜ = 5 * A.card := by
      rw [cutEdgeCount_def]
      have hterm : ∀ u ∈ A, (G.neighborFinset u ∩ Aᶜ).card = 5 := by
        intro u hu
        have hdu : G.degree u = 5 := (Finset.mem_filter.mp hu).2
        have hsub : G.neighborFinset u ⊆ Aᶜ := by
          intro v hv
          simp only [A, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and]
          have huv := hdeg u v ((G.mem_neighborFinset u v).mp hv)
          omega
        rw [Finset.inter_eq_left.mpr hsub, G.card_neighborFinset_eq_degree, hdu]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_comm]
    have hcard_sum : A.card + (Aᶜ : Finset V).card = Fintype.card V :=
      Finset.card_add_card_compl A
    have hbip := card_bipartite_cutEdgeCount_le hpl (A := A) (B := Aᶜ)
      disjoint_compl_right (by omega)
    rw [hcut_eq] at hbip
    have hsum := G.sum_degrees_eq_twice_card_edges
    rw [← Finset.sum_add_sum_compl A (fun v ↦ G.degree v)] at hsum
    have hsumA : ∑ v ∈ A, G.degree v = 5 * A.card := by
      have ht : ∀ v ∈ A, G.degree v = 5 := fun v hv ↦ (Finset.mem_filter.mp hv).2
      rw [Finset.sum_congr rfl ht, Finset.sum_const, smul_eq_mul, mul_comm]
    have hsumAc : ∑ v ∈ Aᶜ, G.degree v ≤ 4 * (Aᶜ : Finset V).card := by
      calc
        ∑ v ∈ Aᶜ, G.degree v ≤ ∑ _v ∈ Aᶜ, 4 := by
          refine Finset.sum_le_sum fun v hv ↦ ?_
          have hne : G.degree v ≠ 5 := by simpa [A] using Finset.mem_compl.mp hv
          have hle := hmax v
          omega
        _ = 4 * (Aᶜ : Finset V).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    omega

private lemma cut_of_isBridge_s24 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {e : Sym2 V} (hbr : G.IsBridge e) :
    ∃ A : Finset V, A.Nonempty ∧ (Aᶜ : Finset V).Nonempty ∧ cutEdgeCount G A Aᶜ ≤ 1 := by
  classical
  induction e using Sym2.ind with | _ u v =>
  let H := G.deleteEdges {s(u, v)}
  let A : Finset V := Finset.univ.filter fun w ↦ H.Reachable u w
  have huA : u ∈ A := by simp [A]
  have hvAc : v ∈ Aᶜ := by
    simp only [A, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and]
    exact (SimpleGraph.isBridge_iff (G := G)).mp hbr
  refine ⟨A, ⟨u, huA⟩, ⟨v, hvAc⟩, ?_⟩
  rw [cutEdgeCount_def]
  have hle : ∀ a ∈ A, (G.neighborFinset a ∩ Aᶜ).card ≤ if a = u then 1 else 0 := by
    intro a ha
    have hua : H.Reachable u a := (Finset.mem_filter.mp ha).2
    have hsub : G.neighborFinset a ∩ Aᶜ ⊆ if a = u then {v} else ∅ := by
      intro b hb
      rcases Finset.mem_inter.mp hb with ⟨hab, hbAc⟩
      have hadj : G.Adj a b := (G.mem_neighborFinset a b).mp hab
      have hnb : ¬ H.Reachable u b := by simpa [A] using Finset.mem_compl.mp hbAc
      have hna : ¬ H.Adj a b := fun hH ↦ hnb (hua.trans hH.reachable)
      have heq : s(a, b) = s(u, v) := by
        by_contra hne
        exact hna (SimpleGraph.deleteEdges_adj.mpr ⟨hadj, hne⟩)
      rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp
      · exfalso; simp at hnb
    split_ifs at hsub ⊢ with hau
    · exact (Finset.card_le_card hsub).trans (by simp)
    · rw [Finset.subset_empty] at hsub
      simp [hsub]
  calc
    ∑ a ∈ A, (G.neighborFinset a ∩ Aᶜ).card ≤ ∑ a ∈ A, if a = u then 1 else 0 :=
      Finset.sum_le_sum hle
    _ ≤ 1 := by simp [huA]

private noncomputable def compOut {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (H : Finset V) (w : V) (hw : w ∉ H) : Finset V :=
  by
    classical
    exact Finset.univ.filter fun z ↦
      ∃ hz : z ∈ (Hᶜ : Finset V),
        (G.induce ((Hᶜ : Finset V) : Set V)).Reachable ⟨w, Finset.mem_compl.mpr hw⟩ ⟨z, hz⟩

private lemma mem_compOut_self {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    {H : Finset V} {w : V} (hw : w ∉ H) :
    w ∈ compOut G H w hw := by
  classical
  simp only [compOut, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨Finset.mem_compl.mpr hw, SimpleGraph.Reachable.refl _⟩

private lemma compOut_subset_compl {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    {H : Finset V} {w : V} (hw : w ∉ H) :
    compOut G H w hw ⊆ Hᶜ := by
  classical
  intro z hz
  simp only [compOut, Finset.mem_filter, Finset.mem_univ, true_and] at hz
  exact hz.1

private lemma adj_mem_compOut {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    {H : Finset V} {w : V} (hw : w ∉ H) {z u : V}
    (hz : z ∈ compOut G H w hw) (hu : u ∉ H) (hzu : G.Adj z u) :
    u ∈ compOut G H w hw := by
  classical
  simp only [compOut, Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
  rcases hz with ⟨_, hreach⟩
  exact ⟨Finset.mem_compl.mpr hu, hreach.trans (SimpleGraph.Adj.reachable (by exact hzu))⟩

private lemma walk_induce_compOut {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    {H : Finset V} {w : V} (hw : w ∉ H) :
    ∀ {a b : ↥((Hᶜ : Finset V) : Set V)},
      (G.induce ((Hᶜ : Finset V) : Set V)).Reachable ⟨w, Finset.mem_compl.mpr hw⟩ a →
      (p : (G.induce ((Hᶜ : Finset V) : Set V)).Walk a b) →
      ∃ (ha : a.1 ∈ compOut G H w hw) (hb : b.1 ∈ compOut G H w hw),
        (G.induce (compOut G H w hw : Set V)).Reachable ⟨a.1, ha⟩ ⟨b.1, hb⟩
  | a, _, ha, .nil => by
    have haD : a.1 ∈ compOut G H w hw := by
      classical
      simp only [compOut, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨a.2, ha⟩
    exact ⟨haD, haD, SimpleGraph.Reachable.refl _⟩
  | a, _, ha, .cons h q => by
    have hnext : (G.induce ((Hᶜ : Finset V) : Set V)).Reachable
        ⟨w, Finset.mem_compl.mpr hw⟩ _ :=
      ha.trans (SimpleGraph.Adj.reachable h)
    obtain ⟨hm, hb, hq⟩ := walk_induce_compOut G hw hnext q
    have haD : a.1 ∈ compOut G H w hw := by
      classical
      simp only [compOut, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨a.2, ha⟩
    have hadj : (G.induce (compOut G H w hw : Set V)).Adj ⟨a.1, haD⟩ ⟨_, hm⟩ := h
    exact ⟨haD, hb, (SimpleGraph.Adj.reachable hadj).trans hq⟩

private lemma connected_induce_compOut {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    {H : Finset V} {w : V} (hw : w ∉ H) :
    (G.induce (compOut G H w hw : Set V)).Connected := by
  classical
  have hwD : w ∈ compOut G H w hw := mem_compOut_self G hw
  refine { preconnected := fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ ?_, nonempty := ⟨⟨w, hwD⟩⟩ }
  have hreach : ∀ z : ↥(compOut G H w hw : Set V),
      (G.induce (compOut G H w hw : Set V)).Reachable ⟨w, hwD⟩ z := by
    rintro ⟨z, hz⟩
    simp only [compOut, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hz
    rcases hz with ⟨_, ⟨p⟩⟩
    obtain ⟨_, _, hp⟩ := walk_induce_compOut G hw (SimpleGraph.Reachable.refl _) p
    exact hp
  exact (hreach ⟨a, ha⟩).symm.trans (hreach ⟨b, hb⟩)

private lemma cutEdgeCount_compOut_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {H : Finset V} {w : V} (hw : w ∉ H) :
    cutEdgeCount G (compOut G H w hw) (compOut G H w hw)ᶜ =
      cutEdgeCount G H (compOut G H w hw) := by
  let D := compOut G H w hw
  have hsub : D ⊆ Hᶜ := compOut_subset_compl G hw
  have hDc : Dᶜ = H ∪ (Hᶜ \ D) := by
    ext v
    have hvH : v ∈ D → v ∉ H := fun hv ↦ Finset.mem_compl.mp (hsub hv)
    simp only [Finset.mem_compl, Finset.mem_union, Finset.mem_sdiff]
    tauto
  have hdisj : Disjoint H (Hᶜ \ D) := Finset.disjoint_left.mpr fun v hvH hv ↦
    (Finset.mem_compl.mp (Finset.mem_sdiff.mp hv).1) hvH
  have hzero : cutEdgeCount G (Hᶜ \ D) D = 0 := by
    rw [cutEdgeCount_def]
    refine Finset.sum_eq_zero fun v hv ↦ ?_
    rcases Finset.mem_sdiff.mp hv with ⟨hvHc, hvD⟩
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro z hz
    rcases Finset.mem_inter.mp hz with ⟨hvz, hzD⟩
    exact hvD (adj_mem_compOut G hw hzD (Finset.mem_compl.mp hvHc)
      ((G.mem_neighborFinset v z).mp hvz).symm)
  rw [cutEdgeCount_comm, hDc, cutEdgeCount_union_left G hdisj, hzero, add_zero]

private lemma connected_induce_insert {V : Type*} (G : SimpleGraph V) {D : Set V}
    (hD : (G.induce D).Connected) {d u : V} (hu : u ∈ D) (hdu : G.Adj d u) :
    (G.induce (insert d D)).Connected := by
  refine { preconnected := fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ ?_, nonempty := ⟨⟨d, Set.mem_insert d D⟩⟩ }
  have hto : ∀ z : ↥(insert d D),
      (G.induce (insert d D)).Reachable z ⟨u, Set.mem_insert_of_mem d hu⟩ := by
    rintro ⟨z, rfl | hz⟩
    · exact SimpleGraph.Adj.reachable (by exact hdu)
    · obtain ⟨p⟩ := hD.preconnected ⟨z, hz⟩ ⟨u, hu⟩
      let f : G.induce D →g G.induce (insert d D) :=
        { toFun := fun x ↦ ⟨x.1, Set.mem_insert_of_mem d x.2⟩
          map_rel' := id }
      exact (p.map f).reachable
  exact (hto ⟨a, ha⟩).trans (hto ⟨b, hb⟩).symm

private lemma outer_le_one_of_card_six {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hfree : (doubleStar 2 4).Free G)
    {H S : Finset V} {u v : V} (huv : G.Adj u v) (hdu : 5 ≤ G.degree u)
    (hSH : S ⊆ H) (hSN : S ⊆ G.neighborFinset u ∪ G.neighborFinset v)
    (hScard : 6 ≤ S.card) (hinner : 1 ≤ innerEdgeCount G H v) :
    outerEdgeCount G H v ≤ 1 := by
  by_contra hgt
  have hb := outerEdgeCount_le_of_inner_and_subset (a := 4) (b := 2)
    (doubleStar_free_comm.mp hfree) huv hdu hSH hSN (by omega)
  omega

private lemma outer_eq_zero_of_card_seven {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hfree : (doubleStar 2 4).Free G)
    {H : Finset V} {u v : V} (huv : G.Adj u v) (hdu : 5 ≤ G.degree u)
    (hHN : H ⊆ G.neighborFinset u ∪ G.neighborFinset v)
    (hHcard : 7 ≤ H.card) (hinner : 2 ≤ innerEdgeCount G H v) :
    outerEdgeCount G H v = 0 :=
  outerEdgeCount_eq_zero_of_inner_ge (a := 4) (b := 2)
    (doubleStar_free_comm.mp hfree) huv hdu (Finset.Subset.refl H) hHN hinner (by omega)

private lemma four_vertex_core_edges_le {V : Type*} [Finite V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {x y d e : V}
    (hxy : x ≠ y) (hxd : x ≠ d) (hxe : x ≠ e) (hdy : d ≠ y) (hye : y ≠ e) (hde : d ≠ e)
    (hnxe : ¬ G.Adj x e) (hnyd : ¬ G.Adj y d) :
    (G.induce (({x, y, d, e} : Finset V) : Set V)).edgeFinset.card ≤
      3 + if G.Adj d e then 1 else 0 := by
  let _ := Fintype.ofFinite V
  let H₀ : Finset V := {x, y, d, e}
  have hsum := (G.induce (H₀ : Set V)).sum_degrees_eq_twice_card_edges
  have hsum_coe : (∑ v : ↥(H₀ : Set V), (G.induce (H₀ : Set V)).degree v) =
      ∑ v ∈ H₀, (G.neighborFinset v ∩ H₀).card := by
    rw [Finset.sum_congr rfl fun v _ ↦ degree_induce_eq_card_inter_s24 G H₀ v]
    exact Finset.sum_coe_sort H₀ fun v ↦ (G.neighborFinset v ∩ H₀).card
  rw [hsum_coe] at hsum
  have hx_deg : (G.neighborFinset x ∩ H₀).card ≤ 2 := by
    have hsub : G.neighborFinset x ∩ H₀ ⊆ {y, d} := by
      intro w hw
      rcases Finset.mem_inter.mp hw with ⟨hxw, hwH⟩
      simp only [H₀, Finset.mem_insert, Finset.mem_singleton] at hwH
      rcases hwH with hwx | hwy | hwd | hwe
      · rw [hwx] at hxw; exact (G.notMem_neighborFinset_self x hxw).elim
      · rw [hwy]; exact Finset.mem_insert_self y _
      · rw [hwd]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self d)
      · rw [hwe] at hxw; exact (hnxe ((G.mem_neighborFinset x e).mp hxw)).elim
    exact (Finset.card_le_card hsub).trans Finset.card_le_two
  have hy_deg : (G.neighborFinset y ∩ H₀).card ≤ 2 := by
    have hsub : G.neighborFinset y ∩ H₀ ⊆ {x, e} := by
      intro w hw
      rcases Finset.mem_inter.mp hw with ⟨hyw, hwH⟩
      simp only [H₀, Finset.mem_insert, Finset.mem_singleton] at hwH
      rcases hwH with hwx | hwy | hwd | hwe
      · rw [hwx]; exact Finset.mem_insert_self x _
      · rw [hwy] at hyw; exact (G.notMem_neighborFinset_self y hyw).elim
      · rw [hwd] at hyw; exact (hnyd ((G.mem_neighborFinset y d).mp hyw)).elim
      · rw [hwe]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self e)
    exact (Finset.card_le_card hsub).trans Finset.card_le_two
  have hd_deg : (G.neighborFinset d ∩ H₀).card ≤ 1 + if G.Adj d e then 1 else 0 := by
    by_cases hde_adj : G.Adj d e
    · simp only [hde_adj, ↓reduceIte]
      have hsub : G.neighborFinset d ∩ H₀ ⊆ {x, e} := by
        intro w hw
        rcases Finset.mem_inter.mp hw with ⟨hdw, hwH⟩
        simp only [H₀, Finset.mem_insert, Finset.mem_singleton] at hwH
        rcases hwH with hwx | hwy | hwd | hwe
        · rw [hwx]; exact Finset.mem_insert_self x _
        · rw [hwy] at hdw; exact (hnyd ((G.mem_neighborFinset d y).mp hdw).symm).elim
        · rw [hwd] at hdw; exact (G.notMem_neighborFinset_self d hdw).elim
        · rw [hwe]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self e)
      exact (Finset.card_le_card hsub).trans Finset.card_le_two
    · simp only [hde_adj, ↓reduceIte, add_zero]
      have hsub : G.neighborFinset d ∩ H₀ ⊆ {x} := by
        intro w hw
        rcases Finset.mem_inter.mp hw with ⟨hdw, hwH⟩
        simp only [H₀, Finset.mem_insert, Finset.mem_singleton] at hwH
        rcases hwH with hwx | hwy | hwd | hwe
        · rw [hwx]; exact Finset.mem_singleton_self x
        · rw [hwy] at hdw; exact (hnyd ((G.mem_neighborFinset d y).mp hdw).symm).elim
        · rw [hwd] at hdw; exact (G.notMem_neighborFinset_self d hdw).elim
        · rw [hwe] at hdw; exact (hde_adj ((G.mem_neighborFinset d e).mp hdw)).elim
      exact (Finset.card_le_card hsub).trans (by simp)
  have he_deg : (G.neighborFinset e ∩ H₀).card ≤ 1 + if G.Adj d e then 1 else 0 := by
    by_cases hde_adj : G.Adj d e
    · simp only [hde_adj, ↓reduceIte]
      have hsub : G.neighborFinset e ∩ H₀ ⊆ {y, d} := by
        intro w hw
        rcases Finset.mem_inter.mp hw with ⟨hew, hwH⟩
        simp only [H₀, Finset.mem_insert, Finset.mem_singleton] at hwH
        rcases hwH with hwx | hwy | hwd | hwe
        · rw [hwx] at hew; exact (hnxe ((G.mem_neighborFinset e x).mp hew).symm).elim
        · rw [hwy]; exact Finset.mem_insert_self y _
        · rw [hwd]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self d)
        · rw [hwe] at hew; exact (G.notMem_neighborFinset_self e hew).elim
      exact (Finset.card_le_card hsub).trans Finset.card_le_two
    · simp only [hde_adj, ↓reduceIte, add_zero]
      have hsub : G.neighborFinset e ∩ H₀ ⊆ {y} := by
        intro w hw
        rcases Finset.mem_inter.mp hw with ⟨hew, hwH⟩
        simp only [H₀, Finset.mem_insert, Finset.mem_singleton] at hwH
        rcases hwH with hwx | hwy | hwd | hwe
        · rw [hwx] at hew; exact (hnxe ((G.mem_neighborFinset e x).mp hew).symm).elim
        · rw [hwy]; exact Finset.mem_singleton_self y
        · rw [hwd] at hew; exact (hde_adj ((G.mem_neighborFinset e d).mp hew).symm).elim
        · rw [hwe] at hew; exact (G.notMem_neighborFinset_self e hew).elim
      exact (Finset.card_le_card hsub).trans (by simp)
  have hH0_sum : ∑ v ∈ H₀, (G.neighborFinset v ∩ H₀).card =
      (G.neighborFinset x ∩ H₀).card + (G.neighborFinset y ∩ H₀).card +
        ((G.neighborFinset d ∩ H₀).card + (G.neighborFinset e ∩ H₀).card) := by
    simp only [H₀]
    rw [Finset.sum_insert (by simp [hxy, hxd, hxe]),
      Finset.sum_insert (by simp [hdy.symm, hye]), Finset.sum_pair hde]
    ring
  change (G.induce (H₀ : Set V)).edgeFinset.card ≤ 3 + if G.Adj d e then 1 else 0
  omega

private lemma no_adj_compOut_in_three_tri {V : Type*}
    {G : SimpleGraph V} (hpl : G.IsTopologicallyPlanar)
    {x y z b w : V} (hxy : x ≠ y) {S₁ : Finset V} (hS1 : S₁.card = 3)
    (hxS : x ∉ S₁) (hyS : y ∉ S₁) (hAx : ∀ a ∈ S₁, G.Adj x a) (hAy : ∀ a ∈ S₁, G.Adj y a)
    {D : Finset V} (hDc : (G.induce (D : Set V)).Connected)
    (hxD : x ∉ D) (hyD : y ∉ D) (hSD : ∀ a ∈ S₁, a ∉ D)
    (hzx : z ≠ x) (hzy : z ≠ y) (hzS : z ∉ S₁)
    (hz_all : ∀ a ∈ S₁, a ≠ b → G.Adj z a) (hwD : w ∈ D) (hbw : G.Adj b w) :
    ¬ ∃ u ∈ (D : Set V), G.Adj z u := by
  classical
  rintro ⟨u, huD, hzu⟩
  have hDc' := connected_induce_insert G hDc huD hzu
  have hK := card_common_adj_component_le_two hpl hxy hxS hyS hAx hAy hDc'
    (by simp [hzx.symm, hxD]) (by simp [hzy.symm, hyD])
    (fun a ha ↦ by simp [show a ≠ z from fun h ↦ hzS (h ▸ ha), hSD a ha])
  have hfull : S₁ ⊆ S₁.filter fun a ↦ ∃ q ∈ insert z (D : Set V), G.Adj q a := by
    intro a ha
    refine Finset.mem_filter.mpr ⟨ha, ?_⟩
    by_cases hab : a = b
    · subst hab
      exact ⟨w, Set.mem_insert_of_mem z hwD, hbw.symm⟩
    · exact ⟨z, Set.mem_insert z _, hz_all a ha hab⟩
  have hc := Finset.card_le_card hfull
  omega

end Helpers

section ReductionSteps

private lemma two_cut_step {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (ih : ∀ S : Finset V, 1 ≤ S.card → S.card < Fintype.card V →
      7 * (G.induce (S : Set V)).edgeSet.ncard + 14 ≤ 17 * S.card)
    (A : Finset V) (hA : A.Nonempty) (hAc : (Aᶜ : Finset V).Nonempty)
    (hcut : cutEdgeCount G A Aᶜ ≤ 2) :
    7 * G.edgeFinset.card + 14 ≤ 17 * Fintype.card V := by
  have hsum : A.card + (Aᶜ : Finset V).card = Fintype.card V := Finset.card_add_card_compl A
  have h1 := ih A (Finset.card_pos.mpr hA) (by have := Finset.card_pos.mpr hAc; omega)
  have h2 := ih Aᶜ (Finset.card_pos.mpr hAc) (by have := Finset.card_pos.mpr hA; omega)
  rw [← edgeFinset_card_eq_ncard_s24] at h1 h2
  have hpart := card_edgeFinset_eq_induce_add_compl G A
  omega

private lemma deg7_step {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hfree : (doubleStar 2 4).Free G)
    (ih : ∀ S : Finset V, 1 ≤ S.card → S.card < Fintype.card V →
      7 * (G.induce (S : Set V)).edgeSet.ncard + 14 ≤ 17 * S.card)
    (v : V) (hv : 7 ≤ G.degree v) :
    7 * G.edgeFinset.card + 14 ≤ 17 * Fintype.card V := by
  classical
  have hv_ne : (G.neighborFinset v).Nonempty := by
    rw [← Finset.card_pos, G.card_neighborFinset_eq_degree]
    omega
  obtain ⟨u, hu⟩ := hv_ne
  have hvu : G.Adj v u := (G.mem_neighborFinset v u).mp hu
  have hdu : G.degree u ≤ 2 := by
    by_contra hgt
    have hunion := card_union_neighborFinset_le_of_doubleStar_free hfree hvu.symm
      (by omega) (by omega)
    have hsub : insert v (G.neighborFinset v) ⊆ G.neighborFinset u ∪ G.neighborFinset v := by
      intro w hw
      rcases Finset.mem_insert.mp hw with hwv | hw'
      · rw [hwv]; exact Finset.mem_union_left _ ((G.mem_neighborFinset u v).mpr hvu.symm)
      · exact Finset.mem_union_right _ hw'
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem (G.notMem_neighborFinset_self v),
      G.card_neighborFinset_eq_degree] at hcard
    omega
  have hcard_ge : 8 ≤ Fintype.card V := by
    have hle := Finset.card_le_univ (insert v (G.neighborFinset v))
    rw [Finset.card_insert_of_notMem (G.notMem_neighborFinset_self v),
      G.card_neighborFinset_eq_degree] at hle
    omega
  let S : Finset V := ({u} : Finset V)ᶜ
  have hScard : S.card = Fintype.card V - 1 := by
    rw [Finset.card_compl, Finset.card_singleton]
  have hih := ih S (by omega) (by omega)
  rw [← edgeFinset_card_eq_ncard_s24] at hih
  have herase := card_edgeFinset_erase_vertex G u
  change G.edgeFinset.card = (G.induce (S : Set V)).edgeFinset.card + G.degree u at herase
  omega

private lemma deg6_step {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hpl : G.IsTopologicallyPlanar) (hfree : (doubleStar 2 4).Free G)
    (ih : ∀ S : Finset V, 1 ≤ S.card → S.card < Fintype.card V →
      7 * (G.induce (S : Set V)).edgeSet.ncard + 14 ≤ 17 * S.card)
    (v : V) (hv : G.degree v = 6) :
    7 * G.edgeFinset.card + 14 ≤ 17 * Fintype.card V := by
  classical
  let H : Finset V := insert v (G.neighborFinset v)
  have hHcard : H.card = 7 := by
    rw [Finset.card_insert_of_notMem (G.notMem_neighborFinset_self v),
      G.card_neighborFinset_eq_degree, hv]
  have hcard_ge7 : 7 ≤ Fintype.card V := by
    have hle := Finset.card_le_univ H
    omega
  by_cases hout : ∃ u ∈ G.neighborFinset v, 0 < outerEdgeCount G H u
  · obtain ⟨u, hu, hu_pos⟩ := hout
    have hvu : G.Adj v u := (G.mem_neighborFinset v u).mp hu
    have hdu : G.degree u ≤ 2 := by
      by_contra hgt
      have hHsub : H ⊆ G.neighborFinset v ∪ G.neighborFinset u := by
        intro w hw
        rcases Finset.mem_insert.mp hw with hwv | hw'
        · rw [hwv]; exact Finset.mem_union_right _ ((G.mem_neighborFinset u v).mpr hvu.symm)
        · exact Finset.mem_union_left _ hw'
      have hbound := card_subset_add_outerEdgeCount_le (a := 4) (b := 2)
        (doubleStar_free_comm.mp hfree) hvu (by omega) (by omega) (Finset.Subset.refl H) hHsub
      omega
    let S : Finset V := ({u} : Finset V)ᶜ
    have hScard : S.card = Fintype.card V - 1 := by
      rw [Finset.card_compl, Finset.card_singleton]
    have hih := ih S (by omega) (by omega)
    rw [← edgeFinset_card_eq_ncard_s24] at hih
    have herase := card_edgeFinset_erase_vertex G u
    change G.edgeFinset.card = (G.induce (S : Set V)).edgeFinset.card + G.degree u at herase
    omega
  · push Not at hout
    have hout_v : outerEdgeCount G H v = 0 := by
      rw [outerEdgeCount_def, Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset]
      exact Finset.subset_insert v _
    have hsum_out : ∑ w ∈ H, outerEdgeCount G H w = 0 := by
      refine Finset.sum_eq_zero fun w hw ↦ ?_
      rcases Finset.mem_insert.mp hw with rfl | hw'
      · exact hout_v
      · exact Nat.eq_zero_of_le_zero (hout w hw')
    have hH_edges : (G.induce (H : Set V)).edgeFinset.card ≤ 15 := by
      have hcardH := card_coe_set_finset_s24 H
      have hle := card_edgeFinset_le_three_mul_sub_six (hpl.induce (H : Set V)) (by omega)
      omega
    have hpart := card_edgeFinset_eq_induce_add_sum_outer G H
    rw [hsum_out, add_zero] at hpart
    by_cases hHc : (Hᶜ : Finset V).Nonempty
    · have hsum_c := Finset.card_add_card_compl H
      have hih := ih Hᶜ (Finset.card_pos.mpr hHc) (by omega)
      rw [← edgeFinset_card_eq_ncard_s24] at hih
      omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hHc
      have hHc0 : (G.induce ((Hᶜ : Finset V) : Set V)).edgeFinset.card = 0 := by
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro e _
        induction e using Sym2.ind with | _ a b =>
        exact Finset.notMem_empty a.1 (hHc ▸ a.2)
      omega

private lemma five_five_four_triangles_step {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hpl : G.IsTopologicallyPlanar) (hfree : (doubleStar 2 4).Free G)
    (ih : ∀ S : Finset V, 1 ≤ S.card → S.card < Fintype.card V →
      7 * (G.induce (S : Set V)).edgeSet.ncard + 14 ≤ 17 * S.card)
    {x y : V} (hxy : G.Adj x y) (hx : G.degree x = 5) (hy : G.degree y = 5)
    (hS1 : (G.neighborFinset x ∩ G.neighborFinset y).card = 4) :
    7 * G.edgeFinset.card + 14 ≤ 17 * Fintype.card V := by
  let S₁ : Finset V := G.neighborFinset x ∩ G.neighborFinset y
  have hx_not_S1 : x ∉ S₁ := fun h ↦ G.notMem_neighborFinset_self x (Finset.mem_inter.mp h).1
  have hy_not_S1 : y ∉ S₁ := fun h ↦ G.notMem_neighborFinset_self y (Finset.mem_inter.mp h).2
  let H : Finset V := insert x (insert y S₁)
  have hHcard : H.card = 6 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem hy_not_S1, hS1]
    simp [hxy.ne, hx_not_S1]
  have hNx : G.neighborFinset x = insert y S₁ := by
    refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · intro w hw
      rcases Finset.mem_insert.mp hw with hwy | hw'
      · rw [hwy]; exact (G.mem_neighborFinset x y).mpr hxy
      · exact (Finset.mem_inter.mp hw').1
    · rw [Finset.card_insert_of_notMem hy_not_S1, hS1, G.card_neighborFinset_eq_degree, hx]
  have hNy : G.neighborFinset y = insert x S₁ := by
    refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · intro w hw
      rcases Finset.mem_insert.mp hw with hwx | hw'
      · rw [hwx]; exact (G.mem_neighborFinset y x).mpr hxy.symm
      · exact (Finset.mem_inter.mp hw').2
    · rw [Finset.card_insert_of_notMem hx_not_S1, hS1, G.card_neighborFinset_eq_degree, hy]
  have hout_x : outerEdgeCount G H x = 0 := by
    rw [outerEdgeCount_def, Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset, hNx]
    exact Finset.subset_insert x _
  have hout_y : outerEdgeCount G H y = 0 := by
    rw [outerEdgeCount_def, Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset, hNy]
    intro w hw
    rcases Finset.mem_insert.mp hw with hwx | hw'
    · rw [hwx]; exact Finset.mem_insert_self x _
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hw')
  have hout_S1_le : ∀ s ∈ S₁, outerEdgeCount G H s ≤ 1 := by
    intro s hs
    have hxs : G.Adj x s := (G.mem_neighborFinset x s).mp (Finset.mem_inter.mp hs).1
    have hys : G.Adj y s := (G.mem_neighborFinset y s).mp (Finset.mem_inter.mp hs).2
    have hinner2 : 2 ≤ innerEdgeCount G H s := by
      have hxy_in : {x, y} ⊆ G.neighborFinset s ∩ H := by
        intro w hw
        rcases Finset.mem_insert.mp hw with hwx | hw'
        · rw [hwx]
          exact Finset.mem_inter.mpr
            ⟨(G.mem_neighborFinset s x).mpr hxs.symm, Finset.mem_insert_self x _⟩
        · rw [Finset.mem_singleton.mp hw']
          exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset s y).mpr hys.symm,
            Finset.mem_insert_of_mem (Finset.mem_insert_self y _)⟩
      have h2 := Finset.card_le_card hxy_in
      rw [Finset.card_pair hxy.ne, ← innerEdgeCount_def] at h2
      exact h2
    have hHsub : H ⊆ G.neighborFinset x ∪ G.neighborFinset s := by
      intro w hw
      rcases Finset.mem_insert.mp hw with hwx | hw'
      · rw [hwx]; exact Finset.mem_union_right _ ((G.mem_neighborFinset s x).mpr hxs.symm)
      · rw [← hNx] at hw'; exact Finset.mem_union_left _ hw'
    exact outer_le_one_of_card_six hfree hxs (by omega) (Finset.Subset.refl H) hHsub
      (by omega) (by omega)
  by_cases hall0 : ∀ s ∈ S₁, outerEdgeCount G H s = 0
  · have hsum_out : ∑ v ∈ H, outerEdgeCount G H v = 0 := by
      refine Finset.sum_eq_zero fun v hv ↦ ?_
      rcases Finset.mem_insert.mp hv with rfl | hv'
      · exact hout_x
      · rcases Finset.mem_insert.mp hv' with rfl | hv''
        · exact hout_y
        · exact hall0 v hv''
    have hH_edges : (G.induce (H : Set V)).edgeFinset.card ≤ 12 := by
      have hcardH := card_coe_set_finset_s24 H
      have hle := card_edgeFinset_le_three_mul_sub_six (hpl.induce (H : Set V)) (by omega)
      omega
    have hpart := card_edgeFinset_eq_induce_add_sum_outer G H
    rw [hsum_out, add_zero] at hpart
    have hsum_c := Finset.card_add_card_compl H
    by_cases hHc : (Hᶜ : Finset V).Nonempty
    · have hih := ih Hᶜ (Finset.card_pos.mpr hHc) (by omega)
      rw [← edgeFinset_card_eq_ncard_s24] at hih
      omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hHc
      have hHc0 : (G.induce ((Hᶜ : Finset V) : Set V)).edgeFinset.card = 0 := by
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro e _
        induction e using Sym2.ind with | _ a b =>
        exact Finset.notMem_empty a.1 (hHc ▸ a.2)
      rw [hHc, Finset.card_empty] at hsum_c
      omega
  · push Not at hall0
    obtain ⟨s₀, hs₀, hs₀_pos⟩ := hall0
    have hw_ne : (G.neighborFinset s₀ \ H).Nonempty := by
      rw [← Finset.card_pos, ← outerEdgeCount_def]
      exact Nat.pos_of_ne_zero hs₀_pos
    obtain ⟨w, hw⟩ := hw_ne
    have hw_not_H : w ∉ H := (Finset.mem_sdiff.mp hw).2
    let D : Finset V := compOut G H w hw_not_H
    have hDsub : D ⊆ Hᶜ := compOut_subset_compl G hw_not_H
    have hx_not_D : x ∉ D := fun h ↦ (Finset.mem_compl.mp (hDsub h)) (Finset.mem_insert_self x _)
    have hy_not_D : y ∉ D := fun h ↦
      (Finset.mem_compl.mp (hDsub h)) (Finset.mem_insert_of_mem (Finset.mem_insert_self y _))
    have hS1_not_D : ∀ a ∈ S₁, a ∉ D := fun a ha h ↦
      (Finset.mem_compl.mp (hDsub h))
        (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ha))
    let T : Finset V := S₁.filter fun a ↦ ∃ d ∈ (D : Set V), G.Adj d a
    have hT_card : T.card ≤ 2 := by
      refine card_common_adj_component_le_two hpl hxy.ne hx_not_S1 hy_not_S1 ?_ ?_
        (connected_induce_compOut G hw_not_H) hx_not_D hy_not_D hS1_not_D
      · intro a ha; exact (G.mem_neighborFinset x a).mp (Finset.mem_inter.mp ha).1
      · intro a ha; exact (G.mem_neighborFinset y a).mp (Finset.mem_inter.mp ha).2
    have hcut_eq : cutEdgeCount G D Dᶜ = cutEdgeCount G H D :=
      cutEdgeCount_compOut_eq G hw_not_H
    have hcut_le : cutEdgeCount G D Dᶜ ≤ 2 := by
      rw [hcut_eq, cutEdgeCount_def]
      have hterm : ∀ v ∈ H, (G.neighborFinset v ∩ D).card ≤ if v ∈ T then 1 else 0 := by
        intro v hv
        rcases Finset.mem_insert.mp hv with rfl | hv'
        · have hempty : G.neighborFinset v ∩ D = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]
            intro z hz
            rcases Finset.mem_inter.mp hz with ⟨hvz, hzD⟩
            exact (Finset.mem_compl.mp (hDsub hzD))
              (by rw [hNx] at hvz; exact Finset.mem_insert_of_mem hvz)
          simp [hempty]
        · rcases Finset.mem_insert.mp hv' with rfl | hv''
          · have hempty : G.neighborFinset v ∩ D = ∅ := by
              rw [Finset.eq_empty_iff_forall_notMem]
              intro z hz
              rcases Finset.mem_inter.mp hz with ⟨hvz, hzD⟩
              have hzH : z ∈ H := by
                rw [hNy] at hvz
                rcases Finset.mem_insert.mp hvz with rfl | hzS
                · exact Finset.mem_insert_self _ _
                · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hzS)
              exact (Finset.mem_compl.mp (hDsub hzD)) hzH
            simp [hempty]
          · by_cases hvT : v ∈ T
            · simp only [hvT, ↓reduceIte]
              have hsub : G.neighborFinset v ∩ D ⊆ G.neighborFinset v \ H := by
                intro z hz
                rcases Finset.mem_inter.mp hz with ⟨hvz, hzD⟩
                exact Finset.mem_sdiff.mpr ⟨hvz, Finset.mem_compl.mp (hDsub hzD)⟩
              have h1 := Finset.card_le_card hsub
              rw [← outerEdgeCount_def] at h1
              exact h1.trans (hout_S1_le v hv'')
            · simp only [hvT, ↓reduceIte]
              rw [Nat.le_zero, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
              intro z hz
              rcases Finset.mem_inter.mp hz with ⟨hvz, hzD⟩
              exact hvT (Finset.mem_filter.mpr
                ⟨hv'', z, hzD, ((G.mem_neighborFinset v z).mp hvz).symm⟩)
      calc
        ∑ v ∈ H, (G.neighborFinset v ∩ D).card ≤ ∑ v ∈ H, if v ∈ T then 1 else 0 :=
          Finset.sum_le_sum hterm
        _ ≤ T.card := by
          rw [Finset.sum_boole]
          have hsubT : H.filter (· ∈ T) ⊆ T := fun z hz ↦ (Finset.mem_filter.mp hz).2
          simpa using Finset.card_le_card hsubT
        _ ≤ 2 := hT_card
    exact two_cut_step G ih D ⟨w, mem_compOut_self G hw_not_H⟩
      ⟨x, Finset.mem_compl.mpr hx_not_D⟩ hcut_le

private lemma five_five_three_triangles_step {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hpl : G.IsTopologicallyPlanar) (hfree : (doubleStar 2 4).Free G)
    (ih : ∀ S : Finset V, 1 ≤ S.card → S.card < Fintype.card V →
      7 * (G.induce (S : Set V)).edgeSet.ncard + 14 ≤ 17 * S.card)
    {x y : V} (hxy : G.Adj x y) (hx : G.degree x = 5) (hy : G.degree y = 5)
    (hS1 : (G.neighborFinset x ∩ G.neighborFinset y).card = 3) :
    7 * G.edgeFinset.card + 14 ≤ 17 * Fintype.card V := by
  let S₁ : Finset V := G.neighborFinset x ∩ G.neighborFinset y
  have hx_not_S1 : x ∉ S₁ := fun h ↦ G.notMem_neighborFinset_self x (Finset.mem_inter.mp h).1
  have hy_not_S1 : y ∉ S₁ := fun h ↦ G.notMem_neighborFinset_self y (Finset.mem_inter.mp h).2
  have hy_mem_Nx : y ∈ G.neighborFinset x := (G.mem_neighborFinset x y).mpr hxy
  have hx_mem_Ny : x ∈ G.neighborFinset y := (G.mem_neighborFinset y x).mpr hxy.symm
  have hd_ne : (G.neighborFinset x \ insert y S₁).Nonempty := by
    rw [← Finset.card_pos]
    have hsub : insert y S₁ ⊆ G.neighborFinset x :=
      Finset.insert_subset_iff.mpr ⟨hy_mem_Nx, Finset.inter_subset_left⟩
    rw [Finset.card_sdiff_of_subset hsub, Finset.card_insert_of_notMem hy_not_S1, hS1,
      G.card_neighborFinset_eq_degree, hx]
    omega
  have he_ne : (G.neighborFinset y \ insert x S₁).Nonempty := by
    rw [← Finset.card_pos]
    have hsub : insert x S₁ ⊆ G.neighborFinset y :=
      Finset.insert_subset_iff.mpr ⟨hx_mem_Ny, Finset.inter_subset_right⟩
    rw [Finset.card_sdiff_of_subset hsub, Finset.card_insert_of_notMem hx_not_S1, hS1,
      G.card_neighborFinset_eq_degree, hy]
    omega
  obtain ⟨d, hd⟩ := hd_ne
  obtain ⟨e, he⟩ := he_ne
  rcases Finset.mem_sdiff.mp hd with ⟨hdx_mem, hd_not⟩
  rcases Finset.mem_sdiff.mp he with ⟨hey_mem, he_not⟩
  have hxd : G.Adj x d := (G.mem_neighborFinset x d).mp hdx_mem
  have hye : G.Adj y e := (G.mem_neighborFinset y e).mp hey_mem
  have hdy_ne : d ≠ y := fun h ↦ hd_not (h ▸ Finset.mem_insert_self y S₁)
  have hd_not_S1 : d ∉ S₁ := fun h ↦ hd_not (Finset.mem_insert_of_mem h)
  have hnyd : ¬ G.Adj y d := fun h ↦
    hd_not_S1 (Finset.mem_inter.mpr ⟨hdx_mem, (G.mem_neighborFinset y d).mpr h⟩)
  have hex_ne : e ≠ x := fun h ↦ he_not (h ▸ Finset.mem_insert_self x S₁)
  have he_not_S1 : e ∉ S₁ := fun h ↦ he_not (Finset.mem_insert_of_mem h)
  have hnxe : ¬ G.Adj x e := fun h ↦
    he_not_S1 (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset x e).mpr h, hey_mem⟩)
  have hde_ne : d ≠ e := fun h ↦ hnyd (h ▸ hye)
  have hNx : G.neighborFinset x = insert y (insert d S₁) := by
    refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · intro w hw
      rcases Finset.mem_insert.mp hw with hwy | hw'
      · rw [hwy]; exact hy_mem_Nx
      · rcases Finset.mem_insert.mp hw' with hwd | hw''
        · rw [hwd]; exact hdx_mem
        · exact (Finset.mem_inter.mp hw'').1
    · rw [Finset.card_insert_of_notMem (by simp [hdy_ne.symm, hy_not_S1]),
        Finset.card_insert_of_notMem hd_not_S1, hS1, G.card_neighborFinset_eq_degree, hx]
  have hNy : G.neighborFinset y = insert x (insert e S₁) := by
    refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · intro w hw
      rcases Finset.mem_insert.mp hw with hwx | hw'
      · rw [hwx]; exact hx_mem_Ny
      · rcases Finset.mem_insert.mp hw' with hwe | hw''
        · rw [hwe]; exact hey_mem
        · exact (Finset.mem_inter.mp hw'').2
    · rw [Finset.card_insert_of_notMem (by simp [hex_ne.symm, hx_not_S1]),
        Finset.card_insert_of_notMem he_not_S1, hS1, G.card_neighborFinset_eq_degree, hy]
  let H₀ : Finset V := {x, y, d, e}
  have hH0_card : H₀.card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [hxy.ne, hxd.ne, hex_ne.symm]),
      Finset.card_insert_of_notMem (by simp [hdy_ne.symm, hye.ne]), Finset.card_pair hde_ne]
  have hdisj : Disjoint H₀ S₁ := by
    rw [Finset.disjoint_left]
    intro v hv
    simp only [H₀, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl
    exacts [hx_not_S1, hy_not_S1, hd_not_S1, he_not_S1]
  let H : Finset V := H₀ ∪ S₁
  have hHcard : H.card = 7 := by rw [Finset.card_union_of_disjoint hdisj, hH0_card, hS1]
  have hsum_c := Finset.card_add_card_compl H
  by_cases hHc : (Hᶜ : Finset V).Nonempty
  · have hih_out := ih Hᶜ (Finset.card_pos.mpr hHc) (by omega)
    rw [← edgeFinset_card_eq_ncard_s24] at hih_out
    have hpart := card_edgeFinset_eq_induce_add_sum_outer G H
    have hH_part := card_edgeFinset_induce_union G hdisj
    change (G.induce (H : Set V)).edgeFinset.card = _ at hH_part
    have hout_x : outerEdgeCount G H x = 0 := by
      rw [outerEdgeCount_def, Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset, hNx]
      intro w hw
      rcases Finset.mem_insert.mp hw with hwy | hw'
      · rw [hwy]
        exact Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_insert_self y _))
      · rcases Finset.mem_insert.mp hw' with hwd | hw''
        · rw [hwd]; exact Finset.mem_union_left _
            (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self d _)))
        · exact Finset.mem_union_right _ hw''
    have hout_y : outerEdgeCount G H y = 0 := by
      rw [outerEdgeCount_def, Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset, hNy]
      intro w hw
      rcases Finset.mem_insert.mp hw with hwx | hw'
      · rw [hwx]; exact Finset.mem_union_left _ (Finset.mem_insert_self x _)
      · rcases Finset.mem_insert.mp hw' with hwe | hw''
        · rw [hwe]; exact Finset.mem_union_left _
            (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
              (Finset.mem_insert_of_mem (Finset.mem_singleton_self e))))
        · exact Finset.mem_union_right _ hw''
    have hH0_edges := four_vertex_core_edges_le hxy.ne hxd.ne hex_ne.symm
      hdy_ne hye.ne hde_ne hnxe hnyd
    change (G.induce (H₀ : Set V)).edgeFinset.card ≤ 3 + if G.Adj d e then 1 else 0 at hH0_edges
    have hS1_card : S₁.card = 3 := hS1
    let S_d : Finset V := insert x (insert y (insert d S₁))
    have hSd_card : S_d.card = 6 := by
      rw [Finset.card_insert_of_notMem (by simp [hxy.ne, hxd.ne, hx_not_S1]),
        Finset.card_insert_of_notMem (by simp [hdy_ne.symm, hy_not_S1]),
        Finset.card_insert_of_notMem hd_not_S1, hS1]
    have hSd_subH : S_d ⊆ H := by
      intro w hw
      simp only [S_d, Finset.mem_insert] at hw
      rcases hw with rfl | rfl | rfl | hwS
      · exact Finset.mem_union_left _ (Finset.mem_insert_self _ _)
      · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      · exact Finset.mem_union_left _
          (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
      · exact Finset.mem_union_right _ hwS
    let S_e : Finset V := insert x (insert y (insert e S₁))
    have hSe_card : S_e.card = 6 := by
      rw [Finset.card_insert_of_notMem (by simp [hxy.ne, hex_ne.symm, hx_not_S1]),
        Finset.card_insert_of_notMem (by simp [hye.ne, hy_not_S1]),
        Finset.card_insert_of_notMem he_not_S1, hS1]
    have hSe_subH : S_e ⊆ H := by
      intro w hw
      simp only [S_e, Finset.mem_insert] at hw
      rcases hw with rfl | rfl | rfl | hwS
      · exact Finset.mem_union_left _ (Finset.mem_insert_self _ _)
      · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      · exact Finset.mem_union_left _
          (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
            (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))))
      · exact Finset.mem_union_right _ hwS
    have hSd_sub_xd : S_d ⊆ G.neighborFinset x ∪ G.neighborFinset d := by
      intro w hw
      rcases Finset.mem_insert.mp hw with hwx | hw'
      · rw [hwx]; exact Finset.mem_union_right _ ((G.mem_neighborFinset d x).mpr hxd.symm)
      · rw [← hNx] at hw'; exact Finset.mem_union_left _ hw'
    have hSe_sub_ye : S_e ⊆ G.neighborFinset y ∪ G.neighborFinset e := by
      intro w hw
      rcases Finset.mem_insert.mp hw with hwx | hw'
      · rw [hwx]; exact Finset.mem_union_left _ hx_mem_Ny
      · rcases Finset.mem_insert.mp hw' with hwy | hw''
        · rw [hwy]; exact Finset.mem_union_right _ ((G.mem_neighborFinset e y).mpr hye.symm)
        · exact Finset.mem_union_left _ (by rw [hNy]; exact Finset.mem_insert_of_mem hw'')
    have hout_d_le : outerEdgeCount G H d ≤ 1 := by
      refine outer_le_one_of_card_six hfree hxd (by omega) hSd_subH hSd_sub_xd (by omega) ?_
      rw [innerEdgeCount_def, Finset.one_le_card]
      exact ⟨x, Finset.mem_inter.mpr ⟨(G.mem_neighborFinset d x).mpr hxd.symm,
        Finset.mem_union_left _ (Finset.mem_insert_self _ _)⟩⟩
    have hout_e_le : outerEdgeCount G H e ≤ 1 := by
      refine outer_le_one_of_card_six hfree hye (by omega) hSe_subH hSe_sub_ye (by omega) ?_
      rw [innerEdgeCount_def, Finset.one_le_card]
      exact ⟨y, Finset.mem_inter.mpr ⟨(G.mem_neighborFinset e y).mpr hye.symm,
        Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))⟩⟩
    have hH0_bundle : (G.induce (H₀ : Set V)).edgeFinset.card +
        outerEdgeCount G H d + outerEdgeCount G H e ≤ 5 := by
      by_cases hde_adj : G.Adj d e
      · have hinner_d2 : 2 ≤ innerEdgeCount G H d := by
          have hsub : {x, e} ⊆ G.neighborFinset d ∩ H := by
            intro w hw
            rcases Finset.mem_insert.mp hw with hwx | hw'
            · rw [hwx]
              exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset d x).mpr hxd.symm,
                Finset.mem_union_left _ (Finset.mem_insert_self _ _)⟩
            · rw [Finset.mem_singleton.mp hw']
              exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset d e).mpr hde_adj,
                Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                  (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))))⟩
          have hc := Finset.card_le_card hsub
          rwa [Finset.card_pair hex_ne.symm, ← innerEdgeCount_def] at hc
        have hinner_e2 : 2 ≤ innerEdgeCount G H e := by
          have hsub : {y, d} ⊆ G.neighborFinset e ∩ H := by
            intro w hw
            rcases Finset.mem_insert.mp hw with hwy | hw'
            · rw [hwy]
              exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset e y).mpr hye.symm,
                Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))⟩
            · rw [Finset.mem_singleton.mp hw']
              exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset e d).mpr hde_adj.symm,
                Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                  (Finset.mem_insert_self _ _)))⟩
          have hc := Finset.card_le_card hsub
          rwa [Finset.card_pair hdy_ne.symm, ← innerEdgeCount_def] at hc
        have hH_xd : H ⊆ G.neighborFinset x ∪ G.neighborFinset d := by
          intro w hw
          rcases Finset.mem_union.mp hw with hw0 | hwS
          · simp only [H₀, Finset.mem_insert, Finset.mem_singleton] at hw0
            rcases hw0 with hwx | hwy | hwd | hwe
            · rw [hwx]; exact Finset.mem_union_right _ ((G.mem_neighborFinset d x).mpr hxd.symm)
            · rw [hwy]; exact Finset.mem_union_left _ hy_mem_Nx
            · rw [hwd]; exact Finset.mem_union_left _ hdx_mem
            · rw [hwe]; exact Finset.mem_union_right _ ((G.mem_neighborFinset d e).mpr hde_adj)
          · exact Finset.mem_union_left _ (Finset.mem_inter.mp hwS).1
        have hH_ye : H ⊆ G.neighborFinset y ∪ G.neighborFinset e := by
          intro w hw
          rcases Finset.mem_union.mp hw with hw0 | hwS
          · simp only [H₀, Finset.mem_insert, Finset.mem_singleton] at hw0
            rcases hw0 with hwx | hwy | hwd | hwe
            · rw [hwx]; exact Finset.mem_union_left _ hx_mem_Ny
            · rw [hwy]; exact Finset.mem_union_right _ ((G.mem_neighborFinset e y).mpr hye.symm)
            · rw [hwd]; exact Finset.mem_union_right _
                ((G.mem_neighborFinset e d).mpr hde_adj.symm)
            · rw [hwe]; exact Finset.mem_union_left _ hey_mem
          · exact Finset.mem_union_left _ (Finset.mem_inter.mp hwS).2
        have hd0 := outer_eq_zero_of_card_seven hfree hxd (by omega) hH_xd (by omega) hinner_d2
        have he0 := outer_eq_zero_of_card_seven hfree hye (by omega) hH_ye (by omega) hinner_e2
        simp only [hde_adj, ↓reduceIte] at hH0_edges
        omega
      · simp only [hde_adj, ↓reduceIte, add_zero] at hH0_edges
        omega
    have hS1_edges : (G.induce (S₁ : Set V)).edgeFinset.card ≤ 2 := by
      have hS1_sub : (S₁ : Set V) ⊆ G.neighborSet x ∩ G.neighborSet y := fun v hv ↦ by
        rcases Finset.mem_inter.mp (Finset.mem_coe.mp hv) with ⟨hvx, hvy⟩
        exact ⟨(G.mem_neighborFinset x v).mp hvx, (G.mem_neighborFinset y v).mp hvy⟩
      have hacyc := isAcyclic_induce_commonNeighbors hpl hxy (S₁ : Set V) hS1_sub
      have h1 := card_edgeFinset_induce_le_sub_one_of_isAcyclic G hacyc
        (Finset.card_pos.mp (by omega))
      omega
    let Ad : Finset V := G.neighborFinset d ∩ S₁
    let Ae : Finset V := G.neighborFinset e ∩ S₁
    have hcut_H0_S1 : cutEdgeCount G H₀ S₁ = 6 + Ad.card + Ae.card := by
      rw [cutEdgeCount_def]
      have hxS : (G.neighborFinset x ∩ S₁).card = 3 := by
        rw [Finset.inter_eq_right.mpr Finset.inter_subset_left, hS1]
      have hyS : (G.neighborFinset y ∩ S₁).card = 3 := by
        rw [Finset.inter_eq_right.mpr Finset.inter_subset_right, hS1]
      simp only [H₀]
      rw [Finset.sum_insert (by simp [hxy.ne, hxd.ne, hex_ne.symm]),
        Finset.sum_insert (by simp [hdy_ne.symm, hye.ne]),
        Finset.sum_pair hde_ne, hxS, hyS]
      dsimp only [Ad, Ae]
      ring
    have hinner_s2 : ∀ s ∈ S₁, 2 ≤ innerEdgeCount G H s := by
      intro s hs
      have hxs : G.Adj x s := (G.mem_neighborFinset x s).mp (Finset.mem_inter.mp hs).1
      have hys : G.Adj y s := (G.mem_neighborFinset y s).mp (Finset.mem_inter.mp hs).2
      have hsub : {x, y} ⊆ G.neighborFinset s ∩ H := by
        intro w hw
        rcases Finset.mem_insert.mp hw with hwx | hw'
        · rw [hwx]
          exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset s x).mpr hxs.symm,
            Finset.mem_union_left _ (Finset.mem_insert_self _ _)⟩
        · rw [Finset.mem_singleton.mp hw']
          exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset s y).mpr hys.symm,
            Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))⟩
      have hc := Finset.card_le_card hsub
      rwa [Finset.card_pair hxy.ne, ← innerEdgeCount_def] at hc
    have hout_s_le : ∀ s ∈ S₁, outerEdgeCount G H s ≤ 1 := fun s hs ↦ by
      have hxs : G.Adj x s := (G.mem_neighborFinset x s).mp (Finset.mem_inter.mp hs).1
      have hSd_sub_xs : S_d ⊆ G.neighborFinset x ∪ G.neighborFinset s := by
        intro w hw
        rcases Finset.mem_insert.mp hw with hwx | hw'
        · rw [hwx]; exact Finset.mem_union_right _ ((G.mem_neighborFinset s x).mpr hxs.symm)
        · rw [← hNx] at hw'; exact Finset.mem_union_left _ hw'
      exact outer_le_one_of_card_six hfree hxs (by omega) hSd_subH hSd_sub_xs
        (by omega) (by have := hinner_s2 s hs; omega)
    have hout_s_zero_d : ∀ s ∈ S₁, G.Adj d s → outerEdgeCount G H s = 0 := fun s hs hds ↦ by
      have hys : G.Adj y s := (G.mem_neighborFinset y s).mp (Finset.mem_inter.mp hs).2
      have hH_ys : H ⊆ G.neighborFinset y ∪ G.neighborFinset s := by
        intro w hw
        rcases Finset.mem_union.mp hw with hw0 | hwS
        · simp only [H₀, Finset.mem_insert, Finset.mem_singleton] at hw0
          rcases hw0 with hwx | hwy | hwd | hwe
          · rw [hwx]; exact Finset.mem_union_left _ hx_mem_Ny
          · rw [hwy]; exact Finset.mem_union_right _ ((G.mem_neighborFinset s y).mpr hys.symm)
          · rw [hwd]; exact Finset.mem_union_right _ ((G.mem_neighborFinset s d).mpr hds.symm)
          · rw [hwe]; exact Finset.mem_union_left _ hey_mem
        · exact Finset.mem_union_left _ (Finset.mem_inter.mp hwS).2
      exact outer_eq_zero_of_card_seven hfree hys (by omega) hH_ys (by omega) (hinner_s2 s hs)
    have hout_s_zero_e : ∀ s ∈ S₁, G.Adj e s → outerEdgeCount G H s = 0 := fun s hs hes ↦ by
      have hxs : G.Adj x s := (G.mem_neighborFinset x s).mp (Finset.mem_inter.mp hs).1
      have hH_xs : H ⊆ G.neighborFinset x ∪ G.neighborFinset s := by
        intro w hw
        rcases Finset.mem_union.mp hw with hw0 | hwS
        · simp only [H₀, Finset.mem_insert, Finset.mem_singleton] at hw0
          rcases hw0 with hwx | hwy | hwd | hwe
          · rw [hwx]; exact Finset.mem_union_right _ ((G.mem_neighborFinset s x).mpr hxs.symm)
          · rw [hwy]; exact Finset.mem_union_left _ hy_mem_Nx
          · rw [hwd]; exact Finset.mem_union_left _ hdx_mem
          · rw [hwe]; exact Finset.mem_union_right _ ((G.mem_neighborFinset s e).mpr hes.symm)
        · exact Finset.mem_union_left _ (Finset.mem_inter.mp hwS).1
      exact outer_eq_zero_of_card_seven hfree hxs (by omega) hH_xs (by omega) (hinner_s2 s hs)
    have hAd_le : Ad.card ≤ 2 :=
      card_neighborFinset_inter_common_le_two hpl hxy hxd hdy_ne (Finset.Subset.refl S₁)
    have hAe_le : Ae.card ≤ 2 :=
      card_neighborFinset_inter_common_le_two hpl hxy.symm hye hex_ne
        (by simp only [S₁, Finset.inter_comm]; exact Finset.Subset.refl _)
    have hsum_out_H : ∑ v ∈ H, outerEdgeCount G H v =
        outerEdgeCount G H d + outerEdgeCount G H e + ∑ s ∈ S₁, outerEdgeCount G H s := by
      rw [Finset.sum_union hdisj]
      simp only [H₀]
      rw [Finset.sum_insert (by simp [hxy.ne, hxd.ne, hex_ne.symm]),
        Finset.sum_insert (by simp [hdy_ne.symm, hye.ne]),
        Finset.sum_pair hde_ne, hout_x, hout_y, zero_add, zero_add]
    by_cases hinter : (Ad ∩ Ae).card ≤ 1
    · have hsum_S1 : ∑ s ∈ S₁, outerEdgeCount G H s ≤ (S₁ \ (Ad ∪ Ae)).card := by
        calc
          ∑ s ∈ S₁, outerEdgeCount G H s ≤ ∑ s ∈ S₁, if s ∉ Ad ∪ Ae then 1 else 0 := by
            refine Finset.sum_le_sum fun s hs ↦ ?_
            by_cases hsA : s ∈ Ad ∪ Ae
            · simp only [hsA, not_true_eq_false, ↓reduceIte]
              rcases Finset.mem_union.mp hsA with hsd | hse
              · exact Nat.le_of_eq (hout_s_zero_d s hs
                  ((G.mem_neighborFinset d s).mp (Finset.mem_inter.mp hsd).1))
              · exact Nat.le_of_eq (hout_s_zero_e s hs
                  ((G.mem_neighborFinset e s).mp (Finset.mem_inter.mp hse).1))
            · simp only [hsA, not_false_eq_true, ↓reduceIte]
              exact hout_s_le s hs
          _ = (S₁ \ (Ad ∪ Ae)).card := by
            have hfilt : S₁.filter (fun s ↦ s ∉ Ad ∪ Ae) = S₁ \ (Ad ∪ Ae) := by
              ext s
              simp [Finset.mem_sdiff]
            simpa [Finset.sum_boole] using congrArg Finset.card hfilt
      have hcard_sdiff := Finset.card_sdiff_of_subset
        (Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right : Ad ∪ Ae ⊆ S₁)
      have hcard_ui := Finset.card_union_add_card_inter Ad Ae
      omega
    · have hinter2 : (Ad ∩ Ae).card = 2 := by
        have h1 := Finset.card_le_card (Finset.inter_subset_left : Ad ∩ Ae ⊆ Ad)
        omega
      have hAd_eq_Ae : Ad = Ae := by
        have h1 : Ad ∩ Ae = Ad := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
        have h2 : Ad ∩ Ae = Ae :=
          Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
        exact h1.symm.trans h2
      have hAd_card : Ad.card = 2 := by
        have h1 := Finset.card_le_card (Finset.inter_subset_left : Ad ∩ Ae ⊆ Ad)
        omega
      have hsdiff_card : (S₁ \ Ad).card = 1 := by
        rw [Finset.card_sdiff_of_subset (Finset.inter_subset_right : Ad ⊆ S₁), hS1, hAd_card]
      obtain ⟨b, hb_eq⟩ := Finset.card_eq_one.mp hsdiff_card
      have hb_mem : b ∈ S₁ \ Ad := by rw [hb_eq]; exact Finset.mem_singleton_self b
      have hbS1 : b ∈ S₁ := (Finset.mem_sdiff.mp hb_mem).1
      have hmem_Ad_of_ne : ∀ a ∈ S₁, a ≠ b → a ∈ Ad := fun a ha hab ↦ by
        by_contra ha_not
        have hm : a ∈ S₁ \ Ad := Finset.mem_sdiff.mpr ⟨ha, ha_not⟩
        rw [hb_eq, Finset.mem_singleton] at hm
        exact hab hm
      by_cases hb0 : outerEdgeCount G H b = 0
      · have hsum_S1_0 : ∑ s ∈ S₁, outerEdgeCount G H s = 0 := by
          refine Finset.sum_eq_zero fun s hs ↦ ?_
          by_cases hsb : s = b
          · subst hsb; exact hb0
          · exact hout_s_zero_d s hs ((G.mem_neighborFinset d s).mp
              (Finset.mem_inter.mp (hmem_Ad_of_ne s hs hsb)).1)
        have hAe_card : Ae.card = 2 := by rw [← hAd_eq_Ae, hAd_card]
        omega
      · have hw_ne : (G.neighborFinset b \ H).Nonempty := by
          rw [← Finset.card_pos, ← outerEdgeCount_def]
          omega
        obtain ⟨w, hw⟩ := hw_ne
        have hbw : G.Adj b w := (G.mem_neighborFinset b w).mp (Finset.mem_sdiff.mp hw).1
        have hw_not_H : w ∉ H := (Finset.mem_sdiff.mp hw).2
        let D : Finset V := compOut G H w hw_not_H
        have hDsub : D ⊆ Hᶜ := compOut_subset_compl G hw_not_H
        have hD_conn := connected_induce_compOut G hw_not_H
        have hx_not_D : x ∉ D := fun h ↦
          (Finset.mem_compl.mp (hDsub h)) (Finset.mem_union_left _ (Finset.mem_insert_self _ _))
        have hy_not_D : y ∉ D := fun h ↦
          (Finset.mem_compl.mp (hDsub h))
            (Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
        have hS1_not_D : ∀ a ∈ S₁, a ∉ D := fun a ha h ↦
          (Finset.mem_compl.mp (hDsub h)) (Finset.mem_union_right _ ha)
        have hAx : ∀ a ∈ S₁, G.Adj x a := fun a ha ↦
          (G.mem_neighborFinset x a).mp (Finset.mem_inter.mp ha).1
        have hAy : ∀ a ∈ S₁, G.Adj y a := fun a ha ↦
          (G.mem_neighborFinset y a).mp (Finset.mem_inter.mp ha).2
        have hd_no_D : ¬ ∃ u ∈ (D : Set V), G.Adj d u :=
          no_adj_compOut_in_three_tri hpl hxy.ne hS1 hx_not_S1 hy_not_S1 hAx hAy hD_conn
            hx_not_D hy_not_D hS1_not_D hxd.ne.symm hdy_ne hd_not_S1
            (fun a ha hab ↦ (G.mem_neighborFinset d a).mp
              (Finset.mem_inter.mp (hmem_Ad_of_ne a ha hab)).1)
            (mem_compOut_self G hw_not_H) hbw
        have he_no_D : ¬ ∃ u ∈ (D : Set V), G.Adj e u :=
          no_adj_compOut_in_three_tri hpl hxy.ne hS1 hx_not_S1 hy_not_S1 hAx hAy hD_conn
            hx_not_D hy_not_D hS1_not_D hex_ne hye.ne.symm he_not_S1
            (fun a ha hab ↦ (G.mem_neighborFinset e a).mp
              (Finset.mem_inter.mp (hAd_eq_Ae ▸ hmem_Ad_of_ne a ha hab)).1)
            (mem_compOut_self G hw_not_H) hbw
        have hcut_eq : cutEdgeCount G D Dᶜ = cutEdgeCount G H D :=
          cutEdgeCount_compOut_eq G hw_not_H
        have hcut_le : cutEdgeCount G D Dᶜ ≤ 2 := by
          rw [hcut_eq, cutEdgeCount_def]
          have hterm : ∀ v ∈ H, (G.neighborFinset v ∩ D).card ≤ if v = b then 1 else 0 := by
            intro v hv
            by_cases hvb : v = b
            · subst hvb
              simp only [↓reduceIte]
              have hsub : G.neighborFinset v ∩ D ⊆ G.neighborFinset v \ H := fun z hz ↦
                Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hz).1,
                  Finset.mem_compl.mp (hDsub (Finset.mem_inter.mp hz).2)⟩
              exact (Finset.card_le_card hsub).trans (by
                rw [← outerEdgeCount_def]; exact hout_s_le v hbS1)
            · simp only [hvb, ↓reduceIte]
              rw [Nat.le_zero, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
              intro z hz
              rcases Finset.mem_inter.mp hz with ⟨hvz, hzD⟩
              have hv_out_zero : outerEdgeCount G H v = 0 → False := fun hv0 ↦ by
                have hsub : G.neighborFinset v ∩ D ⊆ G.neighborFinset v \ H := fun q hq ↦
                  Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hq).1,
                    Finset.mem_compl.mp (hDsub (Finset.mem_inter.mp hq).2)⟩
                have hc := Finset.card_le_card hsub
                rw [← outerEdgeCount_def, hv0] at hc
                have hpos : 0 < (G.neighborFinset v ∩ D).card := Finset.card_pos.mpr ⟨z, hz⟩
                omega
              rcases Finset.mem_union.mp hv with hv0 | hvS
              · simp only [H₀, Finset.mem_insert, Finset.mem_singleton] at hv0
                rcases hv0 with hvx | hvy | hvd | hve
                · rw [hvx] at hv_out_zero; exact hv_out_zero hout_x
                · rw [hvy] at hv_out_zero; exact hv_out_zero hout_y
                · rw [hvd] at hvz; exact hd_no_D ⟨z, hzD, (G.mem_neighborFinset d z).mp hvz⟩
                · rw [hve] at hvz; exact he_no_D ⟨z, hzD, (G.mem_neighborFinset e z).mp hvz⟩
              · exact hv_out_zero (hout_s_zero_d v hvS ((G.mem_neighborFinset d v).mp
                  (Finset.mem_inter.mp (hmem_Ad_of_ne v hvS hvb)).1))
          calc
            ∑ v ∈ H, (G.neighborFinset v ∩ D).card ≤ ∑ v ∈ H, if v = b then 1 else 0 :=
              Finset.sum_le_sum hterm
            _ ≤ 1 := by
              by_cases hbH : b ∈ H <;> simp [hbH]
            _ ≤ 2 := by omega
        exact two_cut_step G ih D ⟨w, mem_compOut_self G hw_not_H⟩
          ⟨x, Finset.mem_compl.mpr hx_not_D⟩ hcut_le
  · rw [Finset.not_nonempty_iff_eq_empty] at hHc
    rw [hHc, Finset.card_empty] at hsum_c
    exact small_order_bound_s24 hpl (by omega) (by omega)

private lemma edge_5_5_step {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hpl : G.IsTopologicallyPlanar) (hfree : (doubleStar 2 4).Free G)
    (ih : ∀ S : Finset V, 1 ≤ S.card → S.card < Fintype.card V →
      7 * (G.induce (S : Set V)).edgeSet.ncard + 14 ≤ 17 * S.card)
    {x y : V} (hxy : G.Adj x y) (hx : G.degree x = 5) (hy : G.degree y = 5) :
    7 * G.edgeFinset.card + 14 ≤ 17 * Fintype.card V := by
  classical
  have hcomm := card_commonNeighbors_ge_of_doubleStar_free hfree hxy (by omega) (by omega)
  have hsub : G.neighborFinset x ∩ G.neighborFinset y ⊆ (G.neighborFinset x).erase y := by
    intro w hw
    rcases Finset.mem_inter.mp hw with ⟨hwx, hwy⟩
    refine Finset.mem_erase.mpr ⟨?_, hwx⟩
    intro h
    exact G.notMem_neighborFinset_self y (h ▸ hwy)
  have hcard_le := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem ((G.mem_neighborFinset x y).mpr hxy),
    G.card_neighborFinset_eq_degree, hx] at hcard_le
  have hcases : (G.neighborFinset x ∩ G.neighborFinset y).card = 4 ∨
      (G.neighborFinset x ∩ G.neighborFinset y).card = 3 := by omega
  rcases hcases with h4 | h3
  · exact five_five_four_triangles_step G hpl hfree ih hxy hx hy h4
  · exact five_five_three_triangles_step G hpl hfree ih hxy hx hy h3

end ReductionSteps

section MainTheorems

private lemma upper_all_aux :
    ∀ n : ℕ, 1 ≤ n → ∀ {V : Type*} [Fintype V]
      (G : SimpleGraph V) [DecidableRel G.Adj],
      Fintype.card V = n → G.IsTopologicallyPlanar → (doubleStar 2 4).Free G →
      7 * G.edgeFinset.card + 14 ≤ 17 * Fintype.card V := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn V _ G _ hcard hpl hfree
    classical
    by_cases h7 : Fintype.card V ≤ 7
    · exact small_order_bound_s24 hpl (by omega) h7
    · have h8 : 8 ≤ Fintype.card V := by omega
      have hih : ∀ S : Finset V, 1 ≤ S.card → S.card < Fintype.card V →
          7 * (G.induce (S : Set V)).edgeSet.ncard + 14 ≤ 17 * S.card := by
        intro S hS1 hSlt
        have hScard := card_coe_set_finset_s24 S
        have hres := ih S.card (by omega) hS1 (G.induce (S : Set V))
          hScard (hpl.induce (S : Set V)) (free_induce hfree (S : Set V))
        rw [hScard] at hres
        rwa [← edgeFinset_card_eq_ncard_s24]
      by_cases hdeg7 : ∃ v : V, 7 ≤ G.degree v
      · obtain ⟨v, hv⟩ := hdeg7
        exact deg7_step G hfree hih v hv
      · push Not at hdeg7
        by_cases hdeg6 : ∃ v : V, G.degree v = 6
        · obtain ⟨v, hv⟩ := hdeg6
          exact deg6_step G hpl hfree hih v hv
        · push Not at hdeg6
          have hmax : ∀ v : V, G.degree v ≤ 5 := fun v ↦ by
            have hlt := hdeg7 v
            have hne := hdeg6 v
            omega
          by_cases h55 : ∃ x y : V, G.Adj x y ∧ G.degree x = 5 ∧ G.degree y = 5
          · obtain ⟨x, y, hxy, hx, hy⟩ := h55
            exact edge_5_5_step G hpl hfree hih hxy hx hy
          · push Not at h55
            have hdeg9 : ∀ u v : V, G.Adj u v → G.degree u + G.degree v ≤ 9 := by
              intro u v huv
              have hu := hmax u
              have hv := hmax v
              by_contra hgt
              exact h55 u v huv (by omega) (by omega)
            exact no_five_five_deg_le_five_bound_s24 hpl h8 hmax hdeg9

/-- Sharp-for-induction upper bound for all `S_{2,4}`-free topologically planar graphs on
`n ≥ 1` vertices: `e(G) ≤ 17/7 n - 2`. -/
theorem theorem_2_4_upper_all {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcard : 1 ≤ Fintype.card V) (hpl : G.IsTopologicallyPlanar)
    (hfree : (doubleStar 2 4).Free G) :
    (G.edgeFinset.card : ℝ) ≤ 17 / 7 * (Fintype.card V : ℝ) - 2 :=
  bound_real_of_nat_s24 (upper_all_aux (Fintype.card V) hcard G rfl hpl hfree)

private lemma upper_induce_of_all {V : Type*} [Finite V] (G : SimpleGraph V)
    (hpl : G.IsTopologicallyPlanar) (hfree : (doubleStar 2 4).Free G)
    (S : Finset V) (hS1 : 1 ≤ S.card) :
    7 * (G.induce (S : Set V)).edgeSet.ncard + 14 ≤ 17 * S.card := by
  classical
  let _ := Fintype.ofFinite V
  have hScard := card_coe_set_finset_s24 S
  have hR := theorem_2_4_upper_all (G.induce (S : Set V))
    (by omega) (hpl.induce (S : Set V)) (free_induce hfree (S : Set V))
  rw [hScard, edgeFinset_card_eq_ncard_s24] at hR
  exact nat_of_bound_real_s24 hR

/-- **Lemma (`\ref{2-cut-2,4}`)**: if an `S_{2,4}`-free topologically planar graph `G` contains a
bridge or a 2-edge-cut, then `e(G) ≤ 17/7 n - 2`. -/
theorem lemma_two_cut_s24 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hpl : G.IsTopologicallyPlanar) (hfree : (doubleStar 2 4).Free G)
    (hcut : (∃ e : Sym2 V, G.IsBridge e) ∨
      ∃ A : Finset V, A.Nonempty ∧ (Aᶜ : Finset V).Nonempty ∧ cutEdgeCount G A Aᶜ ≤ 2) :
    (G.edgeFinset.card : ℝ) ≤ 17 / 7 * (Fintype.card V : ℝ) - 2 := by
  have hih := fun S hS1 (_ : S.card < Fintype.card V) ↦
    upper_induce_of_all G hpl hfree S hS1
  rcases hcut with ⟨e, hbr⟩ | ⟨A, hA, hAc, hle⟩
  · obtain ⟨A, hA, hAc, hle1⟩ := cut_of_isBridge_s24 G hbr
    exact bound_real_of_nat_s24 (two_cut_step G hih A hA hAc (by omega))
  · exact bound_real_of_nat_s24 (two_cut_step G hih A hA hAc hle)

/-- **Claim (`\ref{deg7_S_2,4}`)**: if an `S_{2,4}`-free topologically planar graph `G` contains a
vertex of degree at least `7`, then `e(G) ≤ 17/7 n - 2`. -/
theorem claim_deg7_s24 {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hpl : G.IsTopologicallyPlanar) (hfree : (doubleStar 2 4).Free G)
    (hdeg : ∃ v : V, 7 ≤ G.degree v) :
    (G.edgeFinset.card : ℝ) ≤ 17 / 7 * (Fintype.card V : ℝ) - 2 := by
  obtain ⟨v, hv⟩ := hdeg
  exact bound_real_of_nat_s24
    (deg7_step G hfree (fun S hS1 _ ↦ upper_induce_of_all G hpl hfree S hS1) v hv)

/-- **Claim (`\ref{deg6_S_2,4}`)**: if an `S_{2,4}`-free topologically planar graph `G` contains a
vertex of degree `6`, then `e(G) ≤ 17/7 n - 2`. -/
theorem claim_deg6_s24 {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hpl : G.IsTopologicallyPlanar) (hfree : (doubleStar 2 4).Free G)
    (hdeg : ∃ v : V, G.degree v = 6) :
    (G.edgeFinset.card : ℝ) ≤ 17 / 7 * (Fintype.card V : ℝ) - 2 := by
  obtain ⟨v, hv⟩ := hdeg
  exact bound_real_of_nat_s24
    (deg6_step G hpl hfree (fun S hS1 _ ↦ upper_induce_of_all G hpl hfree S hS1) v hv)

/-- **Claim (5-5 edge, Section 4)**: if an `S_{2,4}`-free topologically planar graph `G` contains a
$5$-$5$ edge, then `e(G) ≤ 17/7 n - 2`. -/
theorem claim_5_5_s24 {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hpl : G.IsTopologicallyPlanar) (hfree : (doubleStar 2 4).Free G)
    (hedge : ∃ x y : V, G.Adj x y ∧ G.degree x = 5 ∧ G.degree y = 5) :
    (G.edgeFinset.card : ℝ) ≤ 17 / 7 * (Fintype.card V : ℝ) - 2 := by
  obtain ⟨x, y, hxy, hx, hy⟩ := hedge
  exact bound_real_of_nat_s24
    (edge_5_5_step G hpl hfree (fun S hS1 _ ↦ upper_induce_of_all G hpl hfree S hS1) hxy hx hy)

/-- **Theorem (`\ref{doublestarsmain}`(iii))**: for all `n ≥ 12`,
`ex_P(n, S_{2,4}) ≤ 17/7 n - 2`. -/
theorem theorem_doublestarsmain_iii {n : ℕ} (hn : 12 ≤ n) :
    (planarExtremalNumber n (doubleStar 2 4) : ℝ) ≤ 17 / 7 * (n : ℝ) - 2 := by
  refine planarExtremalNumber_doubleStar_le_real fun G _ hpl hfree ↦ ?_
  simpa only [Fintype.card_fin] using
    theorem_2_4_upper_all G (by simpa only [Fintype.card_fin] using by omega) hpl hfree

end MainTheorems

end Papers.arxiv_2110_10515
