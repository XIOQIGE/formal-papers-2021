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

public import Papers.arxiv_2110_10515.Conclusions
public import Papers.arxiv_2110_10515.ErrataN11L0
public import Papers.arxiv_2110_10515.S33

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Witness Proofs for Compiled Statement Discrepancies (`arXiv:2110.10515`)

Formalizes the two compiling witness disproofs for `README.md#formalization-notes` on
canonical `SimpleGraph`, `SimpleGraph.doubleStar`, `SimpleGraph.IsTopologicallyPlanar`, and
`SimpleGraph.planarExtremalNumber` carriers under standard Lean axioms:

1. For `n = 11`, every `(doubleStar 3 3)`-free topologically planar simple graph has at most `22`
   edges (`card_edgeFinset_le_22_of_card_11`), whence `planarExtremalNumber 11 (doubleStar 3 3)
   ≤ 22` (`planarExtremalNumber_11_doubleStar_3_3_le_22`) and hence `< 5 / 2 * 11 - 5 = 22.5`
   (`doublestarsmain_v_erratum_n11`), refuting the unfloored lower bound `5 / 2 * n - 5` for odd
   `n = 11` in `Theorem \ref{doublestarsmain}(v)` (`main.tex:164`) and showing why the floor
   `⌊5 / 2 * n⌋ - 5` in `theorem_doublestarsmain_v_repaired` is required. Combined with
   `s33LowerGraph 9`, this also establishes `planarExtremalNumber 11 (doubleStar 3 3) = 22`.
2. For `n = 9`, `gnGraph 3` on `Fin 3 × Fin 3` is a `9`-vertex, topologically planar,
   `(doubleStar 3 5)`-free simple graph with exactly `21` edges (`claim_cm1_erratum_n9`),
   refuting the `8 / 3 * n` edge count stated in `Claim \ref{cm1}` (`main.tex:2421–2422`, where
   `8 / 3 * 9 = 24`).

## Main declarations

* `Papers.«arxiv-2110.10515».card_edgeFinset_le_22_of_card_11`: every `11`-vertex
  `(doubleStar 3 3)`-free topologically planar graph has at most `22` edges.
* `Papers.«arxiv-2110.10515».planarExtremalNumber_11_doubleStar_3_3_le_22`:
  `planarExtremalNumber 11 (doubleStar 3 3) ≤ 22`.
* `Papers.«arxiv-2110.10515».planarExtremalNumber_11_doubleStar_3_3_eq_22`:
  `planarExtremalNumber 11 (doubleStar 3 3) = 22`.
* `Papers.«arxiv-2110.10515».doublestarsmain_v_erratum_n11`:
  `(planarExtremalNumber 11 (doubleStar 3 3) : ℝ) < 5 / 2 * (11 : ℝ) - 5`.
* `Papers.«arxiv-2110.10515».claim_cm1_erratum_n9`: `gnGraph 3` witnesses
  `(gnGraph 3).edgeFinset.card = 21` and `((gnGraph 3).edgeFinset.card : ℝ) < 8 / 3 * (9 : ℝ)`.

## Source correspondence

Corresponds to `main.tex` line 164 (`Theorem \ref{doublestarsmain}`
(v)) and lines 2421–2422 (`Claim \ref{cm1}`).

## Formalization notes

Documents and formalizes the counterexample witnesses for the two statement discrepancies listed in
`README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2110_10515

open SimpleGraph Finset

section N11L1

private lemma card_coe_set_ew' {V : Type*} (S : Finset V) :
    Fintype.card ↥(S : Set V) = S.card := by
  rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, Set.ncard_coe_finset]

private lemma card_inter_singleton_adj {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w u : V) :
    (G.neighborFinset w ∩ {u}).card = if G.Adj u w then 1 else 0 := by
  split_ifs with hadj
  · rw [Finset.inter_eq_right.mpr
      (Finset.singleton_subset_iff.mpr ((G.mem_neighborFinset w u).mpr hadj.symm)),
      Finset.card_singleton]
  · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro x hx
    rcases Finset.mem_inter.mp hx with ⟨hwx, hxu⟩
    rw [Finset.mem_singleton.mp hxu] at hwx
    exact hadj ((G.mem_neighborFinset w u).mp hwx).symm

private lemma s5_eq4_l1_absurd {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hpl : G.IsTopologicallyPlanar)
    (hfree : (doubleStar 3 3).Free G) {v u : V} (hdv : G.degree v = 5)
    (huN : u ∈ G.neighborFinset v) (hdu : G.degree u ≤ 3)
    (hA5 : ∀ w ∈ (G.neighborFinset v).erase u, G.degree w = 5) :
    False := by
  let N := G.neighborFinset v
  let H := insert v N
  let A := N.erase u
  have hN5 : N.card = 5 := by rw [G.card_neighborFinset_eq_degree, hdv]
  have hA4 : A.card = 4 := by rw [Finset.card_erase_of_mem huN, hN5]
  have hAN : A ⊆ N := Finset.erase_subset u N
  have hout1 : ∀ w ∈ A, outerEdgeCount G H w ≤ 1 := fun w hw ↦
    (neighbor_outer_le_one_ew hfree hdv (hAN hw) (by rw [hA5 w hw]; omega)).2.2
  have heA_le5 : (G.induce (A : Set V)).edgeFinset.card ≤ 5 := by
    by_contra hlt
    have h6 : (G.induce (A : Set V)).edgeFinset.card = 6 := by
      have hle := edges_induce_le_choose_two_ew G A
      rw [hA4] at hle
      have hc42 : Nat.choose 4 2 = 6 := by decide
      omega
    have htop : (G.induce (A : Set V)).edgeFinset = (⊤ : SimpleGraph ↥(A : Set V)).edgeFinset :=
      Finset.eq_of_subset_of_card_le (SimpleGraph.edgeFinset_mono le_top) (by
        rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two, card_coe_set_ew', hA4, h6]
        decide)
    have hcf := (hpl.isOuterplanar_induce_neighborSet v).cliqueFree_four
    let S : Finset ↥(G.neighborSet v) := A.attach.map
      ⟨fun x ↦ ⟨x.1, (G.mem_neighborFinset v x.1).mp (hAN x.2)⟩,
        fun ⟨_, _⟩ ⟨_, _⟩ h ↦ Subtype.ext (Subtype.mk.inj h)⟩
    have hScard : S.card = 4 := by rw [Finset.card_map, Finset.card_attach, hA4]
    refine hcf S ⟨fun x hx y hy hxy ↦ ?_, hScard⟩
    rcases Finset.mem_map.mp hx with ⟨⟨a, ha⟩, _, rfl⟩
    rcases Finset.mem_map.mp hy with ⟨⟨b, hb⟩, _, rfl⟩
    have hab : a ≠ b := fun h ↦ hxy (Subtype.ext h)
    have hmem : s((⟨a, ha⟩ : ↥(A : Set V)), ⟨b, hb⟩) ∈
        (⊤ : SimpleGraph ↥(A : Set V)).edgeFinset := by
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
      exact fun h ↦ hab (congrArg Subtype.val h)
    rw [← htop, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
      SimpleGraph.induce_adj] at hmem
    exact hmem
  have hsum_A : ∑ w ∈ A, G.degree w = 20 := by
    calc ∑ w ∈ A, G.degree w = ∑ _w ∈ A, 5 := Finset.sum_congr rfl fun w hw ↦ hA5 w hw
      _ = 20 := by simp [hA4]
  have he_u_le2 : (G.neighborFinset u ∩ A).card ≤ 2 := by
    have hv_not : v ∉ G.neighborFinset u ∩ A := fun h ↦
      G.notMem_neighborFinset_self v (hAN (Finset.mem_inter.mp h).2)
    have hsub : insert v (G.neighborFinset u ∩ A) ⊆ G.neighborFinset u :=
      Finset.insert_subset_iff.mpr
        ⟨(G.mem_neighborFinset u v).mpr ((G.mem_neighborFinset v u).mp huN).symm,
          Finset.inter_subset_left⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hv_not, G.card_neighborFinset_eq_degree] at hle
    omega
  have hO_A_le4 : ∑ w ∈ A, outerEdgeCount G H w ≤ 4 := by
    calc _ ≤ ∑ _w ∈ A, 1 := Finset.sum_le_sum hout1
      _ = 4 := by simp [hA4]
  have hsum_deg_split :
      2 * (G.induce (A : Set V)).edgeFinset.card + (G.neighborFinset u ∩ A).card +
        ∑ w ∈ A, outerEdgeCount G H w + 4 = 20 := by
    have hs_in := sum_indeg_eq_two_mul_edges_ew G A
    have hcut_uA : (G.neighborFinset u ∩ A).card = ∑ w ∈ A, if G.Adj u w then 1 else 0 := by
      rw [← Finset.card_filter]
      congr 1; ext w
      simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_filter, and_comm]
    have hsplit_w : ∀ w ∈ A, G.degree w =
        1 + (G.neighborFinset w ∩ A).card + (if G.Adj u w then 1 else 0) +
          outerEdgeCount G H w := fun w hw ↦ by
      have hwN := hAN hw
      have hvw := (G.mem_neighborFinset v w).mp hwN
      have hw_part : G.neighborFinset w =
          insert v ((G.neighborFinset w ∩ A) ∪ (G.neighborFinset w ∩ {u}) ∪
            (G.neighborFinset w \ H)) := by
        ext z
        simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_inter, Finset.mem_singleton,
          Finset.mem_sdiff, H, A, Finset.mem_erase]
        constructor
        · intro hzw
          by_cases hzv : z = v
          · exact Or.inl hzv
          · by_cases hzu : z = u
            · exact Or.inr (Or.inl (Or.inr ⟨hzw, hzu⟩))
            · by_cases hzN : z ∈ N
              · exact Or.inr (Or.inl (Or.inl ⟨hzw, hzu, hzN⟩))
              · exact Or.inr (Or.inr ⟨hzw, fun h ↦ by
                  rcases h with rfl | hzN'
                  · exact hzv rfl
                  · exact hzN hzN'⟩)
        · rintro (hzv | ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩))
          · rw [hzv]; exact (G.mem_neighborFinset w v).mpr hvw.symm
          · exact h
          · exact h
          · exact h
      have hdj1 : Disjoint (G.neighborFinset w ∩ A) (G.neighborFinset w ∩ {u}) :=
        Finset.disjoint_left.mpr fun z h1 h2 ↦
          (Finset.mem_erase.mp (Finset.mem_inter.mp h1).2).1
            (Finset.mem_singleton.mp (Finset.mem_inter.mp h2).2)
      have hdj2 : Disjoint ((G.neighborFinset w ∩ A) ∪ (G.neighborFinset w ∩ {u}))
          (G.neighborFinset w \ H) :=
        Finset.disjoint_left.mpr fun z h1 h2 ↦ by
          apply (Finset.mem_sdiff.mp h2).2
          rcases Finset.mem_union.mp h1 with hA | hu'
          · exact Finset.mem_insert_of_mem (hAN (Finset.mem_inter.mp hA).2)
          · rw [Finset.mem_singleton.mp (Finset.mem_inter.mp hu').2]
            exact Finset.mem_insert_of_mem huN
      have hv_not : v ∉ (G.neighborFinset w ∩ A) ∪ (G.neighborFinset w ∩ {u}) ∪
          (G.neighborFinset w \ H) := fun h ↦ by
        rcases Finset.mem_union.mp h with h1 | h2
        · rcases Finset.mem_union.mp h1 with hA | hu'
          · exact G.notMem_neighborFinset_self v (hAN (Finset.mem_inter.mp hA).2)
          · exact G.notMem_neighborFinset_self v
              ((Finset.mem_singleton.mp (Finset.mem_inter.mp hu').2) ▸ huN)
        · exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_insert_self v N)
      have hu_card := card_inter_singleton_adj G w u
      have hcw := congrArg Finset.card hw_part
      rw [G.card_neighborFinset_eq_degree, Finset.card_insert_of_notMem hv_not,
        Finset.card_union_of_disjoint hdj2, Finset.card_union_of_disjoint hdj1,
        hu_card, ← outerEdgeCount_def] at hcw
      omega
    have hsum_all := Finset.sum_congr rfl hsplit_w
    simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, hA4,
      hs_in, ← hcut_uA] at hsum_all
    omega
  have heA5 : (G.induce (A : Set V)).edgeFinset.card = 5 := by omega
  have hnot_complete : ∃ w₃ ∈ A, ∃ w₄ ∈ A, w₃ ≠ w₄ ∧ ¬ G.Adj w₃ w₄ := by
    by_contra hnone; push Not at hnone
    have hsub_top : (⊤ : SimpleGraph ↥(A : Set V)).edgeFinset ⊆
        (G.induce (A : Set V)).edgeFinset := fun e he ↦ by
      induction e using Sym2.ind with | _ a b =>
      simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.top_adj,
        SimpleGraph.induce_adj] at he ⊢
      exact hnone a.1 a.2 b.1 b.2 (fun h ↦ he (Subtype.ext h))
    have hle := Finset.card_le_card hsub_top
    rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two, card_coe_set_ew', hA4] at hle
    have hc42 : Nat.choose 4 2 = 6 := by decide
    omega
  obtain ⟨w₃, hw3A, w₄, hw4A, hw34, hw3_not_4⟩ := hnot_complete
  have hw34_sub : ({w₃, w₄} : Finset V) ⊆ A :=
    Finset.insert_subset hw3A (Finset.singleton_subset_iff.mpr hw4A)
  have hdiff2 : (A \ {w₃, w₄}).card = 2 := by
    rw [Finset.card_sdiff_of_subset hw34_sub, hA4, Finset.card_pair hw34]
  obtain ⟨w₁, w₂, hw12, hdiff_eq⟩ := Finset.card_eq_two.mp hdiff2
  have hw1_mem : w₁ ∈ A \ {w₃, w₄} := hdiff_eq ▸ Finset.mem_insert_self w₁ {w₂}
  have hw2_mem : w₂ ∈ A \ {w₃, w₄} :=
    hdiff_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self w₂)
  have hw1A : w₁ ∈ A := (Finset.mem_sdiff.mp hw1_mem).1
  have hw2A : w₂ ∈ A := (Finset.mem_sdiff.mp hw2_mem).1
  have hw13 : w₁ ≠ w₃ := fun h ↦ (Finset.mem_sdiff.mp hw1_mem).2 (by simp [h])
  have hw14 : w₁ ≠ w₄ := fun h ↦ (Finset.mem_sdiff.mp hw1_mem).2 (by simp [h])
  have hw23 : w₂ ≠ w₃ := fun h ↦ (Finset.mem_sdiff.mp hw2_mem).2 (by simp [h])
  have hw24 : w₂ ≠ w₄ := fun h ↦ (Finset.mem_sdiff.mp hw2_mem).2 (by simp [h])
  have hadj_other : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → s(x, y) ≠ s(w₃, w₄) → G.Adj x y := by
    intro x hx y hy hxy hne_pair
    let e₀ : Sym2 ↥(A : Set V) := s(⟨w₃, hw3A⟩, ⟨w₄, hw4A⟩)
    have he0_not : e₀ ∉ (G.induce (A : Set V)).edgeFinset := fun h ↦ by
      simp only [e₀, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
        SimpleGraph.induce_adj] at h
      exact hw3_not_4 h
    have hsub : insert e₀ (G.induce (A : Set V)).edgeFinset ⊆
        (⊤ : SimpleGraph ↥(A : Set V)).edgeFinset := by
      refine Finset.insert_subset_iff.mpr ⟨?_, SimpleGraph.edgeFinset_mono le_top⟩
      simp only [e₀, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.top_adj]
      exact fun h ↦ hw34 (congrArg Subtype.val h)
    have heq : insert e₀ (G.induce (A : Set V)).edgeFinset =
        (⊤ : SimpleGraph ↥(A : Set V)).edgeFinset :=
      Finset.eq_of_subset_of_card_le hsub (by
        rw [Finset.card_insert_of_notMem he0_not,
          SimpleGraph.card_edgeFinset_top_eq_card_choose_two, card_coe_set_ew', hA4, heA5]
        decide)
    have hmem_top : s((⟨x, hx⟩ : ↥(A : Set V)), ⟨y, hy⟩) ∈
        (⊤ : SimpleGraph ↥(A : Set V)).edgeFinset := by
      simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.top_adj]
      exact fun h ↦ hxy (congrArg Subtype.val h)
    rw [← heq, Finset.mem_insert] at hmem_top
    rcases hmem_top with h_eq | h_in
    · exfalso
      apply hne_pair
      have hmap := congrArg (Sym2.map Subtype.val) h_eq
      simpa [e₀] using hmap
    · simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
        SimpleGraph.induce_adj] at h_in
      exact h_in
  have hpair_ne : ∀ a b : V, a ∉ ({w₃, w₄} : Finset V) → s(a, b) ≠ s(w₃, w₄) := fun a b ha h ↦ by
    have ha_in : a ∈ s(w₃, w₄) := h ▸ Sym2.mem_mk_left a b
    rw [Sym2.mem_iff] at ha_in
    rcases ha_in with rfl | rfl <;> exact ha (by simp)
  have huw3 : G.Adj u w₃ := by
    have hsub : G.neighborFinset w₃ ∩ A ⊆ {w₁, w₂} := fun z hz ↦ by
      rcases Finset.mem_inter.mp hz with ⟨hwz, hzA⟩
      have hz3 : z ≠ w₃ := fun h ↦ G.notMem_neighborFinset_self w₃ (h ▸ hwz)
      have hz4 : z ≠ w₄ := fun h ↦ hw3_not_4 ((G.mem_neighborFinset w₃ w₄).mp (h ▸ hwz))
      exact hdiff_eq ▸ Finset.mem_sdiff.mpr ⟨hzA, by simp [hz3, hz4]⟩
    have hle2 := (Finset.card_le_card hsub).trans (Finset.card_pair hw12).le
    have hv_not : v ∉ (G.neighborFinset w₃ ∩ A) ∪ (G.neighborFinset w₃ \ H) := fun h ↦ by
      rcases Finset.mem_union.mp h with h1 | h2
      · exact G.notMem_neighborFinset_self v (hAN (Finset.mem_inter.mp h1).2)
      · exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_insert_self v N)
    have hdj : Disjoint (G.neighborFinset w₃ ∩ A) (G.neighborFinset w₃ \ H) :=
      Finset.disjoint_left.mpr fun x h1 h2 ↦
        (Finset.mem_sdiff.mp h2).2 (Finset.mem_insert_of_mem (hAN (Finset.mem_inter.mp h1).2))
    by_contra hnot
    have hsub_w3 : G.neighborFinset w₃ ⊆
        insert v ((G.neighborFinset w₃ ∩ A) ∪ (G.neighborFinset w₃ \ H)) := fun z hz ↦ by
      by_cases hzv : z = v
      · rw [hzv]; exact Finset.mem_insert_self v _
      · by_cases hzu : z = u
        · exact (hnot ((G.mem_neighborFinset w₃ u).mp (hzu ▸ hz)).symm).elim
        · by_cases hzN : z ∈ N
          · exact Finset.mem_insert_of_mem
              (Finset.mem_union_left _
                (Finset.mem_inter.mpr ⟨hz, Finset.mem_erase.mpr ⟨hzu, hzN⟩⟩))
          · exact Finset.mem_insert_of_mem
              (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hz, by simp [H, hzv, hzN]⟩))
    have hle := Finset.card_le_card hsub_w3
    rw [G.card_neighborFinset_eq_degree, hA5 w₃ hw3A, Finset.card_insert_of_notMem hv_not,
      Finset.card_union_of_disjoint hdj, ← outerEdgeCount_def] at hle
    have := hout1 w₃ hw3A
    omega
  have huw4 : G.Adj u w₄ := by
    have hsub : G.neighborFinset w₄ ∩ A ⊆ {w₁, w₂} := fun z hz ↦ by
      rcases Finset.mem_inter.mp hz with ⟨hwz, hzA⟩
      have hz4 : z ≠ w₄ := fun h ↦ G.notMem_neighborFinset_self w₄ (h ▸ hwz)
      have hz3 : z ≠ w₃ := fun h ↦ hw3_not_4 ((G.mem_neighborFinset w₄ w₃).mp (h ▸ hwz)).symm
      exact hdiff_eq ▸ Finset.mem_sdiff.mpr ⟨hzA, by simp [hz3, hz4]⟩
    have hle2 := (Finset.card_le_card hsub).trans (Finset.card_pair hw12).le
    have hv_not : v ∉ (G.neighborFinset w₄ ∩ A) ∪ (G.neighborFinset w₄ \ H) := fun h ↦ by
      rcases Finset.mem_union.mp h with h1 | h2
      · exact G.notMem_neighborFinset_self v (hAN (Finset.mem_inter.mp h1).2)
      · exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_insert_self v N)
    have hdj : Disjoint (G.neighborFinset w₄ ∩ A) (G.neighborFinset w₄ \ H) :=
      Finset.disjoint_left.mpr fun x h1 h2 ↦
        (Finset.mem_sdiff.mp h2).2 (Finset.mem_insert_of_mem (hAN (Finset.mem_inter.mp h1).2))
    by_contra hnot
    have hsub_w4 : G.neighborFinset w₄ ⊆
        insert v ((G.neighborFinset w₄ ∩ A) ∪ (G.neighborFinset w₄ \ H)) := fun z hz ↦ by
      by_cases hzv : z = v
      · rw [hzv]; exact Finset.mem_insert_self v _
      · by_cases hzu : z = u
        · exact (hnot ((G.mem_neighborFinset w₄ u).mp (hzu ▸ hz)).symm).elim
        · by_cases hzN : z ∈ N
          · exact Finset.mem_insert_of_mem
              (Finset.mem_union_left _
                (Finset.mem_inter.mpr ⟨hz, Finset.mem_erase.mpr ⟨hzu, hzN⟩⟩))
          · exact Finset.mem_insert_of_mem
              (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hz, by simp [H, hzv, hzN]⟩))
    have hle := Finset.card_le_card hsub_w4
    rw [G.card_neighborFinset_eq_degree, hA5 w₄ hw4A, Finset.card_insert_of_notMem hv_not,
      Finset.card_union_of_disjoint hdj, ← outerEdgeCount_def] at hle
    have := hout1 w₄ hw4A
    omega
  exact k5_minor_one_pair hpl
    ⟨(G.mem_neighborFinset v w₁).mp (hAN hw1A) |>.ne,
     (G.mem_neighborFinset v w₂).mp (hAN hw2A) |>.ne,
     (G.mem_neighborFinset v w₃).mp (hAN hw3A) |>.ne,
     (G.mem_neighborFinset v w₄).mp (hAN hw4A) |>.ne,
     (G.mem_neighborFinset v u).mp huN |>.ne⟩
    ⟨hw12, hw13, hw14, (Finset.mem_erase.mp hw1A).1⟩
    ⟨hw23, hw24, (Finset.mem_erase.mp hw2A).1⟩
    ⟨hw34, (Finset.mem_erase.mp hw3A).1⟩
    (Finset.mem_erase.mp hw4A).1
    ⟨(G.mem_neighborFinset v w₁).mp (hAN hw1A),
     (G.mem_neighborFinset v w₂).mp (hAN hw2A),
     (G.mem_neighborFinset v w₃).mp (hAN hw3A),
     (G.mem_neighborFinset v w₄).mp (hAN hw4A),
     (G.mem_neighborFinset v u).mp huN⟩
    ⟨hadj_other w₁ hw1A w₂ hw2A hw12 (hpair_ne w₁ w₂ (Finset.mem_sdiff.mp hw1_mem).2),
     hadj_other w₁ hw1A w₃ hw3A hw13 (hpair_ne w₁ w₃ (Finset.mem_sdiff.mp hw1_mem).2),
     hadj_other w₁ hw1A w₄ hw4A hw14 (hpair_ne w₁ w₄ (Finset.mem_sdiff.mp hw1_mem).2)⟩
    ⟨hadj_other w₂ hw2A w₃ hw3A hw23 (hpair_ne w₂ w₃ (Finset.mem_sdiff.mp hw2_mem).2),
     hadj_other w₂ hw2A w₄ hw4A hw24 (hpair_ne w₂ w₄ (Finset.mem_sdiff.mp hw2_mem).2)⟩
    ⟨huw3, huw4⟩

private lemma n11_l1_he8 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hfree : (doubleStar 3 3).Free G) (hmax5 : ∀ x : V, G.degree x ≤ 5)
    {v u : V} (hdv : G.degree v = 5)
    (hv_not_N : v ∉ G.neighborFinset v)
    {A : Finset V} (hAeq : A = (G.neighborFinset v).erase u) (hA4_card : A.card = 4)
    (hAN : A ⊆ G.neighborFinset v) (hA4 : ∀ w ∈ A, 4 ≤ G.degree w)
    {S₅ : Finset V} (hS5_sub : S₅ ⊆ A)
    (hS5_deg : ∀ a ∈ S₅, G.degree a = 5)
    (hOA_eq_R : ∑ w ∈ A, outerEdgeCount G (insert v (G.neighborFinset v)) w =
      ∑ z ∈ (insert v (G.neighborFinset v))ᶜ, (G.neighborFinset z ∩ A).card)
    (hdisj_ge3 : ∀ z ∈ (insert v (G.neighborFinset v))ᶜ,
      3 ≤ (G.neighborFinset z ∩ (insert v (G.neighborFinset v))ᶜ).card →
        (G.neighborFinset z ∩ A).card = 0)
    (hR5 : ((insert v (G.neighborFinset v))ᶜ : Finset V).card = 5)
    (he8 : (G.induce (((insert v (G.neighborFinset v))ᶜ : Finset V) : Set V)).edgeFinset.card = 8)
    {O_A e_u c_u e_A s5 : ℕ}
    (hOA_def : O_A = ∑ w ∈ A, outerEdgeCount G (insert v (G.neighborFinset v)) w)
    (heu_def : e_u = (G.neighborFinset u ∩ A).card)
    (hs5_def : s5 = S₅.card)
    (heu_cu : e_u + c_u ≤ 2) (heA_le5 : e_A ≤ 5) (hs5_le3 : s5 ≤ 3)
    (hdeg_arith : 2 * e_A + e_u + O_A = 12 + s5)
    (h23_arith : 23 ≤ 8 + (5 + e_u + e_A) + (c_u + O_A)) :
    False := by
  let N := G.neighborFinset v
  let H := insert v N
  let R := (Hᶜ : Finset V)
  let S₄ := A \ S₅
  obtain ⟨hT1, hT_deg2⟩ := five_set_e8_T_le_one G hR5 he8
  let T := R.filter fun z ↦ (G.neighborFinset z ∩ R).card ≤ 2
  have hT_sub : T ⊆ R := Finset.filter_subset _ _
  have hOA_T : O_A = ∑ z ∈ T, (G.neighborFinset z ∩ A).card := by
    rw [hOA_def, hOA_eq_R, ← Finset.sum_sdiff hT_sub (f := fun z ↦ (G.neighborFinset z ∩ A).card)]
    have hzero : ∑ z ∈ R \ T, (G.neighborFinset z ∩ A).card = 0 :=
      Finset.sum_eq_zero fun z hz ↦ hdisj_ge3 z (Finset.sdiff_subset hz) (by
        have hnot := (Finset.mem_sdiff.mp hz).2
        simp only [T, Finset.mem_filter, Finset.sdiff_subset hz, true_and, not_le] at hnot
        exact hnot)
    omega
  have hT_pos : T.card = 1 := by
    by_contra hne
    have h0 : T.card = 0 := by change T.card ≤ 1 at hT1; omega
    rw [Finset.card_eq_zero.mp h0, Finset.sum_empty] at hOA_T
    omega
  obtain ⟨z₀, hz₀_eq⟩ := Finset.card_eq_one.mp hT_pos
  have hz₀T : z₀ ∈ T := hz₀_eq ▸ Finset.mem_singleton_self z₀
  have hz₀R : z₀ ∈ R := hT_sub hz₀T
  have hz₀_R2 : (G.neighborFinset z₀ ∩ R).card = 2 := hT_deg2 z₀ hz₀T
  have hOA_z0 : O_A = (G.neighborFinset z₀ ∩ A).card := by rw [hOA_T, hz₀_eq, Finset.sum_singleton]
  have hdeg_z0 := complement_deg_split_ew G hAN (Finset.mem_compl.mp hz₀R)
  change G.degree z₀ = (G.neighborFinset z₀ ∩ (insert v (G.neighborFinset v))ᶜ).card +
    (G.neighborFinset z₀ ∩ A).card + (G.neighborFinset z₀ ∩ (N \ A)).card at hdeg_z0
  dsimp only [R, H, N] at hz₀_R2
  have hz0_le5 := hmax5 z₀
  have hOA_le3 : O_A ≤ 3 := by omega
  have hS4_card : S₄.card = 4 - s5 := by
    rw [Finset.card_sdiff_of_subset hS5_sub, hA4_card, hs5_def]
  rcases (by omega : O_A ≤ 1 ∨ O_A = 2 ∨ O_A = 3) with h01 | h2 | h3
  · omega
  · have hsub_S4 : G.neighborFinset z₀ ∩ A ⊆ S₄ := fun w hw ↦
      Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hw).2, fun h5 ↦ by
        have h4 := complement_indeg_two_card_ge2_subset hfree hdv hAN hA4 hz₀R hz₀_R2
          (by omega) w hw
        have := hS5_deg w h5; omega⟩
    have hle := Finset.card_le_card hsub_S4
    change (G.neighborFinset z₀ ∩ A).card ≤ S₄.card at hle
    omega
  · have hsub_S4 : G.neighborFinset z₀ ∩ A ⊆ S₄ := fun w hw ↦
      Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hw).2, fun h5 ↦ by
        have h4 := complement_indeg_two_card_ge2_subset hfree hdv hAN hA4 hz₀R hz₀_R2
          (by omega) w hw
        have := hS5_deg w h5; omega⟩
    have hle := Finset.card_le_card hsub_S4
    change (G.neighborFinset z₀ ∩ A).card ≤ S₄.card at hle
    have hS5_1 : s5 = 1 ∧ e_u = 0 ∧ S₄.card = 3 := by omega
    have hS5_card1 : S₅.card = 1 := by rw [← hs5_def, hS5_1.1]
    obtain ⟨a, haS5⟩ := Finset.card_eq_one.mp hS5_card1
    have ha_mem_S5 : a ∈ S₅ := haS5 ▸ Finset.mem_singleton_self a
    have haA : a ∈ A := hS5_sub ha_mem_S5
    have hda : G.degree a = 5 := hS5_deg a ha_mem_S5
    have ha_out0 : outerEdgeCount G H a = 0 := by
      have ha_not_S4 : a ∉ S₄ := fun h ↦ (Finset.mem_sdiff.mp h).2 ha_mem_S5
      have hS4_eq : G.neighborFinset z₀ ∩ A = S₄ :=
        Finset.eq_of_subset_of_card_le hsub_S4 (by omega)
      by_contra hne0
      rw [outerEdgeCount_def, Finset.sdiff_eq_inter_compl] at hne0
      obtain ⟨z, hz⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hne0)
      rcases Finset.mem_inter.mp hz with ⟨haz, hzR⟩
      have hza : a ∈ G.neighborFinset z ∩ A := Finset.mem_inter.mpr
        ⟨(G.mem_neighborFinset z a).mpr ((G.mem_neighborFinset a z).mp haz).symm, haA⟩
      by_cases hzz0 : z = z₀
      · rw [hzz0, hS4_eq] at hza
        exact ha_not_S4 hza
      · have hz_not_T : z ∉ T := fun h ↦ hzz0 (Finset.mem_singleton.mp (hz₀_eq ▸ h))
        have hzR' : z ∈ R := hzR
        have hge3 : 3 ≤ (G.neighborFinset z ∩ R).card := by
          simp only [T, Finset.mem_filter, hzR', true_and, not_le] at hz_not_T
          exact hz_not_T
        have h0 := hdisj_ge3 z hzR hge3
        have hpos := Finset.card_pos.mpr ⟨a, hza⟩
        omega
    have ha_not_u : ¬ G.Adj u a := fun hua ↦ by
      have hpos : 0 < e_u := by
        rw [heu_def]
        exact Finset.card_pos.mpr
          ⟨a, Finset.mem_inter.mpr ⟨(G.mem_neighborFinset u a).mpr hua, haA⟩⟩
      omega
    have hsub_a : G.neighborFinset a ⊆ insert v (A.erase a) := fun z hz ↦ by
      by_cases hzv : z = v
      · rw [hzv]; exact Finset.mem_insert_self v _
      · by_cases hzu : z = u
        · exact (ha_not_u ((G.mem_neighborFinset a u).mp (hzu ▸ hz)).symm).elim
        · by_cases hzN : z ∈ N
          · exact Finset.mem_insert_of_mem
              (Finset.mem_erase.mpr ⟨fun h ↦ G.notMem_neighborFinset_self a (h ▸ hz),
                hAeq ▸ Finset.mem_erase.mpr ⟨hzu, hzN⟩⟩)
          · have hmem : z ∈ G.neighborFinset a \ H :=
              Finset.mem_sdiff.mpr ⟨hz, by simp [H, hzv, hzN]⟩
            have h0 : G.neighborFinset a \ H = ∅ := by
              rw [← Finset.card_eq_zero, ← outerEdgeCount_def]; exact ha_out0
            rw [h0] at hmem
            exact (Finset.notMem_empty z hmem).elim
    have hv_not_Aa : v ∉ A.erase a := fun h ↦
      hv_not_N (hAN (Finset.erase_subset _ _ h))
    have hle_a := Finset.card_le_card hsub_a
    rw [G.card_neighborFinset_eq_degree, hda, Finset.card_insert_of_notMem hv_not_Aa,
      Finset.card_erase_of_mem haA, hA4_card] at hle_a
    omega

private lemma n11_l1_he7 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hpl : G.IsTopologicallyPlanar)
    (hfree : (doubleStar 3 3).Free G) (hmax5 : ∀ x : V, G.degree x ≤ 5)
    {v : V} (hdv : G.degree v = 5) (hv_not_N : v ∉ G.neighborFinset v)
    {A : Finset V} (hA4_card : A.card = 4) (hAN : A ⊆ G.neighborFinset v)
    (hA4 : ∀ w ∈ A, 4 ≤ G.degree w)
    (hout1 : ∀ w ∈ A, outerEdgeCount G (insert v (G.neighborFinset v)) w ≤ 1)
    {S₅ : Finset V} (hS5_eq : S₅ = A.filter fun w ↦ G.degree w = 5)
    (hOA_eq_R : ∑ w ∈ A, outerEdgeCount G (insert v (G.neighborFinset v)) w =
      ∑ z ∈ (insert v (G.neighborFinset v))ᶜ, (G.neighborFinset z ∩ A).card)
    (hdisj_ge3 : ∀ z ∈ (insert v (G.neighborFinset v))ᶜ,
      3 ≤ (G.neighborFinset z ∩ (insert v (G.neighborFinset v))ᶜ).card →
        (G.neighborFinset z ∩ A).card = 0)
    (hR5 : ((insert v (G.neighborFinset v))ᶜ : Finset V).card = 5)
    (he7 : (G.induce (((insert v (G.neighborFinset v))ᶜ : Finset V) : Set V)).edgeFinset.card = 7)
    {O_A e_u c_u e_A s5 : ℕ}
    (hOA_def : O_A = ∑ w ∈ A, outerEdgeCount G (insert v (G.neighborFinset v)) w)
    (heA_def : e_A = (G.induce (A : Set V)).edgeFinset.card)
    (hs5_def : s5 = S₅.card)
    (hOA_le4 : O_A ≤ 4) (heu_cu : e_u + c_u ≤ 2) (heA_le5 : e_A ≤ 5) (hs5_le3 : s5 ≤ 3)
    (hdeg_arith : 2 * e_A + e_u + O_A = 12 + s5)
    (h23_arith : 23 ≤ 7 + (5 + e_u + e_A) + (c_u + O_A)) :
    False := by
  let N := G.neighborFinset v
  let H := insert v N
  let R := (Hᶜ : Finset V)
  let S₄ := A \ S₅
  have hS5_sub : S₅ ⊆ A := by rw [hS5_eq]; exact Finset.filter_subset _ _
  have hS4_card : S₄.card = 4 - s5 := by rw [Finset.card_sdiff_of_subset hS5_sub, hA4_card, hs5_def]
  have hO_eq4 : O_A = 4 ∧ e_A = 5 ∧ 2 ≤ s5 := by omega
  obtain ⟨hT3, _, hT2_deg2, _⟩ := five_set_e7_structure G hR5 he7
  let T := R.filter fun z ↦ (G.neighborFinset z ∩ R).card ≤ 2
  have hT_sub : T ⊆ R := Finset.filter_subset _ _
  have hOA_T : O_A = ∑ z ∈ T, (G.neighborFinset z ∩ A).card := by
    rw [hOA_def, hOA_eq_R, ← Finset.sum_sdiff hT_sub (f := fun z ↦ (G.neighborFinset z ∩ A).card)]
    have hzero : ∑ z ∈ R \ T, (G.neighborFinset z ∩ A).card = 0 :=
      Finset.sum_eq_zero fun z hz ↦ hdisj_ge3 z (Finset.sdiff_subset hz) (by
        have hnot := (Finset.mem_sdiff.mp hz).2
        simp only [T, Finset.mem_filter, Finset.sdiff_subset hz, true_and, not_le] at hnot
        exact hnot)
    omega
  have hT_ne0 : T.card ≠ 0 := fun h0 ↦ by
    rw [Finset.card_eq_zero.mp h0, Finset.sum_empty] at hOA_T; omega
  change T.card ≤ 3 at hT3
  by_cases hT1 : T.card = 1
  · obtain ⟨z₀, hz₀_eq⟩ := Finset.card_eq_one.mp hT1
    have hz₀T : z₀ ∈ T := hz₀_eq ▸ Finset.mem_singleton_self z₀
    have hz₀R : z₀ ∈ R := hT_sub hz₀T
    have hOA_z0 : (G.neighborFinset z₀ ∩ A).card = 4 := by
      rw [hOA_T, hz₀_eq, Finset.sum_singleton] at hO_eq4; exact hO_eq4.1
    have hz0_eq_A : G.neighborFinset z₀ ∩ A = A :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [hA4_card, hOA_z0])
    have hsum_A_10 : ∑ a ∈ A, (G.neighborFinset a ∩ A).card = 10 := by
      rw [sum_indeg_eq_two_mul_edges_ew, ← heA_def]; omega
    have ha_ex : ∃ a ∈ A, 3 ≤ (G.neighborFinset a ∩ A).card := by
      by_contra hnone; push Not at hnone
      have hle8 : ∑ a ∈ A, (G.neighborFinset a ∩ A).card ≤ 8 := by
        calc _ ≤ ∑ _a ∈ A, 2 := Finset.sum_le_sum fun a ha ↦ by have := hnone a ha; omega
          _ = 8 := by simp [hA4_card]
      omega
    obtain ⟨a, haA, ha3⟩ := ha_ex
    have hvz0 : v ≠ z₀ := fun h ↦ (Finset.mem_compl.mp hz₀R) (h ▸ Finset.mem_insert_self v N)
    have hva : v ≠ a := fun h ↦ hv_not_N (h ▸ hAN haA)
    have hz0a : z₀ ≠ a := fun h ↦
      (Finset.mem_compl.mp hz₀R) (h ▸ Finset.mem_insert_of_mem (hAN haA))
    exact k33_three_common_absurd hpl hvz0 hva hz0a ha3 fun w hw ↦ by
      have hwA : w ∈ A := (Finset.mem_inter.mp hw).2
      exact ⟨(G.mem_neighborFinset v w).mp (hAN hwA),
        (G.mem_neighborFinset z₀ w).mp (Finset.mem_inter.mp (hz0_eq_A.symm ▸ hwA)).1,
        (G.mem_neighborFinset a w).mp (Finset.mem_inter.mp hw).1⟩
  · have hT_ge2 : 2 ≤ T.card := by omega
    by_cases hT3_pos : T.card = 3 ∧ ∀ z ∈ T, 1 ≤ (G.neighborFinset z ∩ A).card
    · exact e7_T3_all_pos_absurd hpl hAN hout1 rfl hR5 he7 rfl hT3_pos.1 hT3_pos.2
    · obtain ⟨z₁, hz1T, z₂, hz2T, hz12, hsum12⟩ :
          ∃ z₁ ∈ T, ∃ z₂ ∈ T, z₁ ≠ z₂ ∧
            (G.neighborFinset z₁ ∩ A).card + (G.neighborFinset z₂ ∩ A).card = 4 := by
        rcases (by omega : T.card = 2 ∨ T.card = 3) with h2 | h3
        · obtain ⟨z₁, z₂, h12, hTeq⟩ := Finset.card_eq_two.mp h2
          refine ⟨z₁, hTeq ▸ Finset.mem_insert_self z₁ {z₂},
            z₂, hTeq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self z₂), h12, ?_⟩
          rw [hOA_T, hTeq, Finset.sum_pair h12] at hO_eq4; exact hO_eq4.1
        · simp only [h3, true_and, not_forall, not_le] at hT3_pos
          obtain ⟨z₃, hz3T, hlt1⟩ := hT3_pos
          have hz3_0 : (G.neighborFinset z₃ ∩ A).card = 0 := by omega
          have hTer2 : (T.erase z₃).card = 2 := by rw [Finset.card_erase_of_mem hz3T, h3]
          obtain ⟨z₁, z₂, h12, hTer_eq⟩ := Finset.card_eq_two.mp hTer2
          have hz1_er : z₁ ∈ T.erase z₃ := hTer_eq ▸ Finset.mem_insert_self z₁ {z₂}
          have hz2_er : z₂ ∈ T.erase z₃ :=
            hTer_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self z₂)
          refine ⟨z₁, Finset.erase_subset _ _ hz1_er, z₂, Finset.erase_subset _ _ hz2_er, h12, ?_⟩
          rw [hOA_T, ← Finset.add_sum_erase T (fun z ↦ (G.neighborFinset z ∩ A).card) hz3T,
            hz3_0, zero_add, hTer_eq, Finset.sum_pair h12] at hO_eq4
          exact hO_eq4.1
      have hz1R : z₁ ∈ R := hT_sub hz1T
      have hz2R : z₂ ∈ R := hT_sub hz2T
      have hz1_R2 : (G.neighborFinset z₁ ∩ R).card = 2 := hT2_deg2 hT_ge2 z₁ hz1T
      have hz2_R2 : (G.neighborFinset z₂ ∩ R).card = 2 := hT2_deg2 hT_ge2 z₂ hz2T
      have hS4_filter : (A.filter fun w ↦ G.degree w = 4) = S₄ := by
        ext w
        simp only [S₄, hS5_eq, Finset.mem_sdiff, Finset.mem_filter]
        constructor
        · rintro ⟨hwA, hw4⟩; exact ⟨hwA, fun ⟨_, hw5⟩ ↦ by omega⟩
        · rintro ⟨hwA, hnot⟩
          have h4 := hA4 w hwA
          have h5 := hmax5 w
          exact ⟨hwA, by by_contra hne4; exact hnot ⟨hwA, by omega⟩⟩
      dsimp only [R, H, N] at hz1_R2 hz2_R2
      exact two_T_e7_four_disjoint_absurd hfree hmax5 hdv hAN hA4 hout1
        (by rw [hS4_filter]; omega) hz1R hz2R hz12 hz1_R2 hz2_R2 hsum12

private lemma n11_l1_absurd {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcard : Fintype.card V = 11) (hpl : G.IsTopologicallyPlanar)
    (hfree : (doubleStar 3 3).Free G) (h23 : 23 ≤ G.edgeFinset.card)
    (hmax5 : ∀ x : V, G.degree x ≤ 5)
    {v : V} (hdv : G.degree v = 5)
    (hl1 : (G.neighborFinset v ∩ Finset.univ.filter (fun u ↦ G.degree u ≤ 3)).card = 1) :
    False := by
  let L := Finset.univ.filter fun u : V ↦ G.degree u ≤ 3
  let N := G.neighborFinset v
  let H := insert v N
  let R := (Hᶜ : Finset V)
  have hN5 : N.card = 5 := by rw [G.card_neighborFinset_eq_degree, hdv]
  have hv_not_N : v ∉ N := G.notMem_neighborFinset_self v
  have hH6 : H.card = 6 := by rw [Finset.card_insert_of_notMem hv_not_N, hN5]
  have hR5 : R.card = 5 := by rw [Finset.card_compl, hcard, hH6]
  obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp hl1
  have hu_inter : u ∈ N ∩ L := hu_eq ▸ Finset.mem_singleton_self u
  have huN : u ∈ N := (Finset.mem_inter.mp hu_inter).1
  have huL : u ∈ L := (Finset.mem_inter.mp hu_inter).2
  have hdu : G.degree u ≤ 3 := (Finset.mem_filter.mp huL).2
  let A := N.erase u
  have hA4_card : A.card = 4 := by rw [Finset.card_erase_of_mem huN, hN5]
  have hAN : A ⊆ N := Finset.erase_subset u N
  have hA4 : ∀ w ∈ A, 4 ≤ G.degree w := fun w hw ↦ by
    by_contra h3
    have hw_inter : w ∈ N ∩ L :=
      Finset.mem_inter.mpr ⟨hAN hw, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩⟩
    rw [hu_eq, Finset.mem_singleton] at hw_inter
    exact (Finset.mem_erase.mp hw).1 hw_inter
  have hout1 : ∀ w ∈ A, outerEdgeCount G H w ≤ 1 := fun w hw ↦
    (neighbor_outer_le_one_ew hfree hdv (hAN hw) (hA4 w hw)).2.2
  let S₅ := A.filter fun w ↦ G.degree w = 5
  let S₄ := A \ S₅
  have hS5_sub : S₅ ⊆ A := Finset.filter_subset _ _
  have hs5_le3 : S₅.card ≤ 3 := by
    by_contra h4
    have h4' : S₅.card = 4 := by
      have hle4 := hA4_card ▸ Finset.card_le_card hS5_sub
      omega
    have hEq : S₅ = A := Finset.eq_of_subset_of_card_le hS5_sub (by omega)
    exact s5_eq4_l1_absurd hpl hfree hdv huN hdu fun w hw ↦ by
      have hw' : w ∈ A := hw
      rw [← hEq] at hw'
      exact (Finset.mem_filter.mp hw').2
  let O_A := ∑ w ∈ A, outerEdgeCount G H w
  let e_u := (G.neighborFinset u ∩ A).card
  let c_u := outerEdgeCount G H u
  let e_A := (G.induce (A : Set V)).edgeFinset.card
  have hO_A_le4 : O_A ≤ 4 := by
    calc O_A ≤ ∑ _w ∈ A, 1 := Finset.sum_le_sum hout1
      _ = 4 := by simp [hA4_card]
  have heu_cu : e_u + c_u ≤ 2 := by
    have hvu : G.Adj v u := (G.mem_neighborFinset v u).mp huN
    have hv_not : v ∉ (G.neighborFinset u ∩ A) ∪ (G.neighborFinset u \ H) := fun h ↦ by
      rcases Finset.mem_union.mp h with h1 | h2
      · exact hv_not_N (hAN (Finset.mem_inter.mp h1).2)
      · exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_insert_self v N)
    have hdj : Disjoint (G.neighborFinset u ∩ A) (G.neighborFinset u \ H) :=
      Finset.disjoint_left.mpr fun z h1 h2 ↦
        (Finset.mem_sdiff.mp h2).2 (Finset.mem_insert_of_mem (hAN (Finset.mem_inter.mp h1).2))
    have hsub : insert v ((G.neighborFinset u ∩ A) ∪ (G.neighborFinset u \ H)) ⊆
        G.neighborFinset u := fun z hz ↦ by
      rcases Finset.mem_insert.mp hz with hzv | h12
      · rw [hzv]; exact (G.mem_neighborFinset u v).mpr hvu.symm
      · rcases Finset.mem_union.mp h12 with h1 | h2
        · exact (Finset.mem_inter.mp h1).1
        · exact (Finset.mem_sdiff.mp h2).1
    have hle := Finset.card_le_card hsub
    rw [G.card_neighborFinset_eq_degree, Finset.card_insert_of_notMem hv_not,
      Finset.card_union_of_disjoint hdj, ← outerEdgeCount_def] at hle
    omega
  have heA_le5 : e_A ≤ 5 := by
    by_contra hlt
    have h6 : e_A = 6 := by
      have hle := edges_induce_le_choose_two_ew G A
      rw [hA4_card] at hle
      have hc42 : Nat.choose 4 2 = 6 := by decide
      change e_A ≤ Nat.choose 4 2 at hle
      omega
    have htop : (G.induce (A : Set V)).edgeFinset = (⊤ : SimpleGraph ↥(A : Set V)).edgeFinset :=
      Finset.eq_of_subset_of_card_le (SimpleGraph.edgeFinset_mono le_top) (by
        dsimp only [e_A] at h6
        rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two, card_coe_set_ew', hA4_card, h6]
        decide)
    have hcf := (hpl.isOuterplanar_induce_neighborSet v).cliqueFree_four
    let S : Finset ↥(G.neighborSet v) := A.attach.map
      ⟨fun x ↦ ⟨x.1, (G.mem_neighborFinset v x.1).mp (hAN x.2)⟩,
        fun ⟨_, _⟩ ⟨_, _⟩ h ↦ Subtype.ext (Subtype.mk.inj h)⟩
    have hScard : S.card = 4 := by rw [Finset.card_map, Finset.card_attach, hA4_card]
    refine hcf S ⟨fun x hx y hy hxy ↦ ?_, hScard⟩
    rcases Finset.mem_map.mp hx with ⟨⟨a, ha⟩, _, rfl⟩
    rcases Finset.mem_map.mp hy with ⟨⟨b, hb⟩, _, rfl⟩
    have hab : a ≠ b := fun h ↦ hxy (Subtype.ext h)
    have hmem : s((⟨a, ha⟩ : ↥(A : Set V)), ⟨b, hb⟩) ∈
        (⊤ : SimpleGraph ↥(A : Set V)).edgeFinset := by
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
      exact fun h ↦ hab (congrArg Subtype.val h)
    rw [← htop, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
      SimpleGraph.induce_adj] at hmem
    exact hmem
  have hdeg_sum_A : 2 * e_A + e_u + O_A = 12 + S₅.card := by
    have hsum_deg_A : ∑ w ∈ A, G.degree w = 5 * S₅.card + 4 * S₄.card := by
      rw [← Finset.sum_sdiff hS5_sub (f := fun w ↦ G.degree w)]
      have hs5 : ∑ w ∈ S₅, G.degree w = 5 * S₅.card := by
        calc _ = ∑ _w ∈ S₅, 5 := Finset.sum_congr rfl fun w hw ↦ (Finset.mem_filter.mp hw).2
          _ = 5 * S₅.card := by simp [mul_comm]
      have hs4 : ∑ w ∈ S₄, G.degree w = 4 * S₄.card := by
        calc _ = ∑ _w ∈ S₄, 4 := Finset.sum_congr rfl fun w hw ↦ by
                have hwA := (Finset.mem_sdiff.mp hw).1
                have hw_not := (Finset.mem_sdiff.mp hw).2
                have h4 := hA4 w hwA
                have h5 := hmax5 w
                have hne5 : G.degree w ≠ 5 := fun h ↦
                  hw_not (Finset.mem_filter.mpr ⟨hwA, h⟩)
                omega
          _ = 4 * S₄.card := by simp [mul_comm]
      change ∑ w ∈ S₄, G.degree w + ∑ w ∈ S₅, G.degree w = 5 * S₅.card + 4 * S₄.card
      omega
    have hS4_card : S₄.card = 4 - S₅.card := by rw [Finset.card_sdiff_of_subset hS5_sub, hA4_card]
    have hs_in := sum_indeg_eq_two_mul_edges_ew G A
    have hcut_uA : e_u = ∑ w ∈ A, if G.Adj u w then 1 else 0 := by
      change (G.neighborFinset u ∩ A).card = _
      rw [← Finset.card_filter]
      congr 1; ext w
      simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_filter, and_comm]
    have hsplit_w : ∀ w ∈ A, G.degree w =
        1 + (G.neighborFinset w ∩ A).card + (if G.Adj u w then 1 else 0) +
          outerEdgeCount G H w := fun w hw ↦ by
      have hwN := hAN hw
      have hvw := (G.mem_neighborFinset v w).mp hwN
      have hw_part : G.neighborFinset w =
          insert v ((G.neighborFinset w ∩ A) ∪ (G.neighborFinset w ∩ {u}) ∪
            (G.neighborFinset w \ H)) := by
        ext z
        simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_inter, Finset.mem_singleton,
          Finset.mem_sdiff, H, A, Finset.mem_erase]
        constructor
        · intro hzw
          by_cases hzv : z = v
          · exact Or.inl hzv
          · by_cases hzu : z = u
            · exact Or.inr (Or.inl (Or.inr ⟨hzw, hzu⟩))
            · by_cases hzN : z ∈ N
              · exact Or.inr (Or.inl (Or.inl ⟨hzw, hzu, hzN⟩))
              · exact Or.inr (Or.inr ⟨hzw, fun h ↦ by
                  rcases h with rfl | hzN'
                  · exact hzv rfl
                  · exact hzN hzN'⟩)
        · rintro (hzv | ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩))
          · rw [hzv]; exact (G.mem_neighborFinset w v).mpr hvw.symm
          · exact h
          · exact h
          · exact h
      have hdj1 : Disjoint (G.neighborFinset w ∩ A) (G.neighborFinset w ∩ {u}) :=
        Finset.disjoint_left.mpr fun z h1 h2 ↦
          (Finset.mem_erase.mp (Finset.mem_inter.mp h1).2).1
            (Finset.mem_singleton.mp (Finset.mem_inter.mp h2).2)
      have hdj2 : Disjoint ((G.neighborFinset w ∩ A) ∪ (G.neighborFinset w ∩ {u}))
          (G.neighborFinset w \ H) :=
        Finset.disjoint_left.mpr fun z h1 h2 ↦ by
          apply (Finset.mem_sdiff.mp h2).2
          rcases Finset.mem_union.mp h1 with hA | hu'
          · exact Finset.mem_insert_of_mem (hAN (Finset.mem_inter.mp hA).2)
          · rw [Finset.mem_singleton.mp (Finset.mem_inter.mp hu').2]
            exact Finset.mem_insert_of_mem huN
      have hv_not : v ∉ (G.neighborFinset w ∩ A) ∪ (G.neighborFinset w ∩ {u}) ∪
          (G.neighborFinset w \ H) := fun h ↦ by
        rcases Finset.mem_union.mp h with h1 | h2
        · rcases Finset.mem_union.mp h1 with hA | hu'
          · exact hv_not_N (hAN (Finset.mem_inter.mp hA).2)
          · exact hv_not_N ((Finset.mem_singleton.mp (Finset.mem_inter.mp hu').2) ▸ huN)
        · exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_insert_self v N)
      have hu_card := card_inter_singleton_adj G w u
      have hcw := congrArg Finset.card hw_part
      rw [G.card_neighborFinset_eq_degree, Finset.card_insert_of_notMem hv_not,
        Finset.card_union_of_disjoint hdj2, Finset.card_union_of_disjoint hdj1,
        hu_card, ← outerEdgeCount_def] at hcw
      omega
    have hsum_all := Finset.sum_congr rfl hsplit_w
    simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, hA4_card,
      hs_in, ← hcut_uA] at hsum_all
    change ∑ w ∈ A, G.degree w = ((4 + 2 * e_A) + e_u) + O_A at hsum_all
    omega
  have heN : (G.induce (N : Set V)).edgeFinset.card = e_u + e_A := by
    have hdisj : Disjoint ({u} : Finset V) A :=
      Finset.disjoint_singleton_left.mpr (Finset.notMem_erase u N)
    have hpart := card_edgeFinset_induce_union G hdisj
    rw [← Finset.insert_eq, Finset.insert_erase huN] at hpart
    have h0 : (G.induce (({u} : Finset V) : Set V)).edgeFinset.card = 0 := by
      have hle := edges_induce_le_choose_two_ew G {u}
      rw [Finset.card_singleton] at hle
      exact Nat.le_zero.mp (hle.trans (by decide))
    have hcut : cutEdgeCount G {u} A = e_u := by
      rw [cutEdgeCount_def, Finset.sum_singleton]
    change (G.induce (N : Set V)).edgeFinset.card =
      (G.induce (({u} : Finset V) : Set V)).edgeFinset.card + cutEdgeCount G {u} A + e_A at hpart
    omega
  have heH : (G.induce (H : Set V)).edgeFinset.card = 5 + e_u + e_A := by
    have hdisj : Disjoint ({v} : Finset V) N := Finset.disjoint_singleton_left.mpr hv_not_N
    have hpart := card_edgeFinset_induce_union G hdisj
    rw [Finset.singleton_union] at hpart
    have h0 : (G.induce (({v} : Finset V) : Set V)).edgeFinset.card = 0 := by
      have hle := edges_induce_le_choose_two_ew G {v}
      rw [Finset.card_singleton] at hle
      exact Nat.le_zero.mp (hle.trans (by decide))
    have hcut : cutEdgeCount G {v} N = 5 := by
      rw [cutEdgeCount_def, Finset.sum_singleton, Finset.inter_self, hN5]
    change (G.induce (H : Set V)).edgeFinset.card =
      (G.induce (({v} : Finset V) : Set V)).edgeFinset.card + cutEdgeCount G {v} N +
        (G.induce (N : Set V)).edgeFinset.card at hpart
    omega
  have hv_out0 : outerEdgeCount G H v = 0 := by
    rw [outerEdgeCount_def, Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset]
    exact Finset.subset_insert v N
  have hsum_outer_H : ∑ w ∈ H, outerEdgeCount G H w = c_u + O_A := by
    rw [Finset.sum_insert hv_not_N, hv_out0, zero_add,
      ← Finset.add_sum_erase N (outerEdgeCount G H) huN]
  have hOA_eq_R : O_A = ∑ z ∈ R, (G.neighborFinset z ∩ A).card :=
    sum_outer_eq_sum_complement_inter G H A
  have hpart_G := card_edgeFinset_eq_induce_add_sum_outer G H
  have heR_le9 : (G.induce (R : Set V)).edgeFinset.card ≤ 9 := by
    have h := edges_induce_le_three_mul_sub_six_ew hpl (by omega : 3 ≤ R.card)
    omega
  change G.edgeFinset.card =
    (G.induce (R : Set V)).edgeFinset.card + (G.induce (H : Set V)).edgeFinset.card +
      ∑ w ∈ H, outerEdgeCount G H w at hpart_G
  have h23_sum : 23 ≤ (G.induce (R : Set V)).edgeFinset.card + (5 + e_u + e_A) + (c_u + O_A) := by
    omega
  have hR_range : (G.induce (R : Set V)).edgeFinset.card = 9 ∨
      (G.induce (R : Set V)).edgeFinset.card = 8 ∨
      (G.induce (R : Set V)).edgeFinset.card = 7 := by omega
  have hdisj_ge3 : ∀ z ∈ R, 3 ≤ (G.neighborFinset z ∩ R).card →
      (G.neighborFinset z ∩ A).card = 0 := fun z hz h3 ↦
    complement_indeg_ge3_disjoint_A hfree hdv hAN hA4 hz h3
  rcases hR_range with he9 | he8 | he7
  · have hall3 := five_set_e9_min_deg_three G hR5 he9
    have hO0 : O_A = 0 := by
      rw [hOA_eq_R]
      exact Finset.sum_eq_zero fun z hz ↦ hdisj_ge3 z hz (hall3 z hz)
    omega
  · exact n11_l1_he8 hfree hmax5 hdv hv_not_N rfl hA4_card hAN hA4 hS5_sub
      (fun a ha ↦ (Finset.mem_filter.mp ha).2) hOA_eq_R hdisj_ge3 hR5 he8
      rfl rfl rfl heu_cu heA_le5 hs5_le3 hdeg_sum_A (by rw [he8] at h23_sum; exact h23_sum)
  · exact n11_l1_he7 hpl hfree hmax5 hdv hv_not_N hA4_card hAN hA4 hout1 rfl
      hOA_eq_R hdisj_ge3 hR5 he7 rfl rfl rfl hO_A_le4 heu_cu heA_le5 hs5_le3 hdeg_sum_A
      (by rw [he7] at h23_sum; exact h23_sum)

end N11L1

section ErrataWitnessTheorems

/-- Every `11`-vertex `(doubleStar 3 3)`-free topologically planar simple graph has at most `22`
edges (strictly less than the unfloored formula `5 / 2 * 11 - 5 = 22.5`). -/
theorem card_edgeFinset_le_22_of_card_11 {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcard : Fintype.card V = 11) (hpl : G.IsTopologicallyPlanar)
    (hfree : (doubleStar 3 3).Free G) :
    G.edgeFinset.card ≤ 22 := by
  classical
  by_contra hlt
  have h23 : 23 ≤ G.edgeFinset.card := by omega
  by_cases hge7 : ∃ v : V, 7 ≤ G.degree v
  · obtain ⟨v, hv⟩ := hge7
    exact n11_deg_ge7_absurd hcard hpl hfree h23 hv
  · push Not at hge7
    have hmax6 : ∀ v : V, G.degree v ≤ 6 := fun v ↦ by have := hge7 v; omega
    by_cases heq6 : ∃ v : V, G.degree v = 6
    · obtain ⟨v, hv⟩ := heq6
      exact n11_deg6_absurd hcard hpl hfree h23 hmax6 hv
    · push Not at heq6
      have hmax5 : ∀ v : V, G.degree v ≤ 5 := fun v ↦ by
        have h6 := hmax6 v; have hne := heq6 v; omega
      by_cases hall : ∀ v : V, G.degree v = 5 →
          2 ≤ (G.neighborFinset v ∩ Finset.univ.filter (fun u ↦ G.degree u ≤ 3)).card
      · exact n11_all_l_ge2_absurd hcard hfree h23 hmax5 hall
      · push Not at hall
        obtain ⟨v, hdv, hl⟩ := hall
        rcases (by omega :
            (G.neighborFinset v ∩ Finset.univ.filter (fun u ↦ G.degree u ≤ 3)).card = 0 ∨
            (G.neighborFinset v ∩ Finset.univ.filter (fun u ↦ G.degree u ≤ 3)).card = 1) with
            hl0 | hl1
        · exact n11_l0_absurd hcard hpl hfree h23 hmax5 hdv hl0
        · exact n11_l1_absurd hcard hpl hfree h23 hmax5 hdv hl1

/-- Sharp upper bound `planarExtremalNumber 11 (doubleStar 3 3) ≤ 22`. -/
theorem planarExtremalNumber_11_doubleStar_3_3_le_22 :
    planarExtremalNumber 11 (doubleStar 3 3) ≤ 22 := by
  have hreal : (planarExtremalNumber 11 (doubleStar 3 3) : ℝ) ≤ 22 :=
    planarExtremalNumber_doubleStar_le_real fun G _ hpl hfree ↦ by
      exact_mod_cast card_edgeFinset_le_22_of_card_11 G (Fintype.card_fin 11) hpl hfree
  exact_mod_cast hreal

/-- Exact planar Turán number at `n = 11`: `planarExtremalNumber 11 (doubleStar 3 3) = 22`. -/
theorem planarExtremalNumber_11_doubleStar_3_3_eq_22 :
    planarExtremalNumber 11 (doubleStar 3 3) = 22 := by
  have hlow := theorem_doublestarsmain_v_lower_repaired (n := 11) (by omega)
  norm_num at hlow
  have hle : planarExtremalNumber 11 (doubleStar 3 3) ≤ 22 :=
    planarExtremalNumber_11_doubleStar_3_3_le_22
  omega

/-- Disproof witness at `n = 11` for the unfloored lower bound `(5 / 2) * n - 5` in Section 1:
`(planarExtremalNumber 11 (doubleStar 3 3) : ℝ) < 5 / 2 * (11 : ℝ) - 5` (`22 < 22.5`). -/
theorem doublestarsmain_v_erratum_n11 :
    (planarExtremalNumber 11 (doubleStar 3 3) : ℝ) < 5 / 2 * (11 : ℝ) - 5 := by
  rw [planarExtremalNumber_11_doubleStar_3_3_eq_22]
  norm_num

/-- Disproof witness at `n = 9` for the Section 8 edge count of `gnGraph 3`: `gnGraph 3` on
`Fin 3 × Fin 3` is a `9`-vertex, topologically planar, `(doubleStar 3 5)`-free simple graph with
`21` edges (`< 8 / 3 * 9 = 24`). -/
theorem claim_cm1_erratum_n9 :
    Fintype.card (Fin (9 / 3) × Fin 3) = 9 ∧
      (gnGraph (9 / 3)).IsTopologicallyPlanar ∧
      (doubleStar 3 5).Free (gnGraph (9 / 3)) ∧
      (gnGraph (9 / 3)).edgeFinset.card = 21 ∧
      ((gnGraph (9 / 3)).edgeFinset.card : ℝ) < 8 / 3 * (9 : ℝ) := by
  obtain ⟨hcard, hpl, hfree, hedge, -⟩ := claim_cm1_repaired (n := 9) (by omega) (by decide)
  have h21 : (gnGraph (9 / 3)).edgeFinset.card = 21 := by
    rw [hedge]
  refine ⟨hcard, hpl, hfree, h21, ?_⟩
  rw [h21]
  norm_num

end ErrataWitnessTheorems

end Papers.arxiv_2110_10515
