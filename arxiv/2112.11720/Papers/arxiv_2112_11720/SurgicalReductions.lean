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

public import Papers.arxiv_2112_11720.KeyLemma

import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Graph-Surgery Reductions for Minimal Counterexamples

Reusable graph-surgery and reduction lemmas used in the proof of Claim 2.2 (no $1$-vertices in a
minimal counterexample) from Section 2 of Cho, Choi, Kwon, and Park
(`arXiv:2112.11720`).

## Main declarations

- **Pendant-cycle elimination**:
  `Papers.arxiv_2112_11720.IsMinimalCounterexample.not_exists_pendant_cycle_component`.
- **Vertex-deletion + edge-addition surgery**:
  `Papers.arxiv_2112_11720.deleteAddEdge`,
  `Papers.arxiv_2112_11720.deleteAddEdge_adj`,
  `Papers.arxiv_2112_11720.deleteAddEdge_isC4Free`,
  `Papers.arxiv_2112_11720.deleteAddEdge_card_add_edgeSet_lt`,
  `Papers.arxiv_2112_11720.deleteAddEdge_degree_eq`,
  `Papers.arxiv_2112_11720.deleteAddEdge_isSubcubic`,
  `Papers.arxiv_2112_11720.deleteAddEdge_graphWeight`.
- **Claim 2.2 surgical configurations**:
  `Papers.arxiv_2112_11720.IsMinimalCounterexample.case1_exists_six_cycle`,
  `Papers.arxiv_2112_11720.IsMinimalCounterexample.not_case2_1_config`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2112.11720`):
- Section 2, Claim 2.2, lines 391–460: pendant-cycle
  component elimination, Case 1 surgery ($G' = (G - \{u_1, u_2, v_1, v_2\}) + xy$), and Case 2-1
  surgery ($G' = (G - \{u_1, v_1\}) + xu_2$).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2112_11720

open SimpleGraph

/-! ### 0. Local Neighborhood Helpers -/

section LocalHelpers

private lemma ne_of_card_triple {V : Type*} [DecidableEq V] {a b c : V}
    (h : ({a, b, c} : Finset V).card = 3) : a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  refine ⟨?_, ?_, ?_⟩
  · rintro rfl
    have hle : ({a, c} : Finset V).card ≤ 2 := Finset.card_le_two
    have heq : ({a, a, c} : Finset V) = {a, c} := by ext; simp
    rw [heq] at h; omega
  · rintro rfl
    have hle : ({a, b} : Finset V).card ≤ 2 := Finset.card_le_two
    have heq : ({a, b, a} : Finset V) = {a, b} := by ext; simp [or_comm]
    rw [heq] at h; omega
  · rintro rfl
    have hle : ({a, b} : Finset V).card ≤ 2 := Finset.card_le_two
    have heq : ({a, b, b} : Finset V) = {a, b} := by ext; simp
    rw [heq] at h; omega

private lemma ne_of_card_pair {V : Type*} [DecidableEq V] {a b : V}
    (h : ({a, b} : Finset V).card = 2) : a ≠ b := by
  rintro rfl
  simp at h

private lemma neighborFinset_eq_singleton_of_degree_one {V : Type*}
    {G : SimpleGraph V} [G.LocallyFinite] {v u : V}
    (hd : G.degree v = 1) (hadj : G.Adj v u) : G.neighborFinset v = {u} := by
  symm
  refine Finset.eq_of_subset_of_card_le ?_ ?_
  · rw [Finset.singleton_subset_iff, mem_neighborFinset]
    exact hadj
  · rw [card_neighborFinset_eq_degree, hd, Finset.card_singleton]

private lemma neighborFinset_eq_pair_of_degree_two {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} [G.LocallyFinite] {v a b : V}
    (hd : G.degree v = 2) (hab : a ≠ b) (ha : G.Adj v a) (hb : G.Adj v b) :
    G.neighborFinset v = {a, b} := by
  symm
  refine Finset.eq_of_subset_of_card_le ?_ ?_
  · intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rw [mem_neighborFinset]
    rcases hw with rfl | rfl <;> assumption
  · rw [card_neighborFinset_eq_degree, hd, Finset.card_pair hab]

private lemma walk_mem_of_closed {V : Type*} {G : SimpleGraph V} {Q : Finset V}
    (hclosed : ∀ x ∈ Q, ∀ y, G.Adj x y → y ∈ Q) {a b : V} (p : G.Walk a b) (ha : a ∈ Q) :
    b ∈ Q := by
  induction p with
  | nil => exact ha
  | @cons u v w hadj _ ih => exact ih (hclosed u ha v hadj)

end LocalHelpers

/-! ### 1. Pendant-Cycle Component Elimination -/

namespace IsMinimalCounterexample

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [G.LocallyFinite]

/-- A minimal counterexample cannot contain a nonempty subset `P` of $3$-vertices, each having
exactly one $1$-neighbor and at least two neighbors inside `P` (ruling out cycle components of
$G[X]$, i.e., the graphs $T_{k,0}$ for $k \ge 3$). -/
theorem not_exists_pendant_cycle_component [DecidableEq V]
    (hG : IsMinimalCounterexample G) {P : Finset V} (hPne : P.Nonempty)
    (hdeg3 : ∀ u ∈ P, G.degree u = 3)
    (ht1 : ∀ u ∈ P, degreeNeighborCount G 1 u = 1)
    (hdegP : ∀ u ∈ P, 2 ≤ (G.neighborFinset u ∩ P).card) : False := by
  classical
  let f : V → V := fun u ↦
    if h : (degreeNeighborFinset G 1 u).Nonempty then h.choose else u
  have hf_mem : ∀ u ∈ P, f u ∈ degreeNeighborFinset G 1 u := by
    intro u hu
    have hcard : (degreeNeighborFinset G 1 u).card = 1 := by
      simpa [degreeNeighborCount_def] using ht1 u hu
    have hne : (degreeNeighborFinset G 1 u).Nonempty := Finset.card_pos.mp (by omega)
    simpa [f, hne] using hne.choose_spec
  have hf_adj : ∀ u ∈ P, G.Adj u (f u) := fun u hu ↦
    ((mem_degreeNeighborFinset G 1 u (f u)).mp (hf_mem u hu)).1
  have hf_deg : ∀ u ∈ P, G.degree (f u) = 1 := fun u hu ↦
    ((mem_degreeNeighborFinset G 1 u (f u)).mp (hf_mem u hu)).2
  have hf_notP : ∀ u ∈ P, f u ∉ P := by
    intro u hu hmem
    have h1 := hf_deg u hu
    have h3 := hdeg3 (f u) hmem
    omega
  have hf_N : ∀ u ∈ P, G.neighborFinset (f u) = {u} := fun u hu ↦
    neighborFinset_eq_singleton_of_degree_one (hf_deg u hu) (hf_adj u hu).symm
  let L : Finset V := P.image f
  let Q : Finset V := P ∪ L
  have hL_deg : ∀ v ∈ L, G.degree v = 1 := by
    intro v hv
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
    exact hf_deg u hu
  have hdisj : Disjoint P L := by
    rw [Finset.disjoint_left]
    intro v hvP hvL
    have h3 := hdeg3 v hvP
    have h1 := hL_deg v hvL
    omega
  have hfinj : Set.InjOn f (P : Set V) := by
    intro u₁ hu₁ u₂ hu₂ heq
    have hmem : u₁ ∈ G.neighborFinset (f u₂) := by
      rw [← heq, mem_neighborFinset]
      exact (hf_adj u₁ hu₁).symm
    rw [hf_N u₂ hu₂, Finset.mem_singleton] at hmem
    exact hmem
  have hL_card : L.card = P.card := Finset.card_image_of_injOn hfinj
  have hclosed : ∀ a ∈ Q, ∀ b, G.Adj a b → b ∈ Q := by
    intro a ha b hab
    rcases Finset.mem_union.mp ha with haP | haL
    · have hsub : insert (f a) (G.neighborFinset a ∩ P) ⊆ G.neighborFinset a := by
        intro w hw
        rcases Finset.mem_insert.mp hw with rfl | hw'
        · exact (mem_neighborFinset _ _ _).mpr (hf_adj a haP)
        · exact (Finset.mem_inter.mp hw').1
      have hnotmem : f a ∉ G.neighborFinset a ∩ P := fun h ↦
        hf_notP a haP (Finset.mem_inter.mp h).2
      have hcard : (G.neighborFinset a).card ≤ (insert (f a) (G.neighborFinset a ∩ P)).card := by
        rw [Finset.card_insert_of_notMem hnotmem, card_neighborFinset_eq_degree, hdeg3 a haP]
        have := hdegP a haP
        omega
      have heq := Finset.eq_of_subset_of_card_le hsub hcard
      have hb : b ∈ insert (f a) (G.neighborFinset a ∩ P) := by
        rw [heq, mem_neighborFinset]
        exact hab
      rcases Finset.mem_insert.mp hb with rfl | hb'
      · exact Finset.mem_union_right P (Finset.mem_image_of_mem f haP)
      · exact Finset.mem_union_left L (Finset.mem_inter.mp hb').2
    · obtain ⟨u, huP, rfl⟩ := Finset.mem_image.mp haL
      have hb : b ∈ G.neighborFinset (f u) := (mem_neighborFinset _ _ _).mpr hab
      rw [hf_N u huP, Finset.mem_singleton] at hb
      exact hb ▸ Finset.mem_union_left L huP
  have hQ_univ : Q = Finset.univ := by
    obtain ⟨u₀, hu₀⟩ := hPne
    ext w
    simp only [Finset.mem_univ, iff_true]
    obtain ⟨p⟩ := hG.connected u₀ w
    exact walk_mem_of_closed hclosed p (Finset.mem_union_left L hu₀)
  have hL_indep : G.IsIndepSet (L : Set V) := by
    intro v₁ hv₁ v₂ hv₂ _ hadj
    obtain ⟨u₁, hu₁, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hv₁)
    have hmem : v₂ ∈ G.neighborFinset (f u₁) := (mem_neighborFinset _ _ _).mpr hadj
    rw [hf_N u₁ hu₁, Finset.mem_singleton] at hmem
    exact Finset.disjoint_left.mp hdisj (hmem ▸ hu₁) (Finset.mem_coe.mp hv₂)
  have hL_dom : G.IsDominatingSet (L : Set V) := by
    rw [isDominatingSet_iff]
    intro w hwL
    have hwQ : w ∈ Q := hQ_univ ▸ Finset.mem_univ w
    have hwP : w ∈ P := by
      rcases Finset.mem_union.mp hwQ with h | h
      · exact h
      · exact absurd h hwL
    exact ⟨f w, Finset.mem_coe.mpr (Finset.mem_image_of_mem f hwP), hf_adj w hwP⟩
  have hi_le : G.indepDominationNumber ≤ P.card := by
    rw [← hL_card]
    exact G.indepDominationNumber_le_of_isIndepDominatingSet
      ((G.isIndepDominatingSet_iff _).mpr ⟨hL_indep, hL_dom⟩)
  have hwP : setWeight G P = 5 * P.card := by
    rw [setWeight_def]
    have hc : ∑ u ∈ P, vertexWeight G u = ∑ _u ∈ P, 5 :=
      Finset.sum_congr rfl fun u hu ↦ vertexWeight_of_degree_three (hdeg3 u hu)
    rw [hc, Finset.sum_const, smul_eq_mul, mul_comm]
  have hwL : setWeight G L = 9 * P.card := by
    rw [setWeight_def]
    have hc : ∑ v ∈ L, vertexWeight G v = ∑ _v ∈ L, 9 :=
      Finset.sum_congr rfl fun v hv ↦ vertexWeight_of_degree_one (hL_deg v hv)
    rw [hc, Finset.sum_const, smul_eq_mul, mul_comm, hL_card]
  have hwG : graphWeight G = 14 * P.card := by
    have : graphWeight G = setWeight G Q := by
      rw [hQ_univ, graphWeight_def, setWeight_def]
    rw [this, setWeight_union_of_disjoint G hdisj, hwP, hwL]
    omega
  have hlt := hG.lt_fourteen_mul_indepDominationNumber
  omega

end IsMinimalCounterexample

/-! ### 2. Deleting a Vertex Finset and Adding One Edge -/

section DeleteAddEdge

variable {V : Type*}

/-- The simple graph obtained from `G` by deleting the vertex finset `D` and adding the single edge
`{a, b}` between two distinct vertices `a, b ∉ D`. -/
def deleteAddEdge (G : SimpleGraph V) (D : Finset V) (a b : ↑(D : Set V)ᶜ) (hab : a ≠ b) :
    SimpleGraph ↑(D : Set V)ᶜ where
  Adj u v := G.Adj u.1 v.1 ∨ (u = a ∧ v = b) ∨ (u = b ∧ v = a)
  symm := ⟨fun _ _ h ↦ by
    rcases h with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl h.symm
    · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
  loopless := ⟨fun u h ↦ by
    rcases h with h | ⟨rfl, h⟩ | ⟨rfl, h⟩
    · exact G.ne_of_adj h rfl
    · exact hab h
    · exact hab h.symm⟩

@[simp, grind =]
lemma deleteAddEdge_adj (G : SimpleGraph V) (D : Finset V) (a b : ↑(D : Set V)ᶜ) (hab : a ≠ b)
    (u v : ↑(D : Set V)ᶜ) :
    (deleteAddEdge G D a b hab).Adj u v ↔
      G.Adj u.1 v.1 ∨ (u = a ∧ v = b) ∨ (u = b ∧ v = a) := Iff.rfl

private lemma no_four_cycle_of_no_three_path {G : SimpleGraph V} {D : Finset V}
    {a b : ↑(D : Set V)ᶜ} {hab : a ≠ b}
    (hfree : IsC4Free G)
    (hno3path : ∀ u v : ↑(D : Set V)ᶜ, u ≠ a → u ≠ b → v ≠ a → v ≠ b → u ≠ v →
      G.Adj a.1 u.1 → G.Adj u.1 v.1 → G.Adj v.1 b.1 → False)
    {x y z w : ↑(D : Set V)ᶜ}
    (hxy : x ≠ y) (hxz : x ≠ z) (hxw : x ≠ w) (hyz : y ≠ z) (hyw : y ≠ w) (hzw : z ≠ w)
    (h1 : (deleteAddEdge G D a b hab).Adj x y)
    (h2 : (deleteAddEdge G D a b hab).Adj y z)
    (h3 : (deleteAddEdge G D a b hab).Adj z w)
    (h4 : (deleteAddEdge G D a b hab).Adj w x) : False := by
  have hne : ∀ {p q : ↑(D : Set V)ᶜ}, p ≠ q → p.1 ≠ q.1 := fun h heq ↦ h (Subtype.ext heq)
  rw [deleteAddEdge_adj] at h1 h2 h3 h4
  have hcase : ∀ {p q r s : ↑(D : Set V)ᶜ},
      p ≠ q → p ≠ r → p ≠ s → q ≠ r → q ≠ s → r ≠ s →
      ((p = a ∧ q = b) ∨ (p = b ∧ q = a)) →
      (G.Adj q.1 r.1 ∨ (q = a ∧ r = b) ∨ (q = b ∧ r = a)) →
      (G.Adj r.1 s.1 ∨ (r = a ∧ s = b) ∨ (r = b ∧ s = a)) →
      (G.Adj s.1 p.1 ∨ (s = a ∧ p = b) ∨ (s = b ∧ p = a)) → False := by
    intro p q r s hpq hpr hps hqr hqs hrs hpqab hqr' hrs' hsp'
    have hqrG : G.Adj q.1 r.1 := by
      rcases hqr' with h | ⟨hq, hr⟩ | ⟨hq, hr⟩
      · exact h
      · rcases hpqab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact absurd hq.symm hab
        · exact absurd hr hpr.symm
      · rcases hpqab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact absurd hr hpr.symm
        · exact absurd hq hab
    have hrsG : G.Adj r.1 s.1 := by
      rcases hrs' with h | ⟨hr, hs⟩ | ⟨hr, hs⟩
      · exact h
      · rcases hpqab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact absurd hr hpr.symm
        · exact absurd hs hps.symm
      · rcases hpqab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact absurd hs hps.symm
        · exact absurd hr hpr.symm
    have hspG : G.Adj s.1 p.1 := by
      rcases hsp' with h | ⟨hs, hp⟩ | ⟨hs, hp⟩
      · exact h
      · rcases hpqab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact absurd hp hab
        · exact absurd hs hqs.symm
      · rcases hpqab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact absurd hs hqs.symm
        · exact absurd hp.symm hab
    rcases hpqab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hno3path s r hps.symm hqs.symm hpr.symm hqr.symm hrs.symm hspG.symm hrsG.symm hqrG.symm
    · exact hno3path r s hqr.symm hpr.symm hqs.symm hps.symm hrs hqrG hrsG hspG
  rcases h1 with h1G | h1ab
  · rcases h2 with h2G | h2ab
    · rcases h3 with h3G | h3ab
      · rcases h4 with h4G | h4ab
        · exact not_two_common_neighbors_of_isC4Free hfree (hne hxz) (hne hyw)
            h1G h2G.symm h4G.symm h3G
        · exact hcase hxw.symm hyw.symm hzw.symm hxy hxz hyz h4ab
            (Or.inl h1G) (Or.inl h2G) (Or.inl h3G)
      · exact hcase hzw hxz.symm hyz.symm hxw.symm hyw.symm hxy h3ab h4
          (Or.inl h1G) (Or.inl h2G)
    · exact hcase hyz hyw hxy.symm hzw hxz.symm hxw.symm h2ab h3 h4 (Or.inl h1G)
  · exact hcase hxy hxz hxw hyz hyw hzw h1ab h2 h3 h4

/-- `deleteAddEdge G D a b hab` is $C_4$-free whenever `G` is $C_4$-free and there is no
$3$-edge path from `a` to `b` in `G - D`. -/
theorem deleteAddEdge_isC4Free {G : SimpleGraph V} {D : Finset V}
    {a b : ↑(D : Set V)ᶜ} {hab : a ≠ b}
    (hfree : IsC4Free G)
    (hno3path : ∀ u v : ↑(D : Set V)ᶜ, u ≠ a → u ≠ b → v ≠ a → v ≠ b → u ≠ v →
      G.Adj a.1 u.1 → G.Adj u.1 v.1 → G.Adj v.1 b.1 → False) :
    IsC4Free (deleteAddEdge G D a b hab) := by
  rintro ⟨c⟩
  have h01 : (cycleGraph 4).Adj 0 1 := by decide
  have h12 : (cycleGraph 4).Adj 1 2 := by decide
  have h23 : (cycleGraph 4).Adj 2 3 := by decide
  have h30 : (cycleGraph 4).Adj 3 0 := by decide
  exact no_four_cycle_of_no_three_path hfree hno3path
    (c.injective.ne (by decide : (0 : Fin 4) ≠ 1))
    (c.injective.ne (by decide : (0 : Fin 4) ≠ 2))
    (c.injective.ne (by decide : (0 : Fin 4) ≠ 3))
    (c.injective.ne (by decide : (1 : Fin 4) ≠ 2))
    (c.injective.ne (by decide : (1 : Fin 4) ≠ 3))
    (c.injective.ne (by decide : (2 : Fin 4) ≠ 3))
    (c.toHom.map_rel h01) (c.toHom.map_rel h12)
    (c.toHom.map_rel h23) (c.toHom.map_rel h30)

/-- Deleting at least two vertices and adding a single edge strictly decreases $|V| + |E|$. -/
theorem deleteAddEdge_card_add_edgeSet_lt [Fintype V] {G : SimpleGraph V} {D : Finset V}
    {a b : ↑(D : Set V)ᶜ} {hab : a ≠ b} [Fintype ↑(D : Set V)ᶜ]
    (hD : 2 ≤ D.card) :
    Fintype.card ↑(D : Set V)ᶜ + (deleteAddEdge G D a b hab).edgeSet.ncard <
      Fintype.card V + G.edgeSet.ncard := by
  classical
  have hcardV : Fintype.card ↑(D : Set V)ᶜ + D.card = Fintype.card V := by
    have hcard_eq : Fintype.card ↑(D : Set V)ᶜ = (Finset.univ.filter fun v ↦ v ∉ D).card := by
      rw [← Fintype.card_coe]
      exact Fintype.card_congr (Equiv.subtypeEquivRight fun v ↦ by simp)
    have hsplit := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset V))
      (p := fun v ↦ v ∈ D)
    have hDeq : (Finset.univ.filter fun v ↦ v ∈ D) = D := by ext; simp
    rw [hDeq, Finset.card_univ] at hsplit
    omega
  have hsubE : (deleteAddEdge G D a b hab).edgeSet ⊆
      (G.induce (D : Set V)ᶜ).edgeSet ∪ {s(a, b)} := by
    intro e he
    induction e using Sym2.ind with
    | _ u v =>
      rw [mem_edgeSet, deleteAddEdge_adj] at he
      rcases he with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl h
      · exact Or.inr rfl
      · exact Or.inr Sym2.eq_swap
  have hind_le : (G.induce (D : Set V)ᶜ).edgeSet.ncard ≤ G.edgeSet.ncard := by
    have hsub : Sym2.map Subtype.val '' (G.induce (D : Set V)ᶜ).edgeSet ⊆ G.edgeSet := by
      rintro e ⟨e', he', rfl⟩
      induction e' using Sym2.ind with
      | _ u v => exact he'
    calc (G.induce (D : Set V)ᶜ).edgeSet.ncard
        = (Sym2.map Subtype.val '' (G.induce (D : Set V)ᶜ).edgeSet).ncard :=
          (Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective)).symm
      _ ≤ G.edgeSet.ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
  have hE_le : (deleteAddEdge G D a b hab).edgeSet.ncard ≤ G.edgeSet.ncard + 1 := by
    calc (deleteAddEdge G D a b hab).edgeSet.ncard
        ≤ ((G.induce (D : Set V)ᶜ).edgeSet ∪ {s(a, b)}).ncard :=
          Set.ncard_le_ncard hsubE (Set.toFinite _)
      _ ≤ (G.induce (D : Set V)ᶜ).edgeSet.ncard + ({s(a, b)} : Set _).ncard :=
          Set.ncard_union_le _ _
      _ ≤ G.edgeSet.ncard + 1 := by rw [Set.ncard_singleton]; omega
  omega

/-- If `a, b ∉ D` are non-adjacent in `G`, each has exactly one neighbor in `D`, and every other
vertex outside `D` has no neighbor in `D`, then `deleteAddEdge G D a b hab` preserves the degree
of every vertex outside `D`. -/
theorem deleteAddEdge_degree_eq (G : SimpleGraph V) [Finite V] [G.LocallyFinite]
    {D : Finset V} {a b : ↑(D : Set V)ᶜ} {hab : a ≠ b}
    [(deleteAddEdge G D a b hab).LocallyFinite]
    (hnotadj : ¬ G.Adj a.1 b.1)
    (ha_cut : cutNeighborCount G D a.1 = 1)
    (hb_cut : cutNeighborCount G D b.1 = 1)
    (hother_cut : ∀ w : ↑(D : Set V)ᶜ, w ≠ a → w ≠ b → cutNeighborCount G D w.1 = 0)
    (w : ↑(D : Set V)ᶜ) :
    (deleteAddEdge G D a b hab).degree w = G.degree w.1 := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have hind := induce_compl_degree_add_cutNeighborCount G D w
  by_cases hwa : w = a
  · subst hwa
    have hnf : (deleteAddEdge G D w b hab).neighborFinset w =
        insert b ((G.induce (D : Set V)ᶜ).neighborFinset w) := by
      ext u
      simp only [mem_neighborFinset, deleteAddEdge_adj, Finset.mem_insert, comap_adj,
        Function.Embedding.coe_subtype]
      constructor
      · rintro (h | ⟨_, rfl⟩ | ⟨h, _⟩)
        · exact Or.inr h
        · exact Or.inl rfl
        · exact absurd h hab
      · rintro (rfl | h)
        · exact Or.inr (Or.inl ⟨trivial, rfl⟩)
        · exact Or.inl h
    have hb_not : b ∉ (G.induce (D : Set V)ᶜ).neighborFinset w := by
      rw [mem_neighborFinset]
      exact hnotadj
    rw [← card_neighborFinset_eq_degree, hnf, Finset.card_insert_of_notMem hb_not,
      card_neighborFinset_eq_degree]
    omega
  · by_cases hwb : w = b
    · subst hwb
      have hnf : (deleteAddEdge G D a w hab).neighborFinset w =
          insert a ((G.induce (D : Set V)ᶜ).neighborFinset w) := by
        ext u
        simp only [mem_neighborFinset, deleteAddEdge_adj, Finset.mem_insert, comap_adj,
          Function.Embedding.coe_subtype]
        constructor
        · rintro (h | ⟨h, _⟩ | ⟨_, rfl⟩)
          · exact Or.inr h
          · exact absurd h.symm hab
          · exact Or.inl rfl
        · rintro (rfl | h)
          · exact Or.inr (Or.inr ⟨trivial, rfl⟩)
          · exact Or.inl h
      have ha_not : a ∉ (G.induce (D : Set V)ᶜ).neighborFinset w := by
        rw [mem_neighborFinset]
        exact fun h ↦ hnotadj h.symm
      rw [← card_neighborFinset_eq_degree, hnf, Finset.card_insert_of_notMem ha_not,
        card_neighborFinset_eq_degree]
      omega
    · have hnf : (deleteAddEdge G D a b hab).neighborFinset w =
          (G.induce (D : Set V)ᶜ).neighborFinset w := by
        ext u
        simp only [mem_neighborFinset, deleteAddEdge_adj, comap_adj,
          Function.Embedding.coe_subtype]
        constructor
        · rintro (h | ⟨h, _⟩ | ⟨h, _⟩)
          · exact h
          · exact absurd h hwa
          · exact absurd h hwb
        · exact Or.inl
      have h0 := hother_cut w hwa hwb
      rw [← card_neighborFinset_eq_degree, hnf, card_neighborFinset_eq_degree]
      omega

/-- Degree-preserving `deleteAddEdge` preserves subcubicness. -/
theorem deleteAddEdge_isSubcubic (G : SimpleGraph V) [G.LocallyFinite]
    {D : Finset V} {a b : ↑(D : Set V)ᶜ} {hab : a ≠ b}
    [(deleteAddEdge G D a b hab).LocallyFinite]
    (hsub : IsSubcubic G)
    (hdeg : ∀ w : ↑(D : Set V)ᶜ, (deleteAddEdge G D a b hab).degree w = G.degree w.1) :
    IsSubcubic (deleteAddEdge G D a b hab) :=
  (isSubcubic_def _).mpr fun w ↦ by
    rw [hdeg w]
    exact (isSubcubic_def G).mp hsub w.1

/-- Weight conservation for degree-preserving `deleteAddEdge`:
`graphWeight G = graphWeight (deleteAddEdge G D a b hab) + setWeight G D`. -/
theorem deleteAddEdge_graphWeight (G : SimpleGraph V) [Fintype V] [G.LocallyFinite]
    {D : Finset V} {a b : ↑(D : Set V)ᶜ} {hab : a ≠ b}
    [Fintype ↑(D : Set V)ᶜ] [(deleteAddEdge G D a b hab).LocallyFinite]
    (hdeg : ∀ w : ↑(D : Set V)ᶜ, (deleteAddEdge G D a b hab).degree w = G.degree w.1) :
    graphWeight G = graphWeight (deleteAddEdge G D a b hab) + setWeight G D := by
  classical
  rw [graphWeight_def, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun v ↦ v ∈ D),
    add_comm]
  congr 1
  · rw [graphWeight_def]
    refine Finset.sum_bij (fun v hv ↦ (⟨v, (Finset.mem_filter.mp hv).2⟩ : ↑(D : Set V)ᶜ))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun ⟨v, hv⟩ _ ↦ ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩, rfl⟩)
      (fun v hv ↦ by simp [vertexWeight_def, hdeg ⟨v, (Finset.mem_filter.mp hv).2⟩])
  · simp [setWeight_def]

end DeleteAddEdge

/-! ### 3. Adjacent Pendant-Bearing $3$-Vertices Surgery -/

namespace IsMinimalCounterexample

variable {V : Type*}

private lemma case1_lift_of_mem [DecidableEq V] {G : SimpleGraph V} [G.LocallyFinite]
    {u₁ u₂ v₁ v₂ x y : V}
    (hNu₁ : G.neighborFinset u₁ = {v₁, u₂, x})
    (hNu₂ : G.neighborFinset u₂ = {v₂, y, u₁})
    (hdv₁ : G.degree v₁ = 1) (hdu₁ : G.degree u₁ = 3)
    {S₀ : Finset V}
    (hS₀_disj : ∀ z ∈ S₀, z ∉ ({u₁, u₂, v₁, v₂} : Finset V))
    (hS₀_indep : G.IsIndepSet (S₀ : Set V))
    (hS₀_dom : ∀ w : V, w ∉ ({u₁, u₂, v₁, v₂} : Finset V) → w ≠ x → w ≠ y →
      w ∈ S₀ ∨ ∃ s ∈ S₀, G.Adj w s)
    (hx_mem : x ∈ S₀) (hy_not : y ∉ S₀) :
    ∃ S : Finset V, G.IsIndepDominatingSet (S : Set V) ∧ S.card = S₀.card + 2 := by
  have hu₁v₁ : G.Adj u₁ v₁ := (mem_neighborFinset _ _ _).mp (by rw [hNu₁]; simp)
  have hu₁u₂ : G.Adj u₁ u₂ := (mem_neighborFinset _ _ _).mp (by rw [hNu₁]; simp)
  have hu₂v₂ : G.Adj u₂ v₂ := (mem_neighborFinset _ _ _).mp (by rw [hNu₂]; simp)
  have hu₂y : G.Adj u₂ y := (mem_neighborFinset _ _ _).mp (by rw [hNu₂]; simp)
  have hNv₁ : G.neighborFinset v₁ = {u₁} :=
    neighborFinset_eq_singleton_of_degree_one hdv₁ hu₁v₁.symm
  have ⟨hv₁u₂, _, _⟩ := ne_of_card_triple (a := v₁) (b := u₂) (c := x)
    (by rw [← hNu₁, card_neighborFinset_eq_degree, hdu₁])
  have hnot_u₂v₁ : ¬ G.Adj u₂ v₁ := by
    intro hadj
    have hmem : u₂ ∈ G.neighborFinset v₁ := (mem_neighborFinset _ _ _).mpr hadj.symm
    rw [hNv₁, Finset.mem_singleton] at hmem
    exact hu₁u₂.ne.symm hmem
  let S : Finset V := insert v₁ (insert u₂ S₀)
  refine ⟨S, (G.isIndepDominatingSet_iff _).mpr ⟨?_, ?_⟩, ?_⟩
  · intro a ha b hb hab hadj
    simp only [S, Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at ha hb
    have hcheck_v₁ : ∀ z, z = u₂ ∨ z ∈ S₀ → ¬ G.Adj v₁ z := by
      intro z hz h
      have hz' : z ∈ G.neighborFinset v₁ := (mem_neighborFinset _ _ _).mpr h
      rw [hNv₁, Finset.mem_singleton] at hz'
      rcases hz with h' | h'
      · exact hu₁u₂.ne (hz'.symm.trans h')
      · exact hS₀_disj z h' (by simp [hz'])
    have hcheck_u₂ : ∀ z ∈ S₀, ¬ G.Adj u₂ z := by
      intro z hz h
      have hz' : z ∈ G.neighborFinset u₂ := (mem_neighborFinset _ _ _).mpr h
      rw [hNu₂] at hz'
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz'
      rcases hz' with h1 | h1 | h1
      · exact hS₀_disj z hz (by simp [h1])
      · exact hy_not (h1 ▸ hz)
      · exact hS₀_disj z hz (by simp [h1])
    rcases ha with ha | ha | haS
    · rcases hb with hb | hb | hbS
      · exact hab (ha.trans hb.symm)
      · exact hcheck_v₁ b (Or.inl hb) (ha ▸ hadj)
      · exact hcheck_v₁ b (Or.inr hbS) (ha ▸ hadj)
    · rcases hb with hb | hb | hbS
      · exact hnot_u₂v₁ (ha ▸ hb ▸ hadj)
      · exact hab (ha.trans hb.symm)
      · exact hcheck_u₂ b hbS (ha ▸ hadj)
    · rcases hb with hb | hb | hbS
      · exact hcheck_v₁ a (Or.inr haS) (hb ▸ hadj.symm)
      · exact hcheck_u₂ a haS (hb ▸ hadj.symm)
      · exact hS₀_indep haS hbS hab hadj
  · rw [isDominatingSet_iff]
    intro w hwS
    have hw_v₁ : w ≠ v₁ := fun h ↦ hwS (by simp [S, h])
    have hw_u₂ : w ≠ u₂ := fun h ↦ hwS (by simp [S, h])
    have hw_S₀ : w ∉ S₀ := fun h ↦ hwS (by simp [S, h])
    by_cases hwu₁ : w = u₁
    · exact ⟨v₁, by simp [S], hwu₁ ▸ hu₁v₁⟩
    · by_cases hwv₂ : w = v₂
      · exact ⟨u₂, by simp [S], hwv₂ ▸ hu₂v₂.symm⟩
      · by_cases hwx : w = x
        · exact absurd (hwx ▸ hx_mem) hw_S₀
        · by_cases hwy : w = y
          · exact ⟨u₂, by simp [S], hwy ▸ hu₂y.symm⟩
          · have hwD : w ∉ ({u₁, u₂, v₁, v₂} : Finset V) := by
              simp [hwu₁, hw_u₂, hw_v₁, hwv₂]
            rcases hS₀_dom w hwD hwx hwy with h | ⟨s, hs, hadj⟩
            · exact absurd h hw_S₀
            · exact ⟨s, by simp [S, hs], hadj⟩
  · have hu₂_not : u₂ ∉ S₀ := fun h ↦ hS₀_disj u₂ h (by simp)
    have hv₁_not : v₁ ∉ insert u₂ S₀ := by
      rw [Finset.mem_insert]
      rintro (rfl | h)
      · exact hv₁u₂ rfl
      · exact hS₀_disj v₁ h (by simp)
    rw [Finset.card_insert_of_notMem hv₁_not, Finset.card_insert_of_notMem hu₂_not]

/-- In a minimal counterexample, if adjacent $3$-vertices `u₁, u₂` each have a $1$-neighbor
`v₁, v₂` and distinct third neighbors `x ≠ y`, then `x` and `y` are joined by a $3$-edge path in
`G - {u₁, u₂, v₁, v₂}` (forming a $6$-cycle through `u₁, u₂`). -/
theorem case1_exists_six_cycle [Fintype V] [DecidableEq V] {G : SimpleGraph V} [G.LocallyFinite]
    (hG : IsMinimalCounterexample G) {u₁ u₂ v₁ v₂ x y : V}
    (hNu₁ : G.neighborFinset u₁ = {v₁, u₂, x})
    (hNu₂ : G.neighborFinset u₂ = {v₂, y, u₁})
    (hdu₁ : G.degree u₁ = 3) (hdu₂ : G.degree u₂ = 3)
    (hdv₁ : G.degree v₁ = 1) (hdv₂ : G.degree v₂ = 1)
    (hxy : x ≠ y) :
    ∃ x₁ y₁ : V, x₁ ∉ ({u₁, u₂, v₁, v₂} : Finset V) ∧ y₁ ∉ ({u₁, u₂, v₁, v₂} : Finset V) ∧
      x₁ ≠ x ∧ x₁ ≠ y ∧ y₁ ≠ x ∧ y₁ ≠ y ∧ x₁ ≠ y₁ ∧
      G.Adj x x₁ ∧ G.Adj x₁ y₁ ∧ G.Adj y₁ y := by
  classical
  have hu₁v₁ : G.Adj u₁ v₁ := (mem_neighborFinset _ _ _).mp (by rw [hNu₁]; simp)
  have hu₁u₂ : G.Adj u₁ u₂ := (mem_neighborFinset _ _ _).mp (by rw [hNu₁]; simp)
  have hu₁x : G.Adj u₁ x := (mem_neighborFinset _ _ _).mp (by rw [hNu₁]; simp)
  have hu₂v₂ : G.Adj u₂ v₂ := (mem_neighborFinset _ _ _).mp (by rw [hNu₂]; simp)
  have hu₂y : G.Adj u₂ y := (mem_neighborFinset _ _ _).mp (by rw [hNu₂]; simp)
  have hNv₁ : G.neighborFinset v₁ = {u₁} :=
    neighborFinset_eq_singleton_of_degree_one hdv₁ hu₁v₁.symm
  have hNv₂ : G.neighborFinset v₂ = {u₂} :=
    neighborFinset_eq_singleton_of_degree_one hdv₂ hu₂v₂.symm
  have ⟨hv₁u₂, hv₁x, hu₂x⟩ := ne_of_card_triple (a := v₁) (b := u₂) (c := x)
    (by rw [← hNu₁, card_neighborFinset_eq_degree, hdu₁])
  have ⟨hv₂y, hv₂u₁, hyu₁⟩ := ne_of_card_triple (a := v₂) (b := y) (c := u₁)
    (by rw [← hNu₂, card_neighborFinset_eq_degree, hdu₂])
  have hu₁u₂_ne : u₁ ≠ u₂ := hu₁u₂.ne
  have hv₁u₁ : v₁ ≠ u₁ := hu₁v₁.ne.symm
  have hv₂u₂ : v₂ ≠ u₂ := hu₂v₂.ne.symm
  have hv₁v₂ : v₁ ≠ v₂ := by
    rintro rfl
    have hmem : u₂ ∈ G.neighborFinset v₁ := (mem_neighborFinset _ _ _).mpr hu₂v₂.symm
    rw [hNv₁, Finset.mem_singleton] at hmem
    exact hu₁u₂_ne hmem.symm
  have hxv₂ : x ≠ v₂ := by
    intro h
    have hmem : u₁ ∈ G.neighborFinset v₂ := (mem_neighborFinset _ _ _).mpr (h ▸ hu₁x).symm
    rw [hNv₂, Finset.mem_singleton] at hmem
    exact hu₁u₂_ne hmem
  have hyv₁ : y ≠ v₁ := by
    intro h
    have hmem : u₂ ∈ G.neighborFinset v₁ := (mem_neighborFinset _ _ _).mpr (h ▸ hu₂y).symm
    rw [hNv₁, Finset.mem_singleton] at hmem
    exact hu₁u₂_ne hmem.symm
  have hnotadj_xy : ¬ G.Adj x y := fun h ↦
    not_two_common_neighbors_of_isC4Free hG.isC4Free hyu₁.symm hu₂x
      hu₁u₂ hu₂y.symm hu₁x h.symm
  let D : Finset V := {u₁, u₂, v₁, v₂}
  have hxD : x ∉ D := by
    simp [D, hu₁x.ne.symm, hu₂x.symm, hv₁x.symm, hxv₂]
  have hyD : y ∉ D := by
    simp [D, hyu₁, hu₂y.ne.symm, hyv₁, hv₂y.symm]
  let a : ↑(D : Set V)ᶜ := ⟨x, hxD⟩
  let b : ↑(D : Set V)ᶜ := ⟨y, hyD⟩
  have hab : a ≠ b := fun h ↦ hxy (congrArg Subtype.val h)
  by_contra hno
  let G' := deleteAddEdge G D a b hab
  have hfree' : IsC4Free G' := by
    refine deleteAddEdge_isC4Free hG.isC4Free ?_
    intro u v hua hub hva hvb huv h1 h2 h3
    exact hno ⟨u.1, v.1, u.2, v.2, fun h ↦ hua (Subtype.ext h), fun h ↦ hub (Subtype.ext h),
      fun h ↦ hva (Subtype.ext h), fun h ↦ hvb (Subtype.ext h),
      fun h ↦ huv (Subtype.ext h), h1, h2, h3⟩
  have hcut_w : ∀ w : ↑(D : Set V)ᶜ,
      G.neighborFinset w.1 ∩ D =
        if w = a then {u₁} else if w = b then {u₂} else ∅ := by
    intro w
    have hne_v₁ : ¬ G.Adj w.1 v₁ := by
      intro h
      have hmem : w.1 ∈ G.neighborFinset v₁ := (mem_neighborFinset _ _ _).mpr h.symm
      rw [hNv₁, Finset.mem_singleton] at hmem
      exact w.2 (by simp [D, hmem])
    have hne_v₂ : ¬ G.Adj w.1 v₂ := by
      intro h
      have hmem : w.1 ∈ G.neighborFinset v₂ := (mem_neighborFinset _ _ _).mpr h.symm
      rw [hNv₂, Finset.mem_singleton] at hmem
      exact w.2 (by simp [D, hmem])
    have hiff_u₁ : G.Adj w.1 u₁ ↔ w = a := by
      constructor
      · intro h
        have hmem : w.1 ∈ G.neighborFinset u₁ := (mem_neighborFinset _ _ _).mpr h.symm
        rw [hNu₁] at hmem
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with h1 | h1 | h1
        · exact absurd (by simp [D, h1]) w.2
        · exact absurd (by simp [D, h1]) w.2
        · exact Subtype.ext h1
      · rintro rfl; exact hu₁x.symm
    have hiff_u₂ : G.Adj w.1 u₂ ↔ w = b := by
      constructor
      · intro h
        have hmem : w.1 ∈ G.neighborFinset u₂ := (mem_neighborFinset _ _ _).mpr h.symm
        rw [hNu₂] at hmem
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with h1 | h1 | h1
        · exact absurd (by simp [D, h1]) w.2
        · exact Subtype.ext h1
        · exact absurd (by simp [D, h1]) w.2
      · rintro rfl; exact hu₂y.symm
    split_ifs with hwa hwb
    · ext z
      simp only [Finset.mem_inter, mem_neighborFinset, Finset.mem_singleton]
      constructor
      · rintro ⟨hadj, hzD⟩
        simp only [D, Finset.mem_insert, Finset.mem_singleton] at hzD
        rcases hzD with rfl | rfl | rfl | rfl
        · rfl
        · exact absurd (hwa.symm.trans (hiff_u₂.mp hadj)) hab
        · exact absurd hadj hne_v₁
        · exact absurd hadj hne_v₂
      · rintro rfl
        exact ⟨hiff_u₁.mpr hwa, by simp [D]⟩
    · ext z
      simp only [Finset.mem_inter, mem_neighborFinset, Finset.mem_singleton]
      constructor
      · rintro ⟨hadj, hzD⟩
        simp only [D, Finset.mem_insert, Finset.mem_singleton] at hzD
        rcases hzD with rfl | rfl | rfl | rfl
        · exact absurd (hiff_u₁.mp hadj) hwa
        · rfl
        · exact absurd hadj hne_v₁
        · exact absurd hadj hne_v₂
      · rintro rfl
        exact ⟨hiff_u₂.mpr hwb, by simp [D]⟩
    · ext z
      simp only [Finset.mem_inter, mem_neighborFinset, Finset.notMem_empty, iff_false, not_and]
      intro hadj hzD
      simp only [D, Finset.mem_insert, Finset.mem_singleton] at hzD
      rcases hzD with rfl | rfl | rfl | rfl
      · exact hwa (hiff_u₁.mp hadj)
      · exact hwb (hiff_u₂.mp hadj)
      · exact hne_v₁ hadj
      · exact hne_v₂ hadj
  have hdeg' : ∀ w : ↑(D : Set V)ᶜ, G'.degree w = G.degree w.1 :=
    deleteAddEdge_degree_eq G hnotadj_xy
      (by rw [cutNeighborCount_def, hcut_w a]; simp)
      (by rw [cutNeighborCount_def, hcut_w b]; simp [hab.symm])
      (fun w hwa hwb ↦ by rw [cutNeighborCount_def, hcut_w w]; simp [hwa, hwb])
  have hD_card : D.card = 4 := by
    have h1 : u₁ ∉ ({u₂, v₁, v₂} : Finset V) := by simp [hu₁u₂_ne, hv₁u₁.symm, hv₂u₁.symm]
    have h2 : u₂ ∉ ({v₁, v₂} : Finset V) := by simp [hv₁u₂.symm, hv₂u₂.symm]
    simp only [D]
    rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2, Finset.card_pair hv₁v₂]
  have hih := hG.ih G' (deleteAddEdge_isSubcubic G hG.isSubcubic hdeg') hfree'
    (deleteAddEdge_card_add_edgeSet_lt (by omega))
  have hwD : setWeight G D = 28 := by
    have h1 : u₁ ∉ ({u₂, v₁, v₂} : Finset V) := by simp [hu₁u₂_ne, hv₁u₁.symm, hv₂u₁.symm]
    have h2 : u₂ ∉ ({v₁, v₂} : Finset V) := by simp [hv₁u₂.symm, hv₂u₂.symm]
    have h3 : v₁ ∉ ({v₂} : Finset V) := by simp [hv₁v₂]
    simp only [D]
    rw [setWeight_insert_of_notMem G h1, setWeight_insert_of_notMem G h2,
      setWeight_insert_of_notMem G h3, setWeight_singleton,
      vertexWeight_of_degree_three hdu₁, vertexWeight_of_degree_three hdu₂,
      vertexWeight_of_degree_one hdv₁, vertexWeight_of_degree_one hdv₂]
  have hw_eq : graphWeight G = graphWeight G' + 28 := by
    rw [deleteAddEdge_graphWeight G hdeg', hwD]
  obtain ⟨S', hS', hS'_card⟩ := G'.exists_isIndepDominatingSet_card_eq_indepDominationNumber
  let S₀ : Finset V := S'.map ⟨Subtype.val, Subtype.val_injective⟩
  have hS₀_card : S₀.card = G'.indepDominationNumber := by
    rw [Finset.card_map, hS'_card]
  have hS₀_mem : ∀ w : ↑(D : Set V)ᶜ, w.1 ∈ S₀ ↔ w ∈ S' := fun w ↦ by simp [S₀]
  have hS₀_disj : ∀ z ∈ S₀, z ∉ D := by
    intro z hz
    obtain ⟨w, _, rfl⟩ := Finset.mem_map.mp hz
    exact w.2
  have hS₀_indep : G.IsIndepSet (S₀ : Set V) := by
    intro z₁ hz₁ z₂ hz₂ hne hadj
    obtain ⟨w₁, hw₁, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hz₁)
    obtain ⟨w₂, hw₂, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hz₂)
    exact hS'.isIndepSet hw₁ hw₂ (fun h ↦ hne (congrArg Subtype.val h)) (Or.inl hadj)
  have hS₀_dom : ∀ w : V, w ∉ D → w ≠ x → w ≠ y → w ∈ S₀ ∨ ∃ s ∈ S₀, G.Adj w s := by
    intro w hwD hwx hwy
    by_cases hwS : (⟨w, hwD⟩ : ↑(D : Set V)ᶜ) ∈ S'
    · exact Or.inl ((hS₀_mem ⟨w, hwD⟩).mpr hwS)
    · obtain ⟨s, hs, hadj⟩ := (isDominatingSet_iff G' _).mp hS'.isDominatingSet ⟨w, hwD⟩ hwS
      rw [deleteAddEdge_adj] at hadj
      rcases hadj with hGadj | ⟨h, _⟩ | ⟨h, _⟩
      · exact Or.inr ⟨s.1, (hS₀_mem s).mpr hs, hGadj⟩
      · exact absurd (congrArg Subtype.val h) hwx
      · exact absurd (congrArg Subtype.val h) hwy
  have hi_le : G.indepDominationNumber ≤ G'.indepDominationNumber + 2 := by
    by_cases haS : a ∈ S'
    · have hbS : b ∉ S' := fun hb ↦
        hS'.isIndepSet haS hb hab (Or.inr (Or.inl ⟨rfl, rfl⟩))
      obtain ⟨S, hS, hScard⟩ := case1_lift_of_mem hNu₁ hNu₂ hdv₁ hdu₁
        hS₀_disj hS₀_indep hS₀_dom ((hS₀_mem a).mpr haS) (fun h ↦ hbS ((hS₀_mem b).mp h))
      have := G.indepDominationNumber_le_of_isIndepDominatingSet hS
      omega
    · by_cases hbS : b ∈ S'
      · have hNu₁' : G.neighborFinset u₁ = {v₁, x, u₂} := by rw [hNu₁]; ext; simp; tauto
        have hNu₂' : G.neighborFinset u₂ = {v₂, u₁, y} := by rw [hNu₂]; ext; simp; tauto
        have hD_sym : ({u₂, u₁, v₂, v₁} : Finset V) = D := by ext; simp [D]; tauto
        obtain ⟨S, hS, hScard⟩ := case1_lift_of_mem hNu₂' hNu₁' hdv₂ hdu₂
          (fun z hz ↦ by rw [hD_sym]; exact hS₀_disj z hz) hS₀_indep
          (fun w hw hwy hwx ↦ hS₀_dom w (by rwa [← hD_sym]) hwx hwy)
          ((hS₀_mem b).mpr hbS) (fun h ↦ haS ((hS₀_mem a).mp h))
        have := G.indepDominationNumber_le_of_isIndepDominatingSet hS
        omega
      · let S : Finset V := insert v₁ (insert v₂ S₀)
        have hS_indep : G.IsIndepSet (S : Set V) := by
          intro p hp q hq hpq hadj
          simp only [S, Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hp hq
          have hv₁_no : ∀ z, z = v₂ ∨ z ∈ S₀ → ¬ G.Adj v₁ z := by
            intro z hz h
            have hz' : z ∈ G.neighborFinset v₁ := (mem_neighborFinset _ _ _).mpr h
            rw [hNv₁, Finset.mem_singleton] at hz'
            rcases hz with h' | h'
            · exact hv₂u₁ (h'.symm.trans hz')
            · exact hS₀_disj z h' (by simp [D, hz'])
          have hv₂_no : ∀ z ∈ S₀, ¬ G.Adj v₂ z := by
            intro z hz h
            have hz' : z ∈ G.neighborFinset v₂ := (mem_neighborFinset _ _ _).mpr h
            rw [hNv₂, Finset.mem_singleton] at hz'
            exact hS₀_disj z hz (by simp [D, hz'])
          rcases hp with hp | hp | hpS
          · rcases hq with hq | hq | hqS
            · exact hpq (hp.trans hq.symm)
            · exact hv₁_no q (Or.inl hq) (hp ▸ hadj)
            · exact hv₁_no q (Or.inr hqS) (hp ▸ hadj)
          · rcases hq with hq | hq | hqS
            · exact hv₁_no p (Or.inl hp) (hq ▸ hadj.symm)
            · exact hpq (hp.trans hq.symm)
            · exact hv₂_no q hqS (hp ▸ hadj)
          · rcases hq with hq | hq | hqS
            · exact hv₁_no p (Or.inr hpS) (hq ▸ hadj.symm)
            · exact hv₂_no p hpS (hq ▸ hadj.symm)
            · exact hS₀_indep hpS hqS hpq hadj
        have hS_dom : G.IsDominatingSet (S : Set V) := by
          rw [isDominatingSet_iff]
          intro w hwS
          have hw_v₁ : w ≠ v₁ := fun h ↦ hwS (by simp [S, h])
          have hw_v₂ : w ≠ v₂ := fun h ↦ hwS (by simp [S, h])
          have hw_S₀ : w ∉ S₀ := fun h ↦ hwS (by simp [S, h])
          by_cases hwu₁ : w = u₁
          · exact ⟨v₁, by simp [S], hwu₁ ▸ hu₁v₁⟩
          · by_cases hwu₂ : w = u₂
            · exact ⟨v₂, by simp [S], hwu₂ ▸ hu₂v₂⟩
            · have hwD : w ∉ D := by simp [D, hwu₁, hwu₂, hw_v₁, hw_v₂]
              have hwS' : (⟨w, hwD⟩ : ↑(D : Set V)ᶜ) ∉ S' := fun h ↦
                hw_S₀ ((hS₀_mem ⟨w, hwD⟩).mpr h)
              obtain ⟨s, hs, hadj⟩ :=
                (isDominatingSet_iff G' _).mp hS'.isDominatingSet ⟨w, hwD⟩ hwS'
              rw [deleteAddEdge_adj] at hadj
              rcases hadj with hGadj | ⟨_, rfl⟩ | ⟨_, rfl⟩
              · exact ⟨s.1, by simp [S, (hS₀_mem s).mpr hs], hGadj⟩
              · exact absurd hs hbS
              · exact absurd hs haS
        have hv₂_not : v₂ ∉ S₀ := fun h ↦ hS₀_disj v₂ h (by simp [D])
        have hv₁_not : v₁ ∉ insert v₂ S₀ := by
          rw [Finset.mem_insert]
          rintro (rfl | h)
          · exact hv₁v₂ rfl
          · exact hS₀_disj v₁ h (by simp [D])
        have hScard : S.card = S₀.card + 2 := by
          rw [Finset.card_insert_of_notMem hv₁_not, Finset.card_insert_of_notMem hv₂_not]
        have := G.indepDominationNumber_le_of_isIndepDominatingSet
          ((G.isIndepDominatingSet_iff _).mpr ⟨hS_indep, hS_dom⟩)
        omega
  have hlt := hG.lt_fourteen_mul_indepDominationNumber
  omega

/-! ### 4. Pendant-Bearing $3$-Vertex Attached to Two $5$-Cycle Configurations -/

private lemma case2_1_no_edge_between [DecidableEq V] {G : SimpleGraph V} [G.LocallyFinite]
    (hfree : IsC4Free G) {u₁ x u₂ a a_other a' a'_other b b' : V}
    (hu₁x : G.Adj u₁ x) (hu₁u₂ : G.Adj u₁ u₂) (hxu₂ : x ≠ u₂)
    (hxa : G.Adj x a) (hxa_o : G.Adj x a_other) (ha_o_u₁ : a_other ≠ u₁)
    (hNa : G.neighborFinset a = {x, a'}) (hNa_o : G.neighborFinset a_other = {x, a'_other})
    (hNb : G.neighborFinset b = {u₂, b'})
    (hnot_aa_o : ¬ G.Adj a a_other) (hadj_a' : G.Adj a' a'_other)
    (hbx : b ≠ x) (hau₂ : a ≠ u₂)
    (hab : G.Adj a b) : False := by
  have hb_mem : b ∈ G.neighborFinset a := (mem_neighborFinset _ _ _).mpr hab
  rw [hNa, Finset.mem_insert, Finset.mem_singleton] at hb_mem
  have ha'_eq : a' = b := by
    rcases hb_mem with rfl | h
    · exact absurd rfl hbx
    · exact h.symm
  have ha_mem : a ∈ G.neighborFinset b := (mem_neighborFinset _ _ _).mpr hab.symm
  rw [hNb, Finset.mem_insert, Finset.mem_singleton] at ha_mem
  have hb'_eq : b' = a := by
    rcases ha_mem with rfl | h
    · exact absurd rfl hau₂
    · exact h.symm
  have ha'_o_mem : a'_other ∈ G.neighborFinset b :=
    (mem_neighborFinset _ _ _).mpr (ha'_eq ▸ hadj_a')
  rw [hNb, hb'_eq, Finset.mem_insert, Finset.mem_singleton] at ha'_o_mem
  have ha_o_a'_o : G.Adj a_other a'_other :=
    (mem_neighborFinset _ _ _).mp (by rw [hNa_o]; simp)
  rcases ha'_o_mem with h1 | h1
  · exact not_two_common_neighbors_of_isC4Free hfree hxu₂ ha_o_u₁.symm
      hu₁x.symm hu₁u₂.symm hxa_o (h1 ▸ ha_o_a'_o).symm
  · exact hnot_aa_o (h1 ▸ ha_o_a'_o).symm

private lemma case2_1_lift_of_mem [DecidableEq V] {G : SimpleGraph V} [G.LocallyFinite]
    {u₁ v₁ p q p₁ p₂ p'₁ p'₂ : V}
    (hNu₁ : G.neighborFinset u₁ = {v₁, p, q})
    (hdu₁ : G.degree u₁ = 3) (hdv₁ : G.degree v₁ = 1)
    (hdp : G.degree p = 3) (hdq : G.degree q = 3)
    (hNp : G.neighborFinset p = {u₁, p₁, p₂})
    (hdp₁ : G.degree p₁ = 2) (hdp₂ : G.degree p₂ = 2)
    (hNp₁p₂ : ¬ G.Adj p₁ p₂)
    (hNp₁ : G.neighborFinset p₁ = {p, p'₁}) (hNp₂ : G.neighborFinset p₂ = {p, p'₂})
    (hdp'₁ : G.degree p'₁ = 2) (hp'adj : G.Adj p'₁ p'₂)
    {S₀ : Finset V}
    (hS₀_disj : ∀ z ∈ S₀, z ∉ ({u₁, v₁} : Finset V))
    (hS₀_indep : G.IsIndepSet (S₀ : Set V))
    (hS₀_dom : ∀ w : V, w ∉ ({u₁, v₁} : Finset V) → w ≠ p → w ≠ q →
      w ∈ S₀ ∨ ∃ s ∈ S₀, G.Adj w s)
    (hp_mem : p ∈ S₀) (hq_not : q ∉ S₀) :
    ∃ S : Finset V, G.IsIndepDominatingSet (S : Set V) ∧ S.card = S₀.card + 1 := by
  have hu₁v₁ : G.Adj u₁ v₁ := (mem_neighborFinset _ _ _).mp (by rw [hNu₁]; simp)
  have hu₁p : G.Adj u₁ p := (mem_neighborFinset _ _ _).mp (by rw [hNu₁]; simp)
  have hu₁q : G.Adj u₁ q := (mem_neighborFinset _ _ _).mp (by rw [hNu₁]; simp)
  have hpp₁ : G.Adj p p₁ := (mem_neighborFinset _ _ _).mp (by rw [hNp]; simp)
  have hpp₂ : G.Adj p p₂ := (mem_neighborFinset _ _ _).mp (by rw [hNp]; simp)
  have hp₁p'₁ : G.Adj p₁ p'₁ := (mem_neighborFinset _ _ _).mp (by rw [hNp₁]; simp)
  have hp₂p'₂ : G.Adj p₂ p'₂ := (mem_neighborFinset _ _ _).mp (by rw [hNp₂]; simp)
  have hp_ne_p'₁ : p ≠ p'₁ := ne_of_card_pair (by rw [← hNp₁, card_neighborFinset_eq_degree, hdp₁])
  have hp_ne_p'₂ : p ≠ p'₂ := ne_of_card_pair (by rw [← hNp₂, card_neighborFinset_eq_degree, hdp₂])
  have hp₁_not_S₀ : p₁ ∉ S₀ := fun h ↦
    hS₀_indep hp_mem h hpp₁.ne hpp₁
  have hp₂_not_S₀ : p₂ ∉ S₀ := fun h ↦
    hS₀_indep hp_mem h hpp₂.ne hpp₂
  have hp₁_ne_p'₂ : p₁ ≠ p'₂ := fun h ↦ hNp₁p₂ (h ▸ hp₂p'₂.symm)
  have hNp'₁ : G.neighborFinset p'₁ = {p₁, p'₂} :=
    neighborFinset_eq_pair_of_degree_two hdp'₁ hp₁_ne_p'₂ hp₁p'₁.symm hp'adj
  have hp'₁_dom : p'₁ ∈ S₀ ∨ p'₂ ∈ S₀ := by
    have hnotD : p'₁ ∉ ({u₁, v₁} : Finset V) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨by rintro rfl; omega, by rintro rfl; omega⟩
    have hneq : p'₁ ≠ q := by rintro rfl; omega
    rcases hS₀_dom p'₁ hnotD hp_ne_p'₁.symm hneq with h | ⟨s, hs, hadj⟩
    · exact Or.inl h
    · have hs' : s ∈ G.neighborFinset p'₁ := (mem_neighborFinset _ _ _).mpr hadj
      rw [hNp'₁, Finset.mem_insert, Finset.mem_singleton] at hs'
      rcases hs' with rfl | rfl
      · exact absurd hs hp₁_not_S₀
      · exact Or.inr hs
  have hswap : ∀ {r r_o r' r'_o : V},
      G.neighborFinset p = {u₁, r, r_o} →
      G.degree r = 2 →
      G.neighborFinset r = {p, r'} → G.neighborFinset r_o = {p, r'_o} →
      r ∉ S₀ → r' ∉ S₀ → r'_o ∈ S₀ → p ≠ r'_o →
      ∃ S : Finset V, G.IsIndepDominatingSet (S : Set V) ∧ S.card = S₀.card + 1 := by
    intro r r_o r' r'_o hNp' hdr hNr hNr_o hr_not hr'_not hr'_o_mem hp_ne_r'_o
    have hr_u₁ : r ≠ u₁ := by rintro rfl; omega
    have hr_not_u₁ : ¬ G.Adj r u₁ := by
      intro hadj
      have hmem : r ∈ G.neighborFinset u₁ := (mem_neighborFinset _ _ _).mpr hadj.symm
      rw [hNu₁] at hmem
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl | rfl <;> omega
    have hro_r'_o : G.Adj r_o r'_o := (mem_neighborFinset _ _ _).mp (by rw [hNr_o]; simp)
    let T : Finset V := S₀.erase p
    let S : Finset V := insert u₁ (insert r T)
    refine ⟨S, (G.isIndepDominatingSet_iff _).mpr ⟨?_, ?_⟩, ?_⟩
    · intro a ha b hb hab hadj
      simp only [S, Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at ha hb
      have hu₁_no : ∀ z ∈ T, ¬ G.Adj u₁ z := by
        intro z hz h
        have hz' : z ∈ G.neighborFinset u₁ := (mem_neighborFinset _ _ _).mpr h
        rw [hNu₁] at hz'
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz'
        have hzS : z ∈ S₀ := Finset.mem_of_mem_erase hz
        have hzp : z ≠ p := Finset.ne_of_mem_erase hz
        rcases hz' with h1 | h1 | h1
        · exact hS₀_disj z hzS (by simp [h1])
        · exact hzp h1
        · exact hq_not (h1 ▸ hzS)
      have hr_no : ∀ z ∈ T, ¬ G.Adj r z := by
        intro z hz h
        have hz' : z ∈ G.neighborFinset r := (mem_neighborFinset _ _ _).mpr h
        rw [hNr, Finset.mem_insert, Finset.mem_singleton] at hz'
        have hzS : z ∈ S₀ := Finset.mem_of_mem_erase hz
        have hzp : z ≠ p := Finset.ne_of_mem_erase hz
        rcases hz' with h1 | h1
        · exact hzp h1
        · exact hr'_not (h1 ▸ hzS)
      rcases ha with rfl | rfl | haT
      · rcases hb with rfl | rfl | hbT
        · exact hab rfl
        · exact hr_not_u₁ hadj.symm
        · exact hu₁_no b hbT hadj
      · rcases hb with rfl | rfl | hbT
        · exact hr_not_u₁ hadj
        · exact hab rfl
        · exact hr_no b hbT hadj
      · rcases hb with rfl | rfl | hbT
        · exact hu₁_no a haT hadj.symm
        · exact hr_no a haT hadj.symm
        · exact hS₀_indep (Finset.mem_of_mem_erase haT) (Finset.mem_of_mem_erase hbT) hab hadj
    · rw [isDominatingSet_iff]
      intro w hwS
      have hw_u₁ : w ≠ u₁ := fun h ↦ hwS (by simp [S, h])
      have hw_r : w ≠ r := fun h ↦ hwS (by simp [S, h])
      have hw_T : w ∉ T := fun h ↦ hwS (by simp [S, h])
      by_cases hwv₁ : w = v₁
      · exact ⟨u₁, by simp [S], hwv₁ ▸ hu₁v₁.symm⟩
      · by_cases hwp : w = p
        · exact ⟨u₁, by simp [S], hwp ▸ hu₁p.symm⟩
        · by_cases hwq : w = q
          · exact ⟨u₁, by simp [S], hwq ▸ hu₁q.symm⟩
          · by_cases hwro : w = r_o
            · refine ⟨r'_o, ?_, hwro ▸ hro_r'_o⟩
              have : r'_o ∈ T := Finset.mem_erase.mpr ⟨hp_ne_r'_o.symm, hr'_o_mem⟩
              simp [S, this]
            · have hwD : w ∉ ({u₁, v₁} : Finset V) := by simp [hw_u₁, hwv₁]
              rcases hS₀_dom w hwD hwp hwq with hwS₀ | ⟨s, hs, hadj⟩
              · exact absurd (Finset.mem_erase.mpr ⟨hwp, hwS₀⟩) hw_T
              · have hsp : s ≠ p := by
                  intro hsp
                  have hw' : w ∈ G.neighborFinset p :=
                    (mem_neighborFinset _ _ _).mpr (hsp ▸ hadj).symm
                  rw [hNp'] at hw'
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hw'
                  rcases hw' with h1 | h1 | h1
                  · exact hw_u₁ h1
                  · exact hw_r h1
                  · exact hwro h1
                exact ⟨s, by simp [S, T, hsp, hs], hadj⟩
    · have hr_not_T : r ∉ T := fun h ↦ hr_not (Finset.mem_of_mem_erase h)
      have hu₁_not : u₁ ∉ insert r T := by
        rw [Finset.mem_insert]
        rintro (rfl | h)
        · exact hr_u₁ rfl
        · exact hS₀_disj u₁ (Finset.mem_of_mem_erase h) (by simp)
      have hT_card : T.card + 1 = S₀.card := Finset.card_erase_add_one hp_mem
      rw [Finset.card_insert_of_notMem hu₁_not, Finset.card_insert_of_notMem hr_not_T]
      omega
  rcases hp'₁_dom with hp'₁_mem | hp'₂_mem
  · have hp'₂_not : p'₂ ∉ S₀ := fun h ↦ hS₀_indep hp'₁_mem h hp'adj.ne hp'adj
    have hNp' : G.neighborFinset p = {u₁, p₂, p₁} := by rw [hNp]; ext; simp; tauto
    exact hswap hNp' hdp₂ hNp₂ hNp₁ hp₂_not_S₀ hp'₂_not hp'₁_mem hp_ne_p'₁
  · have hp'₁_not : p'₁ ∉ S₀ := fun h ↦ hS₀_indep h hp'₂_mem hp'adj.ne hp'adj
    exact hswap hNp hdp₁ hNp₁ hNp₂ hp₁_not_S₀ hp'₁_not hp'₂_mem hp_ne_p'₂

/-- Eliminates the double $5$-cycle pendant configuration in a minimal counterexample by forming
$G' = (G - \{u_1, v_1\}) + x u_2$. -/
theorem not_case2_1_config [Fintype V] [DecidableEq V] {G : SimpleGraph V} [G.LocallyFinite]
    (hG : IsMinimalCounterexample G) {u₁ v₁ x u₂ x₁ x₂ y₁ y₂ x'₁ x'₂ y'₁ y'₂ : V}
    (hNu₁ : G.neighborFinset u₁ = {v₁, x, u₂})
    (hdu₁ : G.degree u₁ = 3) (hdv₁ : G.degree v₁ = 1)
    (hdx : G.degree x = 3) (hdu₂ : G.degree u₂ = 3)
    (hNxu₂ : ¬ G.Adj x u₂)
    (hNx : G.neighborFinset x = {u₁, x₁, x₂})
    (hNu₂ : G.neighborFinset u₂ = {u₁, y₁, y₂})
    (hdx₁ : G.degree x₁ = 2) (hdx₂ : G.degree x₂ = 2)
    (hdy₁ : G.degree y₁ = 2) (hdy₂ : G.degree y₂ = 2)
    (hNx₁x₂ : ¬ G.Adj x₁ x₂) (hNy₁y₂ : ¬ G.Adj y₁ y₂)
    (hNx₁ : G.neighborFinset x₁ = {x, x'₁}) (hNx₂ : G.neighborFinset x₂ = {x, x'₂})
    (hNy₁ : G.neighborFinset y₁ = {u₂, y'₁}) (hNy₂ : G.neighborFinset y₂ = {u₂, y'₂})
    (hdx'₁ : G.degree x'₁ = 2) (hdy'₁ : G.degree y'₁ = 2)
    (hx'adj : G.Adj x'₁ x'₂) (hy'adj : G.Adj y'₁ y'₂) : False := by
  classical
  have hu₁v₁ : G.Adj u₁ v₁ := (mem_neighborFinset _ _ _).mp (by rw [hNu₁]; simp)
  have hu₁x : G.Adj u₁ x := (mem_neighborFinset _ _ _).mp (by rw [hNu₁]; simp)
  have hu₁u₂ : G.Adj u₁ u₂ := (mem_neighborFinset _ _ _).mp (by rw [hNu₁]; simp)
  have hxx₁ : G.Adj x x₁ := (mem_neighborFinset _ _ _).mp (by rw [hNx]; simp)
  have hxx₂ : G.Adj x x₂ := (mem_neighborFinset _ _ _).mp (by rw [hNx]; simp)
  have hNv₁ : G.neighborFinset v₁ = {u₁} :=
    neighborFinset_eq_singleton_of_degree_one hdv₁ hu₁v₁.symm
  have ⟨hv₁x, hv₁u₂, hxu₂⟩ := ne_of_card_triple (a := v₁) (b := x) (c := u₂)
    (by rw [← hNu₁, card_neighborFinset_eq_degree, hdu₁])
  let D : Finset V := {u₁, v₁}
  have hxD : x ∉ D := by simp [D, hu₁x.ne.symm, hv₁x.symm]
  have hu₂D : u₂ ∉ D := by simp [D, hu₁u₂.ne.symm, hv₁u₂.symm]
  let a : ↑(D : Set V)ᶜ := ⟨x, hxD⟩
  let b : ↑(D : Set V)ᶜ := ⟨u₂, hu₂D⟩
  have hab : a ≠ b := fun h ↦ hxu₂ (congrArg Subtype.val h)
  let G' := deleteAddEdge G D a b hab
  have hfree' : IsC4Free G' := by
    refine deleteAddEdge_isC4Free hG.isC4Free ?_
    intro u v _ _ _ _ _ h1 h2 h3
    have hu_mem : u.1 ∈ G.neighborFinset x := (mem_neighborFinset _ _ _).mpr h1
    rw [hNx] at hu_mem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu_mem
    have hu_u₁ : u.1 ≠ u₁ := fun h ↦ u.2 (by simp [D, h])
    have hu_x12 : u.1 = x₁ ∨ u.1 = x₂ := by
      rcases hu_mem with h | h | h
      · exact absurd h hu_u₁
      · exact Or.inl h
      · exact Or.inr h
    have hv_mem : v.1 ∈ G.neighborFinset u₂ := (mem_neighborFinset _ _ _).mpr h3.symm
    rw [hNu₂] at hv_mem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv_mem
    have hv_u₁ : v.1 ≠ u₁ := fun h ↦ v.2 (by simp [D, h])
    have hv_y12 : v.1 = y₁ ∨ v.1 = y₂ := by
      rcases hv_mem with h | h | h
      · exact absurd h hv_u₁
      · exact Or.inl h
      · exact Or.inr h
    rcases hu_x12 with hux | hux <;> rcases hv_y12 with hvy | hvy
    · exact case2_1_no_edge_between hG.isC4Free hu₁x hu₁u₂ hxu₂ hxx₁ hxx₂
        (by rintro rfl; omega) hNx₁ hNx₂ hNy₁ hNx₁x₂ hx'adj
        (by rintro rfl; omega) (by rintro rfl; omega) (hux ▸ hvy ▸ h2)
    · exact case2_1_no_edge_between hG.isC4Free hu₁x hu₁u₂ hxu₂ hxx₁ hxx₂
        (by rintro rfl; omega) hNx₁ hNx₂ hNy₂ hNx₁x₂ hx'adj
        (by rintro rfl; omega) (by rintro rfl; omega) (hux ▸ hvy ▸ h2)
    · exact case2_1_no_edge_between hG.isC4Free hu₁x hu₁u₂ hxu₂ hxx₂ hxx₁
        (by rintro rfl; omega) hNx₂ hNx₁ hNy₁ (fun h ↦ hNx₁x₂ h.symm) hx'adj.symm
        (by rintro rfl; omega) (by rintro rfl; omega) (hux ▸ hvy ▸ h2)
    · exact case2_1_no_edge_between hG.isC4Free hu₁x hu₁u₂ hxu₂ hxx₂ hxx₁
        (by rintro rfl; omega) hNx₂ hNx₁ hNy₂ (fun h ↦ hNx₁x₂ h.symm) hx'adj.symm
        (by rintro rfl; omega) (by rintro rfl; omega) (hux ▸ hvy ▸ h2)
  have hcut_w : ∀ w : ↑(D : Set V)ᶜ,
      G.neighborFinset w.1 ∩ D = if w = a ∨ w = b then {u₁} else ∅ := by
    intro w
    have hne_v₁ : ¬ G.Adj w.1 v₁ := by
      intro h
      have hmem : w.1 ∈ G.neighborFinset v₁ := (mem_neighborFinset _ _ _).mpr h.symm
      rw [hNv₁, Finset.mem_singleton] at hmem
      exact w.2 (by simp [D, hmem])
    have hiff_u₁ : G.Adj w.1 u₁ ↔ w = a ∨ w = b := by
      constructor
      · intro h
        have hmem : w.1 ∈ G.neighborFinset u₁ := (mem_neighborFinset _ _ _).mpr h.symm
        rw [hNu₁] at hmem
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with h1 | h1 | h1
        · exact absurd (by simp [D, h1]) w.2
        · exact Or.inl (Subtype.ext h1)
        · exact Or.inr (Subtype.ext h1)
      · rintro (rfl | rfl)
        · exact hu₁x.symm
        · exact hu₁u₂.symm
    split_ifs with h
    · ext z
      simp only [Finset.mem_inter, mem_neighborFinset, Finset.mem_singleton]
      constructor
      · rintro ⟨hadj, hzD⟩
        simp only [D, Finset.mem_insert, Finset.mem_singleton] at hzD
        rcases hzD with rfl | rfl
        · rfl
        · exact absurd hadj hne_v₁
      · rintro rfl
        exact ⟨hiff_u₁.mpr h, by simp [D]⟩
    · ext z
      simp only [Finset.mem_inter, mem_neighborFinset, Finset.notMem_empty, iff_false, not_and]
      intro hadj hzD
      simp only [D, Finset.mem_insert, Finset.mem_singleton] at hzD
      rcases hzD with rfl | rfl
      · exact h (hiff_u₁.mp hadj)
      · exact hne_v₁ hadj
  have hdeg' : ∀ w : ↑(D : Set V)ᶜ, G'.degree w = G.degree w.1 :=
    deleteAddEdge_degree_eq G hNxu₂
      (by rw [cutNeighborCount_def, hcut_w a]; simp)
      (by rw [cutNeighborCount_def, hcut_w b]; simp)
      (fun w hwa hwb ↦ by rw [cutNeighborCount_def, hcut_w w]; simp [hwa, hwb])
  have hD_card : D.card = 2 := Finset.card_pair hu₁v₁.ne
  have hih := hG.ih G' (deleteAddEdge_isSubcubic G hG.isSubcubic hdeg') hfree'
    (deleteAddEdge_card_add_edgeSet_lt (by omega))
  have hwD : setWeight G D = 14 := by
    have h1 : u₁ ∉ ({v₁} : Finset V) := by simp [hu₁v₁.ne]
    simp only [D]
    rw [setWeight_insert_of_notMem G h1, setWeight_singleton,
      vertexWeight_of_degree_three hdu₁, vertexWeight_of_degree_one hdv₁]
  have hw_eq : graphWeight G = graphWeight G' + 14 := by
    rw [deleteAddEdge_graphWeight G hdeg', hwD]
  obtain ⟨S', hS', hS'_card⟩ := G'.exists_isIndepDominatingSet_card_eq_indepDominationNumber
  let S₀ : Finset V := S'.map ⟨Subtype.val, Subtype.val_injective⟩
  have hS₀_card : S₀.card = G'.indepDominationNumber := by
    rw [Finset.card_map, hS'_card]
  have hS₀_mem : ∀ w : ↑(D : Set V)ᶜ, w.1 ∈ S₀ ↔ w ∈ S' := fun w ↦ by simp [S₀]
  have hS₀_disj : ∀ z ∈ S₀, z ∉ D := by
    intro z hz
    obtain ⟨w, _, rfl⟩ := Finset.mem_map.mp hz
    exact w.2
  have hS₀_indep : G.IsIndepSet (S₀ : Set V) := by
    intro z₁ hz₁ z₂ hz₂ hne hadj
    obtain ⟨w₁, hw₁, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hz₁)
    obtain ⟨w₂, hw₂, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hz₂)
    exact hS'.isIndepSet hw₁ hw₂ (fun h ↦ hne (congrArg Subtype.val h)) (Or.inl hadj)
  have hS₀_dom : ∀ w : V, w ∉ D → w ≠ x → w ≠ u₂ → w ∈ S₀ ∨ ∃ s ∈ S₀, G.Adj w s := by
    intro w hwD hwx hwu₂
    by_cases hwS : (⟨w, hwD⟩ : ↑(D : Set V)ᶜ) ∈ S'
    · exact Or.inl ((hS₀_mem ⟨w, hwD⟩).mpr hwS)
    · obtain ⟨s, hs, hadj⟩ := (isDominatingSet_iff G' _).mp hS'.isDominatingSet ⟨w, hwD⟩ hwS
      rw [deleteAddEdge_adj] at hadj
      rcases hadj with hGadj | ⟨h, _⟩ | ⟨h, _⟩
      · exact Or.inr ⟨s.1, (hS₀_mem s).mpr hs, hGadj⟩
      · exact absurd (congrArg Subtype.val h) hwx
      · exact absurd (congrArg Subtype.val h) hwu₂
  have hi_le : G.indepDominationNumber ≤ G'.indepDominationNumber + 1 := by
    by_cases haS : a ∈ S'
    · have hbS : b ∉ S' := fun hb ↦
        hS'.isIndepSet haS hb hab (Or.inr (Or.inl ⟨rfl, rfl⟩))
      obtain ⟨S, hS, hScard⟩ := case2_1_lift_of_mem hNu₁ hdu₁ hdv₁ hdx hdu₂ hNx hdx₁ hdx₂
        hNx₁x₂ hNx₁ hNx₂ hdx'₁ hx'adj hS₀_disj hS₀_indep hS₀_dom
        ((hS₀_mem a).mpr haS) (fun h ↦ hbS ((hS₀_mem b).mp h))
      have := G.indepDominationNumber_le_of_isIndepDominatingSet hS
      omega
    · by_cases hbS : b ∈ S'
      · have hNu₁' : G.neighborFinset u₁ = {v₁, u₂, x} := by rw [hNu₁]; ext; simp; tauto
        obtain ⟨S, hS, hScard⟩ := case2_1_lift_of_mem hNu₁' hdu₁ hdv₁ hdu₂ hdx hNu₂ hdy₁ hdy₂
          hNy₁y₂ hNy₁ hNy₂ hdy'₁ hy'adj hS₀_disj hS₀_indep
          (fun w hw hwu₂ hwx ↦ hS₀_dom w hw hwx hwu₂)
          ((hS₀_mem b).mpr hbS) (fun h ↦ haS ((hS₀_mem a).mp h))
        have := G.indepDominationNumber_le_of_isIndepDominatingSet hS
        omega
      · let S : Finset V := insert v₁ S₀
        have hS_indep : G.IsIndepSet (S : Set V) := by
          intro p hp q hq hpq hadj
          simp only [S, Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hp hq
          have hv₁_no : ∀ z ∈ S₀, ¬ G.Adj v₁ z := by
            intro z hz h
            have hz' : z ∈ G.neighborFinset v₁ := (mem_neighborFinset _ _ _).mpr h
            rw [hNv₁, Finset.mem_singleton] at hz'
            exact hS₀_disj z hz (by simp [D, hz'])
          rcases hp with hp | hpS
          · rcases hq with hq | hqS
            · exact hpq (hp.trans hq.symm)
            · exact hv₁_no q hqS (hp ▸ hadj)
          · rcases hq with hq | hqS
            · exact hv₁_no p hpS (hq ▸ hadj.symm)
            · exact hS₀_indep hpS hqS hpq hadj
        have hS_dom : G.IsDominatingSet (S : Set V) := by
          rw [isDominatingSet_iff]
          intro w hwS
          have hw_v₁ : w ≠ v₁ := fun h ↦ hwS (by simp [S, h])
          have hw_S₀ : w ∉ S₀ := fun h ↦ hwS (by simp [S, h])
          by_cases hwu₁ : w = u₁
          · exact ⟨v₁, by simp [S], hwu₁ ▸ hu₁v₁⟩
          · have hwD : w ∉ D := by simp [D, hwu₁, hw_v₁]
            have hwS' : (⟨w, hwD⟩ : ↑(D : Set V)ᶜ) ∉ S' := fun h ↦
              hw_S₀ ((hS₀_mem ⟨w, hwD⟩).mpr h)
            obtain ⟨s, hs, hadj⟩ :=
              (isDominatingSet_iff G' _).mp hS'.isDominatingSet ⟨w, hwD⟩ hwS'
            rw [deleteAddEdge_adj] at hadj
            rcases hadj with hGadj | ⟨_, rfl⟩ | ⟨_, rfl⟩
            · exact ⟨s.1, by simp [S, (hS₀_mem s).mpr hs], hGadj⟩
            · exact absurd hs hbS
            · exact absurd hs haS
        have hv₁_not : v₁ ∉ S₀ := fun h ↦ hS₀_disj v₁ h (by simp [D])
        have hScard : S.card = S₀.card + 1 := Finset.card_insert_of_notMem hv₁_not
        have := G.indepDominationNumber_le_of_isIndepDominatingSet
          ((G.isIndepDominatingSet_iff _).mpr ⟨hS_indep, hS_dom⟩)
        omega
  have hlt := hG.lt_fourteen_mul_indepDominationNumber
  omega

end IsMinimalCounterexample

end Papers.arxiv_2112_11720
