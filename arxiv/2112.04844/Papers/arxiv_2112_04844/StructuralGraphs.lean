module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lizhong Chu, Dancheng Lu, "The
   $a_0$-invariants of powers of a two-dimensional squarefree monomial ideal", arXiv:2112.04844,
   https://arxiv.org/abs/2112.04844, DOI: https://doi.org/10.1142/s0219498824500518. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Sum
public import Papers.arxiv_2112_04844.ConcreteGraphs

import Mathlib.Tactic.FinCases

/-!
# Structural Graph Classifications

Structural simple-graph classification theorems for Sections 2–3 of Chu–Lu (`arXiv:2112.04844`):
disconnected `\alpha(G) = 2` decomposition, Ramsey `R(3, 3) = 6`, induced `\mathbb{G}_1` /
`\mathbb{G}_2` extraction, classifications on `4` and `5` vertices, and graphs with pairwise
intersecting non-edges (`\mathbb{E}_3`).

## Main declarations

* `Papers.«arxiv-2112.04844».exists_iso_sum_top_of_not_connected_indepNum_eq_two`
* `Papers.«arxiv-2112.04844».exists_triangle_of_indepNum_le_two_of_six_le_card`
* `Papers.«arxiv-2112.04844».exists_embedding_G1_or_G2_of_triangle`
* `Papers.«arxiv-2112.04844».card_eq_four_indepNum_two_classification`
* `Papers.«arxiv-2112.04844».card_le_four_girth_ge_four_connected_compl`
* `Papers.«arxiv-2112.04844».card_eq_five_indepNum_two_classification`
* `Papers.«arxiv-2112.04844».card_four_cliqueNum_le_three_classification`
* `Papers.«arxiv-2112.04844».pairwise_intersecting_nonEdges_iso_E3`

## Source correspondence

`main.tex` (`arXiv:2112.04844`):
* Section 2 (`\label{disconnected}`, `\label{g4}`, small-order classifications):
  `exists_iso_sum_top_of_not_connected_indepNum_eq_two`,
  `exists_triangle_of_indepNum_le_two_of_six_le_card`, `exists_embedding_G1_or_G2_of_triangle`,
  `card_eq_four_indepNum_two_classification`, `card_le_four_girth_ge_four_connected_compl`,
  `card_eq_five_indepNum_two_classification`.
* Section 3 (`\label{G_2}`, `\label{3n-2}`): `card_four_cliqueNum_le_three_classification`,
  `pairwise_intersecting_nonEdges_iso_E3`.
-/

@[expose] public section

namespace Papers.arxiv_2112_04844

open SimpleGraph

section StructureTheorems

variable {V : Type*} {G H Δ : SimpleGraph V}

private lemma iff_true_of {P Q : Prop} (hp : P) (hq : Q) : P ↔ Q := ⟨fun _ ↦ hq, fun _ ↦ hp⟩

private lemma iff_false_of {P Q : Prop} (hp : ¬ P) (hq : ¬ Q) : P ↔ Q :=
  ⟨fun h ↦ (hp h).elim, fun h ↦ (hq h).elim⟩

private lemma not_adj_of_indepNum_le_two [Finite V] (hα : G.indepNum ≤ 2) {a b c : V}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hn1 : ¬ G.Adj a b) (hn2 : ¬ G.Adj a c)
    (hn3 : ¬ G.Adj b c) : False := by
  classical
  have hind : G.IsIndepSet ({a, b, c} : Finset V) := fun x hx y hy hxy ↦ by
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    all_goals first
      | exact (hxy rfl).elim | exact hn1 | exact fun h ↦ hn1 h.symm | exact hn2
      | exact fun h ↦ hn2 h.symm | exact hn3 | exact fun h ↦ hn3 h.symm
  have hcard : ({a, b, c} : Finset V).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair hbc]; simp [hab, hac]
  have := hind.card_le_indepNum; omega

private def embeddingOfUpper {n : ℕ} {H : SimpleGraph (Fin n)} {G : SimpleGraph V}
    (g : Fin n → V) (hne : ∀ i j : Fin n, i.val < j.val → g i ≠ g j)
    (hupper : ∀ i j : Fin n, i.val < j.val → (G.Adj (g i) (g j) ↔ H.Adj i j)) : H ↪g G where
  toFun := g
  inj' := fun i j hij ↦ by
    rcases lt_trichotomy i.val j.val with h | h | h <;>
      first | exact (hne i j h hij).elim | exact Fin.ext h | exact (hne j i h hij.symm).elim
  map_rel_iff' {i j} := by
    change G.Adj (g i) (g j) ↔ H.Adj i j
    rcases lt_trichotomy i.val j.val with hlt | heq | hgt
    · exact hupper i j hlt
    · have hij : i = j := Fin.ext heq; subst hij
      exact ⟨fun h ↦ (G.loopless.irrefl _ h).elim, fun h ↦ (H.loopless.irrefl _ h).elim⟩
    · rw [adj_comm, H.adj_comm]; exact hupper j i hgt

/-- **Disconnected `α(G) = 2` structure**: a finite disconnected simple graph with independence
number `2` is isomorphic to the disjoint sum of two nonempty complete graphs `K_s ⊕g K_t`. -/
theorem exists_iso_sum_top_of_not_connected_indepNum_eq_two [Finite V]
    (hdisc : ¬ G.Connected) (hα : G.indepNum = 2) :
    ∃ (s t : ℕ), 1 ≤ s ∧ 1 ≤ t ∧
      Nonempty (G ≃g (⊤ : SimpleGraph (Fin s)) ⊕g (⊤ : SimpleGraph (Fin t))) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have hne : Nonempty V := by
    by_contra hempty; rw [not_nonempty_iff] at hempty
    have : G.indepNum = 0 := by rw [← cliqueNum_compl]; exact cliqueNum_of_isEmpty (G := Gᶜ)
    omega
  have hnotpre : ¬ G.Preconnected := fun hp ↦ hdisc ⟨hp⟩
  rw [Preconnected] at hnotpre; push Not at hnotpre
  obtain ⟨u₀, v₀, hnotr⟩ := hnotpre
  let A : Finset V := Finset.univ.filter (G.Reachable u₀)
  let B : Finset V := Finset.univ.filter (¬ G.Reachable u₀ ·)
  have hu₀A : u₀ ∈ A := by simp [A]
  have hv₀B : v₀ ∈ B := by simp [B, hnotr]
  have hno_edge : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b := fun a ha b hb hab ↦
    (Finset.mem_filter.mp hb).2 ((Finset.mem_filter.mp ha).2.trans hab.reachable)
  have hne_AB : ∀ a ∈ A, ∀ b ∈ B, a ≠ b := fun a ha b hb heq ↦
    (Finset.mem_filter.mp hb).2 (heq ▸ (Finset.mem_filter.mp ha).2)
  have hA_cl : ∀ a₁ ∈ A, ∀ a₂ ∈ A, a₁ ≠ a₂ → G.Adj a₁ a₂ := fun a₁ ha₁ a₂ ha₂ hne12 ↦
    by_contra fun hn ↦ not_adj_of_indepNum_le_two hα.le hne12 (hne_AB a₁ ha₁ v₀ hv₀B)
      (hne_AB a₂ ha₂ v₀ hv₀B) hn (hno_edge a₁ ha₁ v₀ hv₀B) (hno_edge a₂ ha₂ v₀ hv₀B)
  have hB_cl : ∀ b₁ ∈ B, ∀ b₂ ∈ B, b₁ ≠ b₂ → G.Adj b₁ b₂ := fun b₁ hb₁ b₂ hb₂ hne12 ↦
    by_contra fun hn ↦ not_adj_of_indepNum_le_two hα.le hne12 (hne_AB u₀ hu₀A b₁ hb₁).symm
      (hne_AB u₀ hu₀A b₂ hb₂).symm hn (fun h ↦ hno_edge u₀ hu₀A b₁ hb₁ h.symm)
      (fun h ↦ hno_edge u₀ hu₀A b₂ hb₂ h.symm)
  let eA : {x // x ∈ A} ≃ Fin A.card := Fintype.equivFinOfCardEq (by simp)
  let eB : {x // x ∈ B} ≃ Fin B.card := Fintype.equivFinOfCardEq (by simp)
  have hmemB : ∀ {x}, x ∉ A → x ∈ B := fun hx ↦ by
    simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢; exact hx
  let eV : V ≃ Fin A.card ⊕ Fin B.card :=
    { toFun := fun x ↦ if hx : x ∈ A then .inl (eA ⟨x, hx⟩) else .inr (eB ⟨x, hmemB hx⟩)
      invFun := Sum.elim (fun i ↦ (eA.symm i).1) (fun j ↦ (eB.symm j).1)
      left_inv := fun x ↦ by by_cases hx : x ∈ A <;> simp [hx]
      right_inv := fun s ↦ by
        rcases s with i | j
        · simp [(eA.symm i).2]
        · have hjB := (eB.symm j).2; simp [show (eB.symm j).1 ∉ A by
            simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hjB ⊢; exact hjB] }
  refine ⟨A.card, B.card, Finset.card_pos.mpr ⟨u₀, hu₀A⟩, Finset.card_pos.mpr ⟨v₀, hv₀B⟩,
    ⟨⟨eV, fun {x y} ↦ ?_⟩⟩⟩
  by_cases hx : x ∈ A <;> by_cases hy : y ∈ A
  · simp only [eV, Equiv.coe_fn_mk, dite_eq_left_of_eq_true (eq_true hx),
      dite_eq_left_of_eq_true (eq_true hy), sum_adj_inl, top_adj, ne_eq,
      EmbeddingLike.apply_eq_iff_eq, Subtype.mk.injEq]
    exact ⟨hA_cl x hx y hy, Adj.ne⟩
  · simp only [eV, Equiv.coe_fn_mk, dite_eq_left_of_eq_true (eq_true hx),
      dite_eq_right_of_eq_false (eq_false hy)]
    exact ⟨fun h ↦ by simp at h, fun h ↦ (hno_edge x hx y (hmemB hy) h).elim⟩
  · simp only [eV, Equiv.coe_fn_mk, dite_eq_right_of_eq_false (eq_false hx),
      dite_eq_left_of_eq_true (eq_true hy)]
    exact ⟨fun h ↦ by simp at h, fun h ↦ (hno_edge y hy x (hmemB hx) h.symm).elim⟩
  · simp only [eV, Equiv.coe_fn_mk, dite_eq_right_of_eq_false (eq_false hx),
      dite_eq_right_of_eq_false (eq_false hy), sum_adj_inr, top_adj, ne_eq,
      EmbeddingLike.apply_eq_iff_eq, Subtype.mk.injEq]
    exact ⟨hB_cl x (hmemB hx) y (hmemB hy), Adj.ne⟩

private lemma card_adj_add_nonAdj [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (v : V) :
    (Finset.univ.filter (G.Adj v)).card + ((Finset.univ.erase v).filter (¬ G.Adj v ·)).card =
      Fintype.card V - 1 := by
  let N := Finset.univ.filter (G.Adj v); let M := (Finset.univ.erase v).filter (¬ G.Adj v ·)
  have hdisj : Disjoint N M := Finset.disjoint_left.mpr fun _ hwN hwM ↦
    (Finset.mem_filter.mp hwM).2 (Finset.mem_filter.mp hwN).2
  have hunion : N ∪ M = Finset.univ.erase v := by
    ext w; simp only [N, M, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_erase, ne_eq]
    exact ⟨fun h ↦ ⟨h.elim (fun ha ↦ ha.ne.symm) (fun hb ↦ hb.1.1), trivial⟩,
      fun ⟨hne', _⟩ ↦ if h : G.Adj v w then .inl h else .inr ⟨⟨hne', trivial⟩, h⟩⟩
  simpa [N, M, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ] using
    (Finset.card_union_of_disjoint hdisj).symm.trans (congrArg Finset.card hunion)

private lemma exists_triple_of_three_le_card {α : Type*} {S : Finset α} (h : 3 ≤ S.card) :
    ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  classical
  obtain ⟨t, htS, ht3⟩ := Finset.exists_subset_card_eq h
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp ht3
  exact ⟨a, htS (by simp), b, htS (by simp), c, htS (by simp), hab, hac, hbc⟩

private lemma triangle_of_three_nonNeighbors [Finite V] (hα : G.indepNum ≤ 2) {v : V}
    {M : Finset V} (hM : ∀ x ∈ M, x ≠ v ∧ ¬ G.Adj v x) (hcard : 3 ≤ M.card) :
    ∃ a b c : V, G.Adj a b ∧ G.Adj b c ∧ G.Adj a c := by
  obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := exists_triple_of_three_le_card hcard
  have ha' := hM a ha; have hb' := hM b hb; have hc' := hM c hc
  exact ⟨a, b, c,
    by_contra fun h ↦ not_adj_of_indepNum_le_two hα ha'.1.symm hb'.1.symm hab ha'.2 hb'.2 h,
    by_contra fun h ↦ not_adj_of_indepNum_le_two hα hb'.1.symm hc'.1.symm hbc hb'.2 hc'.2 h,
    by_contra fun h ↦ not_adj_of_indepNum_le_two hα ha'.1.symm hc'.1.symm hac ha'.2 hc'.2 h⟩

private lemma triangle_of_three_neighbors [Finite V] (hα : G.indepNum ≤ 2) {v : V}
    {N : Finset V} (hN : ∀ x ∈ N, G.Adj v x) (hcard : 3 ≤ N.card) :
    ∃ a b c : V, G.Adj a b ∧ G.Adj b c ∧ G.Adj a c := by
  obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := exists_triple_of_three_le_card hcard
  by_cases hAB : G.Adj a b
  · exact ⟨v, a, b, hN a ha, hAB, hN b hb⟩
  · by_cases hAC : G.Adj a c
    · exact ⟨v, a, c, hN a ha, hAC, hN c hc⟩
    · by_cases hBC : G.Adj b c
      · exact ⟨v, b, c, hN b hb, hBC, hN c hc⟩
      · exact (not_adj_of_indepNum_le_two hα hab hac hbc hAB hAC hBC).elim

/-- **Ramsey `R(3, 3) = 6`**: every simple graph on at least `6` vertices with independence number
at most `2` contains a triangle. -/
theorem exists_triangle_of_indepNum_le_two_of_six_le_card [Fintype V]
    (hα : G.indepNum ≤ 2) (hcard : 6 ≤ Fintype.card V) :
    ∃ a b c : V, G.Adj a b ∧ G.Adj b c ∧ G.Adj a c := by
  classical
  obtain ⟨v⟩ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  let N := Finset.univ.filter (G.Adj v); let M := (Finset.univ.erase v).filter (¬ G.Adj v ·)
  have hpart : N.card + M.card = Fintype.card V - 1 := card_adj_add_nonAdj v
  by_cases hM : 3 ≤ M.card
  · exact triangle_of_three_nonNeighbors hα (fun x hx ↦ by simpa [M] using hx) hM
  · exact triangle_of_three_neighbors hα (N := N) (fun x hx ↦ (Finset.mem_filter.mp hx).2)
      (by omega)

private lemma exists_embedding_G1_or_G2_of_triangle_and_vertex {a b c d : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hac : G.Adj a c)
    (hd : d ∉ ({a, b, c} : Set V)) (hdc : G.Adj d c) (hd_not_all : ¬ G.Adj d a ∨ ¬ G.Adj d b) :
    Nonempty (graphG1 ↪g G) ∨ Nonempty (graphG2 ↪g G) := by
  have build (x₀ x₁ x₂ : V) (h01 : G.Adj x₀ x₁) (h12 : G.Adj x₁ x₂) (h02 : G.Adj x₀ x₂)
      (hdx : d ∉ ({x₀, x₁, x₂} : Set V)) (hd2 : G.Adj d x₂) (hd1 : ¬ G.Adj d x₁) :
      Nonempty (graphG1 ↪g G) ∨ Nonempty (graphG2 ↪g G) := by
    let g : Fin 4 → V := fun i ↦ match i with | 0 => x₀ | 1 => x₁ | 2 => x₂ | 3 => d
    have hne : ∀ i j : Fin 4, i.val < j.val → g i ≠ g j := fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> dsimp [g]
      all_goals first
        | exact absurd hij (by decide) | exact h01.ne | exact h12.ne | exact h02.ne
        | (intro h; exact hdx (by simp [h]))
    by_cases hd0 : G.Adj d x₀
    · refine .inr ⟨embeddingOfUpper g hne fun i j hij ↦ ?_⟩
      fin_cases i <;> fin_cases j <;> dsimp [g]
      all_goals first
        | exact absurd hij (by decide)
        | exact iff_true_of h01 (by decide) | exact iff_true_of h02 (by decide)
        | exact iff_true_of h12 (by decide) | exact iff_true_of hd2.symm (by decide)
        | exact iff_true_of hd0.symm (by decide)
        | exact iff_false_of (fun h ↦ hd1 h.symm) (by decide)
    · refine .inl ⟨embeddingOfUpper g hne fun i j hij ↦ ?_⟩
      fin_cases i <;> fin_cases j <;> dsimp [g]
      all_goals first
        | exact absurd hij (by decide)
        | exact iff_true_of h01 (by decide) | exact iff_true_of h02 (by decide)
        | exact iff_true_of h12 (by decide) | exact iff_true_of hd2.symm (by decide)
        | exact iff_false_of (fun h ↦ hd0 h.symm) (by decide)
        | exact iff_false_of (fun h ↦ hd1 h.symm) (by decide)
  rcases hd_not_all with hna | hnb
  · exact build b a c hab.symm hac hbc (fun h ↦ hd (by rcases h with rfl | rfl | rfl <;> simp))
      hdc hna
  · exact build a b c hab hbc hac hd hdc hnb

private lemma exists_embedding_G1_or_G2_of_some_and_not_all {a b c d : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hac : G.Adj a c) (hd : d ∉ ({a, b, c} : Set V))
    (hsome : G.Adj d a ∨ G.Adj d b ∨ G.Adj d c)
    (hnot_all : ¬ G.Adj d a ∨ ¬ G.Adj d b ∨ ¬ G.Adj d c) :
    Nonempty (graphG1 ↪g G) ∨ Nonempty (graphG2 ↪g G) := by
  rcases hsome with hda | hdb | hdc
  · exact exists_embedding_G1_or_G2_of_triangle_and_vertex hbc hac.symm hab.symm
      (fun h ↦ hd (by rcases h with rfl | rfl | rfl <;> simp)) hda (by tauto)
  · exact exists_embedding_G1_or_G2_of_triangle_and_vertex hac hbc.symm hab
      (fun h ↦ hd (by rcases h with rfl | rfl | rfl <;> simp)) hdb (by tauto)
  · exact exists_embedding_G1_or_G2_of_triangle_and_vertex hab hbc hac hd hdc (by tauto)

/-- If `G` is connected, not complete, and contains a triangle, then `G` contains an induced
subgraph isomorphic to `\mathbb{G}_1` (paw) or `\mathbb{G}_2` (diamond). -/
theorem exists_embedding_G1_or_G2_of_triangle (hconn : G.Connected) (hne : G ≠ ⊤)
    (htri : ∃ a b c : V, G.Adj a b ∧ G.Adj b c ∧ G.Adj a c) :
    Nonempty (graphG1 ↪g G) ∨ Nonempty (graphG2 ↪g G) := by
  classical
  obtain ⟨u₀, v₀, huv_ne, huv_nadj⟩ : ∃ u v : V, u ≠ v ∧ ¬ G.Adj u v := by
    by_contra h; push Not at h; apply hne; ext u v; exact ⟨Adj.ne, h u v⟩
  obtain ⟨a₀, b₀, c₀, hab₀, hbc₀, hac₀⟩ := htri
  have step : ∀ k : ℕ, ∀ {a b c d : V},
      G.Adj a b → G.Adj b c → G.Adj a c → d ∉ ({a, b, c} : Set V) →
      (¬ G.Adj d a ∨ ¬ G.Adj d b ∨ ¬ G.Adj d c) → ∀ (p : G.Walk c d), p.length = k →
      Nonempty (graphG1 ↪g G) ∨ Nonempty (graphG2 ↪g G) := by
    intro k; induction k using Nat.strongRecOn with
    | ind k ih =>
      intro a b c d hab hbc hac hd_notmem hd_nadj p hlen
      cases p with
      | nil => exact (hd_notmem (by simp)).elim
      | @cons _ z _ hcz q =>
        by_cases hz : z ∈ ({a, b, c} : Set V)
        · rcases hz with rfl | rfl | rfl
          · exact ih _ (by simp [← hlen]) hbc hac.symm hab.symm
              (fun h ↦ hd_notmem (by rcases h with rfl | rfl | rfl <;> simp)) (by tauto) q rfl
          · exact ih _ (by simp [← hlen]) hac hbc.symm hab
              (fun h ↦ hd_notmem (by rcases h with rfl | rfl | rfl <;> simp)) (by tauto) q rfl
          · exact ih _ (by simp [← hlen]) hab hbc hac hd_notmem hd_nadj q rfl
        · by_cases hzn : ¬ G.Adj z a ∨ ¬ G.Adj z b
          · exact exists_embedding_G1_or_G2_of_triangle_and_vertex hab hbc hac hz hcz.symm hzn
          · push Not at hzn
            cases q with
            | nil =>
              rcases hd_nadj with h | h | h <;>
                first | exact (h hzn.1).elim | exact (h hzn.2).elim | exact (h hcz.symm).elim
            | @cons _ w _ hzw r =>
              by_cases hdz : d ∈ ({a, b, z} : Set V)
              · rcases hdz with rfl | rfl | rfl
                · exact (hd_notmem (by simp)).elim
                · exact (hd_notmem (by simp)).elim
                · rcases hd_nadj with h | h | h <;>
                    first | exact (h hzn.1).elim | exact (h hzn.2).elim | exact (h hcz.symm).elim
              · by_cases hdn : ¬ G.Adj d a ∨ ¬ G.Adj d b ∨ ¬ G.Adj d z
                · exact ih _ (by simp [← hlen]) hab hzn.2.symm hzn.1.symm hdz hdn
                    (Walk.cons hzw r) rfl
                · push Not at hdn
                  have hndc : ¬ G.Adj d c := by rcases hd_nadj with h | h | h <;> tauto
                  exact exists_embedding_G1_or_G2_of_triangle_and_vertex hdn.1 hzn.1.symm hdn.2.2
                    (by rintro (rfl | rfl | rfl) <;>
                      first | exact hac.ne rfl | exact hcz.ne rfl | exact hd_notmem (by simp))
                    hcz (.inl fun h ↦ hndc h.symm)
  by_cases hu : u₀ ∈ ({a₀, b₀, c₀} : Set V)
  · have hv : v₀ ∉ ({a₀, b₀, c₀} : Set V) := by
      rintro (h1 | h1 | h1) <;> rcases hu with h2 | h2 | h2
      all_goals first
        | exact huv_ne (h2.trans h1.symm) | exact huv_nadj (h2 ▸ h1 ▸ hab₀)
        | exact huv_nadj (h2 ▸ h1 ▸ hab₀.symm) | exact huv_nadj (h2 ▸ h1 ▸ hbc₀)
        | exact huv_nadj (h2 ▸ h1 ▸ hbc₀.symm) | exact huv_nadj (h2 ▸ h1 ▸ hac₀)
        | exact huv_nadj (h2 ▸ h1 ▸ hac₀.symm)
    obtain ⟨p⟩ := hconn c₀ v₀; refine step p.length hab₀ hbc₀ hac₀ hv ?_ p rfl
    rcases hu with rfl | rfl | rfl <;> first
      | exact .inl fun h ↦ huv_nadj h.symm | exact .inr (.inl fun h ↦ huv_nadj h.symm)
      | exact .inr (.inr fun h ↦ huv_nadj h.symm)
  · by_cases hun : ¬ G.Adj u₀ a₀ ∨ ¬ G.Adj u₀ b₀ ∨ ¬ G.Adj u₀ c₀
    · obtain ⟨p⟩ := hconn c₀ u₀; exact step p.length hab₀ hbc₀ hac₀ hu hun p rfl
    · push Not at hun
      by_cases hv : v₀ ∈ ({a₀, b₀, c₀} : Set V)
      · rcases hv with rfl | rfl | rfl <;>
          first | exact (huv_nadj hun.1).elim | exact (huv_nadj hun.2.1).elim
                | exact (huv_nadj hun.2.2).elim
      · obtain ⟨p⟩ := hconn u₀ v₀
        exact step p.length hab₀ hun.2.1.symm hun.1.symm
          (by rintro (rfl | rfl | rfl) <;> first | exact huv_ne rfl | exact hv (by simp))
          (.inr <| .inr fun h ↦ huv_nadj h.symm) p rfl

private noncomputable def isoOfEmbeddingSameCard {α β : Type*} [Fintype α] [Fintype β]
    {G : SimpleGraph α} {H : SimpleGraph β} (f : G ↪g H)
    (hcard : Fintype.card α = Fintype.card β) : G ≃g H :=
  ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨f.injective, hcard⟩),
   f.map_rel_iff'⟩

private lemma card_sdiff_three_mem {α : Type*} [Fintype α] [DecidableEq α] {a b c : α}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (k : ℕ) (hcard : Fintype.card α = 3 + k) :
    (Finset.univ \ ({a, b, c} : Finset α)).card = k := by
  have h3 : ({a, b, c} : Finset α).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair hbc]; simp [hab, hac]
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hcard, h3]; omega

private lemma mem_sdiff_three_iff {α : Type*} [Fintype α] [DecidableEq α] {a b c x : α} :
    x ∈ Finset.univ \ ({a, b, c} : Finset α) ↔ x ≠ a ∧ x ≠ b ∧ x ≠ c := by simp

private lemma card_four_exists_fourth {α : Type*} [Fintype α] (hcard : Fintype.card α = 4)
    {a b c : α} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ d : α, d ≠ a ∧ d ≠ b ∧ d ≠ c ∧ ∀ x : α, x = a ∨ x = b ∨ x = c ∨ x = d := by
  classical
  obtain ⟨d, hd⟩ := Finset.card_eq_one.mp (card_sdiff_three_mem hab hac hbc 1 hcard)
  have hdmem := mem_sdiff_three_iff.mp (by rw [hd]; simp : d ∈ Finset.univ \ {a, b, c})
  refine ⟨d, hdmem.1, hdmem.2.1, hdmem.2.2, fun x ↦ ?_⟩
  by_cases hx : x = a ∨ x = b ∨ x = c
  · tauto
  · have : x ∈ Finset.univ \ ({a, b, c} : Finset α) := mem_sdiff_three_iff.mpr (by tauto)
    rw [hd, Finset.mem_singleton] at this; exact .inr <| .inr <| .inr this

private lemma card_five_exists_rest {α : Type*} [Fintype α] (hcard : Fintype.card α = 5)
    {a b c : α} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ d e : α, d ≠ e ∧ d ∉ ({a, b, c} : Set α) ∧ e ∉ ({a, b, c} : Set α) ∧
      ∀ x : α, x = a ∨ x = b ∨ x = c ∨ x = d ∨ x = e := by
  classical
  obtain ⟨d, e, hde, hdeq⟩ := Finset.card_eq_two.mp (card_sdiff_three_mem hab hac hbc 2 hcard)
  have hdmem := mem_sdiff_three_iff.mp (by rw [hdeq]; simp : d ∈ Finset.univ \ {a, b, c})
  have hemem := mem_sdiff_three_iff.mp (by rw [hdeq]; simp : e ∈ Finset.univ \ {a, b, c})
  refine ⟨d, e, hde, by simp [hdmem], by simp [hemem], fun x ↦ ?_⟩
  by_cases hx : x = a ∨ x = b ∨ x = c
  · tauto
  · have : x ∈ Finset.univ \ ({a, b, c} : Finset α) := mem_sdiff_three_iff.mpr (by tauto)
    rw [hdeq, Finset.mem_insert, Finset.mem_singleton] at this; tauto

private lemma iso_P3_or_C4_of_four_path [Fintype V] (hcard : Fintype.card V = 4)
    {x₀ x₁ x₂ x₃ : V} (h01 : G.Adj x₀ x₁) (h12 : G.Adj x₁ x₂) (h23 : G.Adj x₂ x₃)
    (hn02 : ¬ G.Adj x₀ x₂) (hn13 : ¬ G.Adj x₁ x₃)
    (hne02 : x₀ ≠ x₂) (hne03 : x₀ ≠ x₃) (hne13 : x₁ ≠ x₃) :
    Nonempty (G ≃g graphP3) ∨ Nonempty (G ≃g cycleGraph 4) := by
  let g : Fin 4 → V := fun i ↦ match i with | 0 => x₀ | 1 => x₁ | 2 => x₂ | 3 => x₃
  have hne : ∀ i j : Fin 4, i.val < j.val → g i ≠ g j := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> dsimp [g]
    all_goals first
      | exact absurd hij (by decide) | exact h01.ne | exact h12.ne | exact h23.ne
      | exact hne02 | exact hne03 | exact hne13
  by_cases h03 : G.Adj x₀ x₃
  · refine Or.inr ⟨(isoOfEmbeddingSameCard (embeddingOfUpper g hne fun i j hij ↦ ?_)
      (by simp [hcard])).symm⟩
    fin_cases i <;> fin_cases j <;> dsimp [g] <;> simp only [cycleGraph_adj]
    all_goals first
      | exact absurd hij (by decide)
      | exact iff_true_of h01 (by decide) | exact iff_true_of h12 (by decide)
      | exact iff_true_of h23 (by decide) | exact iff_true_of h03 (by decide)
      | exact iff_false_of hn02 (by decide) | exact iff_false_of hn13 (by decide)
  · refine Or.inl ⟨(isoOfEmbeddingSameCard (embeddingOfUpper g hne fun i j hij ↦ ?_)
      (by simp [hcard])).symm⟩
    fin_cases i <;> fin_cases j <;> dsimp [g]
    all_goals first
      | exact absurd hij (by decide)
      | exact iff_true_of h01 (by decide) | exact iff_true_of h12 (by decide)
      | exact iff_true_of h23 (by decide) | exact iff_false_of h03 (by decide)
      | exact iff_false_of hn02 (by decide) | exact iff_false_of hn13 (by decide)

private lemma walk_mem_pair_of_no_exit {u w : V}
    (hstep : ∀ {x y : V}, G.Adj x y → (x = u ∨ x = w) → (y = u ∨ y = w))
    {a b : V} (p : G.Walk a b) (ha : a = u ∨ a = w) : b = u ∨ b = w := by
  induction p with
  | nil => exact ha
  | cons hab _ ih => exact ih (hstep hab ha)

/-- Every connected non-complete simple graph on `4` vertices with independence number `2` is
isomorphic to `\mathbb{G}_1`, `\mathbb{G}_2`, `\mathbb{P}_3`, or `C_4`. -/
theorem card_eq_four_indepNum_two_classification [Fintype V]
    (hcard : Fintype.card V = 4) (hconn : G.Connected) (hne : G ≠ ⊤) (hα : G.indepNum = 2) :
    Nonempty (G ≃g graphG1) ∨ Nonempty (G ≃g graphG2) ∨
      Nonempty (G ≃g graphP3) ∨ Nonempty (G ≃g cycleGraph 4) := by
  classical
  by_cases htri : ∃ a b c : V, G.Adj a b ∧ G.Adj b c ∧ G.Adj a c
  · rcases exists_embedding_G1_or_G2_of_triangle hconn hne htri with h | h
    · obtain ⟨f⟩ := h; exact .inl ⟨(isoOfEmbeddingSameCard f (by simp [hcard])).symm⟩
    · obtain ⟨f⟩ := h; exact .inr <| .inl ⟨(isoOfEmbeddingSameCard f (by simp [hcard])).symm⟩
  · push Not at htri
    obtain ⟨v₀⟩ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    have hdeg_le2 : ∀ v : V, ¬ ∀ u : V, u ≠ v → G.Adj v u := fun v hall ↦ by
      have h3 : 3 ≤ ((Finset.univ : Finset V).erase v).card := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, hcard]
      obtain ⟨a, b, c, hab, hbc, _⟩ := triangle_of_three_neighbors hα.le
        (fun x hx ↦ hall x (Finset.ne_of_mem_erase hx)) h3
      exact htri a b c hab hbc ‹_›
    have hex_deg2 : ∃ u a b : V, a ≠ b ∧ G.Adj u a ∧ G.Adj u b := by
      by_contra h; push Not at h
      obtain ⟨v₁, hv₁⟩ : ∃ v₁ : V, v₁ ≠ v₀ := by_contra fun h1 ↦ by
        push Not at h1
        have := Fintype.card_le_one_iff.mpr fun x y ↦ (h1 x).trans (h1 y).symm; omega
      obtain ⟨w, hw⟩ := (hconn v₀ v₁).nonempty_neighborSet_left hv₁.symm
      have hstep : ∀ {x y : V}, G.Adj x y → (x = v₀ ∨ x = w) → (y = v₀ ∨ y = w)
        | _, y, hab, .inl rfl => .inr (by_contra fun hne' ↦ h v₀ y w hne' hab hw)
        | _, y, hab, .inr rfl => .inl (by_contra fun hne' ↦ h w y v₀ hne' hab hw.symm)
      have hle2 : Fintype.card V ≤ ({v₀, w} : Finset V).card := by
        rw [← Finset.card_univ]
        exact Finset.card_le_card fun x _ ↦
          by simpa using let ⟨p⟩ := hconn v₀ x; walk_mem_pair_of_no_exit hstep p (.inl rfl)
      have := Finset.card_le_two (a := v₀) (b := w); omega
    obtain ⟨x₁, x₀, x₂, hne02, h10, h12⟩ := hex_deg2
    obtain ⟨x₃, h30, h31, h32, hall⟩ := card_four_exists_fourth hcard h10.symm.ne hne02 h12.ne
    have hn02 : ¬ G.Adj x₀ x₂ := fun h ↦ htri x₁ x₀ x₂ h10 h h12
    have hn13 : ¬ G.Adj x₁ x₃ := fun h13 ↦ hdeg_le2 x₁ fun u hu ↦ by
      rcases hall u with rfl | rfl | rfl | rfl
      all_goals first | exact h10 | exact (hu rfl).elim | exact h12 | exact h13
    obtain ⟨w, hw⟩ := (hconn x₁ x₃).nonempty_neighborSet_right h31.symm
    rcases hall w with h | h | h | h
    · exact .inr <| .inr <| iso_P3_or_C4_of_four_path hcard (h ▸ hw) h10.symm h12
        (fun ha ↦ hn13 ha.symm) hn02 h31 h32 hne02
    · exact (hn13 (h ▸ hw).symm).elim
    · exact .inr <| .inr <| iso_P3_or_C4_of_four_path hcard h10.symm h12 (h ▸ hw).symm
        hn02 hn13 hne02 h30.symm h31.symm
    · exact (G.loopless.irrefl x₃ (h ▸ hw)).elim

/-- If `Δ` is a simple graph on at most `4` vertices with no isolated vertices, extended girth at
least `4`, and connected complement `Δᶜ`, then `Δᶜ` is isomorphic to `\mathbb{P}_3` or `C_4`. -/
theorem card_le_four_girth_ge_four_connected_compl [Fintype V]
    (hcard : Fintype.card V ≤ 4) (hnoiso : ∀ v : V, ∃ w, Δ.Adj v w)
    (hgirth : 4 ≤ Δ.egirth) (hconn : Δᶜ.Connected) :
    Nonempty (Δᶜ ≃g graphP3) ∨ Nonempty (Δᶜ ≃g cycleGraph 4) := by
  classical
  obtain ⟨v₀⟩ := hconn.nonempty; obtain ⟨w₀, hw₀⟩ := hnoiso v₀
  have hne_top : Δᶜ ≠ ⊤ := fun htop ↦ by
    have hadj : Δᶜ.Adj v₀ w₀ := by rw [htop]; exact hw₀.ne
    exact hadj.2 hw₀
  have hcf3 : Δ.CliqueFree 3 := fun s hs ↦ by
    obtain ⟨_, w, hw, hlen⟩ := is3Clique_iff_exists_cycle_length_three.mp ⟨s, hs⟩
    have h43 : (4 : ℕ∞) ≤ 3 := hgirth.trans (hw.egirth_le_length.trans_eq (by simp [hlen]))
    exact absurd (ENat.natCast_le_natCast.mp h43) (by decide)
  have hα : Δᶜ.indepNum = 2 :=
    le_antisymm (by rw [indepNum_compl]; exact cliqueNum_le_of_cliqueFree hcf3)
      (two_le_indepNum_of_not_adj hw₀.ne fun h ↦ h.2 hw₀)
  have hcard4 : Fintype.card V = 4 := by
    by_contra hne4
    obtain ⟨u, hu⟩ := (hconn v₀ w₀).nonempty_neighborSet_left hw₀.ne
    have hne_uw : u ≠ w₀ := fun h ↦ hu.2 (h ▸ hw₀)
    have hcard3 : ({v₀, w₀, u} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair hne_uw.symm]; simp [hw₀.ne, hu.1]
    have hle3 : Fintype.card V ≤ 3 := by omega
    have huniv : ({v₀, w₀, u} : Finset V) = Finset.univ := Finset.eq_univ_of_card _
      (by have := Finset.card_le_univ ({v₀, w₀, u} : Finset V); omega)
    have hall : ∀ x : V, x = v₀ ∨ x = w₀ ∨ x = u := fun x ↦ by
      simpa using (huniv.symm ▸ Finset.mem_univ x : x ∈ ({v₀, w₀, u} : Finset V))
    obtain ⟨z, hz⟩ := hnoiso u
    rcases hall z with h | h | h
    · exact hu.2 (h ▸ hz).symm
    · obtain ⟨y, hy⟩ := (hconn v₀ w₀).nonempty_neighborSet_right hw₀.ne
      rcases hall y with rfl | rfl | rfl
      · exact hy.2 hw₀.symm
      · exact hy.1 rfl
      · exact hy.2 (h ▸ hz).symm
    · exact hz.ne h.symm
  have hno_univ {H : SimpleGraph (Fin 4)} (f : Δᶜ ≃g H) (hu : ∀ j : Fin 4, 2 ≠ j → H.Adj 2 j) :
      False := by
    obtain ⟨w, hw⟩ := hnoiso (f.symm 2)
    have hne' : (2 : Fin 4) ≠ f w := fun h2 ↦
      hw.ne (f.injective (by rw [RelIso.apply_symm_apply, h2]))
    exact ((RelIso.symm_apply_apply f w) ▸ f.symm.map_rel_iff.mpr (hu (f w) hne')).2 hw
  rcases card_eq_four_indepNum_two_classification hcard4 hconn hne_top hα with h | h | hP | hC
  · obtain ⟨f⟩ := h; exact (hno_univ f (by decide)).elim
  · obtain ⟨f⟩ := h; exact (hno_univ f (by decide)).elim
  · exact .inl hP
  · exact .inr hC

private lemma card_five_triangle_free_iso_C5 [Fintype V]
    (hcard : Fintype.card V = 5) (hconn : G.Connected) (hα : G.indepNum = 2)
    (htri : ∀ a b c : V, G.Adj a b → G.Adj b c → ¬ G.Adj a c) :
    Nonempty (G ≃g cycleGraph 5) := by
  classical
  have hdeg2 : ∀ v : V, (Finset.univ.filter (G.Adj v)).card = 2 := fun v ↦ by
    let N := Finset.univ.filter (G.Adj v); let M := (Finset.univ.erase v).filter (¬ G.Adj v ·)
    have hpart : N.card + M.card = 4 := by
      have := card_adj_add_nonAdj (G := G) v; rw [hcard] at this; exact this
    have hNle2 : N.card ≤ 2 := by_contra fun hgt ↦ by
      obtain ⟨a, b, c, hab, hbc, hac⟩ := triangle_of_three_neighbors hα.le (N := N)
        (fun x hx ↦ (Finset.mem_filter.mp hx).2) (by omega)
      exact htri a b c hab hbc hac
    have hMle2 : M.card ≤ 2 := by_contra fun hgt ↦ by
      obtain ⟨a, b, c, hab, hbc, hac⟩ := triangle_of_three_nonNeighbors hα.le (v := v) (M := M)
        (fun x hx ↦ ⟨Finset.ne_of_mem_erase (Finset.mem_of_mem_filter x hx),
          (Finset.mem_filter.mp hx).2⟩) (by omega)
      exact htri a b c hab hbc hac
    change N.card = 2; omega
  obtain ⟨x₀⟩ := hconn.nonempty
  obtain ⟨x₁, x₄, hne14, h014⟩ := Finset.card_eq_two.mp (hdeg2 x₀)
  have h01 : G.Adj x₀ x₁ := (Finset.mem_filter.mp (by rw [h014]; simp)).2
  have h04 : G.Adj x₀ x₄ := (Finset.mem_filter.mp (by rw [h014]; simp)).2
  have hn14 : ¬ G.Adj x₁ x₄ := fun h ↦ htri x₀ x₁ x₄ h01 h h04
  obtain ⟨y₁, y₂, hney, hy12⟩ := Finset.card_eq_two.mp (hdeg2 x₁)
  have h0_in_1 : x₀ ∈ ({y₁, y₂} : Finset V) :=
    hy12 ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, h01.symm⟩
  obtain ⟨x₂, hne02, h12, h1_nbs⟩ : ∃ x₂ : V, x₀ ≠ x₂ ∧ G.Adj x₁ x₂ ∧
      Finset.univ.filter (G.Adj x₁) = {x₀, x₂} := by
    rw [Finset.mem_insert, Finset.mem_singleton] at h0_in_1; rcases h0_in_1 with rfl | rfl
    · exact ⟨y₂, hney, (Finset.mem_filter.mp (by rw [hy12]; simp)).2, hy12⟩
    · exact ⟨y₁, hney.symm, (Finset.mem_filter.mp (by rw [hy12]; simp)).2,
        by rw [hy12, Finset.pair_comm]⟩
  have hn02 : ¬ G.Adj x₀ x₂ := fun h ↦ htri x₁ x₀ x₂ h01.symm h h12
  have hne24 : x₂ ≠ x₄ := fun h ↦ hn02 (h ▸ h04)
  obtain ⟨u, w, huw, hu_not, hw_not, hall⟩ := card_five_exists_rest hcard h01.ne hne02 h12.ne
  obtain ⟨x₃, hne_x3, h01234⟩ : ∃ x₃ : V, x₃ ∉ ({x₀, x₁, x₂, x₄} : Set V) ∧
      ∀ v : V, v = x₀ ∨ v = x₁ ∨ v = x₂ ∨ v = x₃ ∨ v = x₄ := by
    rcases hall x₄ with h | h | h | rfl | rfl
    · exact (h04.ne h.symm).elim
    · exact (hne14 h.symm).elim
    · exact (hne24 h.symm).elim
    · refine ⟨w, ?_, fun v ↦ by rcases hall v <;> tauto⟩
      rintro (rfl | rfl | rfl | rfl) <;> first | exact huw rfl | exact hw_not (by simp)
    · refine ⟨u, ?_, fun v ↦ by rcases hall v <;> tauto⟩
      rintro (rfl | rfl | rfl | rfl) <;> first | exact huw rfl | exact hu_not (by simp)
  have hn_of_nbs {v a b : V} (heq : Finset.univ.filter (G.Adj v) = {a, b})
      (ha : a ∈ ({x₀, x₁, x₂, x₄} : Set V)) (hb : b ∈ ({x₀, x₁, x₂, x₄} : Set V)) :
      ¬ G.Adj v x₃ := fun h ↦ by
    have hm : x₃ ∈ ({a, b} : Finset V) := heq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
    rw [Finset.mem_insert, Finset.mem_singleton] at hm; rcases hm with rfl | rfl <;> tauto
  have hn03 := hn_of_nbs h014 (by simp) (by simp)
  have hn13 := hn_of_nbs h1_nbs (by simp) (by simp)
  have hsub3 : Finset.univ.filter (G.Adj x₃) ⊆ {x₂, x₄} := fun w hw ↦ by
    have hadj := (Finset.mem_filter.mp hw).2
    rcases h01234 w with rfl | rfl | rfl | rfl | rfl
    all_goals first
      | exact (hn03 hadj.symm).elim | exact (hn13 hadj.symm).elim
      | exact (hadj.ne rfl).elim | simp
  have heq3 : Finset.univ.filter (G.Adj x₃) = {x₂, x₄} :=
    Finset.eq_of_subset_of_card_le hsub3 (by rw [hdeg2 x₃, Finset.card_pair hne24])
  have h32 : G.Adj x₃ x₂ := (Finset.mem_filter.mp (by rw [heq3]; simp)).2
  have h34 : G.Adj x₃ x₄ := (Finset.mem_filter.mp (by rw [heq3]; simp)).2
  have hn24 : ¬ G.Adj x₂ x₄ := fun h ↦ htri x₃ x₂ x₄ h32 h h34
  let g : Fin 5 → V := fun i ↦ match i with | 0 => x₀ | 1 => x₁ | 2 => x₂ | 3 => x₃ | 4 => x₄
  have hne : ∀ i j : Fin 5, i.val < j.val → g i ≠ g j := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> dsimp [g]
    all_goals first
      | exact absurd hij (by decide) | exact h01.ne | exact h04.ne | exact h12.ne
      | exact h32.ne.symm | exact h34.ne | exact hne02 | exact hne14 | exact hne24
      | (intro h; exact hne_x3 (by simp [h]))
  refine ⟨(isoOfEmbeddingSameCard (embeddingOfUpper g hne fun i j hij ↦ ?_)
    (by simp [hcard])).symm⟩
  fin_cases i <;> fin_cases j <;> dsimp [g] <;> simp only [cycleGraph_adj]
  all_goals first
    | exact absurd hij (by decide)
    | exact iff_true_of h01 (by decide) | exact iff_true_of h12 (by decide)
    | exact iff_true_of h32.symm (by decide) | exact iff_true_of h34 (by decide)
    | exact iff_true_of h04 (by decide) | exact iff_false_of hn02 (by decide)
    | exact iff_false_of hn03 (by decide) | exact iff_false_of hn13 (by decide)
    | exact iff_false_of hn14 (by decide) | exact iff_false_of hn24 (by decide)

private lemma hasDominatingTriangle_of_rest {x y z : V}
    (hxy : G.Adj x y) (hyz : G.Adj y z) (hxz : G.Adj x z)
    (hrest : ∀ v : V, v ∉ ({x, y, z} : Set V) → G.Adj v x ∨ G.Adj v y ∨ G.Adj v z) :
    G.HasDominatingTriangle := by
  classical
  exact hasDominatingTriangle_iff.mpr ⟨x, y, z, hxy, hyz, hxz, fun v ↦
    if hv : v ∈ ({x, y, z} : Set V) then by
      rcases hv with rfl | rfl | rfl <;>
        first | exact .inr (.inl hxy) | exact .inl hxy.symm | exact .inl hxz.symm
    else hrest v hv⟩

private lemma card_five_domTriangle_or_pawTail [Fintype V] (hcard : Fintype.card V = 5)
    {x₀ x₁ x₂ u w : V} (h01 : G.Adj x₀ x₁) (h12 : G.Adj x₁ x₂) (h02 : G.Adj x₀ x₂)
    (huw : u ≠ w) (hun : u ∉ ({x₀, x₁, x₂} : Set V)) (hwn_m : w ∉ ({x₀, x₁, x₂} : Set V))
    (hall : ∀ x : V, x = x₀ ∨ x = x₁ ∨ x = x₂ ∨ x = u ∨ x = w)
    (hwn : ¬ G.Adj w x₀ ∧ ¬ G.Adj w x₁ ∧ ¬ G.Adj w x₂) (hu0 : G.Adj u x₀) (hwu : G.Adj w u) :
    G.HasDominatingTriangle ∨ Nonempty (G ≃g graphPawTail) := by
  by_cases hu1 : G.Adj u x₁
  · exact .inl <| hasDominatingTriangle_of_rest hu0 h01 hu1 fun v hv ↦ by
      rcases hall v with rfl | rfl | rfl | rfl | rfl <;>
        first | exact .inr (.inl h02.symm) | exact .inl hwu | exact (hv (by simp)).elim
  · by_cases hu2 : G.Adj u x₂
    · exact .inl <| hasDominatingTriangle_of_rest hu0 h02 hu2 fun v hv ↦ by
        rcases hall v with rfl | rfl | rfl | rfl | rfl <;>
          first | exact .inr (.inl h01.symm) | exact .inl hwu | exact (hv (by simp)).elim
    · let g : Fin 5 → V := fun i ↦ match i with | 0 => x₀ | 1 => x₁ | 2 => x₂ | 3 => u | 4 => w
      have hne : ∀ i j : Fin 5, i.val < j.val → g i ≠ g j := fun i j hij ↦ by
        fin_cases i <;> fin_cases j <;> dsimp [g]
        all_goals first
          | exact absurd hij (by decide) | exact h01.ne | exact h12.ne | exact h02.ne | exact huw
          | (intro h; apply hun; simp [h]; done) | (intro h; exact hwn_m (by simp [h]))
      refine .inr ⟨(isoOfEmbeddingSameCard (embeddingOfUpper g hne fun i j hij ↦ ?_)
        (by simp [hcard])).symm⟩
      fin_cases i <;> fin_cases j <;> dsimp [g]
      all_goals first
        | exact absurd hij (by decide)
        | exact iff_true_of h01 (by decide) | exact iff_true_of h12 (by decide)
        | exact iff_true_of h02 (by decide) | exact iff_true_of hu0.symm (by decide)
        | exact iff_true_of hwu.symm (by decide)
        | exact iff_false_of (fun h ↦ hu1 h.symm) (by decide)
        | exact iff_false_of (fun h ↦ hu2 h.symm) (by decide)
        | exact iff_false_of (fun h ↦ hwn.1 h.symm) (by decide)
        | exact iff_false_of (fun h ↦ hwn.2.1 h.symm) (by decide)
        | exact iff_false_of (fun h ↦ hwn.2.2 h.symm) (by decide)

/-- Every connected simple graph `G` on `5` vertices with `α(G) = 2` is isomorphic to `C₅`,
contains a dominating triangle, or is isomorphic to `graphPawTail`. -/
theorem card_eq_five_indepNum_two_classification [Fintype V]
    (hcard : Fintype.card V = 5) (hconn : G.Connected) (hα : G.indepNum = 2) :
    Nonempty (G ≃g cycleGraph 5) ∨ G.HasDominatingTriangle ∨ Nonempty (G ≃g graphPawTail) := by
  classical
  by_cases htri : ∃ a b c : V, G.Adj a b ∧ G.Adj b c ∧ G.Adj a c
  · obtain ⟨a, b, c, hab, hbc, hac⟩ := htri
    obtain ⟨d, e, hde, hd_not, he_not, hall⟩ := card_five_exists_rest hcard hab.ne hac.ne hbc.ne
    by_cases hdom : (G.Adj d a ∨ G.Adj d b ∨ G.Adj d c) ∧ (G.Adj e a ∨ G.Adj e b ∨ G.Adj e c)
    · exact .inr <| .inl <| hasDominatingTriangle_of_rest hab hbc hac fun v hv ↦ by
        rcases hall v with rfl | rfl | rfl | rfl | rfl <;>
          first | exact hdom.1 | exact hdom.2 | exact (hv (by simp)).elim
    · have hcase (u w : V) (huw : u ≠ w) (hu_not : u ∉ ({a, b, c} : Set V))
          (hw_not : w ∉ ({a, b, c} : Set V)) (hall' : ∀ x, x = a ∨ x = b ∨ x = c ∨ x = u ∨ x = w)
          (hw_nadj : ¬ G.Adj w a ∧ ¬ G.Adj w b ∧ ¬ G.Adj w c) :
          G.HasDominatingTriangle ∨ Nonempty (G ≃g graphPawTail) := by
        have hwu : G.Adj w u := by
          obtain ⟨z, hz⟩ := (hconn a w).nonempty_neighborSet_right (fun h ↦ hw_not (by simp [h]))
          rcases hall' z with h | h | h | h | h
          all_goals first
            | exact h ▸ hz | exact (G.loopless.irrefl w (h ▸ hz)).elim
            | exact (hw_nadj.1 (h ▸ hz)).elim | exact (hw_nadj.2.1 (h ▸ hz)).elim
            | exact (hw_nadj.2.2 (h ▸ hz)).elim
        have hu_nb : G.Adj u a ∨ G.Adj u b ∨ G.Adj u c := by
          by_contra h; push Not at h
          have hstep : ∀ {x y : V}, G.Adj x y → (x = u ∨ x = w) → (y = u ∨ y = w) :=
            fun hx₁₂ hx ↦ by
              rcases hx with rfl | rfl <;> rcases hall' _ with hy | hy | hy | hy | hy
              all_goals first
                | exact .inl hy | exact .inr hy | exact (h.1 (hy ▸ hx₁₂)).elim
                | exact (h.2.1 (hy ▸ hx₁₂)).elim | exact (h.2.2 (hy ▸ hx₁₂)).elim
                | exact (hw_nadj.1 (hy ▸ hx₁₂)).elim | exact (hw_nadj.2.1 (hy ▸ hx₁₂)).elim
                | exact (hw_nadj.2.2 (hy ▸ hx₁₂)).elim
          obtain ⟨p⟩ := hconn u a
          exact (walk_mem_pair_of_no_exit hstep p (.inl rfl)).elim
            (fun h1 ↦ hu_not (by simp [h1])) (fun h1 ↦ hw_not (by simp [h1]))
        rcases hu_nb with hua | hub | huc
        · exact card_five_domTriangle_or_pawTail hcard hab hbc hac huw hu_not hw_not hall'
            hw_nadj hua hwu
        · exact card_five_domTriangle_or_pawTail hcard hbc hac.symm hab.symm huw
            (by rintro (rfl | rfl | rfl) <;> exact hu_not (by simp))
            (by rintro (rfl | rfl | rfl) <;> exact hw_not (by simp))
            (fun x ↦ by rcases hall' x <;> tauto) ⟨hw_nadj.2.1, hw_nadj.2.2, hw_nadj.1⟩ hub hwu
        · exact card_five_domTriangle_or_pawTail hcard hac.symm hab hbc.symm huw
            (by rintro (rfl | rfl | rfl) <;> exact hu_not (by simp))
            (by rintro (rfl | rfl | rfl) <;> exact hw_not (by simp))
            (fun x ↦ by rcases hall' x <;> tauto) ⟨hw_nadj.2.2, hw_nadj.1, hw_nadj.2.1⟩ huc hwu
      by_cases hd_ok : G.Adj d a ∨ G.Adj d b ∨ G.Adj d c
      · exact .inr <| hcase d e hde hd_not he_not hall
          (by_contra fun h' ↦ by push Not at h'; exact hdom ⟨hd_ok, by tauto⟩)
      · push Not at hd_ok
        exact .inr <| hcase e d hde.symm he_not hd_not (fun x ↦ by rcases hall x <;> tauto) hd_ok
  · push Not at htri; exact .inl <| card_five_triangle_free_iso_C5 hcard hconn hα htri

private def graphG2IsoE2 : graphG2 ≃g graphEk 2 where
  toFun | 0 => 2 | 1 => 0 | 2 => 3 | 3 => 1
  invFun | 0 => 1 | 1 => 3 | 2 => 0 | 3 => 2
  left_inv x := by fin_cases x <;> rfl
  right_inv x := by fin_cases x <;> rfl
  map_rel_iff' {a b} := by fin_cases a <;> fin_cases b <;> decide

/-- Every simple graph `H` on `4` vertices with `cliqueNum ≤ 3` is either triangle-free or
isomorphic to `\mathbb{G}'_1`, `\mathbb{G}_1`, or `\mathbb{E}_2`. -/
theorem card_four_cliqueNum_le_three_classification [Fintype V]
    (hcard : Fintype.card V = 4) (hcl : H.cliqueNum ≤ 3) :
    H.CliqueFree 3 ∨ Nonempty (H ≃g graphG1Prime) ∨
      Nonempty (H ≃g graphG1) ∨ Nonempty (H ≃g graphEk 2) := by
  classical
  by_cases hcf : H.CliqueFree 3
  · exact .inl hcf
  · rw [CliqueFree] at hcf; push Not at hcf
    obtain ⟨s, hs⟩ := hcf; obtain ⟨a, b, c, hab, hac, hbc, -⟩ := is3Clique_iff.mp hs
    obtain ⟨d, hda, hdb, hdc, hall⟩ := card_four_exists_fourth hcard hab.ne hac.ne hbc.ne
    have hnot_all : ¬ H.Adj d a ∨ ¬ H.Adj d b ∨ ¬ H.Adj d c := by
      by_contra h; push Not at h
      have h4 : H.IsClique (Finset.univ : Finset V) := fun x _ y _ hxy ↦ by
        rcases hall x with rfl | rfl | rfl | rfl <;> rcases hall y with rfl | rfl | rfl | rfl
        all_goals first
          | exact (hxy rfl).elim | exact hab | exact hab.symm | exact hbc | exact hbc.symm
          | exact hac | exact hac.symm | exact h.1 | exact h.1.symm | exact h.2.1
          | exact h.2.1.symm | exact h.2.2 | exact h.2.2.symm
      have := h4.card_le_cliqueNum; rw [Finset.card_univ, hcard] at this; omega
    by_cases hsome : H.Adj d a ∨ H.Adj d b ∨ H.Adj d c
    · rcases exists_embedding_G1_or_G2_of_some_and_not_all hab hbc hac
        (by rintro (rfl | rfl | rfl) <;> tauto) hsome hnot_all with h | h
      · obtain ⟨f⟩ := h
        exact .inr <| .inr <| .inl ⟨(isoOfEmbeddingSameCard f (by simp [hcard])).symm⟩
      · obtain ⟨f⟩ := h
        exact .inr <| .inr <| .inr
          ⟨(isoOfEmbeddingSameCard f (by simp [hcard])).symm.trans graphG2IsoE2⟩
    · push Not at hsome
      let g : Fin 4 → V := fun i ↦ match i with | 0 => a | 1 => b | 2 => c | 3 => d
      have hne : ∀ i j : Fin 4, i.val < j.val → g i ≠ g j := fun i j hij ↦ by
        fin_cases i <;> fin_cases j <;> dsimp [g]
        all_goals first
          | exact absurd hij (by decide) | exact hab.ne | exact hac.ne | exact hbc.ne
          | exact hda.symm | exact hdb.symm | exact hdc.symm
      refine .inr <| .inl ⟨(isoOfEmbeddingSameCard
        (embeddingOfUpper g hne fun i j hij ↦ ?_) (by simp [hcard])).symm⟩
      fin_cases i <;> fin_cases j <;> dsimp [g]
      all_goals first
        | exact absurd hij (by decide)
        | exact iff_true_of hab (by decide) | exact iff_true_of hac (by decide)
        | exact iff_true_of hbc (by decide)
        | exact iff_false_of (fun h ↦ hsome.1 h.symm) (by decide)
        | exact iff_false_of (fun h ↦ hsome.2.1 h.symm) (by decide)
        | exact iff_false_of (fun h ↦ hsome.2.2 h.symm) (by decide)

/-- If `H` is a finite simple graph on at least `5` vertices with `cliqueNum ≤ 3` such that every
two non-edges of `H` share a vertex, then `H ≃g graphEk 3`. -/
theorem pairwise_intersecting_nonEdges_iso_E3 [Fintype V]
    (hcard : 5 ≤ Fintype.card V) (hcl : H.cliqueNum ≤ 3)
    (hint : ∀ u₁ v₁ u₂ v₂ : V, u₁ ≠ v₁ → ¬ H.Adj u₁ v₁ → u₂ ≠ v₂ → ¬ H.Adj u₂ v₂ →
      (({u₁, v₁} : Set V) ∩ {u₂, v₂}).Nonempty) :
    Nonempty (H ≃g graphEk 3) := by
  classical
  have hcl3 : ∀ S : Finset V, (∀ x ∈ S, ∀ y ∈ S, x ≠ y → H.Adj x y) → S.card ≤ 3 :=
    fun S hS ↦ (IsClique.card_le_cliqueNum (G := H) hS).trans hcl
  obtain ⟨a, b, hab_ne, hab_nadj⟩ : ∃ a b : V, a ≠ b ∧ ¬ H.Adj a b := by_contra fun h ↦ by
    push Not at h
    have := hcl3 Finset.univ fun x _ y _ hxy ↦ h x y hxy; rw [Finset.card_univ] at this; omega
  have hex_off (v : V) : ∃ x y : V, x ≠ v ∧ y ≠ v ∧ x ≠ y ∧ ¬ H.Adj x y := by_contra fun h ↦ by
    push Not at h
    have := hcl3 (Finset.univ.erase v) fun x hx y hy hxy ↦
      h x y (Finset.ne_of_mem_erase hx) (Finset.ne_of_mem_erase hy) hxy
    rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ] at this; omega
  obtain ⟨x, y, hxa, hya, hxy_ne, hxy_nadj⟩ := hex_off a
  obtain ⟨_, hz1, hz2⟩ := hint a b x y hab_ne hab_nadj hxy_ne hxy_nadj
  obtain ⟨c, hca, hcb, hbc_nadj⟩ : ∃ c : V, c ≠ a ∧ c ≠ b ∧ ¬ H.Adj b c :=
    (by rcases hz1 with rfl | rfl <;> [rcases hz2 with rfl | rfl <;> tauto; exact hz2] :
      b = x ∨ b = y).elim (fun h ↦ ⟨y, hya, h ▸ hxy_ne.symm, h ▸ hxy_nadj⟩)
      (fun h ↦ ⟨x, hxa, h ▸ hxy_ne, fun ha ↦ hxy_nadj (h ▸ ha).symm⟩)
  obtain ⟨u, w, hub, hwb, huw_ne, huw_nadj⟩ := hex_off b
  have hmem_pair {p₁ q₁ p₂ q₂ : V} (h1 : p₁ ≠ q₁) (hn1 : ¬ H.Adj p₁ q₁) (h2 : p₂ ≠ q₂)
      (hn2 : ¬ H.Adj p₂ q₂) (hnot : p₁ ≠ p₂ ∧ p₁ ≠ q₂) : q₁ = p₂ ∨ q₁ = q₂ := by
    obtain ⟨_, hr1, hr2⟩ := hint p₁ q₁ p₂ q₂ h1 hn1 h2 hn2
    rcases hr1 with rfl | rfl <;> [rcases hr2 with rfl | rfl <;> tauto; exact hr2]
  have hac_nadj : ¬ H.Adj a c := by
    have h1 := hmem_pair hab_ne.symm (fun h ↦ hab_nadj h.symm) huw_ne huw_nadj
      ⟨hub.symm, hwb.symm⟩
    have h2 := hmem_pair hcb.symm hbc_nadj huw_ne huw_nadj ⟨hub.symm, hwb.symm⟩
    rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
    all_goals first | exact (hca rfl).elim | exact huw_nadj | exact fun h ↦ huw_nadj h.symm
  have hall_adj_off : ∀ d : V, d ∉ ({a, b, c} : Set V) → ∀ v : V, d ≠ v → H.Adj d v := by
    intro d hd v hdv; by_contra hn
    have hda : d ≠ a ∧ d ≠ b ∧ d ≠ c :=
      ⟨fun h ↦ hd (by simp [h]), fun h ↦ hd (by simp [h]), fun h ↦ hd (by simp [h])⟩
    have hv1 := hmem_pair hdv hn hab_ne hab_nadj ⟨hda.1, hda.2.1⟩
    have hv2 := hmem_pair hdv hn hcb.symm hbc_nadj ⟨hda.2.1, hda.2.2⟩
    have hv3 := hmem_pair hdv hn hca.symm hac_nadj ⟨hda.1, hda.2.2⟩
    rcases hv1 with rfl | rfl
    · exact hv2.elim hab_ne fun h ↦ hca h.symm
    · exact hv3.elim (fun h ↦ hab_ne h.symm) fun h ↦ hcb h.symm
  let R : Finset V := Finset.univ \ {a, b, c}
  have hRa_cl : (insert a R).card ≤ 3 := hcl3 (insert a R) fun u hu v hv huv ↦ by
    simp only [R, Finset.mem_insert, mem_sdiff_three_iff] at hu hv
    rcases hu with rfl | hu'
    · exact hv.elim (fun h ↦ (huv h.symm).elim) fun hv' ↦
        (hall_adj_off v (by simp [hv']) _ huv.symm).symm
    · exact hall_adj_off u (by simp [hu']) v huv
  rw [Finset.card_insert_of_notMem (by simp [R])] at hRa_cl
  have hcard5 : Fintype.card V = 5 := by
    have := card_sdiff_three_mem hab_ne hca.symm hcb.symm (Fintype.card V - 3) (by omega)
    change R.card = Fintype.card V - 3 at this; omega
  obtain ⟨d, e, hde, hReq⟩ :=
    Finset.card_eq_two.mp (card_sdiff_three_mem hab_ne hca.symm hcb.symm 2 hcard5)
  have hnot_of_R : ∀ z ∈ R, z ∉ ({a, b, c} : Set V) := fun z hz ↦ by
    simpa [R, mem_sdiff_three_iff] using hz
  have hd_not := hnot_of_R d (by simp [R, hReq]); have he_not := hnot_of_R e (by simp [R, hReq])
  let g : Fin 5 → V := fun i ↦ match i with | 0 => a | 1 => b | 2 => c | 3 => d | 4 => e
  have hne : ∀ i j : Fin 5, i.val < j.val → g i ≠ g j := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> dsimp [g]
    all_goals first
      | exact absurd hij (by decide) | exact hab_ne | exact hca.symm
      | exact hcb.symm | exact hde
      | (intro h; apply hd_not; simp [h]; done) | (intro h; exact he_not (by simp [h]))
  have hd_all := hall_adj_off d hd_not; have he_all := hall_adj_off e he_not
  refine ⟨(isoOfEmbeddingSameCard (embeddingOfUpper g hne fun i j hij ↦ ?_)
    (by simp [hcard5])).symm⟩
  fin_cases i <;> fin_cases j <;> dsimp [g]
  all_goals first
    | exact absurd hij (by decide)
    | exact iff_false_of hab_nadj (by decide) | exact iff_false_of hbc_nadj (by decide)
    | exact iff_false_of hac_nadj (by decide) | exact iff_true_of (hd_all e hde) (by decide)
    | exact iff_true_of (hd_all _ (fun h ↦ hd_not (by simp [h]))).symm (by decide)
    | exact iff_true_of (he_all _ (fun h ↦ he_not (by simp [h]))).symm (by decide)

end StructureTheorems

end Papers.arxiv_2112_04844
