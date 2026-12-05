module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richard C. Tillquist, Rafael M. Frongillo,
   and Manuel E. Lladser, "Truncated Metric Dimension for Finite Graphs", arXiv:2106.14314 (v1),
   https://arxiv.org/abs/2106.14314. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_14314.ExtremeGraphsBipartite

/-!
# Graphs with Extreme Truncated Metric Dimension ($n - 1$ and $n - 2$)

This module completes the formalization of Section 4.1 of Richard C. Tillquist, Rafael M.
Frongillo, and Manuel E. Lladser, *Truncated Metric Dimension for Finite Graphs*
(`arXiv:2106.14314v1`), building on `Papers.arxiv_2106_14314.ExtremeGraphsTop` and
`Papers.arxiv_2106_14314.ExtremeGraphsBipartite` (whose public declarations are re-exported):

1. **Lemma 4.1 (``)**:
   `Papers.arxiv_2106_14314.truncatedMetricDim_one_lt_card_sub_one` — for any connected
   non-complete graph $G$ on $n > 2$ vertices, $\beta_1(G) < n - 1$.
2. **Corollary 4.1 (``)**:
   `Papers.arxiv_2106_14314.truncatedMetricDim_eq_card_sub_one_iff_eq_top` and
   `Papers.arxiv_2106_14314.truncatedMetricDim_eq_card_sub_one_iff_nonempty_iso_top` — for
   $n \ge 2$ and $k > 0$, $\beta_k(G) = n - 1$ if and only if $G \cong K_n$.
3. **Lemma 4.2 (``)**:
   `Papers.arxiv_2106_14314.exists_join_sum_top_of_diam_two`,
   `Papers.arxiv_2106_14314.diam_two_beta_eq_card_sub_two_iff`, and
   `Papers.arxiv_2106_14314.truncatedMetricDim_eq_card_sub_two_iff` — for $k \ge 1$ and a
   finite connected graph $G$ on $n \ge 4$ vertices, $\beta_k(G) = n - 2$ if and only if $G$ is
   isomorphic to $K_{s, t}$ ($s, t \ge 1$), $K_s + \overline{K_t}$ ($s \ge 1, t \ge 2$),
   $K_s + (K_1 \cup K_t)$ ($s, t \ge 1$), or $P_4$ when $k = 1$.

## Main declarations

* `Papers.arxiv_2106_14314.exists_join_sum_top_of_diam_two`,
  `Papers.arxiv_2106_14314.diam_two_beta_eq_card_sub_two_iff`,
  `Papers.arxiv_2106_14314.truncatedMetricDim_eq_card_sub_two_iff`.
* Re-exported from `Papers.arxiv_2106_14314.ExtremeGraphsTop`:
  `Papers.arxiv_2106_14314.truncatedMetricDim_one_lt_card_sub_one`,
  `Papers.arxiv_2106_14314.truncatedMetricDim_top`,
  `Papers.arxiv_2106_14314.truncatedMetricDim_eq_card_sub_one_iff_eq_top`,
  `Papers.arxiv_2106_14314.truncatedMetricDim_eq_card_sub_one_iff_nonempty_iso_top`.

## Source correspondence

* `arxiv.tex` (`arXiv:2106.14314v1`):
  * Lemma 4.1 (``):
    `Papers.arxiv_2106_14314.truncatedMetricDim_one_lt_card_sub_one`.
  * Corollary 4.1 (``):
    `Papers.arxiv_2106_14314.truncatedMetricDim_eq_card_sub_one_iff_eq_top`,
    `Papers.arxiv_2106_14314.truncatedMetricDim_eq_card_sub_one_iff_nonempty_iso_top`.
  * Lemma 4.2 (``):
    `Papers.arxiv_2106_14314.exists_join_sum_top_of_diam_two`,
    `Papers.arxiv_2106_14314.diam_two_beta_eq_card_sub_two_iff`,
    `Papers.arxiv_2106_14314.truncatedMetricDim_eq_card_sub_two_iff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2106_14314

open SimpleGraph

variable {V : Type*}

/-! ### Non-Complete-Multipartite Case and Diameter-2 Characterization -/

/-- Structural classification in the non-complete-multipartite case (Lemma 4.2): if $G$ is a
finite connected graph on $n \ge 4$ vertices with $\mathrm{diam}(G) = 2$ and
$\beta_1(G) = n - 2$ that is not complete multipartite, then $G$ is isomorphic to
$K_s + (K_1 \cup K_t)$ for some $s, t \ge 1$. -/
theorem exists_join_sum_top_of_diam_two [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (hn : 4 ≤ Fintype.card V) (hdiam : G.diam = 2)
    (hdim : truncatedMetricDim G 1 = Fintype.card V - 2) (hmp : ¬ G.IsCompleteMultipartite) :
    ∃ s t : ℕ, 1 ≤ s ∧ 1 ≤ t ∧
      Nonempty (G ≃g (⊤ : SimpleGraph (Fin s)).join
        ((⊤ : SimpleGraph (Fin 1)).sum (⊤ : SimpleGraph (Fin t)))) := by
  classical
  have hno_triple := no_resolving_triple_compl hconn hn hdim
  have hcomm_nbr : ∀ u v : V, u ≠ v → ¬ G.Adj u v → ∃ e : V, G.Adj e u ∧ G.Adj e v := by
    intro u v huv hnot
    have hd_le : G.dist u v ≤ 2 := hdiam ▸ dist_le_diam (connected_ediam_ne_top hconn)
    have hd_gt : 1 < G.dist u v := hconn.one_lt_dist_of_ne_of_not_adj huv hnot
    obtain ⟨e, hev, hue⟩ := exists_adj_dist_pred hconn (show G.dist u v = 2 by omega)
    exact ⟨e, (dist_eq_one_iff_adj.mp hue).symm, hev⟩
  have hex_p3 :
      ∃ a b c : V, a ≠ b ∧ b ≠ c ∧ a ≠ c ∧ ¬ G.Adj a b ∧ ¬ G.Adj b c ∧ G.Adj a c := by
    rw [IsCompleteMultipartite, isTrans_def] at hmp; push Not at hmp
    obtain ⟨a, b, c, hab, hbc, hac⟩ := hmp
    exact ⟨a, b, c, fun h ↦ hbc (h ▸ hac), fun h ↦ hab (h ▸ hac), hac.ne, hab, hbc, hac⟩
  obtain ⟨a, b, c, hab, hbc, hac, hnot_ab, hnot_bc, hadj_ac⟩ := hex_p3
  have hclaim1 : ∀ u w d : V, u ≠ b → b ≠ w → u ≠ w → ¬ G.Adj u b → ¬ G.Adj b w →
      G.Adj u w → d ≠ u → d ≠ b → d ≠ w → G.Adj u d := by
    intro u w d hub hbw huw hnot_ub hnot_bw hadj_uw hdu hdb hdw
    by_contra hnot_ud
    obtain ⟨e, heu, heb⟩ := hcomm_nbr u b hub hnot_ub
    have he_ne_u : e ≠ u := heu.ne
    have he_ne_b : e ≠ b := heb.ne
    have he_ne_w : e ≠ w := fun h ↦ hnot_bw (h ▸ heb.symm)
    have he_ne_d : e ≠ d := fun h ↦ hnot_ud (h ▸ heu.symm)
    obtain ⟨x, hx, y, hy, hxy, hagree⟩ := hno_triple d w e hdw he_ne_d.symm he_ne_w.symm
    have hu_not : u ∉ ({d, w, e} : Finset V) := by simp [hdu.symm, huw, he_ne_u.symm]
    have hb_not : b ∉ ({d, w, e} : Finset V) := by simp [hdb.symm, hbw, he_ne_b.symm]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    · exact hxy rfl
    · exact hnot_ud ((hagree u hu_not).mpr hadj_uw.symm).symm
    · exact hnot_ud ((hagree u hu_not).mpr heu).symm
    · exact hnot_ud ((hagree u hu_not).mp hadj_uw.symm).symm
    · exact hxy rfl
    · exact hnot_bw ((hagree b hb_not).mpr heb).symm
    · exact hnot_ud ((hagree u hu_not).mp heu).symm
    · exact hnot_bw ((hagree b hb_not).mp heb).symm
    · exact hxy rfl
  let T : Finset V := Finset.univ.filter fun v : V ↦ v ≠ b ∧ ¬ G.Adj b v
  let S : Finset V := Finset.univ.filter fun v : V ↦ G.Adj b v
  have haT : a ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab, fun h ↦ hnot_ab h.symm⟩
  have hcT : c ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbc.symm, hnot_bc⟩
  have hT_pos : 1 ≤ T.card := Finset.card_pos.mpr ⟨a, haT⟩
  have hS_pos : 1 ≤ S.card := by
    obtain ⟨e, -, heb⟩ := hcomm_nbr a b hab hnot_ab
    exact Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, heb.symm⟩⟩
  have hadj_a_all : ∀ v : V, v ≠ a → v ≠ b → G.Adj a v := by
    intro v hva hvb
    by_cases hvc : v = c
    · exact hvc ▸ hadj_ac
    · exact hclaim1 a c v hab hbc hac hnot_ab hnot_bc hadj_ac hva hvb hvc
  have hadj_T_all : ∀ u ∈ T, ∀ v : V, v ≠ u → v ≠ b → G.Adj u v := by
    intro u hu v hvu hvb
    by_cases hua : u = a
    · exact hua ▸ hadj_a_all v (hua ▸ hvu) hvb
    · have hub : u ≠ b := (Finset.mem_filter.mp hu).2.1
      have hnot_bu : ¬ G.Adj b u := (Finset.mem_filter.mp hu).2.2
      have hadj_ua : G.Adj u a := (hadj_a_all u hua hub).symm
      by_cases hva' : v = a
      · exact hva' ▸ hadj_ua
      · exact hclaim1 u a v hub hab.symm hua (fun h ↦ hnot_bu h.symm)
          (fun h ↦ hnot_ab h.symm) hadj_ua hvu hvb hva'
  have hS_clique : ∀ w₁ ∈ S, ∀ w₂ ∈ S, w₁ ≠ w₂ → G.Adj w₁ w₂ := by
    intro w₁ hw₁ w₂ hw₂ hne
    by_contra hnot
    have hbw1 : G.Adj b w₁ := (Finset.mem_filter.mp hw₁).2
    have hbw2 : G.Adj b w₂ := (Finset.mem_filter.mp hw₂).2
    have hw1b : w₁ ≠ b := hbw1.ne.symm
    have hw2b : w₂ ≠ b := hbw2.ne.symm
    have hw1a : w₁ ≠ a := fun h ↦ hnot_ab (h ▸ hbw1.symm)
    have hw2a : w₂ ≠ a := fun h ↦ hnot_ab (h ▸ hbw2.symm)
    have hw1c : w₁ ≠ c := fun h ↦ hnot_bc (h ▸ hbw1)
    obtain ⟨x, hx, y, hy, hxy, hagree⟩ := hno_triple a b w₁ hab hw1a.symm hw1b.symm
    have hc_not : c ∉ ({a, b, w₁} : Finset V) := by simp [hac.symm, hbc.symm, hw1c.symm]
    have hw2_not : w₂ ∉ ({a, b, w₁} : Finset V) := by simp [hw2a, hw2b, hne.symm]
    have haw2 : G.Adj a w₂ := hadj_a_all w₂ hw2a hw2b
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    · exact hxy rfl
    · exact hnot_bc ((hagree c hc_not).mp hadj_ac)
    · exact hnot ((hagree w₂ hw2_not).mp haw2)
    · exact hnot_bc ((hagree c hc_not).mpr hadj_ac)
    · exact hxy rfl
    · exact hnot ((hagree w₂ hw2_not).mp hbw2)
    · exact hnot ((hagree w₂ hw2_not).mpr haw2)
    · exact hnot ((hagree w₂ hw2_not).mpr hbw2)
    · exact hxy rfl
  refine ⟨S.card, T.card, hS_pos, hT_pos, ?_⟩
  let eS : {v : V // v ∈ S} ≃ Fin S.card := Fintype.equivFinOfCardEq (by simp)
  let eT : {v : V // v ∈ T} ≃ Fin T.card := Fintype.equivFinOfCardEq (by simp)
  let eB : {v : V // v = b} ≃ Fin 1 :=
    { toFun := fun _ ↦ 0
      invFun := fun _ ↦ ⟨b, rfl⟩
      left_inv := fun ⟨_, h⟩ ↦ Subtype.ext h.symm
      right_inv := fun i ↦ Fin.ext (by omega) }
  let splitEquiv : V ≃ {v : V // v ∈ S} ⊕ ({v : V // v = b} ⊕ {v : V // v ∈ T}) :=
    { toFun := fun v ↦
        if hvS : v ∈ S then .inl ⟨v, hvS⟩
        else if hvb : v = b then .inr (.inl ⟨v, hvb⟩)
        else .inr (.inr ⟨v, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hvb, by simpa [S] using hvS⟩⟩)
      invFun := Sum.elim Subtype.val (Sum.elim Subtype.val Subtype.val)
      left_inv := fun v ↦ by dsimp only; split_ifs <;> rfl
      right_inv := fun x ↦ by
        rcases x with ⟨v, hv⟩ | ⟨v, hv⟩ | ⟨v, hv⟩
        · simp [hv]
        · have hbS : b ∉ S := by simp [S]
          dsimp only [Sum.elim_inr, Sum.elim_inl]
          subst hv
          simp [hbS]
        · have hv1 : v ∉ S := by have := (Finset.mem_filter.mp hv).2.2; simp [S, this]
          have hv2 : v ≠ b := (Finset.mem_filter.mp hv).2.1
          simp [hv1, hv2] }
  have hbS : b ∉ S := by simp [S]
  refine ⟨⟨splitEquiv.trans (Equiv.sumCongr eS (Equiv.sumCongr eB eT)), ?_⟩⟩
  intro u v
  simp only [Equiv.trans_apply, Equiv.sumCongr_apply, splitEquiv, Equiv.coe_fn_mk]
  by_cases huS : u ∈ S <;> by_cases hvS : v ∈ S
  · simp only [huS, hvS, ↓reduceDIte, Sum.map_inl, join_adj_inl, top_adj, ne_eq,
      EmbeddingLike.apply_eq_iff_eq, Subtype.mk.injEq]
    exact ⟨fun hne ↦ hS_clique u huS v hvS hne, Adj.ne⟩
  · by_cases hvB : v = b
    · simp only [huS, hvB, ↓reduceDIte, hbS, Sum.map_inl, Sum.map_inr,
        join_adj_inl_inr]
      have hbu : G.Adj u b := (Finset.mem_filter.mp huS).2.symm
      exact (iff_true_intro (hvB ▸ hbu)).symm
    · have hvT : v ∈ T :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvB, by simpa [S] using hvS⟩
      have hub : u ≠ b := (Finset.mem_filter.mp huS).2.ne.symm
      have huv : u ≠ v := fun h ↦ hvS (h ▸ huS)
      simp [huS, hvS, hvB, (hadj_T_all v hvT u huv hub).symm]
  · by_cases huB : u = b
    · simp only [hvS, huB, ↓reduceDIte, hbS, Sum.map_inr, Sum.map_inl,
        join_adj_inr_inl]
      have hbv : G.Adj b v := (Finset.mem_filter.mp hvS).2
      exact (iff_true_intro (huB ▸ hbv)).symm
    · have huT : u ∈ T :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, huB, by simpa [S] using huS⟩
      have hvb : v ≠ b := (Finset.mem_filter.mp hvS).2.ne.symm
      have hvu : v ≠ u := fun h ↦ huS (h ▸ hvS)
      simp [huS, hvS, huB, hadj_T_all u huT v hvu hvb]
  · by_cases huB : u = b <;> by_cases hvB : v = b
    · rw [huB, hvB]
      simp [hbS]
    · have hvT : v ∈ T :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvB, by simpa [S] using hvS⟩
      have hnot : ¬ G.Adj b v := (Finset.mem_filter.mp hvT).2.2
      simp only [hvS, huB, hvB, ↓reduceDIte, hbS, Sum.map_inr, join_adj_inr,
        Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, sum_adj]
      exact (iff_false_intro (huB ▸ hnot)).symm
    · have huT : u ∈ T :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, huB, by simpa [S] using huS⟩
      have hnot : ¬ G.Adj u b := fun h ↦ (Finset.mem_filter.mp huT).2.2 h.symm
      simp only [huS, huB, hvB, ↓reduceDIte, hbS, Sum.map_inr, join_adj_inr,
        Equiv.sumCongr_apply, Sum.map_inr, Sum.map_inl, sum_adj]
      exact (iff_false_intro (hvB ▸ hnot)).symm
    · have huT : u ∈ T :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, huB, by simpa [S] using huS⟩
      have hvT : v ∈ T :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvB, by simpa [S] using hvS⟩
      simp only [huS, huB, hvS, hvB, ↓reduceDIte, Sum.map_inr, join_adj_inr,
        Equiv.sumCongr_apply, sum_adj_inr, top_adj, ne_eq, EmbeddingLike.apply_eq_iff_eq,
        Subtype.mk.injEq]
      exact ⟨fun hne ↦ hadj_T_all u huT v (fun h ↦ hne h.symm) hvB, Adj.ne⟩

/-- Diameter-$2$ classification (Chartrand et al. 2000, Theorem 4) for
`truncatedMetricDim G 1 = |V| - 2`. -/
theorem diam_two_beta_eq_card_sub_two_iff [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (hn : 4 ≤ Fintype.card V) (hdiam : G.diam = 2) :
    truncatedMetricDim G 1 = Fintype.card V - 2 ↔
      (∃ s t : ℕ, 1 ≤ s ∧ 1 ≤ t ∧ Nonempty (G ≃g completeBipartiteGraph (Fin s) (Fin t))) ∨
      (∃ s t : ℕ, 1 ≤ s ∧ 2 ≤ t ∧
        Nonempty (G ≃g (⊤ : SimpleGraph (Fin s)).join (⊥ : SimpleGraph (Fin t)))) ∨
      (∃ s t : ℕ, 1 ≤ s ∧ 1 ≤ t ∧
        Nonempty (G ≃g (⊤ : SimpleGraph (Fin s)).join
          ((⊤ : SimpleGraph (Fin 1)).sum (⊤ : SimpleGraph (Fin t))))) := by
  classical
  have hne_top : G ≠ ⊤ := by
    intro htop
    have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    have hed : (⊤ : SimpleGraph V).ediam = 1 := by rw [ediam]; simp [eccent_top]
    have hd1 : (⊤ : SimpleGraph V).diam = 1 := by rw [diam, hed]; rfl
    rw [htop] at hdiam; omega
  have hle_n2 : truncatedMetricDim G 1 ≤ Fintype.card V - 2 := by
    have := truncatedMetricDim_one_lt_card_sub_one hconn hne_top (by omega); omega
  constructor
  · intro hdim
    by_cases hmp : G.IsCompleteMultipartite
    · rcases exists_bipartite_or_join_bot_of_diam_two hconn hn hdiam hdim hmp with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (exists_join_sum_top_of_diam_two hconn hn hdiam hdim hmp))
  · intro hfam
    apply le_antisymm hle_n2
    rcases hfam with ⟨s, t, hs, ht, ⟨f⟩⟩ | ⟨s, t, hs, ht, ⟨f⟩⟩ | ⟨s, t, hs, _ht, ⟨f⟩⟩
    · have hcard : Fintype.card V = s + t := by
        simpa [Fintype.card_sum, Fintype.card_fin] using Fintype.card_congr f.toEquiv
      rw [iso_truncatedMetricDim_eq f 1, hcard]
      exact card_sub_two_le_completeBipartite hs ht
    · have hcard : Fintype.card V = s + t := by
        simpa [Fintype.card_sum, Fintype.card_fin] using Fintype.card_congr f.toEquiv
      rw [iso_truncatedMetricDim_eq f 1, hcard]
      exact card_sub_two_le_join_bot hs ht
    · have hcard : Fintype.card V = s + (1 + t) := by
        simpa [Fintype.card_sum, Fintype.card_fin] using Fintype.card_congr f.toEquiv
      rw [iso_truncatedMetricDim_eq f 1, hcard]
      exact card_sub_two_le_join_sum_top hs

/-! ### Lemma 4.2: Graphs with $\beta_k(G) = n - 2$ -/

/-- **Lemma 4.2 (``)**: for $k \ge 1$ and a finite connected
graph $G$ on $n \ge 4$ vertices, $\beta_k(G) = n - 2$ if and only if $G$ is isomorphic to
$K_{s, t}$ ($s, t \ge 1$), $K_s + \overline{K_t}$ ($s \ge 1, t \ge 2$),
$K_s + (K_1 \cup K_t)$ ($s, t \ge 1$), or $P_4$ when $k = 1$. -/
theorem truncatedMetricDim_eq_card_sub_two_iff [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (hn : 4 ≤ Fintype.card V) {k : ℕ} (hk : 1 ≤ k) :
    truncatedMetricDim G k = Fintype.card V - 2 ↔
      (∃ s t : ℕ, 1 ≤ s ∧ 1 ≤ t ∧ Nonempty (G ≃g completeBipartiteGraph (Fin s) (Fin t))) ∨
      (∃ s t : ℕ, 1 ≤ s ∧ 2 ≤ t ∧
        Nonempty (G ≃g (⊤ : SimpleGraph (Fin s)).join (⊥ : SimpleGraph (Fin t)))) ∨
      (∃ s t : ℕ, 1 ≤ s ∧ 1 ≤ t ∧
        Nonempty (G ≃g (⊤ : SimpleGraph (Fin s)).join
          ((⊤ : SimpleGraph (Fin 1)).sum (⊤ : SimpleGraph (Fin t))))) ∨
      (k = 1 ∧ Nonempty (G ≃g pathGraph 4)) := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hdiam_two_eq : G.diam = 2 → truncatedMetricDim G k = truncatedMetricDim G 1 := by
    intro hd2
    have hed_ne : G.ediam ≠ ⊤ := connected_ediam_ne_top hconn
    have htr : ∀ R : Set V, IsTruncatedResolving G k R ↔ IsTruncatedResolving G 1 R := by
      intro R
      rw [isTruncatedResolving_iff_dist hconn, isTruncatedResolving_iff_dist hconn]
      refine and_congr_right fun _ ↦ forall₂_congr fun u v ↦ imp_congr_left ?_
      refine forall₂_congr fun r _ ↦ ?_
      have hu : G.dist u r ≤ 2 := hd2 ▸ dist_le_diam hed_ne
      have hv : G.dist v r ≤ 2 := hd2 ▸ dist_le_diam hed_ne
      rw [truncatedDist_eq_dist_of_le (by omega), truncatedDist_eq_dist_of_le (by omega),
        truncatedDist_eq_dist_of_le hu, truncatedDist_eq_dist_of_le hv]
    simp only [truncatedMetricDim_def, htr]
  have hdiam_pos : 1 ≤ G.diam := by
    by_contra h0
    have hdz : G.diam = 0 := by omega
    rw [diam, ENat.toNat_eq_zero] at hdz
    rcases hdz with h | h
    · exact ediam_ne_zero h
    · exact connected_ediam_ne_top hconn h
  constructor
  · intro hdim
    rcases lt_trichotomy G.diam 2 with hd1 | hd2 | hd3
    · have htop : G = ⊤ := by
        ext u v; refine ⟨Adj.ne, fun huv ↦ ?_⟩
        have hle : G.dist u v ≤ 1 := by
          have := dist_le_diam (connected_ediam_ne_top hconn) (u := u) (v := v); omega
        have hpos : 0 < G.dist u v := (hconn u v).pos_dist_of_ne huv
        exact dist_eq_one_iff_adj.mp (by omega)
      rw [htop, truncatedMetricDim_top] at hdim; omega
    · rw [hdiam_two_eq hd2] at hdim
      rcases (diam_two_beta_eq_card_sub_two_iff hconn hn hd2).mp hdim with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
    · by_cases hP4 : Nonempty (G ≃g pathGraph 4)
      · obtain ⟨f⟩ := hP4
        have hn4 : Fintype.card V = 4 := by simpa using Fintype.card_congr f.toEquiv
        rw [iso_truncatedMetricDim_eq f k, truncatedMetricDim_pathGraph (by omega) hk,
          hn4] at hdim
        have hk1 : k = 1 := by
          by_contra hne
          have hval : pathTruncatedMetricDimFormula 4 k = 1 :=
            (pathTruncatedMetricDimFormula_eq_one_iff (by omega) hk).mpr (by omega)
          omega
        exact Or.inr (Or.inr (Or.inr ⟨hk1, ⟨f⟩⟩))
      · have hlt := truncatedMetricDim_lt_card_sub_two_of_three_le_diam hconn hd3
          ⟨fun f ↦ hP4 ⟨f⟩⟩ hk
        omega
  · intro hfam
    rcases hfam with ⟨s, t, hs, ht, ⟨f⟩⟩ | ⟨s, t, hs, ht, ⟨f⟩⟩ | ⟨s, t, hs, ht, ⟨f⟩⟩ | ⟨rfl, ⟨f⟩⟩
    · have hcard : s + t = Fintype.card V := by
        simpa [Fintype.card_sum, Fintype.card_fin] using (Fintype.card_congr f.toEquiv).symm
      have hd2 : G.diam = 2 := by
        have hle : G.diam ≤ 2 := by
          have hed : G.ediam ≤ 2 := ediam_le_of_edist_le fun u v ↦ by
            rw [← (hconn u v).coe_dist_eq_edist]
            refine Nat.cast_le.mpr ?_
            rw [← f.dist_eq]
            cases hu : f u with
            | inl a => cases hv : f v with
              | inl a' =>
                let w₀ : Fin s ⊕ Fin t := .inr ⟨0, by omega⟩
                have h1 : (completeBipartiteGraph (Fin s) (Fin t)).Adj (.inl a) w₀ := by
                  simp [completeBipartiteGraph_adj, w₀]
                have h2 : (completeBipartiteGraph (Fin s) (Fin t)).Adj w₀ (.inl a') := by
                  simp [completeBipartiteGraph_adj, w₀]
                exact dist_le (Walk.cons h1 (Walk.cons h2 .nil))
              | inr b =>
                have hadj : (completeBipartiteGraph (Fin s) (Fin t)).Adj (.inl a) (.inr b) := by
                  simp [completeBipartiteGraph_adj]
                have h1 :
                    (completeBipartiteGraph (Fin s) (Fin t)).dist (.inl a) (.inr b) = 1 :=
                  dist_eq_one_iff_adj.mpr hadj
                exact h1.le.trans (by decide)
            | inr b => cases hv : f v with
              | inl a =>
                have hadj : (completeBipartiteGraph (Fin s) (Fin t)).Adj (.inr b) (.inl a) := by
                  simp [completeBipartiteGraph_adj]
                have h1 :
                    (completeBipartiteGraph (Fin s) (Fin t)).dist (.inr b) (.inl a) = 1 :=
                  dist_eq_one_iff_adj.mpr hadj
                exact h1.le.trans (by decide)
              | inr b' =>
                let w₀ : Fin s ⊕ Fin t := .inl ⟨0, by omega⟩
                have h1 : (completeBipartiteGraph (Fin s) (Fin t)).Adj (.inr b) w₀ := by
                  simp [completeBipartiteGraph_adj, w₀]
                have h2 : (completeBipartiteGraph (Fin s) (Fin t)).Adj w₀ (.inr b') := by
                  simp [completeBipartiteGraph_adj, w₀]
                exact dist_le (Walk.cons h1 (Walk.cons h2 .nil))
          exact ENat.toNat_le_of_le_natCast hed
        have hge : 2 ≤ G.diam := by
          have hnot_top : ∃ x y : V, x ≠ y ∧ ¬ G.Adj x y := by
            by_cases hs2 : 2 ≤ s
            · refine ⟨f.symm (.inl ⟨0, by omega⟩), f.symm (.inl ⟨1, by omega⟩), ?_, ?_⟩
              · intro h; have := f.symm.injective h; simp at this
              · rw [f.symm.map_adj_iff]; simp [completeBipartiteGraph_adj]
            · refine ⟨f.symm (.inr ⟨0, by omega⟩), f.symm (.inr ⟨1, by omega⟩), ?_, ?_⟩
              · intro h; have := f.symm.injective h; simp at this
              · rw [f.symm.map_adj_iff]; simp [completeBipartiteGraph_adj]
          obtain ⟨x, y, hxy, hnot⟩ := hnot_top
          have h1lt := hconn.one_lt_dist_of_ne_of_not_adj hxy hnot
          have := dist_le_diam (connected_ediam_ne_top hconn) (u := x) (v := y)
          omega
        omega
      rw [hdiam_two_eq hd2]
      exact (diam_two_beta_eq_card_sub_two_iff hconn hn hd2).mpr (Or.inl ⟨s, t, hs, ht, ⟨f⟩⟩)
    · have : Nonempty (Fin s) := ⟨⟨0, by omega⟩⟩
      have : Nonempty (Fin t) := ⟨⟨0, by omega⟩⟩
      have hd2 : G.diam = 2 := by
        have hle : G.diam ≤ 2 := by
          have hed : G.ediam ≤ 2 := ediam_le_of_edist_le fun u v ↦ by
            rw [← (hconn u v).coe_dist_eq_edist, ← f.dist_eq]
            exact Nat.cast_le.mpr (dist_join_le_two _ _ (f u) (f v))
          exact ENat.toNat_le_of_le_natCast hed
        have hge : 2 ≤ G.diam := by
          let x : V := f.symm (.inr ⟨0, by omega⟩)
          let y : V := f.symm (.inr ⟨1, by omega⟩)
          have hxy : x ≠ y := fun h ↦ by have := f.symm.injective h; simp at this
          have hnot : ¬ G.Adj x y := by rw [f.symm.map_adj_iff]; simp
          have h1lt := hconn.one_lt_dist_of_ne_of_not_adj hxy hnot
          have := dist_le_diam (connected_ediam_ne_top hconn) (u := x) (v := y)
          omega
        omega
      rw [hdiam_two_eq hd2]
      exact (diam_two_beta_eq_card_sub_two_iff hconn hn hd2).mpr
        (Or.inr (Or.inl ⟨s, t, hs, ht, ⟨f⟩⟩))
    · have : Nonempty (Fin s) := ⟨⟨0, by omega⟩⟩
      have : Nonempty (Fin 1 ⊕ Fin t) := ⟨.inl 0⟩
      have hd2 : G.diam = 2 := by
        have hle : G.diam ≤ 2 := by
          have hed : G.ediam ≤ 2 := ediam_le_of_edist_le fun u v ↦ by
            rw [← (hconn u v).coe_dist_eq_edist, ← f.dist_eq]
            exact Nat.cast_le.mpr (dist_join_le_two _ _ (f u) (f v))
          exact ENat.toNat_le_of_le_natCast hed
        have hge : 2 ≤ G.diam := by
          let x : V := f.symm (.inr (.inl 0))
          let y : V := f.symm (.inr (.inr ⟨0, by omega⟩))
          have hxy : x ≠ y := fun h ↦ by have := f.symm.injective h; simp at this
          have hnot : ¬ G.Adj x y := by rw [f.symm.map_adj_iff]; simp
          have h1lt := hconn.one_lt_dist_of_ne_of_not_adj hxy hnot
          have := dist_le_diam (connected_ediam_ne_top hconn) (u := x) (v := y)
          omega
        omega
      rw [hdiam_two_eq hd2]
      exact (diam_two_beta_eq_card_sub_two_iff hconn hn hd2).mpr
        (Or.inr (Or.inr ⟨s, t, hs, ht, ⟨f⟩⟩))
    · have hcard : Fintype.card V = 4 := by simpa using Fintype.card_congr f.toEquiv
      rw [iso_truncatedMetricDim_eq f 1, truncatedMetricDim_pathGraph (by omega) (by omega),
        hcard, pathTruncatedMetricDimFormula_def]
      decide

end Papers.arxiv_2106_14314
