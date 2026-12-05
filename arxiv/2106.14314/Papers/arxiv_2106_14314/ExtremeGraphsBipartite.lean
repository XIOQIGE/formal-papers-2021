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

public import Papers.arxiv_2106_14314.ExtremeGraphsTop

/-!
# Extreme Diameter-2 Lower Bounds and Complete Multipartite Structure

This module formalizes the family lower bounds and the complete multipartite structural
classification for Lemma 4.2 of Richard C. Tillquist, Rafael M. Frongillo, and Manuel E.
Lladser, *Truncated Metric Dimension for Finite Graphs* (`arXiv:2106.14314v1`):

1. **Diameter-$2$ lower bounds**:
   - `Papers.arxiv_2106_14314.card_sub_two_le_completeBipartite`:
     $s + t - 2 \le \beta_1(K_{s, t})$ for $s, t \ge 1$.
   - `Papers.arxiv_2106_14314.card_sub_two_le_join_bot`:
     $s + t - 2 \le \beta_1(K_s + \overline{K_t})$ for $s \ge 1, t \ge 2$.
   - `Papers.arxiv_2106_14314.card_sub_two_le_join_sum_top`:
     $s + (1 + t) - 2 \le \beta_1(K_s + (K_1 \cup K_t))$ for $s \ge 1$.
2. **Complete multipartite diameter-$2$ structure**:
   `Papers.arxiv_2106_14314.exists_bipartite_or_join_bot_of_diam_two` — if $G$ is connected,
   complete multipartite on $n \ge 4$ vertices with $\mathrm{diam}(G) = 2$ and
   $\beta_1(G) = n - 2$, then $G \cong K_{s, t}$ ($s, t \ge 1$) or
   $G \cong K_s + \overline{K_t}$ ($s \ge 1, t \ge 2$).

## Main declarations

* `Papers.arxiv_2106_14314.card_sub_two_le_completeBipartite`,
  `Papers.arxiv_2106_14314.card_sub_two_le_join_bot`,
  `Papers.arxiv_2106_14314.card_sub_two_le_join_sum_top`.
* `Papers.arxiv_2106_14314.exists_bipartite_or_join_bot_of_diam_two`.

## Source correspondence

* `arxiv.tex` (`arXiv:2106.14314v1`):
  * Lemma 4.2 (``, family lower bounds and complete
    multipartite classification):
    `Papers.arxiv_2106_14314.card_sub_two_le_completeBipartite`,
    `Papers.arxiv_2106_14314.card_sub_two_le_join_bot`,
    `Papers.arxiv_2106_14314.card_sub_two_le_join_sum_top`,
    `Papers.arxiv_2106_14314.exists_bipartite_or_join_bot_of_diam_two`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2106_14314

open SimpleGraph

variable {V : Type*}

/-! ### Lower Bounds for the Three Diameter-2 Extremal Families -/

private lemma twin_filter_card_le_one {V α : Type*} [Fintype α] [DecidableEq V]
    {G : SimpleGraph V} (hconn : G.Connected) {R : Finset V}
    (hR : IsTruncatedResolving G 1 (R : Set V)) {f : α → V} (hf : Function.Injective f)
    (htwin : ∀ u₁ u₂ : α, f u₁ ∉ R → f u₂ ∉ R →
      ∀ r ∈ R, G.Adj (f u₁) r ↔ G.Adj (f u₂) r) :
    (Finset.univ.filter fun u ↦ f u ∉ R).card ≤ 1 := by
  classical
  rw [isTruncatedResolving_iff_dist hconn] at hR
  by_contra hgt
  obtain ⟨u₁, hu₁, u₂, hu₂, hne⟩ := Finset.one_lt_card.mp (by omega :
    1 < (Finset.univ.filter fun u ↦ f u ∉ R).card)
  have hu₁' : f u₁ ∉ R := (Finset.mem_filter.mp hu₁).2
  have hu₂' : f u₂ ∉ R := (Finset.mem_filter.mp hu₂).2
  apply hne (hf (hR.2 fun r hr ↦ ?_))
  rw [truncatedDist_one_eq_adj hconn, truncatedDist_one_eq_adj hconn]
  have hrR : r ∈ R := Finset.mem_coe.mp hr
  have hr1 : f u₁ ≠ r := fun h ↦ hu₁' (h ▸ hrR)
  have hr2 : f u₂ ≠ r := fun h ↦ hu₂' (h ▸ hrR)
  simp only [hr1, hr2, ↓reduceIte]
  by_cases h1 : G.Adj (f u₁) r
  · simp [h1, (htwin u₁ u₂ hu₁' hu₂' r hrR).mp h1]
  · have h2 : ¬ G.Adj (f u₂) r := fun h ↦ h1 ((htwin u₁ u₂ hu₁' hu₂' r hrR).mpr h)
    simp [h1, h2]

private lemma card_sub_two_le_sum {s t : ℕ} {G : SimpleGraph (Fin s ⊕ Fin t)}
    (hconn : G.Connected)
    (htwinL : ∀ (R : Finset (Fin s ⊕ Fin t)) (u₁ u₂ : Fin s),
      Sum.inl u₁ ∉ R → Sum.inl u₂ ∉ R → ∀ r ∈ R, G.Adj (.inl u₁) r ↔ G.Adj (.inl u₂) r)
    (htwinR : ∀ (R : Finset (Fin s ⊕ Fin t)) (w₁ w₂ : Fin t),
      Sum.inr w₁ ∉ R → Sum.inr w₂ ∉ R → ∀ r ∈ R, G.Adj (.inr w₁) r ↔ G.Adj (.inr w₂) r) :
    s + t - 2 ≤ truncatedMetricDim G 1 := by
  have : Nonempty (Fin s ⊕ Fin t) := hconn.nonempty
  refine le_truncatedMetricDim_of_forall fun R hR ↦ ?_
  let Lmiss : Finset (Fin s) := Finset.univ.filter fun u ↦ Sum.inl u ∉ R
  let Rmiss : Finset (Fin t) := Finset.univ.filter fun w ↦ Sum.inr w ∉ R
  have hLle : Lmiss.card ≤ 1 := twin_filter_card_le_one hconn hR Sum.inl_injective (htwinL R)
  have hRle : Rmiss.card ≤ 1 := twin_filter_card_le_one hconn hR Sum.inr_injective (htwinR R)
  have hsub : Finset.univ \ R ⊆ Lmiss.image Sum.inl ∪ Rmiss.image Sum.inr := by
    intro x hx
    have hxR : x ∉ R := (Finset.mem_sdiff.mp hx).2
    rcases x with u | w
    · exact Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxR⟩, rfl⟩)
    · exact Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxR⟩, rfl⟩)
  have hmiss : (Finset.univ \ R).card ≤ Lmiss.card + Rmiss.card :=
    (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
      (add_le_add Finset.card_image_le Finset.card_image_le))
  have hcompl : (Finset.univ \ R).card = s + t - R.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
  omega

/-- Lower bound `s + t - 2 ≤ β_1(K_{s, t})` for `s, t ≥ 1`. -/
theorem card_sub_two_le_completeBipartite {s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t) :
    s + t - 2 ≤ truncatedMetricDim (completeBipartiteGraph (Fin s) (Fin t)) 1 := by
  have : Nonempty (Fin s) := ⟨⟨0, by omega⟩⟩
  have : Nonempty (Fin t) := ⟨⟨0, by omega⟩⟩
  have hconn : (completeBipartiteGraph (Fin s) (Fin t)).Connected := by
    refine ⟨fun x y ↦ ?_⟩
    rcases x with a | b <;> rcases y with a' | b'
    · exact (Adj.reachable (by simp [completeBipartiteGraph_adj] :
          (completeBipartiteGraph (Fin s) (Fin t)).Adj (.inl a) (.inr ⟨0, by omega⟩))).trans
        (Adj.reachable (by simp [completeBipartiteGraph_adj]))
    · exact Adj.reachable (by simp [completeBipartiteGraph_adj])
    · exact Adj.reachable (by simp [completeBipartiteGraph_adj])
    · exact (Adj.reachable (by simp [completeBipartiteGraph_adj] :
          (completeBipartiteGraph (Fin s) (Fin t)).Adj (.inr b) (.inl ⟨0, by omega⟩))).trans
        (Adj.reachable (by simp [completeBipartiteGraph_adj]))
  refine card_sub_two_le_sum hconn (fun _ _ _ _ _ r _ ↦ ?_) (fun _ _ _ _ _ r _ ↦ ?_)
  · rcases r with a | b <;> simp [completeBipartiteGraph_adj]
  · rcases r with a | b <;> simp [completeBipartiteGraph_adj]

/-- Lower bound `s + t - 2 ≤ β_1(K_s + \overline{K_t})` for `s ≥ 1, t ≥ 2`. -/
theorem card_sub_two_le_join_bot {s t : ℕ} (hs : 1 ≤ s) (ht : 2 ≤ t) :
    s + t - 2 ≤
      truncatedMetricDim ((⊤ : SimpleGraph (Fin s)).join (⊥ : SimpleGraph (Fin t))) 1 := by
  have : Nonempty (Fin s) := ⟨⟨0, by omega⟩⟩
  have : Nonempty (Fin t) := ⟨⟨0, by omega⟩⟩
  have hconn := connected_join (⊤ : SimpleGraph (Fin s)) (⊥ : SimpleGraph (Fin t))
  refine card_sub_two_le_sum hconn (fun R u₁ u₂ hu₁ hu₂ r hr ↦ ?_) (fun _ _ _ _ _ r _ ↦ ?_)
  · rcases r with a | b
    · have h1 : u₁ ≠ a := fun h ↦ hu₁ (h ▸ hr)
      have h2 : u₂ ≠ a := fun h ↦ hu₂ (h ▸ hr)
      simp [h1, h2]
    · simp
  · rcases r with a | b <;> simp

/-- Lower bound `s + (1 + t) - 2 ≤ β_1(K_s + (K_1 ∪ K_t))` for `s ≥ 1` (in particular
for `t ≥ 1`). -/
theorem card_sub_two_le_join_sum_top {s t : ℕ} (hs : 1 ≤ s) :
    s + (1 + t) - 2 ≤
      truncatedMetricDim
        ((⊤ : SimpleGraph (Fin s)).join
          ((⊤ : SimpleGraph (Fin 1)).sum (⊤ : SimpleGraph (Fin t)))) 1 := by
  have : Nonempty (Fin s) := ⟨⟨0, by omega⟩⟩
  have : Nonempty (Fin 1 ⊕ Fin t) := ⟨Sum.inl 0⟩
  let H := (⊤ : SimpleGraph (Fin s)).join
    ((⊤ : SimpleGraph (Fin 1)).sum (⊤ : SimpleGraph (Fin t)))
  have hconn : H.Connected := connected_join _ _
  refine le_truncatedMetricDim_of_forall fun R hR ↦ ?_
  let Lmiss : Finset (Fin s) := Finset.univ.filter fun u ↦ Sum.inl u ∉ R
  let Tmiss : Finset (Fin t) := Finset.univ.filter fun w ↦ Sum.inr (Sum.inr w) ∉ R
  have hLle : Lmiss.card ≤ 1 := twin_filter_card_le_one hconn hR Sum.inl_injective
    fun u₁ u₂ hu₁ hu₂ r hr ↦ by
      rcases r with a | b
      · have h1 : u₁ ≠ a := fun h ↦ hu₁ (h ▸ hr)
        have h2 : u₂ ≠ a := fun h ↦ hu₂ (h ▸ hr)
        simp [H, h1, h2]
      · simp [H]
  have hTle : Tmiss.card ≤ 1 := twin_filter_card_le_one hconn hR
    (fun _ _ h ↦ Sum.inr.inj (Sum.inr.inj h)) fun w₁ w₂ hw₁ hw₂ r hr ↦ by
      rcases r with a | (z | b)
      · simp [H]
      · simp [H]
      · have h1 : w₁ ≠ b := fun h ↦ hw₁ (h ▸ hr)
        have h2 : w₂ ≠ b := fun h ↦ hw₂ (h ▸ hr)
        simp [H, h1, h2]
  rw [isTruncatedResolving_iff_dist hconn] at hR
  have hnot_all3 : ¬ (Lmiss.Nonempty ∧ Tmiss.Nonempty ∧ Sum.inr (Sum.inl (0 : Fin 1)) ∉ R) := by
    classical
    rintro ⟨⟨u, hu⟩, ⟨w, hw⟩, hzR⟩
    have heq : (Sum.inl u : Fin s ⊕ (Fin 1 ⊕ Fin t)) = Sum.inr (Sum.inr w) := hR.2 fun r hr ↦ by
      rw [truncatedDist_one_eq_adj hconn, truncatedDist_one_eq_adj hconn]
      have hr1 : Sum.inl u ≠ r :=
        fun h ↦ (Finset.mem_filter.mp hu).2 (h ▸ Finset.mem_coe.mp hr)
      have hr2 : Sum.inr (Sum.inr w) ≠ r :=
        fun h ↦ (Finset.mem_filter.mp hw).2 (h ▸ Finset.mem_coe.mp hr)
      rcases r with a | (z | b)
      · have h1 : u ≠ a := fun h ↦ hr1 (congrArg Sum.inl h)
        simp [H, hr1, hr2, h1]
      · have hz0 : z = 0 := Subsingleton.elim z 0
        subst hz0; exact absurd (Finset.mem_coe.mp hr) hzR
      · have h2 : w ≠ b := fun h ↦ hr2 (by rw [h])
        simp [H, hr1, hr2, h2]
    exact Sum.inl_ne_inr heq
  let Zmiss : Finset (Fin s ⊕ (Fin 1 ⊕ Fin t)) :=
    if Sum.inr (Sum.inl (0 : Fin 1)) ∉ R then {Sum.inr (Sum.inl 0)} else ∅
  have hsub : Finset.univ \ R ⊆
      Lmiss.image Sum.inl ∪ (Tmiss.image (fun w ↦ Sum.inr (Sum.inr w)) ∪ Zmiss) := by
    intro x hx
    have hxR : x ∉ R := (Finset.mem_sdiff.mp hx).2
    rcases x with u | (z | w)
    · exact Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxR⟩, rfl⟩)
    · have hz0 : z = 0 := Subsingleton.elim z 0
      subst hz0; exact Finset.mem_union_right _ (Finset.mem_union_right _ (by simp [Zmiss, hxR]))
    · exact Finset.mem_union_right _ (Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxR⟩, rfl⟩))
  have hcard_le := (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
    (add_le_add Finset.card_image_le ((Finset.card_union_le _ _).trans
      (add_le_add Finset.card_image_le le_rfl))))
  have hmiss_le : (Finset.univ \ R).card ≤ 2 := by
    by_cases hz : Sum.inr (Sum.inl (0 : Fin 1)) ∉ R
    · have hZ1 : Zmiss.card = 1 := by simp [Zmiss, hz]
      have hLT : Lmiss.card = 0 ∨ Tmiss.card = 0 := by
        by_contra h; push Not at h
        exact hnot_all3 ⟨Finset.card_pos.mp (by omega), Finset.card_pos.mp (by omega), hz⟩
      rcases hLT with hL0 | hT0 <;> omega
    · have hZ0 : Zmiss.card = 0 := by simp [Zmiss, hz]
      omega
  have hcompl : (Finset.univ \ R).card = s + (1 + t) - R.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Fintype.card_sum, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
  omega

/-! ### Complete Multipartite Case of Diameter-2 Characterization -/

/-- Structural classification in the complete multipartite case (Lemma 4.2): if $G$ is a finite
connected complete multipartite graph on $n \ge 4$ vertices with $\mathrm{diam}(G) = 2$ and
$\beta_1(G) = n - 2$, then $G$ is isomorphic to $K_{s, t}$ ($s, t \ge 1$) or
$K_s + \overline{K_t}$ ($s \ge 1, t \ge 2$). -/
theorem exists_bipartite_or_join_bot_of_diam_two [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (hn : 4 ≤ Fintype.card V) (hdiam : G.diam = 2)
    (hdim : truncatedMetricDim G 1 = Fintype.card V - 2) (hmp : G.IsCompleteMultipartite) :
    (∃ s t : ℕ, 1 ≤ s ∧ 1 ≤ t ∧ Nonempty (G ≃g completeBipartiteGraph (Fin s) (Fin t))) ∨
    (∃ s t : ℕ, 1 ≤ s ∧ 2 ≤ t ∧
      Nonempty (G ≃g (⊤ : SimpleGraph (Fin s)).join (⊥ : SimpleGraph (Fin t)))) := by
  classical
  have hne_top : G ≠ ⊤ := by
    intro htop
    have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    have hed : (⊤ : SimpleGraph V).ediam = 1 := by rw [ediam]; simp [eccent_top]
    have hd1 : (⊤ : SimpleGraph V).diam = 1 := by rw [diam, hed]; rfl
    rw [htop] at hdiam; omega
  have hno_triple := no_resolving_triple_compl hconn hn hdim
  let setoid := hmp.setoid
  let Q := Quotient setoid
  let cls : Q → Finset V := fun q ↦ Finset.univ.filter fun v ↦ Quotient.mk setoid v = q
  have hcls_mem : ∀ (q : Q) (v : V), v ∈ cls q ↔ Quotient.mk setoid v = q := fun q v ↦ by
    simp [cls]
  have hcls_nonadj : ∀ (q : Q) (u v : V), u ∈ cls q → v ∈ cls q → ¬ G.Adj u v :=
    fun q u v hu hv ↦ Quotient.exact (((hcls_mem q u).mp hu).trans ((hcls_mem q v).mp hv).symm)
  have hcls_adj : ∀ {q₁ q₂ : Q}, q₁ ≠ q₂ → ∀ u ∈ cls q₁, ∀ v ∈ cls q₂, G.Adj u v := by
    intro q₁ q₂ hne u hu v hv
    by_contra hnot
    exact hne (((hcls_mem q₁ u).mp hu).symm.trans
      ((Quotient.sound hnot).trans ((hcls_mem q₂ v).mp hv)))
  let bigQ : Finset Q := Finset.univ.filter fun q : Q ↦ 2 ≤ (cls q).card
  have hbig_ne : bigQ.Nonempty := by
    by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
    apply hne_top; ext u v; refine ⟨Adj.ne, fun huv ↦ ?_⟩
    by_contra hnot
    have hq : Quotient.mk setoid u = Quotient.mk setoid v := Quotient.sound hnot
    have h2 : 2 ≤ (cls (Quotient.mk setoid u)).card := by
      have hsub : ({u, v} : Finset V) ⊆ cls (Quotient.mk setoid u) := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rw [hcls_mem]; rcases hx with rfl | rfl
        · rfl
        · exact hq.symm
      exact (Finset.card_pair huv).symm.trans_le (Finset.card_le_card hsub)
    have hmem : Quotient.mk setoid u ∈ bigQ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩
    rw [hempty] at hmem; exact Finset.notMem_empty _ hmem
  have hbig_le2 : bigQ.card ≤ 2 := by
    by_contra hgt
    obtain ⟨q₁, hq₁, q₂, hq₂, q₃, hq₃, h12, h13, h23⟩ :=
      Finset.two_lt_card.mp (by omega : 2 < bigQ.card)
    have hlt1 : 1 < (cls q₁).card := by have := (Finset.mem_filter.mp hq₁).2; omega
    have hlt2 : 1 < (cls q₂).card := by have := (Finset.mem_filter.mp hq₂).2; omega
    have hlt3 : 1 < (cls q₃).card := by have := (Finset.mem_filter.mp hq₃).2; omega
    obtain ⟨a₁, ha₁, a₂, ha₂, ha12⟩ := Finset.one_lt_card.mp hlt1
    obtain ⟨b₁, hb₁, b₂, hb₂, hb12⟩ := Finset.one_lt_card.mp hlt2
    obtain ⟨c₁, hc₁, _c₂, _hc₂, _hc12⟩ := Finset.one_lt_card.mp hlt3
    obtain ⟨x, hx, y, hy, hxy, hagree⟩ := hno_triple a₁ b₁ c₁
      (hcls_adj h12 a₁ ha₁ b₁ hb₁).ne (hcls_adj h13 a₁ ha₁ c₁ hc₁).ne
      (hcls_adj h23 b₁ hb₁ c₁ hc₁).ne
    have ha2_not : a₂ ∉ ({a₁, b₁, c₁} : Finset V) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨ha12.symm, (hcls_adj h12 a₂ ha₂ b₁ hb₁).ne, (hcls_adj h13 a₂ ha₂ c₁ hc₁).ne⟩
    have hb2_not : b₂ ∉ ({a₁, b₁, c₁} : Finset V) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨(hcls_adj h12.symm b₂ hb₂ a₁ ha₁).ne, hb12.symm, (hcls_adj h23 b₂ hb₂ c₁ hc₁).ne⟩
    have hc_ab : ¬ (∀ r ∉ ({a₁, b₁, c₁} : Finset V), G.Adj a₁ r ↔ G.Adj b₁ r) := fun h ↦
      hcls_nonadj q₁ a₁ a₂ ha₁ ha₂ ((h a₂ ha2_not).mpr (hcls_adj h12.symm b₁ hb₁ a₂ ha₂))
    have hc_ac : ¬ (∀ r ∉ ({a₁, b₁, c₁} : Finset V), G.Adj a₁ r ↔ G.Adj c₁ r) := fun h ↦
      hcls_nonadj q₁ a₁ a₂ ha₁ ha₂ ((h a₂ ha2_not).mpr (hcls_adj h13.symm c₁ hc₁ a₂ ha₂))
    have hc_bc : ¬ (∀ r ∉ ({a₁, b₁, c₁} : Finset V), G.Adj b₁ r ↔ G.Adj c₁ r) := fun h ↦
      hcls_nonadj q₂ b₁ b₂ hb₁ hb₂ ((h b₂ hb2_not).mpr (hcls_adj h23.symm c₁ hc₁ b₂ hb₂))
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    · exact hxy rfl
    · exact hc_ab hagree
    · exact hc_ac hagree
    · exact hc_ab fun r hr ↦ (hagree r hr).symm
    · exact hxy rfl
    · exact hc_bc hagree
    · exact hc_ac fun r hr ↦ (hagree r hr).symm
    · exact hc_bc fun r hr ↦ (hagree r hr).symm
    · exact hxy rfl
  have hbig_pos : 1 ≤ bigQ.card := Finset.card_pos.mpr hbig_ne
  rcases eq_or_lt_of_le hbig_le2 with hbig2 | hbig1
  · obtain ⟨q₁, q₂, hq12, hbig_eq⟩ := Finset.card_eq_two.mp hbig2
    have hq₁ : q₁ ∈ bigQ := hbig_eq ▸ Finset.mem_insert_self q₁ {q₂}
    have hq₂ : q₂ ∈ bigQ := hbig_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self q₂)
    have hall_big : ∀ q : Q, q = q₁ ∨ q = q₂ := by
      intro q; by_contra hnot; push Not at hnot
      obtain ⟨z, hz⟩ := Quotient.exists_rep q
      have hz_mem : z ∈ cls q := (hcls_mem q z).mpr hz
      have hlt1 : 1 < (cls q₁).card := by have := (Finset.mem_filter.mp hq₁).2; omega
      have hlt2 : 1 < (cls q₂).card := by have := (Finset.mem_filter.mp hq₂).2; omega
      obtain ⟨a₁, ha₁, a₂, ha₂, ha12⟩ := Finset.one_lt_card.mp hlt1
      obtain ⟨b₁, hb₁, b₂, hb₂, hb12⟩ := Finset.one_lt_card.mp hlt2
      obtain ⟨x, hx, y, hy, hxy, hagree⟩ := hno_triple a₁ b₁ z
        (hcls_adj hq12 a₁ ha₁ b₁ hb₁).ne (hcls_adj (Ne.symm hnot.1) a₁ ha₁ z hz_mem).ne
        (hcls_adj (Ne.symm hnot.2) b₁ hb₁ z hz_mem).ne
      have ha2_not : a₂ ∉ ({a₁, b₁, z} : Finset V) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨ha12.symm, (hcls_adj hq12 a₂ ha₂ b₁ hb₁).ne,
          (hcls_adj (Ne.symm hnot.1) a₂ ha₂ z hz_mem).ne⟩
      have hb2_not : b₂ ∉ ({a₁, b₁, z} : Finset V) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨(hcls_adj hq12.symm b₂ hb₂ a₁ ha₁).ne, hb12.symm,
          (hcls_adj (Ne.symm hnot.2) b₂ hb₂ z hz_mem).ne⟩
      have hc_ab : ¬ (∀ r ∉ ({a₁, b₁, z} : Finset V), G.Adj a₁ r ↔ G.Adj b₁ r) := fun h ↦
        hcls_nonadj q₁ a₁ a₂ ha₁ ha₂ ((h a₂ ha2_not).mpr (hcls_adj hq12.symm b₁ hb₁ a₂ ha₂))
      have hc_az : ¬ (∀ r ∉ ({a₁, b₁, z} : Finset V), G.Adj a₁ r ↔ G.Adj z r) := fun h ↦
        hcls_nonadj q₁ a₁ a₂ ha₁ ha₂ ((h a₂ ha2_not).mpr (hcls_adj hnot.1 z hz_mem a₂ ha₂))
      have hc_bz : ¬ (∀ r ∉ ({a₁, b₁, z} : Finset V), G.Adj b₁ r ↔ G.Adj z r) := fun h ↦
        hcls_nonadj q₂ b₁ b₂ hb₁ hb₂ ((h b₂ hb2_not).mpr (hcls_adj hnot.2 z hz_mem b₂ hb₂))
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
      · exact hxy rfl
      · exact hc_ab hagree
      · exact hc_az hagree
      · exact hc_ab fun r hr ↦ (hagree r hr).symm
      · exact hxy rfl
      · exact hc_bz hagree
      · exact hc_az fun r hr ↦ (hagree r hr).symm
      · exact hc_bz fun r hr ↦ (hagree r hr).symm
      · exact hxy rfl
    left
    refine ⟨(cls q₁).card, (cls q₂).card, by have := (Finset.mem_filter.mp hq₁).2; omega,
      by have := (Finset.mem_filter.mp hq₂).2; omega, ?_⟩
    let e₁ : {v : V // v ∈ cls q₁} ≃ Fin (cls q₁).card := Fintype.equivFinOfCardEq (by simp)
    let e₂ : {v : V // v ∈ cls q₂} ≃ Fin (cls q₂).card := Fintype.equivFinOfCardEq (by simp)
    let splitEquiv : V ≃ {v : V // v ∈ cls q₁} ⊕ {v : V // v ∈ cls q₂} :=
      { toFun := fun v ↦ if hv : v ∈ cls q₁ then .inl ⟨v, hv⟩ else .inr ⟨v, by
          rcases hall_big (Quotient.mk setoid v) with h | h
          · exact absurd ((hcls_mem q₁ v).mpr h) hv
          · exact (hcls_mem q₂ v).mpr h⟩
        invFun := Sum.elim Subtype.val Subtype.val
        left_inv := fun v ↦ by dsimp only; split_ifs <;> rfl
        right_inv := fun x ↦ by
          rcases x with ⟨v, hv⟩ | ⟨v, hv⟩
          · simp [hv]
          · have hnot : v ∉ cls q₁ :=
              fun h1 ↦ hq12 (((hcls_mem q₁ v).mp h1).symm.trans ((hcls_mem q₂ v).mp hv))
            simp [hnot] }
    refine ⟨⟨splitEquiv.trans (Equiv.sumCongr e₁ e₂), ?_⟩⟩
    intro u v
    simp only [Equiv.trans_apply, Equiv.sumCongr_apply, splitEquiv, Equiv.coe_fn_mk]
    by_cases hu : u ∈ cls q₁ <;> by_cases hv : v ∈ cls q₁
    · simp [hu, hv, completeBipartiteGraph_adj, hcls_nonadj q₁ u v hu hv]
    · have hv2 : v ∈ cls q₂ := by
        rcases hall_big (Quotient.mk setoid v) with h | h
        · exact absurd ((hcls_mem q₁ v).mpr h) hv
        · exact (hcls_mem q₂ v).mpr h
      simp [hu, hv, completeBipartiteGraph_adj, hcls_adj hq12 u hu v hv2]
    · have hu2 : u ∈ cls q₂ := by
        rcases hall_big (Quotient.mk setoid u) with h | h
        · exact absurd ((hcls_mem q₁ u).mpr h) hu
        · exact (hcls_mem q₂ u).mpr h
      simp [hu, hv, completeBipartiteGraph_adj, hcls_adj hq12.symm u hu2 v hv]
    · have hu2 : u ∈ cls q₂ := by
        rcases hall_big (Quotient.mk setoid u) with h | h
        · exact absurd ((hcls_mem q₁ u).mpr h) hu
        · exact (hcls_mem q₂ u).mpr h
      have hv2 : v ∈ cls q₂ := by
        rcases hall_big (Quotient.mk setoid v) with h | h
        · exact absurd ((hcls_mem q₁ v).mpr h) hv
        · exact (hcls_mem q₂ v).mpr h
      simp [hu, hv, completeBipartiteGraph_adj, hcls_nonadj q₂ u v hu2 hv2]
  · obtain ⟨q₁, hbig_eq⟩ := Finset.card_eq_one.mp (by omega : bigQ.card = 1)
    have hq₁_mem : q₁ ∈ bigQ := hbig_eq ▸ Finset.mem_singleton_self q₁
    have hq₁ : 2 ≤ (cls q₁).card := (Finset.mem_filter.mp hq₁_mem).2
    let S : Finset V := Finset.univ \ cls q₁
    have hS_pos : 1 ≤ S.card := by
      by_contra h0
      have hS0 : S = ∅ := Finset.card_eq_zero.mp (by omega)
      have hall : ∀ v : V, v ∈ cls q₁ := fun v ↦ by
        by_contra hv
        have : v ∈ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hv⟩
        rw [hS0] at this; exact Finset.notMem_empty _ this
      have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      obtain ⟨u, v, huv⟩ := exists_pair_ne V
      obtain ⟨p, -⟩ := (hconn u v).exists_walk_length_eq_dist
      cases p with
      | nil => exact huv rfl
      | @cons _ w _ hadj _ => exact hcls_nonadj q₁ u w (hall u) (hall w) hadj
    have hS_clique : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → G.Adj u v := by
      intro u hu v hv huv
      have hqu : Quotient.mk setoid u ≠ q₁ :=
        fun h ↦ (Finset.mem_sdiff.mp hu).2 ((hcls_mem q₁ u).mpr h)
      by_contra hnot
      have hquv : Quotient.mk setoid u = Quotient.mk setoid v := Quotient.sound hnot
      have h2 : 2 ≤ (cls (Quotient.mk setoid u)).card := by
        have hsub : ({u, v} : Finset V) ⊆ cls (Quotient.mk setoid u) := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rw [hcls_mem]; rcases hx with rfl | rfl
          · rfl
          · exact hquv.symm
        exact (Finset.card_pair huv).symm.trans_le (Finset.card_le_card hsub)
      have hmem : Quotient.mk setoid u ∈ bigQ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩
      rw [hbig_eq, Finset.mem_singleton] at hmem; exact hqu hmem
    right
    refine ⟨S.card, (cls q₁).card, hS_pos, hq₁, ?_⟩
    let eS : {v : V // v ∈ S} ≃ Fin S.card := Fintype.equivFinOfCardEq (by simp)
    let eT : {v : V // v ∈ cls q₁} ≃ Fin (cls q₁).card := Fintype.equivFinOfCardEq (by simp)
    let splitEquiv : V ≃ {v : V // v ∈ S} ⊕ {v : V // v ∈ cls q₁} :=
      { toFun := fun v ↦ if hv : v ∈ S then .inl ⟨v, hv⟩ else .inr ⟨v, by simpa [S] using hv⟩
        invFun := Sum.elim Subtype.val Subtype.val
        left_inv := fun v ↦ by dsimp only; split_ifs <;> rfl
        right_inv := fun x ↦ by
          rcases x with ⟨v, hv⟩ | ⟨v, hv⟩
          · simp [hv]
          · have hnot : v ∉ S := by simp [S, hv]
            simp [hnot] }
    refine ⟨⟨splitEquiv.trans (Equiv.sumCongr eS eT), ?_⟩⟩
    intro u v
    simp only [Equiv.trans_apply, Equiv.sumCongr_apply, splitEquiv, Equiv.coe_fn_mk]
    by_cases hu : u ∈ S <;> by_cases hv : v ∈ S
    · simp only [hu, hv, ↓reduceDIte, Sum.map_inl, join_adj_inl, top_adj, ne_eq,
        EmbeddingLike.apply_eq_iff_eq, Subtype.mk.injEq]
      exact ⟨fun hne ↦ hS_clique u hu v hv hne, Adj.ne⟩
    · have hvT : v ∈ cls q₁ := by simpa [S] using hv
      have hqu : Quotient.mk setoid u ≠ q₁ :=
        fun h ↦ (Finset.mem_sdiff.mp hu).2 ((hcls_mem q₁ u).mpr h)
      simp [hu, hv, hcls_adj hqu u ((hcls_mem _ u).mpr rfl) v hvT]
    · have huT : u ∈ cls q₁ := by simpa [S] using hu
      have hqv : Quotient.mk setoid v ≠ q₁ :=
        fun h ↦ (Finset.mem_sdiff.mp hv).2 ((hcls_mem q₁ v).mpr h)
      simp [hu, hv, hcls_adj hqv.symm u huT v ((hcls_mem _ v).mpr rfl)]
    · have huT : u ∈ cls q₁ := by simpa [S] using hu
      have hvT : v ∈ cls q₁ := by simpa [S] using hv
      simp [hu, hv, hcls_nonadj q₁ u v huT hvT]

end Papers.arxiv_2106_14314
