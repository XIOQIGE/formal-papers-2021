module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yong Lu, Qi Wu, "Inertia indices of a
   complex unit gain graph in terms of matching number", arXiv:2108.01443 (v1),
   https://arxiv.org/abs/2108.01443. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_01443.GraphPrelims

/-!
# Cycle Quotient `T_G`, Matching Condition, and Class `𝔊` Pendants

This module establishes the cycle-quotient acyclicity theorem, the matching characterization
Lemma 2.4, and the class-`𝔊` pendant structure Lemma 2.13
for Lu and Wu (*Inertia indices of a complex unit gain graph in terms of matching number*,
`arXiv:2108.01443v1`), all inside `Papers.arxiv_2108_01443`.

## Main declarations

* `Papers.arxiv_2108_01443.isAcyclic_cycleQuotient_of_pairwiseDisjointCycles`,
  `Papers.arxiv_2108_01443.isBipartite_cycleQuotient_of_pairwiseDisjointCycles`.
* `Papers.arxiv_2108_01443.cycleQuotient_induce_compl_nonCyclic_iso`,
  `Papers.arxiv_2108_01443.maxMatchingSize_induce_compl_cycleVertSet_le_cycleQuotient`,
  `Papers.arxiv_2108_01443.exists_nonCyclic_isVertexCover_of_maxMatchingSize_cycleQuotient_eq`.
* `Papers.arxiv_2108_01443.isChordless_of_pairwiseDisjointCycles`,
  `Papers.arxiv_2108_01443.maxMatchingSize_induce_cycleVertSet_eq`,
  `Papers.arxiv_2108_01443.isMatchingSet_union_biUnion_cycles`.
* `Papers.arxiv_2108_01443.lemma_2_4`.
* `Papers.arxiv_2108_01443.lemma_2_13`.

## Source correspondence

Corresponds to the cycle quotient `T_G` (`main.tex:58`), Lemma 2.4 (`\label{le:2.4}`,
`main.tex:104-107`), and Lemma 2.13 (`\label{le:2.13}`, `main.tex:113-118`) in
`main.tex`.

## Formalization notes

None.
-/

public section

open SimpleGraph

namespace Papers.arxiv_2108_01443

/-! ### 1. Cycle Quotient `T_G`, Acyclicity, and Lemma 2.4 -/

section CycleQuotientAndMatching

private abbrev mapSym2Emb {V W : Type*} (f : V ↪ W) : Sym2 V ↪ Sym2 W :=
  ⟨Sym2.map f, Sym2.map.injective f.injective⟩

private lemma mem_support_of_mem_edges {V : Type*} {G : SimpleGraph V} {u v x : V}
    {w : G.Walk u v} {e : Sym2 V} (he : e ∈ w.edges) (hx : x ∈ e) : x ∈ w.support := by
  induction w with
  | nil => simp at he
  | @cons _ _ _ _ _ ih =>
    rcases List.mem_cons.mp he with rfl | hq
    · exact (Sym2.mem_iff.mp hx).elim (· ▸ Walk.start_mem_support _)
        (· ▸ .tail _ (Walk.start_mem_support _))
    · exact .tail _ (ih hq)

private lemma disjoint_cycleQuotientFiber_of_ne {V : Type*} {G : SimpleGraph V}
    (hdisj : PairwiseDisjointCycles G) {p q : CycleQuotientVert G} (hne : p ≠ q) :
    Disjoint (cycleQuotientFiber G p) (cycleQuotientFiber G q) := by
  rcases p with v | C <;> rcases q with w | D <;>
    simp only [cycleQuotientFiber_nonCyclic, cycleQuotientFiber_cyclic]
  · exact Set.disjoint_singleton.mpr fun h ↦ hne (congrArg _ (Subtype.ext h))
  · exact Set.disjoint_singleton_left.mpr fun h ↦ v.2 (mem_cycleVertSet_iff.mpr ⟨D, h⟩)
  · exact Set.disjoint_singleton_right.mpr fun h ↦ w.2 (mem_cycleVertSet_iff.mpr ⟨C, h⟩)
  · exact (pairwiseDisjointCycles_iff.mp hdisj) _ _ fun h ↦ hne (congrArg _ h)

private lemma eq_of_mem_cycleQuotientFiber {V : Type*} {G : SimpleGraph V}
    (hdisj : PairwiseDisjointCycles G) {p q : CycleQuotientVert G} {z : V}
    (hp : z ∈ cycleQuotientFiber G p) (hq : z ∈ cycleQuotientFiber G q) : p = q :=
  by_contra fun hne ↦ Set.disjoint_left.mp (disjoint_cycleQuotientFiber_of_ne hdisj hne) hp hq

private lemma exists_walk_fiber {V : Type*} {G : SimpleGraph V} (p : CycleQuotientVert G)
    {u v : V} (hu : u ∈ cycleQuotientFiber G p) (hv : v ∈ cycleQuotientFiber G p) :
    ∃ w : G.Walk u v, ∀ x ∈ w.support, x ∈ cycleQuotientFiber G p := by
  classical
  rcases p with _ | C
  · rw [cycleQuotientFiber_nonCyclic, Set.mem_singleton_iff] at hu hv; subst hu hv
    exact ⟨.nil, by simp⟩
  · rw [cycleQuotientFiber_cyclic] at hu hv; obtain ⟨c, hc, rfl⟩ := exists_cycle_walk_start_eq C hu
    have hv' := (SimpleCycle.mem_vertSet_ofWalk_iff c hc).mp hv
    exact ⟨c.takeUntil v hv', fun _ hx ↦ (cycleQuotientFiber_cyclic G _).symm ▸
      (SimpleCycle.mem_vertSet_ofWalk_iff c hc).mpr
        (Walk.support_takeUntil_subset_support c hv' hx)⟩

/-- If all simple cycles of `G` are pairwise vertex-disjoint, then the cycle quotient `T_G`
(`cycleQuotient G`) is acyclic. -/
theorem isAcyclic_cycleQuotient_of_pairwiseDisjointCycles {V : Type*} {G : SimpleGraph V}
    (hdisj : PairwiseDisjointCycles G) : (cycleQuotient G).IsAcyclic := by
  classical
  intro v₀ c hc; have hn : 3 ≤ c.length := three_le_length_of_isCycle hc
  choose a ha b hb hadj using
    fun i : Fin c.length ↦ (cycleQuotient_adj_iff.mp (c.adj_getVert_succ i.2)).2
  let i₀ : Fin c.length := ⟨0, by omega⟩; let e₀ : Sym2 V := s(a i₀, b i₀)
  have hne01 : c.getVert 0 ≠ c.getVert 1 := (c.adj_getVert_succ (by omega : 0 < c.length)).ne
  have hno_fiber : ∀ {j : ℕ} {u v : V} {w : G.Walk u v},
      (∀ x ∈ w.support, x ∈ cycleQuotientFiber G (c.getVert j)) → e₀ ∉ w.edges := fun hsupp he ↦
    hne01 ((eq_of_mem_cycleQuotientFiber hdisj (ha i₀) (hsupp _ (mem_support_of_mem_edges he
      (Sym2.mem_mk_left _ _)))).trans (eq_of_mem_cycleQuotientFiber hdisj (hb i₀)
        (hsupp _ (mem_support_of_mem_edges he (Sym2.mem_mk_right _ _)))).symm)
  have hchain : ∀ (k : ℕ) (hk : k < c.length), ∃ w : G.Walk (b i₀) (b ⟨k, hk⟩), e₀ ∉ w.edges := by
    intro k; induction k with
    | zero => exact fun _ ↦ ⟨.nil, by simp⟩
    | succ m ih =>
      intro hm1; obtain ⟨w₁, hw₁⟩ := ih (by omega); let ik : Fin c.length := ⟨m + 1, hm1⟩
      obtain ⟨w₂, hw₂_supp⟩ := exists_walk_fiber (c.getVert (m + 1)) (hb ⟨m, by omega⟩) (ha ik)
      have hik_ne : s(a ik, b ik) ≠ e₀ := fun heq ↦ by
        rcases Sym2.eq_iff.mp heq with ⟨ha_eq, _⟩ | ⟨ha_eq, hb_eq⟩
        · have h1 : m + 1 = 0 := eq_of_isCycle_getVert_eq hc (by omega) (Nat.zero_le _)
            (eq_of_mem_cycleQuotientFiber hdisj (ha ik) (ha_eq ▸ ha i₀)); omega
        · have hm0 : m + 1 = 1 := eq_of_isCycle_getVert_eq hc (by omega) (by omega)
            (eq_of_mem_cycleQuotientFiber hdisj (ha ik) (ha_eq ▸ hb i₀))
          have hb_mem := hb ik; rw [show ik.1 + 1 = 2 by dsimp [ik]; omega] at hb_mem
          have h2 : 2 = 0 := eq_of_isCycle_getVert_eq hc (by omega) (Nat.zero_le _)
            (eq_of_mem_cycleQuotientFiber hdisj hb_mem (hb_eq ▸ ha i₀)); omega
      refine ⟨(w₁.append w₂).concat (hadj ik), fun h ↦ ?_⟩
      simp only [Walk.edges_concat, List.concat_eq_append, Walk.edges_append, List.mem_append,
        List.mem_singleton] at h
      rcases h with (h | h) | h <;> first | exact hw₁ h | exact hno_fiber hw₂_supp h |
        exact hik_ne h.symm
  let ilast : Fin c.length := ⟨c.length - 1, by omega⟩
  obtain ⟨w_last, hw_last⟩ := hchain (c.length - 1) (by omega)
  have hb_last := hb ilast
  rw [show ilast.1 + 1 = c.length by dsimp [ilast]; omega, c.getVert_length, ← c.getVert_zero]
    at hb_last
  obtain ⟨w_close, hw_close_supp⟩ := exists_walk_fiber (c.getVert 0) hb_last (ha i₀)
  let w_tot := w_last.append w_close
  have hw_tot_not : e₀ ∉ w_tot.edges :=
    fun h ↦ (List.mem_append.mp (Walk.edges_append _ _ ▸ h)).elim hw_last (hno_fiber hw_close_supp)
  obtain ⟨p_del, hp_del⟩ := Reachable.exists_isPath ⟨w_tot.transfer (G.deleteEdges {e₀})
    fun e he ↦ by
      induction e using Sym2.ind
      exact deleteEdges_adj.mpr ⟨w_tot.edges_subset_edgeSet he, fun hm ↦ hw_tot_not (hm ▸ he)⟩⟩
  let p : G.Walk (b i₀) (a i₀) := p_del.map (Hom.ofLE (G.deleteEdges_le {e₀}))
  have hp_not : e₀ ∉ p.edges := fun he ↦ by
    obtain ⟨e', he', heq⟩ := List.mem_map.mp (Walk.edges_map _ _ ▸ he); induction e' using Sym2.ind
    exact (deleteEdges_adj.mp (p_del.edges_subset_edgeSet he')).2 (by simpa using heq)
  have hcyc : (Walk.cons (hadj i₀) p).IsCycle :=
    (Walk.cons_isCycle_iff p (hadj i₀)).mpr ⟨hp_del.map Function.injective_id, hp_not⟩
  let C := SimpleCycle.ofWalk (Walk.cons (hadj i₀) p) hcyc
  exact hne01 ((eq_of_mem_cycleQuotientFiber hdisj (ha i₀) ((cycleQuotientFiber_cyclic G C).symm ▸
      (SimpleCycle.mem_vertSet_ofWalk_iff _ hcyc).mpr (Walk.start_mem_support _))).trans
    (eq_of_mem_cycleQuotientFiber hdisj (hb i₀) ((cycleQuotientFiber_cyclic G C).symm ▸
      (SimpleCycle.mem_vertSet_ofWalk_iff _ hcyc).mpr (.tail _ (Walk.start_mem_support _)))).symm)

/-- When all cycles of `G` are pairwise vertex-disjoint, the cycle quotient `T_G` is bipartite. -/
theorem isBipartite_cycleQuotient_of_pairwiseDisjointCycles {V : Type*} {G : SimpleGraph V}
    (hdisj : PairwiseDisjointCycles G) : (cycleQuotient G).IsBipartite :=
  (isAcyclic_cycleQuotient_of_pairwiseDisjointCycles hdisj).isBipartite

/-- Deleting vertices outside every cycle from `G` corresponds canonically to deleting the
corresponding non-cyclic vertices from `cycleQuotient G`. -/
theorem cycleQuotient_induce_compl_nonCyclic_iso {V : Type*} {G : SimpleGraph V}
    {s : Set V} (hs : s ⊆ (cycleVertSet G)ᶜ) :
    Nonempty (cycleQuotient (G.induce sᶜ) ≃g
      (cycleQuotient G).induce (CycleQuotientVert.nonCyclic ''
        {v : {x : V // x ∉ cycleVertSet G} | v.1 ∈ s})ᶜ) := by
  classical
  let H := G.induce (sᶜ : Set V); let S_Q : Set (CycleQuotientVert G) :=
    CycleQuotientVert.nonCyclic '' {v : {x : V // x ∉ cycleVertSet G} | v.1 ∈ s}
  let embS : Sym2 (sᶜ : Set V) ↪ Sym2 V := mapSym2Emb ⟨Subtype.val, Subtype.val_injective⟩
  have hcyc_sub : ∀ C : SimpleCycle G, C.vertSet ⊆ sᶜ :=
    fun C _ hx hxs ↦ hs hxs (mem_cycleVertSet_iff.mpr ⟨C, hx⟩)
  let mapCycle : SimpleCycle H → SimpleCycle G := fun C' ↦ ⟨C'.edges.map embS, by
    obtain ⟨u, c, hc, rfl⟩ := C'.exists_ofWalk_eq
    refine ⟨(Embedding.induce sᶜ).toHom u, c.map (Embedding.induce sᶜ).toHom,
      hc.map Subtype.val_injective, fun e ↦ ?_⟩
    rw [Finset.mem_map, Walk.edges_map, List.mem_map]
    exact exists_congr fun a ↦ and_congr (SimpleCycle.mem_edges_ofWalk_iff c hc a) Iff.rfl⟩
  have liftCycle_aux : ∀ C : SimpleCycle G, ∃ C' : SimpleCycle H, mapCycle C' = C := fun C ↦ by
    obtain ⟨u, c, hc, rfl⟩ := C.exists_ofWalk_eq
    have hsupp : ∀ x ∈ c.support, x ∈ sᶜ :=
      fun _ hx ↦ hcyc_sub _ ((SimpleCycle.mem_vertSet_ofWalk_iff c hc).mpr hx)
    let c' := c.induce sᶜ hsupp
    refine ⟨SimpleCycle.ofWalk c' (.of_map (by rw [Walk.map_induce]; exact hc)),
      SimpleCycle.ext (Finset.ext fun _ ↦ ?_)⟩
    have hed : (c'.map (Embedding.induce sᶜ).toHom).edges = c.edges :=
      congrArg Walk.edges (c.map_induce hsupp)
    simp only [mapCycle, SimpleCycle.edges_mk, Finset.mem_map, SimpleCycle.mem_edges_ofWalk_iff,
      ← hed, Walk.edges_map, List.mem_map]; exact exists_congr fun _ ↦ Iff.rfl
  let liftCycle := fun C ↦ (liftCycle_aux C).choose
  have hlift_right : ∀ C, mapCycle (liftCycle C) = C := fun C ↦ (liftCycle_aux C).choose_spec
  have hlift_left : ∀ C', liftCycle (mapCycle C') = C' := fun C' ↦
    SimpleCycle.ext (Finset.map_injective embS (congrArg SimpleCycle.edges (hlift_right _)))
  have hvert_map : ∀ (C' : SimpleCycle H) (x : (sᶜ : Set V)),
      x ∈ C'.vertSet ↔ x.1 ∈ (mapCycle C').vertSet := fun C' x ↦ by
    rw [SimpleCycle.mem_vertSet_iff, SimpleCycle.mem_vertSet_iff]
    refine ⟨fun ⟨e, he, hxe⟩ ↦ ⟨embS e, Finset.mem_map.mpr ⟨e, he, rfl⟩,
        Sym2.mem_map.mpr ⟨x, hxe, rfl⟩⟩, fun ⟨_, he', hxe⟩ ↦ ?_⟩
    obtain ⟨e, he, rfl⟩ := Finset.mem_map.mp he'; obtain ⟨_, hy, hyx⟩ := Sym2.mem_map.mp hxe
    exact ⟨e, he, Subtype.ext hyx ▸ hy⟩
  have hcyc_vert_iff : ∀ x : (sᶜ : Set V), x ∈ cycleVertSet H ↔ x.1 ∈ cycleVertSet G := fun x ↦ by
    rw [mem_cycleVertSet_iff, mem_cycleVertSet_iff]
    exact ⟨fun ⟨C', hx⟩ ↦ ⟨mapCycle C', (hvert_map C' x).mp hx⟩,
      fun ⟨C, hx⟩ ↦ ⟨liftCycle C, (hvert_map (liftCycle C) x).mpr (by rwa [hlift_right C])⟩⟩
  let toFun : CycleQuotientVert H → (S_Qᶜ : Set (CycleQuotientVert G)) := fun
    | .nonCyclic v => ⟨.nonCyclic ⟨v.1.1, fun h ↦ v.2 ((hcyc_vert_iff v.1).mpr h)⟩,
        fun ⟨_, hws, hw⟩ ↦ by cases hw; exact v.1.2 hws⟩
    | .cyclic C' => ⟨.cyclic (mapCycle C'), fun ⟨_, _, hw⟩ ↦ by cases hw⟩
  let invFun : (S_Qᶜ : Set (CycleQuotientVert G)) → CycleQuotientVert H := fun
    | ⟨.nonCyclic v, hv⟩ =>
        .nonCyclic ⟨⟨v.1, fun hvs ↦ hv ⟨v, hvs, rfl⟩⟩, fun h ↦ v.2 ((hcyc_vert_iff _).mp h)⟩
    | ⟨.cyclic C, _⟩ => .cyclic (liftCycle C)
  have hleft : Function.LeftInverse invFun toFun := fun
    | .nonCyclic _ => rfl | .cyclic C' => congrArg CycleQuotientVert.cyclic (hlift_left C')
  have hright : Function.RightInverse invFun toFun := fun
    | ⟨.nonCyclic _, _⟩ => rfl
    | ⟨.cyclic C, _⟩ => Subtype.ext (congrArg CycleQuotientVert.cyclic (hlift_right C))
  have hfib : ∀ (p : CycleQuotientVert H) (u : V), u ∈ cycleQuotientFiber G (toFun p).1 ↔
      ∃ hu : u ∈ sᶜ, ⟨u, hu⟩ ∈ cycleQuotientFiber H p := fun
    | .nonCyclic v, u => by
      simp only [toFun, cycleQuotientFiber_nonCyclic, Set.mem_singleton_iff]
      exact ⟨fun h ↦ ⟨h ▸ v.1.2, Subtype.ext h⟩, fun ⟨_, h⟩ ↦ congrArg Subtype.val h⟩
    | .cyclic C', u => by
      simp only [toFun, cycleQuotientFiber_cyclic]
      exact ⟨fun hu ↦ ⟨hcyc_sub _ hu, (hvert_map C' ⟨u, _⟩).mpr hu⟩,
        fun ⟨_, hu⟩ ↦ (hvert_map C' _).mp hu⟩
  refine ⟨⟨⟨toFun, invFun, hleft, hright⟩, fun {p q} ↦ ?_⟩⟩
  simp only [Equiv.coe_fn_mk, induce_adj, cycleQuotient_adj_iff]
  exact ⟨fun ⟨hne, u, hu, w, hw, hadj⟩ ↦ let ⟨hu', huH⟩ := (hfib p u).mp hu
      let ⟨hw', hwH⟩ := (hfib q w).mp hw
      ⟨fun h ↦ hne (congrArg (fun x ↦ (toFun x).1) h), ⟨u, hu'⟩, huH, ⟨w, hw'⟩, hwH, hadj⟩,
    fun ⟨hne, u, hu, w, hw, hadj⟩ ↦ ⟨fun h ↦ hne (hleft.injective (Subtype.ext h)),
      u.1, (hfib p u.1).mpr ⟨u.2, hu⟩, w.1, (hfib q w.1).mpr ⟨w.2, hw⟩, hadj⟩⟩

private def nonCyclicEmb {V : Type*} (G : SimpleGraph V) :
    G.induce (cycleVertSet G)ᶜ ↪g cycleQuotient G :=
  ⟨⟨CycleQuotientVert.nonCyclic, fun _ _ h ↦ by cases h; rfl⟩, fun {_ _} ↦ by
    change (cycleQuotient G).Adj (.nonCyclic _) (.nonCyclic _) ↔ (G.induce _).Adj _ _
    simp only [cycleQuotient_adj_iff, cycleQuotientFiber_nonCyclic, Set.mem_singleton_iff,
      ne_eq, CycleQuotientVert.nonCyclic.injEq, Subtype.ext_iff, exists_eq_left, induce_adj]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.ne, h⟩⟩⟩

/-- `G - O(G)` embeds into the cycle quotient `T_G` via `.nonCyclic`, so `m(G - O(G)) ≤ m(T_G)`. -/
theorem maxMatchingSize_induce_compl_cycleVertSet_le_cycleQuotient {V : Type*} [Finite V]
    (G : SimpleGraph V) [Fintype ((cycleVertSet G)ᶜ : Set V)] :
    (G.induce (cycleVertSet G)ᶜ).maxMatchingSize ≤ (cycleQuotient G).maxMatchingSize := by
  classical
  obtain ⟨M, hM, hcard⟩ := (G.induce (cycleVertSet G)ᶜ).exists_isMatchingSet_card_eq_maxMatchingSize
  simpa [hcard] using (isMatchingSet_map_emb (nonCyclicEmb G) hM).card_le_maxMatchingSize

private lemma mem_matching_of_isVertexCover_card_eq {W : Type*}
    {H : SimpleGraph W} {K : Finset W} (hK : H.IsVertexCover (K : Set W))
    {M : Finset (Sym2 W)} (hM : H.IsMatchingSet (M : Set (Sym2 W))) (hcard : M.card = K.card) :
    ∀ v ∈ K, ∃ w ∉ K, s(v, w) ∈ M := by
  classical
  let f : Sym2 W → Finset W := fun e ↦ K.filter (· ∈ e)
  have hdisj : (M : Set (Sym2 W)).PairwiseDisjoint f := fun e₁ he₁ e₂ he₂ hne ↦
    Finset.disjoint_left.mpr fun _ hv₁ hv₂ ↦ Set.disjoint_left.mp (hM.2 he₁ he₂ hne)
      (Finset.mem_filter.mp hv₁).2 (Finset.mem_filter.mp hv₂).2
  have hge1 : ∀ e ∈ M, 1 ≤ (f e).card := fun e he ↦ by
    induction e using Sym2.ind; rcases hK (hM.1 he) with h | h <;>
      exact Finset.card_pos.mpr ⟨_, Finset.mem_filter.mpr ⟨h, by simp⟩⟩
  have hbi_sub : M.biUnion f ⊆ K :=
    fun _ hv ↦ (Finset.mem_filter.mp (Finset.mem_biUnion.mp hv).choose_spec.2).1
  have hsum_eq : ∑ e ∈ M, (f e).card = ∑ _ ∈ M, 1 := le_antisymm
    (by simpa [← Finset.card_biUnion hdisj, hcard] using Finset.card_le_card hbi_sub)
    (Finset.sum_le_sum hge1)
  have hcard1 : ∀ e ∈ M, (f e).card = 1 := fun e he ↦ le_antisymm
    ((Finset.sum_eq_sum_iff_of_le (fun _ hx ↦ hge1 _ hx)).mp hsum_eq.symm e he).symm.le (hge1 e he)
  have hbi_eq : M.biUnion f = K := Finset.eq_of_subset_of_card_le hbi_sub
    (by rw [Finset.card_biUnion hdisj, hsum_eq, Finset.sum_const, smul_eq_mul, mul_one, hcard])
  have hnot_both : ∀ {x y : W}, s(x, y) ∈ M → x ∈ K → y ∉ K := fun {x y} hxy hxK hyK ↦ by
    have hle := (Finset.card_le_card (fun z hz ↦ Finset.mem_filter.mpr
      ⟨(Finset.mem_insert.mp hz).elim (· ▸ hxK) (Finset.mem_singleton.mp · ▸ hyK),
        by simpa using hz⟩ : ({x, y} : Finset W) ⊆ f s(x, y))).trans_eq (hcard1 _ hxy)
    rw [Finset.card_pair (hM.1 hxy).ne] at hle; omega
  intro v hv; obtain ⟨e, heM, hve⟩ := Finset.mem_biUnion.mp (hbi_eq ▸ hv)
  obtain ⟨hvK, hve_mem⟩ := Finset.mem_filter.mp hve; induction e using Sym2.ind with | _ a b =>
  exact (Sym2.mem_iff.mp hve_mem).elim (fun h ↦ ⟨b, hnot_both (h ▸ heM) hvK, h ▸ heM⟩)
    fun h ↦ ⟨a, hnot_both (h ▸ Sym2.eq_swap ▸ heM) hvK, h ▸ Sym2.eq_swap ▸ heM⟩

/-- Under `PairwiseDisjointCycles G` and `m(T_G) = m(G - O(G))`, König's theorem yields a
minimum vertex cover of `T_G` consisting purely of non-cyclic vertices `S₀`, and every maximum
matching of `G - O(G)` saturates `S₀` by matching each vertex of `S₀` into `S₀ᶜ`. -/
theorem exists_nonCyclic_isVertexCover_of_maxMatchingSize_cycleQuotient_eq {V : Type*}
    [Finite V] {G : SimpleGraph V} (hdisj : PairwiseDisjointCycles G)
    [Fintype ((cycleVertSet G)ᶜ : Set V)]
    (heq : (cycleQuotient G).maxMatchingSize = (G.induce (cycleVertSet G)ᶜ).maxMatchingSize) :
    ∃ S₀ : Finset {x : V // x ∉ cycleVertSet G},
      S₀.card = (G.induce (cycleVertSet G)ᶜ).maxMatchingSize ∧
      (cycleQuotient G).IsVertexCover (CycleQuotientVert.nonCyclic '' (S₀ : Set _)) ∧
      ∀ M₀ : Finset (Sym2 {x : V // x ∉ cycleVertSet G}),
        (G.induce (cycleVertSet G)ᶜ).IsMatchingSet (M₀ : Set _) →
        M₀.card = (G.induce (cycleVertSet G)ᶜ).maxMatchingSize →
        ∀ v ∈ S₀, ∃ w ∉ S₀, s(v, w) ∈ M₀ := by
  classical
  let H := G.induce (cycleVertSet G)ᶜ
  have hvc :=
    (isBipartite_cycleQuotient_of_pairwiseDisjointCycles hdisj).matchingNumber_eq_vertexCoverNum
  rw [← maxMatchingSize_eq_matchingNumber, heq] at hvc
  obtain ⟨Kset, hK_encard, hK_cov⟩ := (cycleQuotient G).vertexCoverNum_exists
  rw [← hvc] at hK_encard
  have hK_fin := Set.finite_of_encard_eq_coe hK_encard; let K := hK_fin.toFinset
  have hK_card : K.card = H.maxMatchingSize :=
    (Nat.cast_injective (hK_encard ▸ hK_fin.encard_eq_coe_toFinset_card)).symm
  obtain ⟨M₁, hM₁, hM₁_card⟩ := H.exists_isMatchingSet_card_eq_maxMatchingSize
  have hK_noncyc : ∀ p ∈ K,
      ∃ v : {x : V // x ∉ cycleVertSet G}, CycleQuotientVert.nonCyclic v = p := fun p hp ↦ by
    obtain ⟨_, _, hmem⟩ := mem_matching_of_isVertexCover_card_eq (by simpa [K] using hK_cov)
      (isMatchingSet_map_emb (nonCyclicEmb G) hM₁) (by rw [Finset.card_map, hM₁_card, hK_card]) p hp
    obtain ⟨_, _, heq_e⟩ := Finset.mem_map.mp hmem
    obtain ⟨v, -, hv⟩ := Sym2.mem_map.mp (heq_e ▸ Sym2.mem_mk_left _ _); exact ⟨v, hv⟩
  let S₀ : Finset {x : V // x ∉ cycleVertSet G} :=
    Finset.univ.filter fun v ↦ CycleQuotientVert.nonCyclic v ∈ K
  have hS₀_img : S₀.image CycleQuotientVert.nonCyclic = K := Finset.ext fun p ↦
    ⟨fun hp ↦ let ⟨_, hv, hv'⟩ := Finset.mem_image.mp hp; hv' ▸ (Finset.mem_filter.mp hv).2,
      fun hp ↦ let ⟨v, hv⟩ := hK_noncyc p hp
        Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv ▸ hp⟩, hv⟩⟩
  have hS₀_card : S₀.card = H.maxMatchingSize := by
    rw [← hK_card, ← hS₀_img, Finset.card_image_of_injective _ fun _ _ h ↦ by cases h; rfl]
  have hS₀_cov_T : (cycleQuotient G).IsVertexCover (CycleQuotientVert.nonCyclic '' (S₀ : Set _)) :=
    by rw [← Finset.coe_image, hS₀_img]; simpa [K] using hK_cov
  exact ⟨S₀, hS₀_card, hS₀_cov_T, fun M₀ hM₀ hM₀_card ↦
    mem_matching_of_isVertexCover_card_eq (fun _ _ huv ↦ by
      rcases hS₀_cov_T ((nonCyclicEmb G).map_rel_iff.mpr huv) with ⟨_, ha, h⟩ | ⟨_, hb, h⟩ <;>
        [cases h; cases h] <;> [exact Or.inl ha; exact Or.inr hb])
      hM₀ (hM₀_card.trans hS₀_card.symm)⟩

private lemma mem_of_vc_nc_nc {V : Type*} {G : SimpleGraph V}
    {S₀ : Finset {x : V // x ∉ cycleVertSet G}}
    (hcov : (cycleQuotient G).IsVertexCover (CycleQuotientVert.nonCyclic '' (S₀ : Set _)))
    {a b : V} (ha : a ∉ cycleVertSet G) (hb : b ∉ cycleVertSet G) (hab : G.Adj a b) :
    ⟨a, ha⟩ ∈ S₀ ∨ ⟨b, hb⟩ ∈ S₀ := by
  rcases hcov ((nonCyclicEmb G).map_rel_iff.mpr (show (G.induce _).Adj ⟨a, ha⟩ ⟨b, hb⟩ from hab))
    with ⟨_, hx, h⟩ | ⟨_, hx, h⟩ <;> cases h <;> [exact Or.inl hx; exact Or.inr hx]

private lemma mem_of_vc_nc_cyc {V : Type*} {G : SimpleGraph V}
    {S₀ : Finset {x : V // x ∉ cycleVertSet G}}
    (hcov : (cycleQuotient G).IsVertexCover (CycleQuotientVert.nonCyclic '' (S₀ : Set _)))
    {a b : V} (ha : a ∉ cycleVertSet G) {C : SimpleCycle G} (hb : b ∈ C.vertSet)
    (hab : G.Adj a b) : ⟨a, ha⟩ ∈ S₀ := by
  have hadj : (cycleQuotient G).Adj (.nonCyclic ⟨a, ha⟩) (.cyclic C) :=
    cycleQuotient_adj_iff.mpr ⟨by rintro ⟨⟩, a, (cycleQuotientFiber_nonCyclic G _).symm ▸ rfl,
      b, (cycleQuotientFiber_cyclic G C).symm ▸ hb, hab⟩
  rcases hcov hadj with ⟨_, hx, h⟩ | ⟨_, _, h⟩ <;> [exact (by cases h; exact hx); cases h]

private lemma eq_of_vc_cyc_cyc {V : Type*} {G : SimpleGraph V}
    {S₀ : Finset {x : V // x ∉ cycleVertSet G}}
    (hcov : (cycleQuotient G).IsVertexCover (CycleQuotientVert.nonCyclic '' (S₀ : Set _)))
    {C₁ C₂ : SimpleCycle G} {a b : V} (ha : a ∈ C₁.vertSet) (hb : b ∈ C₂.vertSet)
    (hab : G.Adj a b) : C₁ = C₂ := by_contra fun hne ↦ by
  have hadj : (cycleQuotient G).Adj (.cyclic C₁) (.cyclic C₂) :=
    cycleQuotient_adj_iff.mpr ⟨fun h ↦ hne (by cases h; rfl),
      a, (cycleQuotientFiber_cyclic G C₁).symm ▸ ha,
      b, (cycleQuotientFiber_cyclic G C₂).symm ▸ hb, hab⟩
  rcases hcov hadj with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h

/-- Under `PairwiseDisjointCycles G`, every simple cycle of `G` is chordless. -/
theorem isChordless_of_pairwiseDisjointCycles {V : Type*} {G : SimpleGraph V}
    (hdisj : PairwiseDisjointCycles G) (C : SimpleCycle G) : C.IsChordless := by
  classical
  rw [SimpleCycle.isChordless_iff]; rintro ⟨u, hu⟩ ⟨v, hv⟩ hadj; by_contra hnot
  obtain ⟨c, hc, rfl⟩ := exists_cycle_walk_start_eq C hu
  have hv_supp := (SimpleCycle.mem_vertSet_ofWalk_iff c hc).mp hv
  have hp_not : s(v, u) ∉ (c.takeUntil v hv_supp).edges := fun hm ↦ hnot (by
    rw [SimpleCycle.mem_edges_ofWalk_iff, Sym2.eq_swap, ← congrArg Walk.edges (c.take_spec hv_supp),
      Walk.edges_append]; exact List.mem_append_left _ hm)
  have hcyc : (Walk.cons hadj.symm (c.takeUntil v hv_supp)).IsCycle :=
    (Walk.cons_isCycle_iff _ hadj.symm).mpr ⟨hc.isPath_takeUntil hv_supp, hp_not⟩
  let C' := SimpleCycle.ofWalk (Walk.cons hadj.symm (c.takeUntil v hv_supp)) hcyc
  have hne : C' ≠ SimpleCycle.ofWalk c hc := fun heq ↦ hnot (by
    have h1 : s(u, v) ∈ C'.edges := by rw [SimpleCycle.mem_edges_ofWalk_iff]; simp
    rwa [heq] at h1)
  exact Set.disjoint_left.mp ((pairwiseDisjointCycles_iff.mp hdisj) C' _ hne)
    ((SimpleCycle.mem_vertSet_ofWalk_iff _ hcyc).mpr (.tail _ (Walk.start_mem_support _))) hu

/-- Exact matching number of the subgraph induced on an odd chordless cycle `C`:
`(C.length - 1) / 2`. -/
theorem maxMatchingSize_induce_cycleVertSet_eq {V : Type*}
    {G : SimpleGraph V} (C : SimpleCycle G) (hC : C.IsChordless) (hodd : Odd C.length)
    [Fintype (C.vertSet : Set V)] : (G.induce C.vertSet).maxMatchingSize = (C.length - 1) / 2 := by
  obtain ⟨e⟩ := C.nonempty_cycleGraph_iso_induce hC
  rw [← maxMatchingSize_congr e, maxMatchingSize_cycleGraph]; obtain ⟨k, hk⟩ := hodd; omega

private lemma maxMatchingSize_induce_cycleVertSet_sdiff_eq {V : Type*}
    {G : SimpleGraph V} (C : SimpleCycle G) (hC : C.IsChordless) (hodd : Odd C.length)
    {s : Set V} (hs : s = ∅ ∨ ∃ x ∈ C.vertSet, s = {x}) [Fintype (C.vertSet \ s : Set V)] :
    (G.induce (C.vertSet \ s)).maxMatchingSize = (C.length - 1) / 2 := by
  classical
  have _ : Fintype (C.vertSet : Set V) := Fintype.ofFinite _
  rcases hs with rfl | ⟨x, hx, rfl⟩
  · exact (maxMatchingSize_congr (⟨⟨fun v ↦ ⟨v.1, v.2.1⟩, fun v ↦ ⟨v.1, v.2, fun h ↦ h⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩, Iff.rfl⟩ : G.induce (C.vertSet \ ∅) ≃g G.induce C.vertSet)).trans
      (maxMatchingSize_induce_cycleVertSet_eq C hC hodd)
  · obtain ⟨e⟩ := C.nonempty_cycleGraph_iso_induce hC
    let x' : C.vertSet := ⟨x, hx⟩; let i : Fin C.length := e.symm x'
    let e₁ : G.induce (C.vertSet \ {x}) ≃g (G.induce C.vertSet).induce ({x'}ᶜ : Set C.vertSet) :=
      ⟨⟨fun ⟨v, hv, hvn⟩ ↦ ⟨⟨v, hv⟩, fun h ↦ hvn (congrArg Subtype.val h)⟩,
        fun ⟨⟨v, hv⟩, hvn⟩ ↦ ⟨v, hv, fun h ↦ hvn (Subtype.ext h)⟩,
        fun _ ↦ rfl, fun _ ↦ rfl⟩, Iff.rfl⟩
    let e₂ : (G.induce C.vertSet).induce ({x'}ᶜ : Set C.vertSet) ≃g
        (cycleGraph C.length).induce ({i}ᶜ : Set (Fin C.length)) :=
      ⟨⟨fun ⟨u, hu⟩ ↦ ⟨e.symm u, fun h ↦ hu (e.symm.injective h)⟩,
        fun ⟨j, hj⟩ ↦ ⟨e j, fun h ↦ hj (by simpa [i] using congrArg e.symm h)⟩,
        fun _ ↦ Subtype.ext (e.apply_symm_apply _), fun _ ↦ Subtype.ext (e.symm_apply_apply _)⟩,
        e.symm.map_rel_iff⟩
    obtain ⟨e₃⟩ := cycleGraph_induce_compl_singleton_iso_pathGraph C.three_le_length i
    rw [maxMatchingSize_congr (e₁.trans (e₂.trans e₃)), maxMatchingSize_pathGraph]

/-- Combine a matching `M₁` with vertex-disjoint matchings `MC C` on pairwise vertex-disjoint
cycles `C`. -/
theorem isMatchingSet_union_biUnion_cycles {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [Fintype (SimpleCycle G)] (hdisj : PairwiseDisjointCycles G)
    (M₁ : Finset (Sym2 V)) (MC : SimpleCycle G → Finset (Sym2 V))
    (hM₁ : G.IsMatchingSet (M₁ : Set (Sym2 V)))
    (hMC : ∀ C, G.IsMatchingSet (MC C : Set (Sym2 V)) ∧ ∀ e ∈ MC C, ∀ v ∈ e, v ∈ C.vertSet)
    (hdisj_1C : ∀ C, ∀ e₁ ∈ M₁, ∀ e₂ ∈ MC C, ∀ v ∈ e₁, v ∉ e₂) :
    G.IsMatchingSet ((M₁ ∪ Finset.univ.biUnion MC : Finset (Sym2 V)) : Set (Sym2 V)) ∧
      (M₁ ∪ Finset.univ.biUnion MC).card = M₁.card + ∑ C : SimpleCycle G, (MC C).card := by
  have hMC_disj : ∀ C₁ ∈ Finset.univ, ∀ C₂ ∈ Finset.univ, C₁ ≠ C₂ →
      ∀ e₁ ∈ MC C₁, ∀ e₂ ∈ MC C₂, ∀ v ∈ e₁, v ∉ e₂ := fun C₁ _ C₂ _ hne _ he₁ _ he₂ v hv₁ hv₂ ↦
    Set.disjoint_left.mp (pairwiseDisjointCycles_iff.mp hdisj C₁ C₂ hne)
      ((hMC C₁).2 _ he₁ v hv₁) ((hMC C₂).2 _ he₂ v hv₂)
  have hdisj_bi : ∀ e₁ ∈ M₁, ∀ e₂ ∈ Finset.univ.biUnion MC, ∀ v ∈ e₁, v ∉ e₂ :=
    fun e₁ he₁ e₂ he₂ v hv₁ hv₂ ↦
      let ⟨C, _, heC⟩ := Finset.mem_biUnion.mp he₂; hdisj_1C C e₁ he₁ e₂ heC v hv₁ hv₂
  refine ⟨isMatchingSet_union_of_disjoint hM₁
    (isMatchingSet_biUnion_of_disjoint Finset.univ MC (fun C _ ↦ (hMC C).1) hMC_disj) hdisj_bi, ?_⟩
  rw [Finset.card_union_of_disjoint (disjoint_finset_sym2_of_verts hdisj_bi),
    Finset.card_biUnion fun C₁ h₁ C₂ h₂ hne ↦
      disjoint_finset_sym2_of_verts (hMC_disj C₁ h₁ C₂ h₂ hne)]

/-- **Lemma 2.4**: if all cycles of `G` are pairwise vertex-disjoint and every
cycle of `G` has odd length (generalizing `\label{le:2.4}` by not requiring `¬ G.IsAcyclic`), then
`m(T_G) = m(G - O(G))` if and only if `G` has a maximum matching disjoint from the cycle-incident
edge set `F(G)`. -/
theorem lemma_2_4 {V : Type*} [Fintype V] (G : SimpleGraph V)
    [Fintype ((cycleVertSet G)ᶜ : Set V)]
    (hdisj : PairwiseDisjointCycles G) (hodd : ∀ C : SimpleCycle G, Odd C.length) :
    (cycleQuotient G).maxMatchingSize = (G.induce (cycleVertSet G)ᶜ).maxMatchingSize ↔
      ∃ M : Finset (Sym2 V), G.IsMatchingSet (M : Set (Sym2 V)) ∧ M.card = G.maxMatchingSize ∧
        Disjoint (M : Set (Sym2 V)) (cycleIncidentEdgeSet G) := by
  classical
  have _ : Fintype (SimpleCycle G) := Fintype.ofFinite _
  have hchord := isChordless_of_pairwiseDisjointCycles hdisj
  let sumCycles : ℕ := ∑ C : SimpleCycle G, (C.length - 1) / 2
  have hcyc_sum : ∀ {P : Finset (Sym2 V)}, G.IsMatchingSet (P : Set (Sym2 V)) →
      (∀ e ∈ P, ∃ C : SimpleCycle G, ∀ v ∈ e, v ∈ C.vertSet) → P.card ≤ sumCycles :=
    fun {P} hP hPC ↦ (Finset.card_le_card fun e he ↦ let ⟨C, hC⟩ := hPC e he
      Finset.mem_biUnion.mpr ⟨C, Finset.mem_univ _, Finset.mem_filter.mpr ⟨he, hC⟩⟩).trans
      (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun C _ ↦
        (maxMatchingSize_induce_cycleVertSet_eq C (hchord C) (hodd C)) ▸
          card_le_maxMatchingSize_induce C.vertSet (N := P.filter fun e ↦ ∀ v ∈ e, v ∈ C.vertSet)
            (isMatchingSet_filter hP _) fun _ h ↦ (Finset.mem_filter.mp h).2))
  constructor
  · intro heq
    obtain ⟨S₀, hS₀_card, hS₀_cov, _⟩ :=
      exists_nonCyclic_isVertexCover_of_maxMatchingSize_cycleQuotient_eq hdisj heq
    have hupper : ∀ (N : Finset (Sym2 V)), G.IsMatchingSet (N : Set (Sym2 V)) →
        N.card ≤ (G.induce (cycleVertSet G)ᶜ).maxMatchingSize + sumCycles := fun N hN ↦ by
      let NS := N.filter fun e ↦ ∃ u ∈ S₀, u.1 ∈ e
      let NR := N.filter fun e ↦ ¬ ∃ u ∈ S₀, u.1 ∈ e
      have hNS_le : NS.card ≤ S₀.card := by
        choose g hgS hg_mem using fun e : NS ↦ (Finset.mem_filter.mp e.2).2
        simpa using Fintype.card_le_of_injective (fun e : NS ↦ (⟨g e, hgS e⟩ : S₀)) fun e₁ e₂ h ↦
          Subtype.ext (hN.eq_of_mem (Finset.mem_filter.mp e₁.2).1 (Finset.mem_filter.mp e₂.2).1
            (hg_mem e₁) ((show (g e₁).1 = (g e₂).1 from congrArg (fun x ↦ x.1.1) h) ▸ hg_mem e₂))
      have hNR_le : NR.card ≤ sumCycles := hcyc_sum (isMatchingSet_filter hN _) fun e he ↦ by
        obtain ⟨heN, he_not⟩ := Finset.mem_filter.mp he; induction e using Sym2.ind with | _ a b =>
        have h_cyc : ∀ {u v}, G.Adj u v → u ∈ s(a, b) → v ∈ s(a, b) → u ∈ cycleVertSet G :=
          fun {u v} huv hu hv ↦ by_contra fun hu_out ↦ (em (v ∈ cycleVertSet G)).elim
            (fun hvc ↦ (mem_cycleVertSet_iff.mp hvc).elim fun _ hC ↦
              he_not ⟨_, mem_of_vc_nc_cyc hS₀_cov hu_out hC huv, hu⟩) fun hvc ↦
            (mem_of_vc_nc_nc hS₀_cov hu_out hvc huv).elim
              (fun h ↦ he_not ⟨_, h, hu⟩) (fun h ↦ he_not ⟨_, h, hv⟩)
        obtain ⟨C₁, hC₁⟩ := mem_cycleVertSet_iff.mp (h_cyc (hN.1 heN) (by simp) (by simp))
        obtain ⟨C₂, hC₂⟩ := mem_cycleVertSet_iff.mp (h_cyc (hN.1 heN).symm (by simp) (by simp))
        obtain rfl := eq_of_vc_cyc_cyc hS₀_cov hC₁ hC₂ (hN.1 heN)
        exact ⟨C₁, fun _ hv ↦ (Sym2.mem_iff.mp hv).elim (· ▸ hC₁) (· ▸ hC₂)⟩
      have hsplitN : NS.card + NR.card = N.card :=
        Finset.card_filter_add_card_filter_not (s := N) (fun e ↦ ∃ u ∈ S₀, u.1 ∈ e)
      omega
    obtain ⟨M₀', hM₀', hM₀'_card, hM₀'_in⟩ := exists_matching_induce_subset G (cycleVertSet G)ᶜ
    choose MC hMC_match hMC_card' hMC_in using
      fun C : SimpleCycle G ↦ exists_matching_induce_subset G C.vertSet
    obtain ⟨hM, hM_card⟩ := isMatchingSet_union_biUnion_cycles hdisj M₀' MC hM₀'
      (fun C ↦ ⟨hMC_match C, hMC_in C⟩) fun C _ he₁ _ he₂ v hv₁ hv₂ ↦
        hM₀'_in _ he₁ v hv₁ (mem_cycleVertSet_iff.mpr ⟨C, hMC_in C _ he₂ v hv₂⟩)
    obtain ⟨Mmax, hMmax, hMmax_card⟩ := G.exists_isMatchingSet_card_eq_maxMatchingSize
    refine ⟨_, hM, le_antisymm hM.card_le_maxMatchingSize ?_,
      Set.disjoint_left.mpr fun _ hM hF ↦ ?_⟩
    · rw [← hMmax_card, hM_card, hM₀'_card, Finset.sum_congr rfl fun C _ ↦
        (hMC_card' C).trans (maxMatchingSize_induce_cycleVertSet_eq C (hchord C) (hodd C))]
      exact hupper Mmax hMmax
    · obtain ⟨_, C', ⟨u, huC', hue⟩, ⟨v, hvC', hve⟩⟩ := mem_cycleIncidentEdgeSet_iff.mp hF
      rcases Finset.mem_union.mp (Finset.mem_coe.mp hM) with h | h
      · exact hM₀'_in _ h u hue (mem_cycleVertSet_iff.mpr ⟨C', huC'⟩)
      · obtain ⟨C, _, hC⟩ := Finset.mem_biUnion.mp h
        obtain rfl : C = C' := by_contra fun hneC ↦ Set.disjoint_left.mp
          (pairwiseDisjointCycles_iff.mp hdisj C C' hneC) (hMC_in C _ hC u hue) huC'
        exact hvC' (hMC_in C _ hC v hve)
  · rintro ⟨M, hM, hM_card, hM_disj⟩
    have hG_le : G.maxMatchingSize ≤ (G.induce (cycleVertSet G)ᶜ).maxMatchingSize + sumCycles := by
      have h1 := card_le_maxMatchingSize_induce (cycleVertSet G)ᶜ
        (isMatchingSet_filter hM (fun e ↦ ∀ v ∈ e, v ∉ cycleVertSet G))
        fun _ h v hv ↦ (Finset.mem_filter.mp h).2 v hv
      have h2 := hcyc_sum (isMatchingSet_filter hM (fun e ↦ ¬ ∀ v ∈ e, v ∉ cycleVertSet G))
        fun e he ↦ by
          obtain ⟨heM, he_not⟩ := Finset.mem_filter.mp he
          induction e using Sym2.ind with | _ a b =>
          have hp : ∀ {x y}, G.Adj x y → s(x, y) ∈ M → x ∈ cycleVertSet G →
              ∃ C : SimpleCycle G, ∀ v ∈ s(x, y), v ∈ C.vertSet := fun {x y} hxy hmem hx ↦
            (mem_cycleVertSet_iff.mp hx).elim fun C hC ↦ by_contra fun hnot ↦
              Set.disjoint_left.mp hM_disj hmem (mem_cycleIncidentEdgeSet_iff.mpr ⟨hxy, C,
                ⟨x, hC, Sym2.mem_mk_left _ _⟩, ⟨y, fun hyC ↦ hnot ⟨C, fun _ hv ↦
                  (Sym2.mem_iff.mp hv).elim (· ▸ hC) (· ▸ hyC)⟩, Sym2.mem_mk_right _ _⟩⟩)
          by_cases ha : a ∈ cycleVertSet G; · exact hp (hM.1 heM) heM ha
          by_cases hb : b ∈ cycleVertSet G
          · simpa only [Sym2.eq_swap] using hp (hM.1 heM).symm (Sym2.eq_swap ▸ heM) hb
          exact absurd (fun _ hv ↦ (Sym2.mem_iff.mp hv).elim (· ▸ ha) (· ▸ hb)) he_not
      have := Finset.card_filter_add_card_filter_not (s := M) fun e ↦ ∀ v ∈ e, v ∉ cycleVertSet G
      omega
    obtain ⟨MT, hMT, hMT_card⟩ := (cycleQuotient G).exists_isMatchingSet_card_eq_maxMatchingSize
    have hMT_rep : ∀ e : MT, ∃ p q u v, s(p, q) = e.1 ∧ p ≠ q ∧ u ∈ cycleQuotientFiber G p ∧
        v ∈ cycleQuotientFiber G q ∧ G.Adj u v := fun e ↦ by
      obtain ⟨⟨p, q⟩, hpq⟩ := Quot.exists_rep e.1; change s(p, q) = e.1 at hpq
      obtain ⟨hne, u, hu, v, hv, hadj⟩ := cycleQuotient_adj_iff.mp (hpq ▸ hMT.1 e.2)
      exact ⟨p, q, u, v, hpq, hne, hu, hv, hadj⟩
    choose ep eq eu ev he_eq hpq_ne hu_fib hv_fib huv_adj using hMT_rep
    let lift : MT → Sym2 V := fun e ↦ s(eu e, ev e); let M_lift := Finset.univ.image lift
    have huniq_vert : ∀ {e₁ : MT} {z : V} {r : CycleQuotientVert G}, z ∈ lift e₁ →
        z ∈ cycleQuotientFiber G r → r ∈ e₁.1 ∧ ∀ y ∈ lift e₁, y ∈ cycleQuotientFiber G r → y = z :=
      fun {e₁ z r} hz hzr ↦ by
        have hdf := disjoint_cycleQuotientFiber_of_ne hdisj (hpq_ne e₁)
        rcases Sym2.mem_iff.mp hz with rfl | rfl
        · obtain rfl := eq_of_mem_cycleQuotientFiber hdisj hzr (hu_fib e₁)
          exact ⟨he_eq e₁ ▸ Sym2.mem_mk_left _ _, fun y hy hyr ↦ (Sym2.mem_iff.mp hy).elim id
            fun h ↦ False.elim (Set.disjoint_left.mp hdf (h ▸ hyr) (hv_fib e₁))⟩
        · obtain rfl := eq_of_mem_cycleQuotientFiber hdisj hzr (hv_fib e₁)
          exact ⟨he_eq e₁ ▸ Sym2.mem_mk_right _ _, fun y hy hyr ↦ (Sym2.mem_iff.mp hy).elim
            (fun h ↦ False.elim (Set.disjoint_left.mp hdf (hu_fib e₁) (h ▸ hyr))) id⟩
    have hlift_inj : Function.Injective lift := fun e₁ e₂ heq ↦ Subtype.ext (hMT.eq_of_mem e₁.2 e₂.2
      (he_eq e₁ ▸ Sym2.mem_mk_left _ _) (huniq_vert (heq ▸ Sym2.mem_mk_left _ _) (hu_fib e₁)).1)
    have hM_lift_card : M_lift.card = (cycleQuotient G).maxMatchingSize := by
      rw [Finset.card_image_of_injective _ hlift_inj, Finset.card_univ, Fintype.card_coe, hMT_card]
    have hM_lift_match : G.IsMatchingSet (M_lift : Set (Sym2 V)) :=
      ⟨fun _ he ↦ let ⟨e', _, he'⟩ := Finset.mem_image.mp (Finset.mem_coe.mp he); he' ▸ huv_adj e',
       fun _ he₁ _ he₂ hne ↦ Set.disjoint_left.mpr fun _ hz₁ hz₂ ↦ by
        obtain ⟨e₁', -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp he₁)
        obtain ⟨e₂', -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp he₂)
        have hne' : e₁'.1 ≠ e₂'.1 := fun h ↦ hne (congrArg lift (Subtype.ext h))
        exact (Sym2.mem_iff.mp hz₁).elim
          (fun h ↦ hne' (hMT.eq_of_mem e₁'.2 e₂'.2 (he_eq e₁' ▸ Sym2.mem_mk_left _ _)
            (huniq_vert (h ▸ hz₂) (hu_fib e₁')).1))
          fun h ↦ hne' (hMT.eq_of_mem e₁'.2 e₂'.2 (he_eq e₁' ▸ Sym2.mem_mk_right _ _)
            (huniq_vert (h ▸ hz₂) (hv_fib e₁')).1)⟩
    have hMC'_ex : ∀ C : SimpleCycle G, ∃ M' : Finset (Sym2 V),
        G.IsMatchingSet (M' : Set (Sym2 V)) ∧ M'.card = (C.length - 1) / 2 ∧
          ∀ e ∈ M', ∀ v ∈ e, v ∈ C.vertSet ∧ ∀ f ∈ M_lift, v ∉ f := fun C ↦ by
      let sC : Set V := {v ∈ C.vertSet | ∃ f ∈ M_lift, v ∈ f}
      have hsC_sub : sC = ∅ ∨ ∃ x ∈ C.vertSet, sC = {x} := (em sC.Nonempty).elim (fun ⟨x, hxC, hf,
          hfM, hxf⟩ ↦ Or.inr ⟨x, hxC, Set.eq_singleton_iff_unique_mem.mpr ⟨⟨hxC, hf, hfM, hxf⟩, by
            rintro y ⟨hyC, g, hgM, hyg⟩
            obtain ⟨e₁, -, rfl⟩ := Finset.mem_image.mp hfM
            obtain ⟨e₂, -, rfl⟩ := Finset.mem_image.mp hgM
            have hC1 := huniq_vert hxf ((cycleQuotientFiber_cyclic G C).symm ▸ hxC)
            have hC2 := huniq_vert hyg ((cycleQuotientFiber_cyclic G C).symm ▸ hyC)
            obtain rfl : e₁ = e₂ := Subtype.ext (hMT.eq_of_mem e₁.2 e₂.2 hC1.1 hC2.1)
            exact hC1.2 y hyg ((cycleQuotientFiber_cyclic G C).symm ▸ hyC)⟩⟩)
        (Or.inl ∘ Set.not_nonempty_iff_eq_empty.mp)
      obtain ⟨M', hM', hM'_card, hM'_in⟩ := exists_matching_induce_subset G (C.vertSet \ sC)
      exact ⟨M', hM', hM'_card.trans (maxMatchingSize_induce_cycleVertSet_sdiff_eq C (hchord C)
        (hodd C) hsC_sub), fun e he v hv ↦ ⟨(hM'_in e he v hv).1,
          fun f hf hvf ↦ (hM'_in e he v hv).2 ⟨(hM'_in e he v hv).1, f, hf, hvf⟩⟩⟩
    choose MC' hMC'_match hMC'_card hMC'_in using hMC'_ex
    obtain ⟨hMtot, hMtot_card⟩ := isMatchingSet_union_biUnion_cycles hdisj M_lift MC' hM_lift_match
      (fun C ↦ ⟨hMC'_match C, fun e he v hv ↦ (hMC'_in C e he v hv).1⟩)
      fun C _ he₁ _ he₂ v hv₁ hv₂ ↦ (hMC'_in C _ he₂ v hv₂).2 _ he₁ hv₁
    have hle_G := hMtot.card_le_maxMatchingSize
    rw [hMtot_card, hM_lift_card, Finset.sum_congr rfl fun C _ ↦ hMC'_card C] at hle_G
    exact le_antisymm (by omega) (maxMatchingSize_induce_compl_cycleVertSet_le_cycleQuotient G)

end CycleQuotientAndMatching

/-! ### 2. Lemma 2.13 (Pendant and Quasi-Pendant Structure in Class `𝔊`) -/

section ClassGPendants

/-- **Lemma 2.13**: if `G ∈ 𝔊` satisfies `m(T_G) = m(G - O(G))`, then `G`
contains at least one pendant vertex and every quasi-pendant vertex of `G` lies outside all cycles
of `G`. -/
theorem lemma_2_13 {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsClassG G) [Fintype ((cycleVertSet G)ᶜ : Set V)]
    (heq : (cycleQuotient G).maxMatchingSize = (G.induce (cycleVertSet G)ᶜ).maxMatchingSize) :
    (∃ x : V, G.IsPendant x) ∧ (∀ y : V, IsQuasiPendant G y → y ∉ cycleVertSet G) := by
  classical
  obtain ⟨_, hdisj, hnot_unions⟩ := isClassG_iff.mp hG
  obtain ⟨S₀, _, hS₀_cov, hS₀_sat⟩ :=
    exists_nonCyclic_isVertexCover_of_maxMatchingSize_cycleQuotient_eq hdisj heq
  obtain ⟨M₀, hM₀, hM₀_card⟩ :=
    (G.induce (cycleVertSet G)ᶜ).exists_isMatchingSet_card_eq_maxMatchingSize
  refine ⟨?_, fun y hy hy_cyc ↦ by
    obtain ⟨x, hx_pend, hxy⟩ := isQuasiPendant_iff.mp hy
    obtain ⟨C, hyC⟩ := mem_cycleVertSet_iff.mp hy_cyc
    have hx_out : x ∉ cycleVertSet G := fun hxc ↦ by
      obtain ⟨_, c, hc, hxs⟩ := mem_cycleVertSet_iff_exists_walk.mp hxc
      have := two_le_degree_of_mem_cycle_support hc hxs; have := isPendant_iff.mp hx_pend; omega
    obtain ⟨z, _, hzx⟩ :=
      hS₀_sat M₀ hM₀ hM₀_card ⟨x, hx_out⟩ (mem_of_vc_nc_cyc hS₀_cov hx_out hyC hxy)
    exact z.2 ((show z.1 = y from hx_pend.existsUnique_adj.unique (hM₀.1 hzx) hxy) ▸ hy_cyc)⟩
  by_contra hno_pend; push Not at hno_pend
  rcases S₀.eq_empty_or_nonempty with rfl | ⟨v₀, hv₀⟩
  · refine hnot_unions fun c ↦ ?_
    obtain ⟨u₀, hu₀⟩ := c.exists_rep; change G.connectedComponentMk u₀ = c at hu₀
    by_cases hu₀_cyc : u₀ ∈ cycleVertSet G
    · obtain ⟨C, hu₀C⟩ := mem_cycleVertSet_iff.mp hu₀_cyc
      have hwalk_C : ∀ {a b : V}, G.Walk a b → a ∈ C.vertSet → b ∈ C.vertSet := fun q ↦ by
        induction q with
        | nil => exact id
        | @cons _ y _ hxy _ ih =>
          exact fun hxC ↦ ih (by
            by_cases hyc : y ∈ cycleVertSet G
            · exact (mem_cycleVertSet_iff.mp hyc).elim fun _ hC' ↦
                (eq_of_vc_cyc_cyc hS₀_cov hxC hC' hxy) ▸ hC'
            · exact False.elim (Finset.notMem_empty _ (mem_of_vc_nc_cyc hS₀_cov hyc hxC hxy.symm)))
      have hc_eq : ∀ v : V, v ∈ c ↔ v ∈ C.vertSet := fun v ↦ ⟨fun hv ↦ hwalk_C
        (ConnectedComponent.exact
          (hu₀.trans ((ConnectedComponent.mem_supp_iff c v).mp hv).symm)).some
        hu₀C, fun hvC ↦ (ConnectedComponent.mem_supp_iff c v).mpr ((ConnectedComponent.sound
          ⟨(exists_walk_fiber (.cyclic C) ((cycleQuotientFiber_cyclic G C).symm ▸ hu₀C)
            ((cycleQuotientFiber_cyclic G C).symm ▸ hvC)).choose⟩).symm.trans hu₀)⟩
      obtain ⟨eC⟩ := C.nonempty_cycleGraph_iso_induce
        (isChordless_of_pairwiseDisjointCycles hdisj C)
      exact Or.inr ⟨C.length, C.three_le_length, ⟨RelIso.trans ⟨⟨fun v ↦ ⟨v.1, (hc_eq v.1).mp v.2⟩,
        fun v ↦ ⟨v.1, (hc_eq v.1).mpr v.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩,
        fun {_ _} ↦ by simpa [induce_adj] using (c.toSimpleGraph_adj _ _).symm⟩ eC.symm⟩⟩
    · refine Or.inl ((isTree_iff _).mpr ⟨c.connected_toSimpleGraph, fun u q hq ↦ by
        obtain ⟨p⟩ := ConnectedComponent.exact
          (hu₀.trans ((ConnectedComponent.mem_supp_iff c u.1).mp u.2).symm)
        have hno : ∀ {x y : V}, x ∉ cycleVertSet G → ¬ G.Adj x y := fun {x y} hx hxy ↦
          (em (y ∈ cycleVertSet G)).elim (fun hy ↦ (mem_cycleVertSet_iff.mp hy).elim fun _ hC ↦
            Finset.notMem_empty _ (mem_of_vc_nc_cyc hS₀_cov hx hC hxy)) fun hy ↦
            (mem_of_vc_nc_nc hS₀_cov hx hy hxy).elim
              (Finset.notMem_empty _) (Finset.notMem_empty _)
        cases p with
        | nil =>
          cases q with
          | nil => simp at hq
          | @cons _ _ _ huv _ => exact hno hu₀_cyc ((c.toSimpleGraph_adj _ _).mp huv)
        | @cons _ _ _ hxy _ => exact hno hu₀_cyc hxy⟩)
  · choose mate hmate_not hmate_mem using fun v : S₀ ↦ hS₀_sat M₀ hM₀ hM₀_card v.1 v.2
    have hmate_inj : Function.Injective mate := fun v₁ v₂ h ↦ Subtype.ext ((Sym2.eq_iff.mp
      (hM₀.eq_of_mem (hmate_mem v₁) (h ▸ hmate_mem v₂) (Sym2.mem_mk_right _ _)
        (Sym2.mem_mk_right _ _))).elim And.left fun h1 ↦ absurd (h1.1 ▸ v₁.2) (hmate_not v₁))
    let S₁ := Finset.univ.image mate; let embNC := (nonCyclicEmb G).toEmbedding
    let T₀ := S₀.map embNC; let T₁ := S₁.map embNC; let T := T₀ ∪ T₁
    have hS₁_card : S₁.card = S₀.card := by
      rw [Finset.card_image_of_injective _ hmate_inj, Finset.card_univ, Fintype.card_coe]
    have hT₀₁_disj : Disjoint T₀ T₁ := (Finset.disjoint_map embNC).mpr (Finset.disjoint_right.mpr
      fun _ hw hw₀ ↦ let ⟨v, _, hv⟩ := Finset.mem_image.mp hw; hmate_not v (hv ▸ hw₀))
    let F := (cycleQuotient G).induce (T : Set (CycleQuotientVert G))
    have _ : Nonempty (T : Set (CycleQuotientVert G)) :=
      ⟨⟨embNC v₀, Finset.mem_union_left _ (Finset.mem_map.mpr ⟨v₀, hv₀, rfl⟩)⟩⟩
    have hF_edges_le : F.edgeFinset.card + 1 ≤ 2 * S₀.card := by
      have hnc := ((isAcyclic_cycleQuotient_of_pairwiseDisjointCycles hdisj).induce
        (T : Set (CycleQuotientVert G))).ncard_edgeSet_add_one_le_card
      have hT_card : T.card = 2 * S₀.card := by
        rw [Finset.card_union_of_disjoint hT₀₁_disj, Finset.card_map, Finset.card_map, hS₁_card,
          two_mul]
      rw [← coe_edgeFinset, Set.ncard_coe_finset, Nat.card_eq_fintype_card] at hnc
      simpa [Fintype.card_coe, hT_card] using hnc
    have hT₁_deg : ∀ q ∈ T₁, ∃ hq : q ∈ (T : Set (CycleQuotientVert G)), 2 ≤ F.degree ⟨q, hq⟩ :=
      fun q hq ↦ ⟨Finset.mem_union_right _ hq, by
        obtain ⟨_, hw₁, rfl⟩ := Finset.mem_map.mp hq; obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp hw₁
        have hw_pos : 0 < G.degree (mate v).1 := (G.card_neighborFinset_eq_degree (mate v).1).symm ▸
          Finset.card_pos.mpr ⟨_, (G.mem_neighborFinset _ _).mpr (hM₀.1 (hmate_mem v)).symm⟩
        have hw_ne1 : G.degree (mate v).1 ≠ 1 := fun h1 ↦ hno_pend _ (isPendant_iff.mpr h1)
        have hnbr_in : ∀ u ∈ G.neighborFinset (mate v).1, ∃ hu : u ∉ cycleVertSet G, ⟨u, hu⟩ ∈ S₀ :=
          fun u hu ↦
            let hadj := (G.mem_neighborFinset _ _).mp hu
            have hu_out : u ∉ cycleVertSet G := fun huc ↦ (mem_cycleVertSet_iff.mp huc).elim
              fun _ huC ↦ hmate_not v (mem_of_vc_nc_cyc hS₀_cov (mate v).2 huC hadj)
            ⟨hu_out, (mem_of_vc_nc_nc hS₀_cov (mate v).2 hu_out hadj).elim
              (fun h ↦ absurd h (hmate_not v)) id⟩
        let mapNbr : G.neighborFinset (mate v).1 →
            F.neighborFinset ⟨embNC (mate v), Finset.mem_union_right _ hq⟩ := fun ⟨u, hu⟩ ↦
          let huS := hnbr_in u hu
          ⟨⟨embNC ⟨u, huS.1⟩, Finset.mem_union_left _ (Finset.mem_map.mpr ⟨_, huS.2, rfl⟩)⟩,
            (F.mem_neighborFinset _ _).mpr ((nonCyclicEmb G).map_rel_iff.mpr
              (show (G.induce (cycleVertSet G)ᶜ).Adj (mate v) ⟨u, huS.1⟩ from
                (G.mem_neighborFinset _ _).mp hu))⟩
        have hle := Fintype.card_le_of_injective mapNbr fun ⟨_, _⟩ ⟨_, _⟩ h ↦ Subtype.ext
          (congrArg (Subtype.val : {x : V // x ∉ cycleVertSet G} → V)
            (CycleQuotientVert.nonCyclic.inj (congrArg (fun x ↦ x.1.1) h)))
        simp only [Fintype.card_coe, card_neighborFinset_eq_degree] at hle; omega⟩
    choose hqT hdeg2 using fun q : T₁ ↦ hT₁_deg q.1 q.2
    let incT : T₁ → Finset (Sym2 (T : Set (CycleQuotientVert G))) :=
      fun q ↦ F.incidenceFinset ⟨q.1, hqT q⟩
    have hinc_disj : ((Finset.univ : Finset T₁) : Set T₁).PairwiseDisjoint incT :=
      fun q₁ _ q₂ _ hne ↦ Finset.disjoint_left.mpr fun e he₁ he₂ ↦ by
        obtain ⟨he_mem, hq1⟩ := F.mem_incidenceFinset.mp he₁
        have hadj : F.Adj ⟨q₁.1, hqT q₁⟩ ⟨q₂.1, hqT q₂⟩ := by
          induction e using Sym2.ind
          rcases Sym2.mem_iff.mp hq1 with h1 | h1 <;>
            rcases Sym2.mem_iff.mp (F.mem_incidenceFinset.mp he₂).2 with h2 | h2 <;> first
              | exact False.elim (hne (Subtype.ext (Subtype.mk.inj (h1.trans h2.symm))))
              | exact h1 ▸ h2 ▸ he_mem | exact h1 ▸ h2 ▸ he_mem.symm
        rcases hS₀_cov hadj with ⟨a, ha, ha_eq⟩ | ⟨b, hb, hb_eq⟩
        · exact Finset.disjoint_left.mp hT₀₁_disj (Finset.mem_map.mpr ⟨a, ha, rfl⟩)
            ((show embNC a = q₁.1 from ha_eq) ▸ q₁.2)
        · exact Finset.disjoint_left.mp hT₀₁_disj (Finset.mem_map.mpr ⟨b, hb, rfl⟩)
            ((show embNC b = q₂.1 from hb_eq) ▸ q₂.2)
    have hsum_ge : 2 * S₀.card ≤ F.edgeFinset.card := by
      have h1 : 2 * S₀.card ≤ (Finset.univ.biUnion incT).card := by
        rw [Finset.card_biUnion hinc_disj, show 2 * S₀.card = ∑ _ : T₁, 2 by rw [Finset.sum_const,
          Finset.card_univ, Fintype.card_coe, Finset.card_map, hS₁_card, smul_eq_mul, mul_comm]]
        exact (Finset.sum_le_sum fun q _ ↦ hdeg2 q).trans_eq
          (by simp_rw [incT, card_incidenceFinset_eq_degree])
      exact h1.trans (Finset.card_le_card fun _ he ↦
        let ⟨_, _, hq⟩ := Finset.mem_biUnion.mp he
        F.mem_edgeFinset.mpr (F.mem_incidenceFinset.mp hq).1)
    omega

end ClassGPendants

end Papers.arxiv_2108_01443
