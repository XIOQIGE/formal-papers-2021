module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rebekah Herrman, Stephen G. Z. Smith, "On
   the length of L-Grundy sequences", arXiv:2108.12264, https://arxiv.org/abs/2108.12264.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.GrundyDomination.LGrundy
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Papers.arxiv_2108_12264.Cycles

/-!
# Edge Removal Bounds and Problem 2 for L-Grundy Domination

Formalization of Section 4.1 (``, ``,
$K_4 \Box K_2$, $+1$/$0$/$-1$ tightness examples) and Conclusion Problem 2 (`main.tex:366-432`)
of Rebekah Herrman and Stephen G. Z. Smith, *On the length of L-Grundy sequences*
(`arXiv:2108.12264v1`, `main.tex`).

## Main declarations

- **Edge removal & adding $k$ edges**: `lGrundyDominationNumber_le_deleteEdges_singleton_add_one`,
  `lGrundyDominationNumber_deleteEdges_singleton_le_add_one`,
  `lGrundyDominationNumber_deleteEdge_sharp`, `lGrundyDominationNumber_deleteEdge_bounds`,
  `lGrundyDominationNumber_add_edges_sharp`, `lGrundyDominationNumber_add_edges_bounds`,
  `lGrundyDominationNumber_sup_fromEdgeSet_bounds`.
- **Conclusion Problem 2**: `not_exists_edge_lGrundyDominationNumber_deleteEdge_eq_add_two`,
  `not_exists_graph_realizing_all_edge_removal_bounds`.
- **$K_4 \Box K_2$ & tightness**: `lGrundyDominationNumber_k4_box_k2`,
  `lGrundyDominationNumber_k4_box_k2_ne_four`, `lGrundyDominationNumber_k4_box_k2_deleteEdge`,
  `lGrundyDominationNumber_top_deleteEdge`, `lGrundyDominationNumber_cycleWithLeaf_deleteEdge`,
  `joinedCyclesGraph`, `lGrundyDominationNumber_joinedCyclesGraph`,
  `lGrundyDominationNumber_joinedCyclesGraph_deleteEdge`.

## Formalization Notes

1. `` (`main.tex:373-375`) and `` (`386-388`)
   state upper bounds $+2$ and $+2k$; the sharp single-edge bound is
   $\gamma_{\mathrm{gr}}^L(G - e) \le \gamma_{\mathrm{gr}}^L(G) + 1$, giving $\pm k$ for adding
   $k$ edges and a negative answer to Problem 2
   (`not_exists_graph_realizing_all_edge_removal_bounds`).
2. `main.tex:390` claims $\gamma_{\mathrm{gr}}^L(K_4 \Box K_2) = 4$ and cites $(K_4 \Box K_2) -
   u_1 v_1$ as a $+2$ example. In fact $\gamma_{\mathrm{gr}}^L(K_4 \Box K_2) = 5$
   (`lGrundyDominationNumber_k4_box_k2_ne_four`), so deleting $u_1 v_1$ gives $+1$ (`6`), while
   $K_n - e$ ($n \ge 3$) gives a sharp $+1$ increase from `2` to `3`.
-/

public section

namespace Papers.arxiv_2108_12264

open SimpleGraph

/-! ### 1. Sharp Edge-Removal Bounds -/
section EdgeRemoval

private lemma deleteEdges_singleton_eq_self_of_eq {V : Type*} (G : SimpleGraph V) (u : V) :
    G.deleteEdges {s(u, u)} = G := by
  ext a b; simp only [deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff, and_iff_left_iff_imp]
  rintro hadj (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> exact G.loopless.irrefl _ hadj

private lemma closedNeighborSet_deleteEdges_singleton_eq {V : Type*} (G : SimpleGraph V)
    {u v x : V} (hxu : x ≠ u) (hxv : x ≠ v) :
    (G.deleteEdges {s(u, v)}).closedNeighborSet x = G.closedNeighborSet x := by
  ext w; simp only [mem_closedNeighborSet, deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff]
  exact ⟨fun h ↦ h.imp id (·.1), fun h ↦ h.imp id fun hw ↦
    ⟨hw, by rintro (⟨rfl, _⟩ | ⟨rfl, _⟩) <;> contradiction⟩⟩

private lemma footprint_deleteEdges_singleton_of_ne {V : Type*} {G : SimpleGraph V}
    {T : List V} (hTG : G.IsLGrundySeq T) {a b : V} (k : Fin T.length)
    (hka : T[k] ≠ a) (hkb : T[k] ≠ b) :
    ∃ w, w ∈ (G.deleteEdges {s(a, b)}).lGrundyFootprint T k := by
  obtain ⟨w, hw⟩ := hTG.2 k; rw [mem_lGrundyFootprint_iff] at hw
  exact ⟨w, (mem_lGrundyFootprint_iff _ T k w).mpr
    ⟨(closedNeighborSet_deleteEdges_singleton_eq G hka hkb) ▸ hw.1, fun j hj hm ↦ hw.2 j hj hm.1⟩⟩

private lemma isLGrundySeq_deleteEdges_singleton_of_avoid {V : Type*} (G : SimpleGraph V)
    {u v : V} {T : List V} (hT : G.IsLGrundySeq T) (hu : u ∉ T) (hv : v ∉ T) :
    (G.deleteEdges {s(u, v)}).IsLGrundySeq T :=
  ⟨hT.nodup, fun i ↦ footprint_deleteEdges_singleton_of_ne hT i
    (fun h ↦ hu (h ▸ List.getElem_mem i.2)) (fun h ↦ hv (h ▸ List.getElem_mem i.2))⟩

private lemma isLGrundySeq_of_deleteEdges_singleton_of_avoid {V : Type*} (G : SimpleGraph V)
    {u v : V} {T : List V} (hT : (G.deleteEdges {s(u, v)}).IsLGrundySeq T)
    (hu : u ∉ T) (hv : v ∉ T) : G.IsLGrundySeq T := ⟨hT.nodup, fun i ↦ by
  obtain ⟨w, hw⟩ := hT.2 i; rw [mem_lGrundyFootprint_iff] at hw
  refine ⟨w, (mem_lGrundyFootprint_iff G T i w).mpr ⟨hw.1.imp id (·.1), fun j hj hm ↦
    hw.2 j hj (deleteEdges_adj.mpr ⟨hm, ?_⟩)⟩⟩
  rw [Set.mem_singleton_iff, Sym2.eq_iff]
  rintro (⟨h, _⟩ | ⟨h, _⟩) <;> [exact hu (h ▸ List.getElem_mem j.2);
    exact hv (h ▸ List.getElem_mem j.2)]⟩

private lemma sublist_lift_take {V : Type*} {A B : List V} (hAB : A.Sublist B)
    (i : Fin A.length) : ∃ k : Fin B.length, B[k] = A[i] ∧ ∀ x ∈ A.take i, x ∈ B.take k := by
  induction hAB with
  | slnil => exact Fin.elim0 i
  | cons _ _ ih =>
    obtain ⟨k, hk, ht⟩ := ih i; exact ⟨k.succ, hk, fun x hx ↦ List.mem_cons_of_mem _ (ht x hx)⟩
  | cons_cons _ _ ih =>
    rcases i with ⟨_ | m, hm⟩
    · exact ⟨0, rfl, fun _ hx ↦ by simp at hx⟩
    · obtain ⟨k, hk, ht⟩ := ih ⟨m, Nat.lt_of_succ_lt_succ hm⟩
      exact ⟨k.succ, hk, fun x hx ↦ by
        simp only [Fin.val_succ, List.take_succ_cons, List.mem_cons] at hx ⊢
        exact hx.imp id (ht x)⟩

private lemma mem_take_erase_of_lt {V : Type*} [DecidableEq V] :
    ∀ {S : List V}, S.Nodup → ∀ (a : V) {i j : Fin S.length}, j < i → S[j] ≠ a →
      ∀ {k : Fin (S.erase a).length}, (S.erase a)[k] = S[i] → S[j] ∈ (S.erase a).take k
  | [], _, _, i, _, _, _, _, _ => Fin.elim0 i
  | x :: xs, hS, a, i, j, hji, hja, k, hk => by
    rw [List.nodup_cons] at hS
    by_cases hxa : x = a
    · subst hxa; rcases j with ⟨_ | j, hj⟩
      · exact absurd rfl hja
      · rcases i with ⟨_ | i, hi⟩
        · exact absurd hji (Fin.not_lt.mpr (Fin.zero_le _))
        · simp only [List.erase_cons_head] at hk ⊢
          have hik : k.1 = i := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hS.2)
            (a₁ := ⟨k.1, by simpa using k.2⟩) (a₂ := ⟨i, Nat.lt_of_succ_lt_succ hi⟩) hk)
          exact List.mem_take_iff_getElem.mpr ⟨j, by simp [show j < k.1 by
            change j + 1 < i + 1 at hji; omega, Nat.lt_of_succ_lt_succ hj], rfl⟩
    · have hne : (x == a) = false := beq_false_of_ne hxa
      simp only [List.erase_cons, hne, Bool.false_eq_true, ↓reduceIte] at hk ⊢
      have hk_len : k.1 < (x :: xs.erase a).length := by simpa [List.erase_cons, hne] using k.2
      rcases k with ⟨_ | k, hk'⟩ <;> rcases i with ⟨_ | i, hi⟩
      · exact absurd hji (Fin.not_lt.mpr (Fin.zero_le _))
      · have hi' := Nat.lt_of_succ_lt_succ hi
        have hmem : x = xs[i]'hi' := hk; exact absurd (hmem ▸ List.getElem_mem hi') hS.1
      · have hk'' : k < (xs.erase a).length := Nat.lt_of_succ_lt_succ hk_len
        have hmem : (xs.erase a)[k]'hk'' = x := hk
        exact absurd (List.erase_sublist.mem (hmem ▸ List.getElem_mem hk'')) hS.1
      · rcases j with ⟨_ | j, hj⟩
        · simp
        · simp only [List.take_succ_cons, List.mem_cons]; right
          exact mem_take_erase_of_lt hS.2 a (i := ⟨i, Nat.lt_of_succ_lt_succ hi⟩)
            (j := ⟨j, Nat.lt_of_succ_lt_succ hj⟩) (Nat.lt_of_succ_lt_succ hji) hja
            (k := ⟨k, Nat.lt_of_succ_lt_succ hk_len⟩) hk

private lemma lGrundyDominationNumber_le_deleteEdges_singleton_add_one_aux {V : Type*} [Finite V]
    (G : SimpleGraph V) {u v : V} (huv : u ≠ v) :
    G.lGrundyDominationNumber ≤ (G.deleteEdges {s(u, v)}).lGrundyDominationNumber + 1 := by
  classical
  obtain ⟨S, hS, hSlen⟩ := G.exists_isLGrundySeq_length_eq; rw [← hSlen]
  have finish : ∀ {a b x : V}, s(a, b) = s(u, v) → x ∈ S →
      (G.deleteEdges {s(a, b)}).IsLGrundySeq (S.erase x) →
      S.length ≤ (G.deleteEdges {s(u, v)}).lGrundyDominationNumber + 1 := fun heq hxS hT ↦ by
    have hlen := (heq ▸ hT).length_le_lGrundyDominationNumber
    rw [List.length_erase_of_mem hxS] at hlen; omega
  have case_avoid_one : ∀ {a b : V}, s(a, b) = s(u, v) → a ∉ S → b ∈ S →
      S.length ≤ (G.deleteEdges {s(u, v)}).lGrundyDominationNumber + 1 := fun heq ha hb ↦
    finish heq hb (isLGrundySeq_deleteEdges_singleton_of_avoid G (hS.sublist List.erase_sublist)
      (fun h ↦ ha (List.erase_sublist.mem h)) (fun h ↦ ((hS.nodup.mem_erase_iff).mp h).1 rfl))
  have case_both : ∀ a b : V, a ≠ b → s(a, b) = s(u, v) →
      ∀ ia ib : Fin S.length, S[ia] = a → S[ib] = b → ia < ib →
      S.length ≤ (G.deleteEdges {s(u, v)}).lGrundyDominationNumber + 1 := by
    intro a b hab heq ia ib hia hib hlt
    by_cases hself : a ∈ G.lGrundyFootprint S ia
    · let T := S.erase b
      refine finish heq (hib ▸ List.getElem_mem ib.2)
        ⟨(hS.sublist List.erase_sublist).nodup, fun k ↦ ?_⟩
      by_cases hka : T[k] = a
      · refine ⟨a, (mem_lGrundyFootprint_iff _ T k a).mpr ⟨Or.inl hka.symm, fun j hj hm ↦ ?_⟩⟩
        obtain ⟨k', hk'get, htake⟩ := sublist_lift_take List.erase_sublist k
        have hk'ia :=
          List.nodup_iff_injective_getElem.mp hS.nodup (hk'get.trans (hka.trans hia.symm))
        obtain ⟨j', hj', hj'get⟩ := List.mem_take_iff_getElem.mp
          (hk'ia ▸ htake T[j] (List.mem_take_iff_getElem.mpr ⟨j.1, by simp [hj], rfl⟩))
        have hj'lt : j' < ia.1 := by have : j' < min ia.1 S.length := hj'; omega
        exact ((mem_lGrundyFootprint_iff G S ia a).mp hself).2 ⟨j', lt_trans hj'lt ia.2⟩
          hj'lt (by simpa [mem_neighborSet, hj'get] using hm.1)
      · exact footprint_deleteEdges_singleton_of_ne (hS.sublist List.erase_sublist) k hka
          fun h ↦ ((hS.nodup.mem_erase_iff).mp (h ▸ List.getElem_mem k.2)).1 rfl
    · rw [mem_lGrundyFootprint_iff, not_and] at hself
      have hnot := hself (by simp [mem_closedNeighborSet, hia]); push Not at hnot
      obtain ⟨j₀, hj₀, hhadj⟩ := hnot; rw [mem_neighborSet] at hhadj
      let T := S.erase a; have hTG : G.IsLGrundySeq T := hS.sublist List.erase_sublist
      refine finish heq (hia ▸ List.getElem_mem ia.2) ⟨hTG.nodup, fun k ↦ ?_⟩
      by_cases hkb : T[k] = b
      · obtain ⟨w, hw⟩ := hTG.2 k; rw [mem_lGrundyFootprint_iff] at hw
        have hwa : w ≠ a := fun hwa ↦ by
          obtain ⟨j₁, hj₁, hj₁get⟩ := List.mem_take_iff_getElem.mp (mem_take_erase_of_lt
            hS.nodup a (lt_trans hj₀ hlt) (G.ne_of_adj hhadj) (hkb.trans hib.symm))
          have hj₁lt : j₁ < k.1 := by have : j₁ < min k.1 T.length := hj₁; omega
          refine hw.2 ⟨j₁, lt_trans hj₁lt k.2⟩ hj₁lt ?_
          rw [mem_neighborSet, Fin.getElem_fin, hj₁get, hwa]; exact hhadj
        refine ⟨w, (mem_lGrundyFootprint_iff _ T k w).mpr
          ⟨hw.1.imp id fun hadj ↦ deleteEdges_adj.mpr ⟨hadj, ?_⟩, fun j hj hm ↦ hw.2 j hj hm.1⟩⟩
        rw [hkb, Set.mem_singleton_iff, Sym2.eq_iff]
        rintro (⟨hba, _⟩ | ⟨_, rfl⟩) <;> [exact hab hba.symm; exact hwa rfl]
      · exact footprint_deleteEdges_singleton_of_ne hTG k
          (fun h ↦ ((hS.nodup.mem_erase_iff).mp (h ▸ List.getElem_mem k.2)).1 rfl) hkb
  by_cases hu : u ∈ S <;> by_cases hv : v ∈ S
  · obtain ⟨iu, hiu, rfl_u⟩ := List.getElem_of_mem hu
    obtain ⟨iv, hiv, rfl_v⟩ := List.getElem_of_mem hv
    rcases lt_trichotomy iu iv with hlt | heq | hgt
    · exact case_both u v huv rfl ⟨iu, hiu⟩ ⟨iv, hiv⟩ rfl_u rfl_v hlt
    · exact absurd (rfl_u.symm.trans (by simp [heq, rfl_v])) huv
    · exact case_both v u huv.symm Sym2.eq_swap ⟨iv, hiv⟩ ⟨iu, hiu⟩ rfl_v rfl_u hgt
  · exact case_avoid_one Sym2.eq_swap hv hu
  · exact case_avoid_one rfl hu hv
  · exact (isLGrundySeq_deleteEdges_singleton_of_avoid G hS hu hv
      ).length_le_lGrundyDominationNumber.trans (Nat.le_succ _)

/-- Deleting a single edge can decrease $\gamma_{\mathrm{gr}}^L(G)$ by at most `1`. -/
theorem lGrundyDominationNumber_le_deleteEdges_singleton_add_one {V : Type*} [Finite V]
    (G : SimpleGraph V) (e : Sym2 V) :
    G.lGrundyDominationNumber ≤ (G.deleteEdges {e}).lGrundyDominationNumber + 1 := by
  induction e using Sym2.ind with | _ u v =>
    by_cases huv : u = v
    · subst huv; rw [deleteEdges_singleton_eq_self_of_eq]; exact Nat.le_succ _
    · exact lGrundyDominationNumber_le_deleteEdges_singleton_add_one_aux G huv

private lemma analyze_erase_of_not_isLGrundySeq {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {S' : List V} {u v a b : V} (heq : s(a, b) = s(u, v))
    (hS' : (G.deleteEdges {s(u, v)}).IsLGrundySeq S') {ib : Fin S'.length} (hib : S'[ib] = b)
    (hnot : ¬ G.IsLGrundySeq (S'.erase a)) :
    ∃ ix : Fin S'.length, ib < ix ∧ S'[ix] ≠ a ∧
      (G.deleteEdges {s(u, v)}).lGrundyFootprint S' ix = {a} := by
  let G' := G.deleteEdges {s(u, v)}
  have hTG' : G'.IsLGrundySeq (S'.erase a) := hS'.sublist List.erase_sublist
  rw [isLGrundySeq_iff] at hnot; push Not at hnot; obtain ⟨k, hk⟩ := hnot hTG'.nodup
  obtain ⟨ix, hixget, htake⟩ := sublist_lift_take List.erase_sublist k
  have hixa : S'[ix] ≠ a := fun h ↦
    ((hS'.nodup.mem_erase_iff).mp (h ▸ hixget ▸ List.getElem_mem k.2)).1 rfl
  have hsub : ∀ w ∈ G'.lGrundyFootprint (S'.erase a) k,
      w = a ∧ ∃ j < k.1, ∃ hj : j < (S'.erase a).length, (S'.erase a)[j]'hj = b := by
    intro w hw; have hwG : w ∉ G.lGrundyFootprint (S'.erase a) k := by rw [hk]; simp
    rw [mem_lGrundyFootprint_iff] at hw hwG
    have ⟨j, hj, hmemG⟩ : ∃ j : Fin (S'.erase a).length, j < k ∧ G.Adj (S'.erase a)[j] w := by
      by_contra hno; push Not at hno; exact hwG ⟨hw.1.imp id (·.1), hno⟩
    have hnotG' := hw.2 j hj; rw [mem_neighborSet] at hnotG'
    have hpair : s((S'.erase a)[j], w) = s(a, b) := by
      rw [heq]; by_contra hne; exact hnotG' (deleteEdges_adj.mpr ⟨hmemG, by simpa using hne⟩)
    have hja : (S'.erase a)[j] ≠ a := fun h ↦
      ((hS'.nodup.mem_erase_iff).mp (h ▸ List.getElem_mem j.2)).1 rfl
    exact (Sym2.eq_iff.mp hpair).elim (fun h ↦ absurd h.1 hja) (fun h ↦ ⟨h.2, j.1, hj, j.2, h.1⟩)
  obtain ⟨w₀, hw₀⟩ := hTG'.2 k; obtain ⟨hwa, j₀, hj₀, _, hj₀b⟩ := hsub w₀ hw₀; rw [hwa] at hw₀
  have hib_lt : ib < ix := by
    obtain ⟨m, hm, hmget⟩ := List.mem_take_iff_getElem.mp
      (htake b (List.mem_take_iff_getElem.mpr ⟨j₀, by simp [hj₀], hj₀b⟩))
    have hmlt : m < ix.1 := by have : m < min ix.1 S'.length := hm; omega
    have hm_eq : m = ib.1 := congrArg Fin.val (List.nodup_iff_injective_getElem.mp hS'.nodup
      (a₁ := ⟨m, lt_trans hmlt ix.2⟩) (a₂ := ib) (hmget.trans hib.symm))
    change ib.1 < ix.1; rw [← hm_eq]; exact hmlt
  have ha_mem : a ∈ G'.lGrundyFootprint S' ix := by
    rw [mem_lGrundyFootprint_iff] at hw₀ ⊢
    refine ⟨hixget ▸ hw₀.1, fun m hm hadj ↦ ?_⟩
    by_cases hma : S'[m] = a
    · simp only [mem_neighborSet, hma] at hadj; exact G'.loopless.irrefl a hadj
    · obtain ⟨j', hj', hj'get⟩ := List.mem_take_iff_getElem.mp
        (mem_take_erase_of_lt hS'.nodup a hm hma hixget.symm)
      have hj'lt : j' < k.1 := by have : j' < min k.1 (S'.erase a).length := hj'; omega
      exact hw₀.2 ⟨j', lt_trans hj'lt k.2⟩ hj'lt
        (by rw [mem_neighborSet, Fin.getElem_fin, hj'get]; exact hadj)
  refine ⟨ix, hib_lt, hixa, Set.ext fun w ↦
    ⟨fun hw ↦ ?_, fun hwa ↦ (Set.mem_singleton_iff.mp hwa) ▸ ha_mem⟩⟩
  rw [Set.mem_singleton_iff]; refine (hsub w ?_).1; rw [mem_lGrundyFootprint_iff] at hw ⊢
  refine ⟨hixget.symm ▸ hw.1, fun j hj hadj ↦ ?_⟩
  obtain ⟨m, hm, hmget⟩ := List.mem_take_iff_getElem.mp
    (htake _ (List.mem_take_iff_getElem.mpr ⟨j.1, by simp [hj], rfl⟩))
  have hmlt : m < ix.1 := by have : m < min ix.1 S'.length := hm; omega
  exact hw.2 ⟨m, lt_trans hmlt ix.2⟩ hmlt
    (by rw [mem_neighborSet, Fin.getElem_fin, hmget]; exact hadj)

private lemma length_filter_ne_pair {V : Type*} [DecidableEq V] {L : List V} (hL : L.Nodup)
    {a b : V} (hab : a ≠ b) (ha : a ∈ L) (hb : b ∈ L) :
    (L.filter (fun x ↦ decide (x ≠ a ∧ x ≠ b))).length + 2 = L.length := by
  let p : V → Bool := fun x ↦ decide (x ≠ a ∧ x ≠ b)
  have hsum : (L.filter p).length + (L.filter (fun x ↦ !p x)).length = L.length := by
    clear hL hab ha hb; induction L with
    | nil => simp | cons x xs ih => cases hpx : p x <;> simp [hpx] <;> omega
  have hFset : (L.filter (fun x ↦ !p x)).toFinset = {a, b} := by
    ext x; simp only [List.mem_toFinset, List.mem_filter, Bool.not_eq_eq_eq_not, Bool.not_true,
      p, decide_eq_false_iff_not, not_and, not_not, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun ⟨_, h⟩ ↦ by by_cases hxa : x = a <;> [exact Or.inl hxa; exact Or.inr (h hxa)],
      by rintro (rfl | rfl) <;> [exact ⟨ha, fun h ↦ absurd rfl h⟩; exact ⟨hb, fun _ ↦ rfl⟩]⟩
  have hFlen : (L.filter (fun x ↦ !p x)).length = 2 := by
    rw [← List.toFinset_card_of_nodup (List.filter_sublist.nodup hL), hFset, Finset.card_pair hab]
  dsimp only [p] at hsum hFlen; omega

private lemma insert_after_isLGrundySeq {V : Type*}
    {G : SimpleGraph V} {S' : List V} {u v a b : V} (hab : a ≠ b) (heq : s(a, b) = s(u, v))
    (hS' : (G.deleteEdges {s(u, v)}).IsLGrundySeq S')
    {ia ib ip : Fin S'.length} (hia : S'[ia] = a) (hib : S'[ib] = b)
    (hiap : ia < ip) (hibp : ib ≠ ip)
    (hno_a : ∀ j : Fin S'.length, j ≤ ip → ¬ (G.deleteEdges {s(u, v)}).Adj S'[j] a)
    (hb_foot : b ∈ (G.deleteEdges {s(u, v)}).lGrundyFootprint S' ip) :
    ∃ T : List V, G.IsLGrundySeq T ∧ T.length = S'.length - 1 := by
  classical
  let G' := G.deleteEdges {s(u, v)}; let keep : V → Bool := fun x ↦ decide (x ≠ a ∧ x ≠ b)
  let P' := (S'.take (ip.1 + 1)).filter keep; let Q' := (S'.drop (ip.1 + 1)).filter keep
  let T := P' ++ [a] ++ Q'
  have hP'Q'_eq : P' ++ Q' = S'.filter keep := by rw [← List.filter_append, List.take_append_drop]
  have hlen : T.length = S'.length - 1 := by
    have hflt := length_filter_ne_pair hS'.nodup hab
      (hia ▸ List.getElem_mem ia.2) (hib ▸ List.getElem_mem ib.2)
    change (S'.filter keep).length + 2 = S'.length at hflt
    have : P'.length + Q'.length = (S'.filter keep).length := by
      rw [← List.length_append, hP'Q'_eq]
    have : ia.1 < ip.1 := hiap; have : ip.1 < S'.length := ip.2
    simp only [T, List.length_append, List.length_singleton]; omega
  have h_not_keep : ∀ {c} {L : List V}, (c = a ∨ c = b) → c ∉ L.filter keep := fun hc h ↦ by
    have hk := (List.mem_filter.mp h).2; dsimp only [keep] at hk; rw [decide_eq_true_eq] at hk
    rcases hc with rfl | rfl <;> [exact hk.1 rfl; exact hk.2 rfl]
  have hb_not_T : b ∉ T := fun h ↦ by
    simp only [T, List.append_assoc, List.mem_append, List.mem_singleton] at h
    rcases h with h | hba | h <;> [exact h_not_keep (Or.inr rfl) h; exact hab hba.symm;
      exact h_not_keep (Or.inr rfl) h]
  have hT_nodup : T.Nodup := by
    have hPQ : (P' ++ Q').Nodup := hP'Q'_eq ▸ (List.filter_sublist).nodup hS'.nodup
    dsimp only [T]; rw [List.append_assoc, List.nodup_append]
    refine ⟨(List.nodup_append.mp hPQ).1, List.nodup_cons.mpr ⟨h_not_keep (Or.inl rfl),
      (List.nodup_append.mp hPQ).2.1⟩, fun x hx y hy hxy ↦ ?_⟩
    subst hxy; rcases List.mem_cons.mp hy with rfl | hyQ' <;>
      [exact h_not_keep (Or.inl rfl) hx; exact (List.nodup_append.mp hPQ).2.2 x hx x hyQ' rfl]
  have hP'_G : G.IsLGrundySeq P' := isLGrundySeq_of_deleteEdges_singleton_of_avoid G
    (heq ▸ hS'.sublist (List.filter_sublist.trans (List.take_sublist _ _)))
    (h_not_keep (Or.inl rfl)) (h_not_keep (Or.inr rfl))
  have hT_lt {n : ℕ} (hn : n < P'.length) (hnT : n < T.length) : T[n]'hnT = P'[n]'hn := by
    dsimp only [T]; rw [List.getElem_append_left (by simp; omega), List.getElem_append_left hn]
  refine ⟨T, ⟨hT_nodup, fun m ↦ ?_⟩, hlen⟩
  by_cases hm1 : m.1 < P'.length
  · obtain ⟨w, hw⟩ := hP'_G.2 ⟨m.1, hm1⟩; rw [mem_lGrundyFootprint_iff] at hw
    have hj1 : ∀ {j : Fin T.length}, j < m → j.1 < P'.length := fun hj ↦ lt_trans hj hm1
    exact ⟨w, (mem_lGrundyFootprint_iff G T m w).mpr
      ⟨by simpa [Fin.getElem_fin, hT_lt hm1 m.2] using hw.1, fun j hj hadj ↦ hw.2 ⟨j.1, hj1 hj⟩
        hj (by simpa [Fin.getElem_fin, hT_lt (hj1 hj) j.2] using hadj)⟩⟩
  · by_cases hm2 : m.1 = P'.length
    · refine ⟨a, (mem_lGrundyFootprint_iff G T m a).mpr ⟨by simp [T, hm2], fun j hj hadj ↦ ?_⟩⟩
      have hj1 : j.1 < P'.length := by have : j.1 < m.1 := hj; omega
      have hj_memP' : T[j] ∈ P' :=
        ((Fin.getElem_fin ..).trans (hT_lt hj1 j.2)) ▸ List.getElem_mem hj1
      have hj_ne : T[j] ≠ a ∧ T[j] ≠ b := by
        have hk := (List.mem_filter.mp hj_memP').2; dsimp only [keep] at hk; simpa using hk
      obtain ⟨j', hj', hj'get⟩ := List.mem_take_iff_getElem.mp (List.filter_sublist.mem hj_memP')
      have hj'_le : j' ≤ ip.1 := by have : j' < min (ip.1 + 1) S'.length := hj'; omega
      apply hno_a ⟨j', lt_of_le_of_lt hj'_le ip.2⟩ hj'_le
      rw [mem_neighborSet] at hadj; change G'.Adj S'[j'] a; rw [hj'get]
      refine deleteEdges_adj.mpr ⟨hadj, ?_⟩; rw [← heq, Set.mem_singleton_iff, Sym2.eq_iff]
      rintro (⟨h1, _⟩ | ⟨h1, _⟩) <;> [exact hj_ne.1 (hj'get ▸ h1); exact hj_ne.2 (hj'get ▸ h1)]
    · let r : ℕ := m.1 - (P'.length + 1)
      have hr : r < Q'.length := by
        have hm_lt : m.1 < T.length := m.2; dsimp only [T] at hm_lt; simp at hm_lt; omega
      have hm_get : T[m] = Q'[r]'hr := by
        rw [Fin.getElem_fin]; dsimp only [T]; rw [List.getElem_append_right (by simp; omega)]
        simp only [List.length_append, List.length_singleton]; rfl
      obtain ⟨k, hkget, htakeQ⟩ := sublist_lift_take List.filter_sublist ⟨r, hr⟩
      have hkS' : ip.1 + 1 + k.1 < S'.length := by
        have hkQ : k.1 < (S'.drop (ip.1 + 1)).length := k.2; simp at hkQ; omega
      let iy : Fin S'.length := ⟨ip.1 + 1 + k.1, hkS'⟩
      have hip_lt_iy : ip < iy := by change ip.1 < ip.1 + 1 + k.1; omega
      have hiy_get : S'[iy] = T[m] := by
        have hk' : (S'.drop (ip.1 + 1))[k.1] = Q'[r] := hkget
        rw [hm_get, Fin.getElem_fin]
        exact (List.getElem_drop (i := ip.1 + 1) (j := k.1)).symm.trans hk'
      obtain ⟨w, hw⟩ := hS'.2 iy
      have hw_ne_b : w ≠ b := fun hwb ↦ hibp (List.nodup_iff_injective_getElem.mp hS'.nodup
        (hib.trans (eq_getElem_of_lt_of_mem_lGrundyFootprint hS'.nodup
          hip_lt_iy hb_foot (hwb ▸ hw)).1.symm))
      rw [mem_lGrundyFootprint_iff] at hw
      refine ⟨w, (mem_lGrundyFootprint_iff G T m w).mpr ⟨hiy_get ▸ hw.1.imp id (·.1),
        fun j hj hadj ↦ ?_⟩⟩
      have hx : T[j] ∈ P' ++ [a] ++ Q'.take r := by
        have hTm : T.take m = P' ++ [a] ++ Q'.take r := by
          dsimp only [T]; rw [List.take_append, List.take_of_length_le (by simp; omega)]
          simp [r, List.length_append]
        exact hTm ▸ List.mem_take_iff_getElem.mpr ⟨j.1, by simp [hj], rfl⟩
      simp only [List.mem_append, List.mem_singleton] at hx
      have hj_memS' : T[j] ∈ S'.take iy := by
        rcases hx with (hxP' | hTa) | hxQ'
        · obtain ⟨j', hj', hj'get⟩ := List.mem_take_iff_getElem.mp (List.filter_sublist.mem hxP')
          exact List.mem_take_iff_getElem.mpr ⟨j', by
            have : j' < min (ip.1 + 1) S'.length := hj'
            simp [show j' < iy.1 by omega], hj'get⟩
        · exact List.mem_take_iff_getElem.mpr
            ⟨ia.1, by simp [lt_trans hiap hip_lt_iy], hia.trans hTa.symm⟩
        · obtain ⟨j', hj', hj'get⟩ := List.mem_take_iff_getElem.mp (htakeQ _ hxQ')
          exact List.mem_take_iff_getElem.mpr ⟨ip.1 + 1 + j', by
            have := iy.2; have : j' < min k.1 (S'.drop (ip.1 + 1)).length := hj'
            change ip.1 + 1 + j' < min (ip.1 + 1 + k.1) S'.length; omega,
            (List.getElem_drop (i := ip.1 + 1) (j := j')).symm.trans hj'get⟩
      obtain ⟨j', hj', hj'get⟩ := List.mem_take_iff_getElem.mp hj_memS'
      have hj'lt : j' < iy.1 := by have : j' < min iy.1 S'.length := hj'; omega
      have hnotG' : ¬ G'.Adj T[j] w := fun hadj' ↦ hw.2 ⟨j', lt_trans hj'lt iy.2⟩ hj'lt
        (by rw [mem_neighborSet, Fin.getElem_fin, hj'get]; exact hadj')
      rw [mem_neighborSet] at hadj
      have hpair : s(T[j], w) = s(a, b) := by
        rw [heq]; by_contra hne; exact hnotG' (deleteEdges_adj.mpr ⟨hadj, by simpa using hne⟩)
      rcases Sym2.eq_iff.mp hpair with ⟨_, hwb⟩ | ⟨hjb, _⟩ <;>
        [exact hw_ne_b hwb; exact hb_not_T (hjb ▸ List.getElem_mem j.2)]

private lemma lGrundyDominationNumber_deleteEdges_singleton_le_add_one_aux {V : Type*} [Finite V]
    (G : SimpleGraph V) {u v : V} (huv : u ≠ v) :
    (G.deleteEdges {s(u, v)}).lGrundyDominationNumber ≤ G.lGrundyDominationNumber + 1 := by
  classical
  let G' := G.deleteEdges {s(u, v)}
  obtain ⟨S', hS', hS'len⟩ := G'.exists_isLGrundySeq_length_eq; rw [← hS'len]
  have case_avoid_one : ∀ a b : V, s(a, b) = s(u, v) → a ∉ S' → b ∈ S' →
      S'.length ≤ G.lGrundyDominationNumber + 1 := fun a b heq ha hb ↦ by
    have hlen := (isLGrundySeq_of_deleteEdges_singleton_of_avoid G
      (heq ▸ hS'.sublist List.erase_sublist : (G.deleteEdges {s(a, b)}).IsLGrundySeq (S'.erase b))
      (fun h ↦ ha (List.erase_sublist.mem h))
      (fun h ↦ ((hS'.nodup.mem_erase_iff).mp h).1 rfl)).length_le_lGrundyDominationNumber
    rw [List.length_erase_of_mem hb] at hlen; omega
  have of_erase : ∀ {x : V}, x ∈ S' → G.IsLGrundySeq (S'.erase x) →
      S'.length ≤ G.lGrundyDominationNumber + 1 := fun hx hTx ↦ by
    have hlen := hTx.length_le_lGrundyDominationNumber
    rw [List.length_erase_of_mem hx] at hlen; omega
  by_cases hu : u ∈ S' <;> by_cases hv : v ∈ S'
  · by_cases hTu : G.IsLGrundySeq (S'.erase u); · exact of_erase hu hTu
    by_cases hTv : G.IsLGrundySeq (S'.erase v); · exact of_erase hv hTv
    obtain ⟨iu, hiu, rfl_u⟩ := List.getElem_of_mem hu
    obtain ⟨iv, hiv, rfl_v⟩ := List.getElem_of_mem hv
    obtain ⟨ix, hiv_lt_ix, hix_ne_u, hfoot_x⟩ :=
      analyze_erase_of_not_isLGrundySeq rfl hS' (ib := ⟨iv, hiv⟩) rfl_v hTu
    obtain ⟨iz, hiu_lt_iz, hiz_ne_v, hfoot_z⟩ :=
      analyze_erase_of_not_isLGrundySeq Sym2.eq_swap hS' (ib := ⟨iu, hiu⟩) rfl_u hTv
    have hxz : ix ≠ iz := fun h ↦ huv (Set.singleton_eq_singleton_iff.mp
      (by rw [← hfoot_x, ← hfoot_z, h]))
    have go : ∀ a b : V, a ≠ b → s(a, b) = s(u, v) → ∀ {ia ib ip iq : Fin S'.length},
        S'[ia] = a → S'[ib] = b → ia < ip → S'[ip] ≠ b → ip < iq →
        G'.lGrundyFootprint S' ip = {b} → G'.lGrundyFootprint S' iq = {a} →
        S'.length ≤ G.lGrundyDominationNumber + 1 := fun a b hab heq ia ib ip iq hia hib hiap
          hipb hlt hfp hfq ↦ by
      obtain ⟨T, hTG, hTlen⟩ := insert_after_isLGrundySeq hab heq hS' hia hib hiap
        (fun h ↦ hipb (h ▸ hib)) (fun j hj hadj ↦ ((mem_lGrundyFootprint_iff G' S' iq a).mp
          (hfq ▸ Set.mem_singleton a)).2 j (lt_of_le_of_lt hj hlt) hadj)
        (hfp ▸ Set.mem_singleton b)
      have hlen := hTG.length_le_lGrundyDominationNumber; omega
    rcases lt_or_gt_of_ne hxz with hxz_lt | hzx
    · exact go v u huv.symm Sym2.eq_swap (ia := ⟨iv, hiv⟩) (ib := ⟨iu, hiu⟩)
        rfl_v rfl_u hiv_lt_ix hix_ne_u hxz_lt hfoot_x hfoot_z
    · exact go u v huv rfl (ia := ⟨iu, hiu⟩) (ib := ⟨iv, hiv⟩)
        rfl_u rfl_v hiu_lt_iz hiz_ne_v hzx hfoot_z hfoot_x
  · exact case_avoid_one v u Sym2.eq_swap hv hu
  · exact case_avoid_one u v rfl hu hv
  · exact (isLGrundySeq_of_deleteEdges_singleton_of_avoid G hS' hu hv
      ).length_le_lGrundyDominationNumber.trans (Nat.le_succ _)

/-- Deleting a single edge can increase $\gamma_{\mathrm{gr}}^L(G)$ by at most `1`. -/
theorem lGrundyDominationNumber_deleteEdges_singleton_le_add_one {V : Type*} [Finite V]
    (G : SimpleGraph V) (e : Sym2 V) :
    (G.deleteEdges {e}).lGrundyDominationNumber ≤ G.lGrundyDominationNumber + 1 := by
  induction e using Sym2.ind with | _ u v =>
    by_cases huv : u = v
    · subst huv; rw [deleteEdges_singleton_eq_self_of_eq]; exact Nat.le_succ _
    · exact lGrundyDominationNumber_deleteEdges_singleton_le_add_one_aux G huv

/-- Sharp bounds for single-edge deletion:
$\gamma_{\mathrm{gr}}^L(G) - 1 \le \gamma_{\mathrm{gr}}^L(G - e) \le
\gamma_{\mathrm{gr}}^L(G) + 1$. -/
theorem lGrundyDominationNumber_deleteEdge_sharp {V : Type*} [Finite V]
    (G : SimpleGraph V) (e : Sym2 V) :
    G.lGrundyDominationNumber - 1 ≤ (G.deleteEdges {e}).lGrundyDominationNumber ∧
      (G.deleteEdges {e}).lGrundyDominationNumber ≤ G.lGrundyDominationNumber + 1 :=
  ⟨Nat.sub_le_iff_le_add.mpr (lGrundyDominationNumber_le_deleteEdges_singleton_add_one G e),
    lGrundyDominationNumber_deleteEdges_singleton_le_add_one G e⟩

/-- Single-edge deletion bounds:
$\gamma_{\mathrm{gr}}^L(G) - 1 \le \gamma_{\mathrm{gr}}^L(G - e) \le
\gamma_{\mathrm{gr}}^L(G) + 2$. -/
theorem lGrundyDominationNumber_deleteEdge_bounds {V : Type*} [Finite V]
    (G : SimpleGraph V) (e : Sym2 V) :
    G.lGrundyDominationNumber - 1 ≤ (G.deleteEdges {e}).lGrundyDominationNumber ∧
      (G.deleteEdges {e}).lGrundyDominationNumber ≤ G.lGrundyDominationNumber + 2 :=
  ⟨(lGrundyDominationNumber_deleteEdge_sharp G e).1,
    (lGrundyDominationNumber_deleteEdge_sharp G e).2.trans (Nat.le_succ _)⟩

end EdgeRemoval

/-! ### 2. Adding $k$ Edges Corollary -/
section AddEdges

private lemma lGrundyDominationNumber_add_edges_le {V : Type*} [Finite V] :
    ∀ k : ℕ, ∀ G G' : SimpleGraph V, G ≤ G' → (G'.edgeSet \ G.edgeSet).ncard ≤ k →
      G.lGrundyDominationNumber ≤ G'.lGrundyDominationNumber + k ∧
        G'.lGrundyDominationNumber ≤ G.lGrundyDominationNumber + k
  | 0, G, G', hle, hk => by
    have hemp := (Set.ncard_eq_zero (Set.toFinite _)).mp (Nat.eq_zero_of_le_zero hk)
    have heq : G = G' := le_antisymm hle fun u v huv ↦ by
      by_contra hnot; exact Set.eq_empty_iff_forall_notMem.mp hemp s(u, v) ⟨huv, hnot⟩
    subst heq; simp
  | k + 1, G, G', hle, hk => by
    by_cases hemp : G'.edgeSet \ G.edgeSet = ∅
    · have ih := lGrundyDominationNumber_add_edges_le 0 G G' hle (by simp [hemp]); omega
    · obtain ⟨e, he⟩ := Set.nonempty_iff_ne_empty.mpr hemp
      have hGH : G ≤ G'.deleteEdges {e} := fun u v huv ↦ deleteEdges_adj.mpr
        ⟨hle huv, fun hmem ↦ he.2 ((Set.mem_singleton_iff.mp hmem) ▸ huv)⟩
      have hHedge : (G'.deleteEdges {e}).edgeSet \ G.edgeSet =
          (G'.edgeSet \ G.edgeSet) \ {e} := by
        ext x; simp only [Set.mem_sdiff, edgeSet_deleteEdges, Set.mem_singleton_iff]; tauto
      have ih := lGrundyDominationNumber_add_edges_le k G _ hGH
        (by rw [hHedge, Set.ncard_sdiff_singleton_of_mem he]; omega)
      have h1 := lGrundyDominationNumber_deleteEdge_sharp G' e; omega

/-- Sharp bounds for adding $k$ edges: if `G ≤ G'` and `G'` adds `k` edges to `G`, then
$\gamma_{\mathrm{gr}}^L(G) - k \le \gamma_{\mathrm{gr}}^L(G') \le
\gamma_{\mathrm{gr}}^L(G) + k$. -/
theorem lGrundyDominationNumber_add_edges_sharp {V : Type*} [Finite V] {G G' : SimpleGraph V}
    (hle : G ≤ G') {k : ℕ} (hk : (G'.edgeSet \ G.edgeSet).ncard = k) :
    G.lGrundyDominationNumber - k ≤ G'.lGrundyDominationNumber ∧
      G'.lGrundyDominationNumber ≤ G.lGrundyDominationNumber + k :=
  let h := lGrundyDominationNumber_add_edges_le k G G' hle hk.le
  ⟨Nat.sub_le_iff_le_add.mpr h.1, h.2⟩

/-- Adding $k$ edges bounds: if `G ≤ G'` and `G'` adds `k` edges to `G`, then
$\gamma_{\mathrm{gr}}^L(G) - k \le \gamma_{\mathrm{gr}}^L(G') \le
\gamma_{\mathrm{gr}}^L(G) + 2k$. -/
theorem lGrundyDominationNumber_add_edges_bounds {V : Type*} [Finite V] {G G' : SimpleGraph V}
    (hle : G ≤ G') {k : ℕ} (hk : (G'.edgeSet \ G.edgeSet).ncard = k) :
    G.lGrundyDominationNumber - k ≤ G'.lGrundyDominationNumber ∧
      G'.lGrundyDominationNumber ≤ G.lGrundyDominationNumber + 2 * k :=
  ⟨(lGrundyDominationNumber_add_edges_sharp hle hk).1,
    (lGrundyDominationNumber_add_edges_sharp hle hk).2.trans (by omega)⟩

/-- Adding at most `k` edges given by a `Finset (Sym2 V)` satisfies the bounds
$\gamma_{\mathrm{gr}}^L(G) - k \le \gamma_{\mathrm{gr}}^L(G \sqcup \mathrm{fromEdgeSet}(S)) \le
\gamma_{\mathrm{gr}}^L(G) + 2k$. -/
theorem lGrundyDominationNumber_sup_fromEdgeSet_bounds {V : Type*} [Finite V]
    (G : SimpleGraph V) (S : Finset (Sym2 V)) {k : ℕ} (hk : S.card = k) :
    G.lGrundyDominationNumber - k ≤ (G ⊔ fromEdgeSet (S : Set (Sym2 V))).lGrundyDominationNumber ∧
      (G ⊔ fromEdgeSet (S : Set (Sym2 V))).lGrundyDominationNumber ≤
        G.lGrundyDominationNumber + 2 * k := by
  have hsub : (G ⊔ fromEdgeSet (S : Set (Sym2 V))).edgeSet \ G.edgeSet ⊆ (S : Set (Sym2 V)) := by
    intro e he; rw [Set.mem_sdiff, edgeSet_sup, edgeSet_fromEdgeSet] at he
    exact (he.1.resolve_left he.2).1
  have h := lGrundyDominationNumber_add_edges_le k G _ le_sup_left
    ((Set.ncard_le_ncard hsub (Set.toFinite _)).trans_eq
      (by simpa [Set.ncard_coe_finset] using hk))
  exact ⟨Nat.sub_le_iff_le_add.mpr h.1, h.2.trans (by omega)⟩

end AddEdges

/-! ### 3. Negative Solution to Conclusion Problem 2 -/
section ProblemTwo

/-- No finite graph admits an edge whose deletion increases $\gamma_{\mathrm{gr}}^L(G)$ by `2`. -/
theorem not_exists_edge_lGrundyDominationNumber_deleteEdge_eq_add_two {V : Type*} [Finite V]
    (G : SimpleGraph V) :
    ¬ ∃ e ∈ G.edgeSet,
      (G.deleteEdges {e}).lGrundyDominationNumber = G.lGrundyDominationNumber + 2 := by
  rintro ⟨e, _, he⟩; have := lGrundyDominationNumber_deleteEdges_singleton_le_add_one G e; omega

/-- No finite graph realizes every integer in
$[\gamma_{\mathrm{gr}}^L(G) - 1, \gamma_{\mathrm{gr}}^L(G) + 2]$ as
$\gamma_{\mathrm{gr}}^L(G - e)$ over edges $e \in E(G)$. -/
theorem not_exists_graph_realizing_all_edge_removal_bounds :
    ∀ {V : Type*} [Finite V] (G : SimpleGraph V),
      ¬ ∀ m ∈ Set.Icc (G.lGrundyDominationNumber - 1) (G.lGrundyDominationNumber + 2),
        ∃ e ∈ G.edgeSet, (G.deleteEdges {e}).lGrundyDominationNumber = m := fun G h ↦
  not_exists_edge_lGrundyDominationNumber_deleteEdge_eq_add_two G
    (h (G.lGrundyDominationNumber + 2) ⟨by omega, le_rfl⟩)

end ProblemTwo

/-! ### 4. The $K_4 \Box K_2$ Erratum -/
section K4BoxK2

private lemma isLGrundySeq_of_witness_bool {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (adj : V → V → Bool) (hadj : ∀ x y, adj x y = true ↔ G.Adj x y) (S W : List V)
    (hS : S.Nodup) (hlen : S.length = W.length)
    (hchk : (List.finRange S.length).all (fun i ↦ let w := W[i]'(hlen ▸ i.2)
      (decide (w = S[i]) || adj S[i] w) &&
        (List.finRange i.1).all fun j ↦ !adj S[j.1] w) = true) :
    G.IsLGrundySeq S := ⟨hS, fun i ↦ by
  have hi := List.all_eq_true.mp hchk i (List.mem_finRange i)
  simp only [Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, Bool.not_eq_true'] at hi
  refine ⟨W[i]'(hlen ▸ i.2), (mem_lGrundyFootprint_iff G S i _).mpr ⟨?_, fun j hj hm ↦ ?_⟩⟩
  · exact hi.1.elim (fun h ↦ Or.inl (of_decide_eq_true h)) (fun h ↦ Or.inr ((hadj _ _).mp h))
  · have hnot := hi.2 ⟨j.1, hj⟩ (List.mem_finRange _)
    have htrue := (hadj S[j] _).mpr hm; rw [Fin.getElem_fin] at htrue
    exact Bool.noConfusion (htrue.symm.trans hnot)⟩

/-- The Cartesian product $K_4 \Box K_2$ has L-Grundy domination number `5`. -/
theorem lGrundyDominationNumber_k4_box_k2 :
    ((⊤ : SimpleGraph (Fin 4)) □ (⊤ : SimpleGraph (Fin 2))).lGrundyDominationNumber = 5 := by
  let G : SimpleGraph (Fin 4 × Fin 2) := (⊤ : SimpleGraph (Fin 4)) □ (⊤ : SimpleGraph (Fin 2))
  have hle : G.lGrundyDominationNumber ≤ 5 := by
    rw [lGrundyDominationNumber_le_iff]; intro S hS; by_contra hgt
    have h6 : 6 ≤ S.length := by omega
    let T := S.take 5; have hTlen : T.length = 5 := by simp [T]; omega
    let A : Fin 2 → Finset (Fin 4) := fun c ↦ Finset.univ.filter fun i ↦ (i, c) ∈ T
    have hsub : T.toFinset ⊆ (A 0).image (·, 0) ∪ (A 1).image (·, 1) := by
      rintro ⟨i, c⟩ hp; rw [List.mem_toFinset] at hp
      rcases (by omega : c = 0 ∨ c = 1) with rfl | rfl <;>
        [exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, by simp [A, hp], rfl⟩);
         exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, by simp [A, hp], rfl⟩)]
    have hsum : 5 ≤ (A 0).card + (A 1).card := by
      have hcard := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have hi0 := Finset.card_image_le (f := fun i : Fin 4 ↦ (i, (0 : Fin 2))) (s := A 0)
      have hi1 := Finset.card_image_le (f := fun i : Fin 4 ↦ (i, (1 : Fin 2))) (s := A 1)
      rw [List.toFinset_card_of_nodup (hS.nodup.sublist (List.take_sublist _ _)), hTlen] at hcard
      omega
    have hAle : ∀ c : Fin 2, (A c).card ≤ 4 :=
      fun _ ↦ (Finset.card_le_univ _).trans_eq (Fintype.card_fin 4)
    have hcov : ∀ c, (2 ≤ (A c).card ∨ (A (1 - c)).card = 4) →
        ∀ i : Fin 4, ∃ j : Fin S.length, j.1 < 5 ∧ G.Adj S[j] (i, c) := by
      rintro c (hc | hc) i
      · obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < (A c).card)
        have ⟨i', hi', hne⟩ : ∃ i' ∈ A c, i' ≠ i :=
          if hxi : x = i then ⟨y, hy, hxi ▸ hxy.symm⟩ else ⟨x, hx, hxi⟩
        obtain ⟨j, hj, hjget⟩ := List.mem_take_iff_getElem.mp (Finset.mem_filter.mp hi').2
        have hj5 : j < 5 := by have : j < min 5 S.length := hj; omega
        exact ⟨⟨j, by omega⟩, hj5, by rw [Fin.getElem_fin, hjget]; simp [G, boxProd_adj, hne]⟩
      · have hiA := (Finset.eq_univ_of_card (A (1 - c)) (by rw [Fintype.card_fin]; exact hc)) ▸
          Finset.mem_univ i
        obtain ⟨j, hj, hjget⟩ := List.mem_take_iff_getElem.mp (Finset.mem_filter.mp hiA).2
        have hj5 : j < 5 := by have : j < min 5 S.length := hj; omega
        have hne : 1 - c ≠ c := by fin_cases c <;> decide
        exact ⟨⟨j, by omega⟩, hj5, by rw [Fin.getElem_fin, hjget]; simp [G, boxProd_adj, hne]⟩
    obtain ⟨⟨i, c⟩, hw⟩ := hS.2 ⟨5, h6⟩; rw [mem_lGrundyFootprint_iff] at hw
    obtain ⟨j, hj5, hadj⟩ := hcov c (by
      have := hAle 0; have := hAle 1; rcases (by omega : c = 0 ∨ c = 1) with rfl | rfl
      · change 2 ≤ (A 0).card ∨ (A 1).card = 4; omega
      · change 2 ≤ (A 1).card ∨ (A 0).card = 4; omega) i
    exact hw.2 j (Fin.mk_lt_mk.mpr hj5) hadj
  let adj : Fin 4 × Fin 2 → Fin 4 × Fin 2 → Bool := fun a b ↦
    (a.1 == b.1 && a.2 != b.2) || (a.2 == b.2 && a.1 != b.1)
  have hadj : ∀ x y, adj x y = true ↔ G.Adj x y := fun x y ↦ by
    simp only [adj, G, boxProd_adj, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne]
    tauto
  have hS := isLGrundySeq_of_witness_bool G adj hadj [(0, 0), (1, 0), (2, 0), (3, 1), (3, 0)]
    [(0, 0), (1, 1), (2, 1), (3, 1), (3, 1)] (by decide) rfl (by decide)
  exact le_antisymm hle (by simpa using hS.length_le_lGrundyDominationNumber)

/-- The L-Grundy domination number of $K_4 \Box K_2$ is not `4`. -/
theorem lGrundyDominationNumber_k4_box_k2_ne_four :
    ((⊤ : SimpleGraph (Fin 4)) □ (⊤ : SimpleGraph (Fin 2))).lGrundyDominationNumber ≠ 4 := by
  rw [lGrundyDominationNumber_k4_box_k2]; omega

/-- Deleting one edge between the two $K_4$ layers of $K_4 \Box K_2$ increases the L-Grundy
domination number from `5` to `6`. -/
theorem lGrundyDominationNumber_k4_box_k2_deleteEdge :
    (((⊤ : SimpleGraph (Fin 4)) □ (⊤ : SimpleGraph (Fin 2))).deleteEdges
      {s((0, 0), (0, 1))}).lGrundyDominationNumber = 6 := by
  let G' : SimpleGraph (Fin 4 × Fin 2) :=
    ((⊤ : SimpleGraph (Fin 4)) □ (⊤ : SimpleGraph (Fin 2))).deleteEdges {s((0, 0), (0, 1))}
  have hle : G'.lGrundyDominationNumber ≤ 6 :=
    (lGrundyDominationNumber_deleteEdges_singleton_le_add_one
      ((⊤ : SimpleGraph (Fin 4)) □ (⊤ : SimpleGraph (Fin 2))) s((0, 0), (0, 1))).trans_eq
      (by rw [lGrundyDominationNumber_k4_box_k2])
  let adj : Fin 4 × Fin 2 → Fin 4 × Fin 2 → Bool := fun a b ↦
    ((a.1 == b.1 && a.2 != b.2) || (a.2 == b.2 && a.1 != b.1)) &&
      !((a == (0, 0) && b == (0, 1)) || (a == (0, 1) && b == (0, 0)))
  have hadj : ∀ x y, adj x y = true ↔ G'.Adj x y := fun x y ↦ by
    simp only [adj, G', deleteEdges_adj, boxProd_adj, Set.mem_singleton_iff, Sym2.eq_iff,
      Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff,
      Bool.and_eq_false_iff, beq_iff_eq, bne_iff_ne, beq_eq_false_iff_ne, not_or, not_and]; tauto
  have hS := isLGrundySeq_of_witness_bool G' adj hadj
    [(0, 0), (1, 0), (2, 0), (3, 0), (0, 1), (1, 1)]
    [(0, 0), (1, 1), (2, 1), (3, 1), (0, 1), (0, 1)] (by decide) rfl (by decide)
  exact le_antisymm hle (by simpa using hS.length_le_lGrundyDominationNumber)

end K4BoxK2

/-! ### 5. Tightness Examples (`+1`, `0`, `-1`) -/
section TightnessExamples

/-- Deleting an edge from the complete graph $K_n$ ($n \ge 3$) increases its L-Grundy domination
number from `2` to `3`. -/
theorem lGrundyDominationNumber_top_deleteEdge {n : ℕ} (hn : 3 ≤ n) :
    ((⊤ : SimpleGraph (Fin n)).deleteEdges
      {s(⟨0, by omega⟩, ⟨1, by omega⟩)}).lGrundyDominationNumber = 3 := by
  let u₀ : Fin n := ⟨0, by omega⟩; let u₁ : Fin n := ⟨1, by omega⟩
  let u₂ : Fin n := ⟨2, by omega⟩; let G' := (⊤ : SimpleGraph (Fin n)).deleteEdges {s(u₀, u₁)}
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by omega)
  have hle : G'.lGrundyDominationNumber ≤ 3 :=
    (lGrundyDominationNumber_deleteEdges_singleton_le_add_one (⊤ : SimpleGraph (Fin n))
      s(u₀, u₁)).trans_eq (by rw [lGrundyDominationNumber_top])
  have hne : u₀ ≠ u₁ ∧ u₀ ≠ u₂ ∧ u₁ ≠ u₂ := by simp [Fin.ext_iff, u₀, u₁, u₂]
  let S : List (Fin n) := [u₀, u₁, u₂]
  have hS : G'.IsLGrundySeq S := ⟨by simp [S, hne.1, hne.2.1, hne.2.2], fun i ↦ by
    rcases i with ⟨_ | _ | _ | k, hi⟩
    · exact ⟨u₀, (mem_lGrundyFootprint_iff G' S 0 u₀).mpr ⟨Or.inl rfl, fun j hj ↦ by cases hj⟩⟩
    · refine ⟨u₁, (mem_lGrundyFootprint_iff G' S 1 u₁).mpr ⟨Or.inl rfl, fun j hj hm ↦ ?_⟩⟩
      rcases j with ⟨_ | k', hj'⟩ <;>
        [simp [G', S, mem_neighborSet, deleteEdges_adj] at hm; simp [S] at hj]
    · refine ⟨u₀, (mem_lGrundyFootprint_iff G' S 2 u₀).mpr ⟨Or.inr ?_, fun j hj hm ↦ ?_⟩⟩
      · exact deleteEdges_adj.mpr ⟨hne.2.1.symm, by simp [S, hne.2.1.symm, hne.2.2.symm]⟩
      · rcases j with ⟨_ | _ | k', hj'⟩ <;> [simp [G', S, mem_neighborSet] at hm;
          simp [G', S, mem_neighborSet, deleteEdges_adj] at hm;
          (have hk : k' + 2 < 2 := hj; omega)]
    · simp [S] at hi; omega⟩
  exact le_antisymm hle (by simpa [S] using hS.length_le_lGrundyDominationNumber)

private lemma mem_edges_of_walk_inr {V : Type*} {G : SimpleGraph V} {r : V}
    {w z : V ⊕ Unit} (p : (attachSingleLeaf G r).Walk w z)
    (hne : w ≠ z) (hz : z = .inr ()) : s(.inl r, .inr ()) ∈ p.edges := by
  induction p with
  | nil => exact absurd rfl hne
  | @cons w y z hadj q ih =>
    subst hz; rcases y with a | ⟨⟩
    · exact List.mem_cons_of_mem _ (ih (by simp) rfl)
    · rw [Walk.edges_cons, List.mem_cons]; left; rcases w with a | ⟨⟩
      · rw [attachSingleLeaf_adj_inl_inr] at hadj; subst hadj; rfl
      · simp at hadj

private lemma exists_walk_attachSingleLeaf {V : Type*} {G : SimpleGraph V} {r : V} :
    ∀ {u w : V} (p : (attachSingleLeaf G r).Walk (.inl u) (.inl w)), (.inr () ∉ p.support) →
      ∃ q : G.Walk u w, q.support.map .inl = p.support ∧ q.edges.map (Sym2.map .inl) = p.edges
  | _, _, .nil, _ => ⟨.nil, rfl, rfl⟩
  | _, _, .cons (v := .inl _) hadj q, hnot =>
    let ⟨q', hsup, hedg⟩ :=
      exists_walk_attachSingleLeaf q fun hy ↦ hnot (List.mem_cons_of_mem _ hy)
    ⟨.cons (by simpa using hadj) q', by simp [hsup], by simp [hedg]⟩
  | _, _, .cons (v := .inr u) _ q, hnot =>
    absurd (List.mem_cons_of_mem _ (Subsingleton.elim u () ▸ q.start_mem_support)) hnot

private lemma isAcyclic_attachSingleLeaf {V : Type*} {G : SimpleGraph V} (hG : G.IsAcyclic)
    (r : V) : (attachSingleLeaf G r).IsAcyclic := by
  classical
  intro v c hc
  by_cases hmem : .inr () ∈ c.support
  · have hc' := hc.rotate hmem
    match hrot : c.rotate (.inr ()) hmem with
    | .nil => exact hc'.ne_nil hrot
    | .cons (v := .inl a) hadj q =>
      rw [attachSingleLeaf_adj_inr_inl] at hadj; subst hadj
      have hnod := hc'.isCircuit.isTrail.edges_nodup
      rw [hrot, Walk.edges_cons, List.nodup_cons] at hnod
      exact hnod.1 (Sym2.eq_swap ▸ mem_edges_of_walk_inr q (by simp) rfl)
    | .cons (v := .inr _) hadj _ => simp at hadj
  · rcases v with v₀ | ⟨⟩
    · obtain ⟨q, hsup, hedg⟩ := exists_walk_attachSingleLeaf c hmem
      have hq_ne : q ≠ .nil := fun hq ↦ by
        cases c with | nil => exact hc.ne_nil rfl | cons _ _ => simp [hq] at hedg
      exact hG q ⟨⟨⟨List.Nodup.of_map _ (hedg.symm ▸ hc.isCircuit.isTrail.edges_nodup)⟩, hq_ne⟩,
        List.Nodup.of_map Sum.inl (by rw [List.map_tail, hsup]; exact hc.support_nodup)⟩
    · exact hmem c.start_mem_support

private def cycleWithLeafDeleteEdgeIso {m : ℕ} :
    ((cycleWithLeaf (m + 3)).deleteEdges {s(.inl 0, .inl 1)}) ≃g
      attachSingleLeaf (pathGraph (m + 3)) 0 where
  toEquiv :=
    ({ toFun := fun x ↦ x - 1, invFun := fun x ↦ x + 1,
       left_inv := fun x ↦ sub_add_cancel x 1,
       right_inv := fun x ↦ add_sub_cancel_right x 1 } : Equiv.Perm (Fin (m + 3))).sumCongr
      (Equiv.refl Unit)
  map_rel_iff' {x y} := by
    suffices h : ∀ a b : Fin (m + 3), (pathGraph (m + 3)).Adj a b ↔
        ((cycleGraph (m + 3)).deleteEdges {s(0, 1)}).Adj (a + 1) (b + 1) by
      rcases x with a | ⟨⟩ <;> rcases y with b | ⟨⟩
      · simpa [Equiv.sumCongr_apply, Sum.map_inl, Equiv.coe_fn_mk, attachSingleLeaf_adj_inl_inl,
          deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff, sub_add_cancel] using
          h (a - 1) (b - 1)
      · simp [sub_eq_zero]
      · simp [sub_eq_zero]
      · simp
    intro a b
    have h1 : (1 : Fin (m + 3)).1 = 1 := by rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)
    have hadd : ∀ z : Fin (m + 3), (z + 1).1 = if z.1 = m + 2 then 0 else z.1 + 1 := fun z ↦ by
      rw [Fin.val_add, h1]; have := z.isLt; split_ifs with hz <;>
        [exact hz ▸ Nat.mod_self _; exact Nat.mod_eq_of_lt (by omega)]
    have hadd_zero : ∀ z : Fin (m + 3), z + 1 = 0 ↔ z.1 = m + 2 := fun z ↦
      ⟨fun h ↦ by
        have h' := congrArg Fin.val h; rw [hadd z, Fin.val_zero] at h'
        split_ifs at h' with hz; exact hz,
       fun h ↦ Fin.ext (by rw [hadd z, ite_eq_left_iff.mpr (fun hn ↦ absurd h hn)]; rfl)⟩
    have hadd_one : ∀ z : Fin (m + 3), z + 1 = 1 ↔ z.1 = 0 := fun z ↦
      ⟨fun h ↦ by
        have h' := congrArg Fin.val h; rw [hadd z, h1] at h'
        split_ifs at h'; omega,
       fun h ↦ Fin.ext (by rw [hadd z, ite_eq_right_iff.mpr (fun he ↦ by omega), h, h1])⟩
    have hsub_one : ∀ u v : Fin (m + 3), u - v = 1 ↔ u.1 = v.1 + 1 ∨ (u.1 = 0 ∧ v.1 = m + 2) :=
      fun u v ↦ by
        rw [sub_eq_iff_eq_add, add_comm 1 v, Fin.ext_iff, hadd v]; have := u.isLt; have := v.isLt
        split_ifs <;> omega
    simp only [pathGraph_adj, deleteEdges_adj, cycleGraph_adj, add_sub_add_right_eq_sub,
      Set.mem_singleton_iff, Sym2.eq_iff, hsub_one, hadd_zero, hadd_one]
    have := a.isLt; have := b.isLt; omega

/-- Deleting an edge of the cycle in `cycleWithLeaf k` (`3 ≤ k`) leaves the L-Grundy domination
number equal to `k + 1`. -/
theorem lGrundyDominationNumber_cycleWithLeaf_deleteEdge {k : ℕ} [NeZero k] (hk : 3 ≤ k) :
    ((cycleWithLeaf k).deleteEdges {s(.inl 0, .inl 1)}).lGrundyDominationNumber = k + 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [cycleWithLeafDeleteEdgeIso.lGrundyDominationNumber_eq, (isAcyclic_attachSingleLeaf
    (isAcyclic_pathGraph (m + 3)) 0).lGrundyDominationNumber_eq_natCard]
  simp

/-- Two disjoint copies of `cycleGraph n` joined by a single bridge edge between `.inl ⟨0, _⟩`
and `.inr ⟨0, _⟩` (more precisely, `.inl a` and `.inr b` are adjacent iff `a.1 = 0 ∧ b.1 = 0`). -/
@[expose] def joinedCyclesGraph (n : ℕ) : SimpleGraph (Fin n ⊕ Fin n) where
  Adj x y := match x, y with
    | .inl a, .inl b => (cycleGraph n).Adj a b
    | .inl a, .inr b => a.1 = 0 ∧ b.1 = 0
    | .inr a, .inl b => a.1 = 0 ∧ b.1 = 0
    | .inr a, .inr b => (cycleGraph n).Adj a b
  symm := ⟨by rintro (a | a) (b | b) h <;> exact h.symm⟩
  loopless := ⟨by rintro (a | a) h <;> exact (cycleGraph n).loopless.irrefl a h⟩

lemma joinedCyclesGraph_def (n : ℕ) (x y : Fin n ⊕ Fin n) :
    (joinedCyclesGraph n).Adj x y = match x, y with
      | .inl a, .inl b => (cycleGraph n).Adj a b
      | .inl a, .inr b => a.1 = 0 ∧ b.1 = 0
      | .inr a, .inl b => a.1 = 0 ∧ b.1 = 0
      | .inr a, .inr b => (cycleGraph n).Adj a b := rfl

@[simp, grind =] lemma joinedCyclesGraph_adj_inl_inl (n : ℕ) (a b : Fin n) :
    (joinedCyclesGraph n).Adj (.inl a) (.inl b) ↔ (cycleGraph n).Adj a b := Iff.rfl
@[simp, grind =] lemma joinedCyclesGraph_adj_inl_inr (n : ℕ) (a b : Fin n) :
    (joinedCyclesGraph n).Adj (.inl a) (.inr b) ↔ a.1 = 0 ∧ b.1 = 0 := Iff.rfl
@[simp, grind =] lemma joinedCyclesGraph_adj_inr_inl (n : ℕ) (a b : Fin n) :
    (joinedCyclesGraph n).Adj (.inr a) (.inl b) ↔ a.1 = 0 ∧ b.1 = 0 := Iff.rfl
@[simp, grind =] lemma joinedCyclesGraph_adj_inr_inr (n : ℕ) (a b : Fin n) :
    (joinedCyclesGraph n).Adj (.inr a) (.inr b) ↔ (cycleGraph n).Adj a b := Iff.rfl

instance instDecidableRelJoinedCyclesGraphAdj (n : ℕ) :
    DecidableRel (joinedCyclesGraph n).Adj
  | .inl a, .inl b => inferInstanceAs (Decidable ((cycleGraph n).Adj a b))
  | .inl a, .inr b => inferInstanceAs (Decidable (a.1 = 0 ∧ b.1 = 0))
  | .inr a, .inl b => inferInstanceAs (Decidable (a.1 = 0 ∧ b.1 = 0))
  | .inr a, .inr b => inferInstanceAs (Decidable ((cycleGraph n).Adj a b))

/-- Deleting the bridge edge from `joinedCyclesGraph n` (`3 ≤ n`) reduces the L-Grundy
domination number to `2 * n - 2`. -/
theorem lGrundyDominationNumber_joinedCyclesGraph_deleteEdge {n : ℕ} (hn : 3 ≤ n) :
    ((joinedCyclesGraph n).deleteEdges
      {s(.inl ⟨0, by omega⟩, .inr ⟨0, by omega⟩)}).lGrundyDominationNumber = 2 * n - 2 := by
  let v₀ : Fin n := ⟨0, by omega⟩
  have heq : (joinedCyclesGraph n).deleteEdges {s(.inl v₀, .inr v₀)} =
      (cycleGraph n) ⊕g (cycleGraph n) := by
    ext x y
    rcases x with a | a <;> rcases y with b | b <;> simp [deleteEdges_adj, Fin.ext_iff, v₀]
  rw [heq, lGrundyDominationNumber_sum, lGrundyDominationNumber_cycleGraph hn]; omega

/-- Two cycles $C_n$ (`3 ≤ n`) joined by a single bridge edge have L-Grundy domination number
`2 * n - 1`. -/
theorem lGrundyDominationNumber_joinedCyclesGraph {n : ℕ} (hn : 3 ≤ n) :
    (joinedCyclesGraph n).lGrundyDominationNumber = 2 * n - 1 := by
  let v₀ : Fin n := ⟨0, by omega⟩
  have hle : (joinedCyclesGraph n).lGrundyDominationNumber ≤ 2 * n - 1 := by
    have := lGrundyDominationNumber_le_deleteEdges_singleton_add_one
      (joinedCyclesGraph n) s(.inl v₀, .inr v₀)
    rw [lGrundyDominationNumber_joinedCyclesGraph_deleteEdge hn] at this; omega
  obtain ⟨S, hS, hSlen, hv₀S, hFoot⟩ := exists_isLGrundySeq_cycleGraph_avoid hn v₀
  let T : List (Fin n ⊕ Fin n) := S.map .inl ++ [.inl v₀] ++ S.map .inr
  have hTlen : T.length = 2 * n - 1 := by simp [T, hSlen]; omega
  have hTnodup : T.Nodup := by
    dsimp only [T]; rw [List.append_assoc, List.nodup_append]
    refine ⟨hS.nodup.map Sum.inl_injective, List.nodup_cons.mpr ⟨by simp,
      hS.nodup.map Sum.inr_injective⟩, fun x hx y hy hxy ↦ ?_⟩
    subst hxy; simp only [List.mem_append, List.mem_map, List.mem_singleton] at hx hy
    obtain ⟨a, ha, rfl⟩ := hx; rcases hy with heq | ⟨b, _, hba⟩ <;>
      [exact hv₀S ((Sum.inl.inj heq).symm ▸ ha); exact Sum.inr_ne_inl hba]
  have hT_inl {k : ℕ} (hk : k < S.length) (hkT : k < T.length) : T[k]'hkT = .inl (S[k]'hk) := by
    dsimp only [T]
    rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp [hk])]; simp
  have hT_mid {k : ℕ} (hk : k = S.length) (hkT : k < T.length) : T[k]'hkT = .inl v₀ := by
    dsimp only [T]
    rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp [hk])]
    simp [hk]
  have hT_gt {k : ℕ} (hk : ¬ k ≤ S.length) (hkT : k < T.length) :
      T[k]'hkT = .inr (S[k - (S.length + 1)]'(by dsimp only [T] at hkT; simp at hkT; omega)) := by
    dsimp only [T]; rw [List.getElem_append_right (by simp; omega)]; simp
  have hT : (joinedCyclesGraph n).IsLGrundySeq T := ⟨hTnodup, fun m ↦ by
    by_cases hm1 : m.1 < S.length
    · obtain ⟨w, hw⟩ := hS.2 ⟨m.1, hm1⟩
      rw [mem_lGrundyFootprint_iff, mem_closedNeighborSet] at hw
      refine ⟨.inl w, (mem_lGrundyFootprint_iff _ T m (.inl w)).mpr ⟨?_, fun j hj hadj ↦ ?_⟩⟩
      · rw [mem_closedNeighborSet, Fin.getElem_fin, hT_inl hm1 m.2]
        exact hw.1.imp (fun h ↦ by simp [h]) fun h ↦ by simpa using h
      · have hj1 : j.1 < S.length := lt_trans hj hm1
        exact hw.2 ⟨j.1, hj1⟩ hj (by simpa [hT_inl hj1 j.2] using hadj)
    · by_cases hm2 : m.1 = S.length
      · refine ⟨.inr v₀, (mem_lGrundyFootprint_iff _ T m (.inr v₀)).mpr
          ⟨Or.inr (by rw [Fin.getElem_fin, hT_mid hm2 m.2]; simp [v₀]), fun j hj hadj ↦ ?_⟩⟩
        have hj1 : j.1 < S.length := lt_of_lt_of_eq hj hm2
        rw [mem_neighborSet, Fin.getElem_fin, hT_inl hj1 j.2,
          joinedCyclesGraph_adj_inl_inr] at hadj
        exact hv₀S ((Fin.ext hadj.1 : S[j.1] = v₀) ▸ List.getElem_mem hj1)
      · let r : ℕ := m.1 - (S.length + 1)
        have hr : r < S.length := by have hmT := m.2; dsimp only [T] at hmT; simp at hmT; omega
        obtain ⟨w, hw, hwr⟩ := hFoot ⟨r, hr⟩; have hwne : w ≠ v₀ := by simpa using hwr
        rw [mem_lGrundyFootprint_iff, mem_closedNeighborSet] at hw
        refine ⟨.inr w, (mem_lGrundyFootprint_iff _ T m (.inr w)).mpr ⟨?_, fun j hj hadj ↦ ?_⟩⟩
        · rw [mem_closedNeighborSet, Fin.getElem_fin, hT_gt (by omega) m.2]
          exact hw.1.imp (fun h ↦ by dsimp only [r] at h; simp [h])
            fun h ↦ by dsimp only [r] at h; simpa using h
        · by_cases hjle : j.1 ≤ S.length
          · rcases lt_or_eq_of_le hjle with hj1 | hj2 <;>
              [rw [mem_neighborSet, Fin.getElem_fin, hT_inl hj1 j.2] at hadj;
               rw [mem_neighborSet, Fin.getElem_fin, hT_mid hj2 j.2] at hadj] <;>
              exact hwne (Fin.ext hadj.2)
          · have hrj : j.1 - (S.length + 1) < r := by have : j.1 < m.1 := hj; omega
            exact hw.2 ⟨j.1 - (S.length + 1), lt_trans hrj hr⟩ hrj
              (by simpa [hT_gt hjle j.2] using hadj)⟩
  exact le_antisymm hle (by simpa [hTlen] using hT.length_le_lGrundyDominationNumber)

end TightnessExamples

end Papers.arxiv_2108_12264
