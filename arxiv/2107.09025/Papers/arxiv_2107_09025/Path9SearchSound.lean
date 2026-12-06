module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rupert Li, "The spum and sum-diameter of
   graphs: Labelings of sum graphs", arXiv:2107.09025, https://arxiv.org/abs/2107.09025, DOI:
   https://doi.org/10.1016/j.disc.2022.112806. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Papers.arxiv_2107_09025.Defs
public import Papers.arxiv_2107_09025.PathsSearch
public import Papers.arxiv_2107_09025.Path9SearchEngine

import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Data.Finset.Sort

/-!
# Soundness of the $\mathrm{spum}(P_9)$ Backtracking Search Engine

Soundness proof for `searchLoop9`, `isConnected9`, `updDegs`, and `deadOrTooManyLeaves`
for `SimpleGraph.pathGraph 9` (used by `Path9Search.lean` for Example 7.5 in Section 7 of
Rupert Li, *"The spum and sum-diameter of graphs: labelings of sum graphs"*
(`arXiv:2107.09025`)).
-/

@[expose] public section

open Finset

namespace Papers.arxiv_2107_09025

/-! ### 1. Soundness Helpers for `updDegs`, `deadOrTooManyLeaves`, and `isConnected9` -/

lemma adjTo_def9 (b : ℕ) (xs : List ℕ) (u w : ℕ) :
    adjTo b xs u w = (decide (w ≠ u) && (decide (u + w = b) || hasMem xs (u + w))) := rfl

lemma degIn_def9 (b : ℕ) (xs : List ℕ) (u : ℕ) :
    degIn b xs u = (xs.filter (adjTo b xs u)).length := rfl

lemma degList_def9 (b : ℕ) (pref : List ℕ) :
    degList b pref = pref.map (degIn b pref) := rfl

private lemma updDegs_nil9 (b nextV : ℕ) (pref : List ℕ) (nd : ℕ) :
    updDegs b nextV pref [] [] nd = if nd ≤ 2 then some [nd] else none := rfl

private lemma updDegs_cons9 (b nextV : ℕ) (pref : List ℕ) (u : ℕ) (us : List ℕ)
    (d : ℕ) (ds : List ℕ) (nd : ℕ) :
    updDegs b nextV pref (u :: us) (d :: ds) nd =
      let e1 := decide (u + nextV = b)
      let e2 := decide (u < nextV ∧ u + u ≠ nextV) && hasMem pref (nextV - u)
      let d' := d + (if e1 then 1 else 0) + (if e2 then 1 else 0)
      let nd' := nd + (if e1 then 1 else 0)
      if 2 < d' ∨ 2 < nd' then none
      else (updDegs b nextV pref us ds nd').map (d' :: ·) := rfl

lemma adjTo_eq_true9 {b : ℕ} {xs : List ℕ} {u w : ℕ} :
    adjTo b xs u w = true ↔ w ≠ u ∧ (u + w = b ∨ u + w ∈ xs) := by
  simp [adjTo_def9, hasMem_iff_mem]

private lemma degIn_mono9 {b : ℕ} {xs ys : List ℕ} (hsub : ∀ z ∈ xs, z ∈ ys)
    (hnd : xs.Nodup) (u : ℕ) : degIn b xs u ≤ degIn b ys u := by
  rw [degIn_def9, degIn_def9]
  have hsubF : ∀ w ∈ xs.filter (adjTo b xs u), w ∈ ys.filter (adjTo b ys u) := fun w hw ↦ by
    rw [List.mem_filter, adjTo_eq_true9] at hw ⊢
    exact ⟨hsub w hw.1, hw.2.1, hw.2.2.imp id (hsub _)⟩
  exact List.Subperm.length_le (List.subperm_of_subset (hnd.filter _) hsubF)

private lemma degIn_append_singleton_eq9 {b nextV u : ℕ} {pref : List ℕ}
    (hnd : pref.Nodup) (hbd_p : ∀ z ∈ pref, 0 < z ∧ z < nextV) (hnot_b : nextV ≠ b)
    (hu : u ∈ pref) :
    degIn b (pref ++ [nextV]) u = degIn b pref u +
      (if decide (u + nextV = b) = true then 1 else 0) +
      (if (decide (u < nextV ∧ u + u ≠ nextV) && hasMem pref (nextV - u)) = true
        then 1 else 0) := by
  rw [degIn_def9, degIn_def9, List.filter_append, List.length_append]
  have hu_pos : 0 < u := (hbd_p u hu).1
  have hu_lt : u < nextV := (hbd_p u hu).2
  have hnot_mem : nextV ∉ pref := fun h ↦ Nat.lt_irrefl _ (hbd_p nextV h).2
  have hiff1 : adjTo b (pref ++ [nextV]) u nextV = decide (u + nextV = b) := by
    rw [Bool.eq_iff_iff, adjTo_eq_true9, decide_eq_true_eq, List.mem_append]
    refine ⟨fun ⟨_, h⟩ ↦ h.elim id fun h2 ↦ ?_, fun h ↦ ⟨by omega, Or.inl h⟩⟩
    rcases h2 with hmem | heq
    · have := (hbd_p (u + nextV) hmem).2; omega
    · rw [List.mem_singleton] at heq; omega
  have hlen2 : ([nextV].filter (adjTo b (pref ++ [nextV]) u)).length =
      if decide (u + nextV = b) = true then 1 else 0 := by
    rw [List.filter_cons, List.filter_nil, hiff1]; split_ifs <;> simp
  rw [hlen2]
  by_cases hc2 : (decide (u < nextV ∧ u + u ≠ nextV) && hasMem pref (nextV - u)) = true
  · simp only [hc2, ↓reduceIte]
    simp only [Bool.and_eq_true, decide_eq_true_eq, hasMem_iff_mem] at hc2
    have hperm : (pref.filter (adjTo b (pref ++ [nextV]) u)).Perm
        ((nextV - u) :: pref.filter (adjTo b pref u)) := by
      refine List.perm_ext_iff_of_nodup (hnd.filter _) (List.nodup_cons.mpr ⟨?_, hnd.filter _⟩)
        |>.mpr fun w ↦ ?_
      · simp only [List.mem_filter, adjTo_eq_true9]
        rintro ⟨_, _, hsum⟩
        have heq : u + (nextV - u) = nextV := by omega
        rcases hsum with h1 | h2
        · omega
        · rw [heq] at h2; exact hnot_mem h2
      · simp only [List.mem_filter, List.mem_cons, List.not_mem_nil, or_false,
          adjTo_eq_true9, List.mem_append]
        constructor
        · rintro ⟨hw_p, hwu, hsum⟩
          by_cases hweq : w = nextV - u
          · exact Or.inl hweq
          · exact Or.inr ⟨hw_p, hwu, hsum.imp id fun h2 ↦ h2.resolve_right (by omega)⟩
        · rintro (rfl | ⟨hw_p, hwu, hsum⟩)
          · refine ⟨hc2.2, ?_, Or.inr (Or.inr (by omega))⟩
            by_contra heq; omega
          · exact ⟨hw_p, hwu, hsum.imp id Or.inl⟩
    rw [hperm.length_eq, List.length_cons]; omega
  · simp only [hc2, Bool.false_eq_true, ↓reduceIte, add_zero]
    have hfilt_eq : pref.filter (adjTo b (pref ++ [nextV]) u) = pref.filter (adjTo b pref u) :=
      List.filter_congr fun w hw_p ↦ by
        rw [Bool.eq_iff_iff, adjTo_eq_true9, adjTo_eq_true9, List.mem_append]
        refine ⟨fun ⟨hwu, hsum⟩ ↦ ⟨hwu, hsum.imp id fun h2 ↦ h2.resolve_right fun heq ↦ ?_⟩,
          fun ⟨hwu, hsum⟩ ↦ ⟨hwu, hsum.imp id Or.inl⟩⟩
        rw [List.mem_singleton] at heq
        have htrue :
            (decide (u < nextV ∧ u + u ≠ nextV) && hasMem pref (nextV - u)) = true := by
          simp only [Bool.and_eq_true, decide_eq_true_eq, hasMem_iff_mem]
          refine ⟨⟨hu_lt, by omega⟩, ?_⟩
          have : nextV - u = w := by omega
          rwa [this]
        exact absurd htrue hc2
    rw [hfilt_eq]

private lemma updDegs_spec9 {b nextV : ℕ} {pref : List ℕ}
    (hnd : pref.Nodup) (hbd_p : ∀ z ∈ pref, 0 < z ∧ z < nextV) (hnot_b : nextV ≠ b) :
    ∀ (seen us ds : List ℕ) (nd : ℕ),
      pref = seen ++ us →
      ds = us.map (degIn b pref) →
      nd = (seen.filter (adjTo b (pref ++ [nextV]) nextV)).length →
      (∀ res, updDegs b nextV pref us ds nd = some res →
        res = (us ++ [nextV]).map (degIn b (pref ++ [nextV])) ∧ ∀ d ∈ res, d ≤ 2) ∧
      (updDegs b nextV pref us ds nd = none →
        ∃ u ∈ pref ++ [nextV], 2 < degIn b (pref ++ [nextV]) u)
  | seen, [], ds, nd, hpref, hds, hnd_eq => by
    simp only [List.map_nil] at hds; subst hds
    rw [List.append_nil] at hpref; subst hpref
    have hnd_self : nd = degIn b (pref ++ [nextV]) nextV := by
      rw [hnd_eq, degIn_def9, List.filter_append, List.length_append]
      have hself_f : [nextV].filter (adjTo b (pref ++ [nextV]) nextV) = [] := by
        rw [List.filter_cons, List.filter_nil]; simp [adjTo_def9]
      rw [hself_f, List.length_nil, add_zero]
    rw [updDegs_nil9]; constructor
    · intro res hres
      by_cases hle : nd ≤ 2
      · simp only [hle, ↓reduceIte, Option.some.injEq] at hres
        subst hres
        exact ⟨by simp [hnd_self], fun x hx ↦ by simp only [List.mem_singleton] at hx; omega⟩
      · simp only [hle, ↓reduceIte] at hres; cases hres
    · intro hnone
      by_cases hle : nd ≤ 2
      · simp only [hle, ↓reduceIte] at hnone; cases hnone
      · exact ⟨nextV, by simp, by omega⟩
  | seen, u :: us, [], _, _, hds, _ => by simp at hds
  | seen, u :: us, d :: ds, nd, hpref, hds, hnd_eq => by
    simp only [List.map_cons, List.cons.injEq] at hds
    have hu_pref : u ∈ pref := by rw [hpref]; simp
    have hu_pos : 0 < u := (hbd_p u hu_pref).1
    have hu_lt : u < nextV := (hbd_p u hu_pref).2
    have hd'_eq : d +
        (if decide (u + nextV = b) = true then 1 else 0) +
        (if (decide (u < nextV ∧ u + u ≠ nextV) && hasMem pref (nextV - u)) = true
          then 1 else 0) =
        degIn b (pref ++ [nextV]) u := by
      rw [hds.1]
      exact (degIn_append_singleton_eq9 hnd hbd_p hnot_b hu_pref).symm
    have hadj_nu : adjTo b (pref ++ [nextV]) nextV u = decide (u + nextV = b) := by
      rw [Bool.eq_iff_iff, adjTo_eq_true9, decide_eq_true_eq, List.mem_append, Nat.add_comm nextV u]
      refine ⟨fun ⟨_, h⟩ ↦ h.elim id fun h2 ↦ ?_, fun h ↦ ⟨by omega, Or.inl h⟩⟩
      rcases h2 with hmem | heq
      · have := (hbd_p (u + nextV) hmem).2; omega
      · rw [List.mem_singleton] at heq; omega
    have hnd'_eq : nd + (if decide (u + nextV = b) = true then 1 else 0) =
        ((seen ++ [u]).filter (adjTo b (pref ++ [nextV]) nextV)).length := by
      rw [hnd_eq, List.filter_append, List.length_append, List.filter_cons,
        List.filter_nil, hadj_nu]
      split_ifs <;> simp
    have hseen_u_nd : (seen ++ [u]).Nodup := by
      have hnd1 := hpref ▸ hnd
      rw [List.nodup_append] at hnd1
      exact List.nodup_append.mpr ⟨hnd1.1, List.nodup_singleton u, fun z hz1 w hw2 ↦ by
        rw [List.mem_singleton.mp hw2]; exact fun hzu ↦ hnd1.2.2 z hz1 u (by simp) hzu⟩
    have hnd'_le : ((seen ++ [u]).filter (adjTo b (pref ++ [nextV]) nextV)).length ≤
        degIn b (pref ++ [nextV]) nextV := by
      rw [degIn_def9]
      refine List.Subperm.length_le (List.subperm_of_subset (hseen_u_nd.filter _) fun z hz ↦ ?_)
      rw [List.mem_filter] at hz ⊢
      refine ⟨?_, hz.2⟩
      rcases List.mem_append.mp hz.1 with h1 | h2
      · exact List.mem_append_left _ (hpref ▸ List.mem_append_left _ h1)
      · rw [List.mem_singleton.mp h2]; exact List.mem_append_left _ hu_pref
    have ih := updDegs_spec9 hnd hbd_p hnot_b (seen ++ [u]) us ds
      (nd + (if decide (u + nextV = b) = true then 1 else 0))
      (by simpa [List.append_assoc] using hpref) hds.2 hnd'_eq
    rw [updDegs_cons9]
    by_cases hgt : 2 <
        d + (if decide (u + nextV = b) = true then 1 else 0) +
          (if (decide (u < nextV ∧ u + u ≠ nextV) && hasMem pref (nextV - u)) = true
            then 1 else 0) ∨
        2 < nd + (if decide (u + nextV = b) = true then 1 else 0)
    · simp only [hgt, ↓reduceIte]
      constructor
      · rintro _ ⟨⟩
      · intro _
        rcases hgt with hgt1 | hgt2
        · exact ⟨u, List.mem_append_left _ hu_pref, by omega⟩
        · exact ⟨nextV, by simp, by omega⟩
    · simp only [hgt, ↓reduceIte, Option.map_eq_some_iff, Option.map_eq_none_iff]
      refine ⟨?_, ih.2⟩
      rintro res ⟨tailRes, hsome, rfl⟩
      obtain ⟨ht_eq, ht_le⟩ := ih.1 tailRes hsome
      refine ⟨by simp only [List.cons_append, List.map_cons, hd'_eq, ht_eq], fun x hx ↦ ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx'
      · omega
      · exact ht_le x hx'

private lemma deadOrTooManyLeaves_spec9 {b maxV nextV rem : ℕ} {pref : List ℕ} :
    ∀ (us : List ℕ) (ds : List ℕ) (f1 : ℕ),
      f1 ≤ 2 →
      deadOrTooManyLeaves b maxV nextV rem pref us ds f1 = true →
      ds = us.map (degIn b pref) →
      (∃ u ∈ us, maxV + u + 3 < nextV + 2 * rem + degIn b pref u) ∨
      (∃ u ∈ us, degIn b pref u = 0 ∧ b < u + nextV ∧
        ∀ w ∈ pref, w = u ∨ u + w < nextV ∨ b ≤ u + w) ∨
      (∃ L1 : List ℕ, L1.Sublist us ∧ f1 + L1.length = 3 ∧
        ∀ u ∈ L1, degIn b pref u = 1 ∧ b < u + nextV ∧
          ∀ w ∈ pref, w = u ∨ u + w < nextV ∨ b ≤ u + w)
  | [], [], _, _, h, _ => by simp [deadOrTooManyLeaves] at h
  | [], _ :: _, _, _, _, hds => by simp at hds
  | _ :: _, [], _, _, _, hds => by simp at hds
  | u :: us, d :: ds, f1, hf1_le, h, hds => by
    simp only [List.map_cons, List.cons.injEq] at hds
    dsimp only [deadOrTooManyLeaves] at h
    by_cases hph : decide (maxV + u + 3 < nextV + 2 * rem + d) = true
    · rw [decide_eq_true_eq, hds.1] at hph
      exact Or.inl ⟨u, List.mem_cons_self, hph⟩
    simp only [hph, Bool.false_eq_true, ↓reduceIte] at h
    by_cases hfrz : (decide (d < 2) && decide (b < u + nextV) &&
        pref.all (fun w ↦ decide (w = u ∨ u + w < nextV ∨ b ≤ u + w))) = true
    · simp only [hfrz, ↓reduceIte] at h
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hfrz
      cases hd0 : (d == 0)
      · simp only [hd0, Bool.false_eq_true, ↓reduceIte] at h
        have hd_ne : d ≠ 0 := beq_eq_false_iff_ne.mp hd0
        have hd1 : d = 1 := by have := hfrz.1.1; omega
        by_cases hf1 : 2 ≤ f1
        · exact Or.inr (Or.inr ⟨[u], List.Sublist.cons_cons u (List.nil_sublist us),
            by simp only [List.length_singleton]; omega,
            fun z hz ↦ by rw [List.mem_singleton.mp hz]; exact ⟨hds.1 ▸ hd1, hfrz.1.2, hfrz.2⟩⟩)
        · simp only [hf1, ↓reduceIte] at h
          rcases deadOrTooManyLeaves_spec9 us ds (f1 + 1) (by omega) h hds.2 with
            ⟨w, hw, hphw⟩ | ⟨w, hw, hdw, hwgt, hwall⟩ | ⟨L1, hsub, hlen, hall⟩
          · exact Or.inl ⟨w, List.mem_cons_of_mem _ hw, hphw⟩
          · exact Or.inr (Or.inl ⟨w, List.mem_cons_of_mem _ hw, hdw, hwgt, hwall⟩)
          · refine Or.inr (Or.inr ⟨u :: L1, List.Sublist.cons_cons u hsub,
              by simp only [List.length_cons]; omega, fun z hz ↦ ?_⟩)
            rcases List.mem_cons.mp hz with rfl | hzL
            · exact ⟨hds.1 ▸ hd1, hfrz.1.2, hfrz.2⟩
            · exact hall z hzL
      · have hd_eq : d = 0 := beq_iff_eq.mp hd0
        exact Or.inr (Or.inl ⟨u, List.mem_cons_self, hds.1 ▸ hd_eq, hfrz.1.2, hfrz.2⟩)
    · simp only [hfrz, Bool.false_eq_true, ↓reduceIte] at h
      rcases deadOrTooManyLeaves_spec9 us ds f1 hf1_le h hds.2 with
        ⟨w, hw, hphw⟩ | ⟨w, hw, hdw, hwgt, hwall⟩ | ⟨L1, hsub, hlen, hall⟩
      · exact Or.inl ⟨w, List.mem_cons_of_mem _ hw, hphw⟩
      · exact Or.inr (Or.inl ⟨w, List.mem_cons_of_mem _ hw, hdw, hwgt, hwall⟩)
      · exact Or.inr (Or.inr ⟨L1, List.Sublist.cons u hsub, hlen, hall⟩)

private lemma tail_pigeonhole_bound9 {b maxV nextV u : ℕ} {pref tail : List ℕ}
    (hnext : nextV ≤ maxV + 1) (hpw_p : pref.Pairwise (· < ·)) (hpw_t : tail.Pairwise (· < ·))
    (hbd_p : ∀ z ∈ pref, 0 < z ∧ z < nextV) (hbd_t : ∀ w ∈ tail, nextV ≤ w ∧ w ≤ maxV)
    (hu : u ∈ pref) (hdeg_u : degIn b (pref ++ tail) u ≤ 2) :
    nextV + 2 * tail.length + degIn b pref u ≤ maxV + u + 3 := by
  have hp_nd : pref.Nodup := hpw_p.imp ne_of_lt
  have ht_nd : tail.Nodup := hpw_t.imp ne_of_lt
  have hxs_pw : (pref ++ tail).Pairwise (· < ·) :=
    List.pairwise_append.mpr ⟨hpw_p, hpw_t, fun x hx y hy ↦
      lt_of_lt_of_le (hbd_p x hx).2 (hbd_t y hy).1⟩
  have hxs_nd : (pref ++ tail).Nodup := hxs_pw.imp ne_of_lt
  have hu_pos : 0 < u := (hbd_p u hu).1
  have hu_lt : u < nextV := (hbd_p u hu).2
  let St : Finset ℕ := tail.toFinset
  have hSt_card : St.card = tail.length := List.toFinset_card_of_nodup ht_nd
  let P : Finset ℕ := St.filter (fun w ↦ u + w ∈ St)
  let Q : Finset ℕ := St.filter (fun w ↦ u + w ∉ St)
  have hPQ : P.card + Q.card = tail.length := by
    rw [← hSt_card, ← Finset.card_union_of_disjoint
      (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1)]
    congr 1; ext w; simp only [Finset.mem_union, Finset.mem_filter]
    by_cases hw : u + w ∈ St <;> simp [hw]
  let Np : Finset ℕ := (pref.filter (adjTo b pref u)).toFinset
  have hNp_card : Np.card = degIn b pref u := List.toFinset_card_of_nodup (hp_nd.filter _)
  have hdisj_NP : Disjoint Np P := Finset.disjoint_left.mpr fun w hwN hwP ↦ by
    have h1 := (hbd_p w (List.mem_of_mem_filter (List.mem_toFinset.mp hwN))).2
    have h2 := (hbd_t w (List.mem_toFinset.mp (Finset.mem_filter.mp hwP).1)).1
    omega
  have hsub_NP : Np ∪ P ⊆ ((pref ++ tail).filter (adjTo b (pref ++ tail) u)).toFinset :=
    fun w hw ↦ by
      rw [List.mem_toFinset, List.mem_filter, adjTo_eq_true9]
      rcases Finset.mem_union.mp hw with hwN | hwP
      · rw [List.mem_toFinset, List.mem_filter, adjTo_eq_true9] at hwN
        exact ⟨List.mem_append_left _ hwN.1, hwN.2.1,
          hwN.2.2.imp id (List.mem_append_left _)⟩
      · obtain ⟨hwSt, hsumSt⟩ := Finset.mem_filter.mp hwP
        have hwt : w ∈ tail := List.mem_toFinset.mp hwSt
        have hsumt : u + w ∈ tail := List.mem_toFinset.mp hsumSt
        have hw_ge := (hbd_t w hwt).1
        exact ⟨List.mem_append_right _ hwt, by omega, Or.inr (List.mem_append_right _ hsumt)⟩
  have hNP_le : degIn b pref u + P.card ≤ 2 := by
    rw [← hNp_card, ← Finset.card_union_of_disjoint hdisj_NP]
    have hcard_xs :
        ((pref ++ tail).filter (adjTo b (pref ++ tail) u)).toFinset.card =
          degIn b (pref ++ tail) u :=
      List.toFinset_card_of_nodup (hxs_nd.filter _)
    exact (Finset.card_le_card hsub_NP).trans (hcard_xs.trans_le hdeg_u)
  let Q' : Finset ℕ := Q.image (fun w ↦ u + w)
  have hQ'_card : Q'.card = Q.card :=
    Finset.card_image_of_injective Q (fun _ _ h ↦ by omega)
  have hdisj_SQ : Disjoint St Q' := Finset.disjoint_left.mpr fun x hxS hxQ ↦ by
    obtain ⟨w, hwQ, rfl⟩ := Finset.mem_image.mp hxQ
    exact (Finset.mem_filter.mp hwQ).2 hxS
  have hsub_SQ : St ∪ Q' ⊆ Finset.Icc nextV (maxV + u) := fun x hx ↦ by
    rw [Finset.mem_Icc]
    rcases Finset.mem_union.mp hx with hxS | hxQ
    · have hbd := hbd_t x (List.mem_toFinset.mp hxS); omega
    · obtain ⟨w, hwQ, rfl⟩ := Finset.mem_image.mp hxQ
      have hbd := hbd_t w (List.mem_toFinset.mp (Finset.mem_filter.mp hwQ).1); omega
  have hSQ_le : tail.length + Q.card ≤ maxV + u + 1 - nextV := by
    rw [← hSt_card, ← hQ'_card, ← Finset.card_union_of_disjoint hdisj_SQ]
    exact (Finset.card_le_card hsub_SQ).trans_eq (Nat.card_Icc nextV (maxV + u))
  omega

private lemma sum_deg_le_of_sublist_deg1_9 {f : ℕ → ℕ} :
    ∀ {xs L1 : List ℕ}, (∀ u ∈ xs, f u ≤ 2) → L1.Sublist xs → (∀ u ∈ L1, f u = 1) →
      (xs.map f).sum + L1.length ≤ 2 * xs.length
  | [], [], _, _, _ => by simp
  | [], u :: _, _, hsub, _ => by cases hsub
  | x :: xs, [], hub, _, _ => by
    simp only [List.map_cons, List.sum_cons, List.length_nil, List.length_cons, add_zero]
    have hx := hub x (by simp)
    have hrec := sum_deg_le_of_sublist_deg1_9 (fun z hz ↦ hub z (List.mem_cons_of_mem _ hz))
      (List.nil_sublist xs) (by simp)
    simp at hrec; omega
  | x :: xs, u :: us, hub, hsub, h1 => by
    cases hsub with
    | cons _ hsub' =>
      simp only [List.map_cons, List.sum_cons, List.length_cons] at *
      have hx := hub x (by simp)
      have hrec := sum_deg_le_of_sublist_deg1_9 (fun z hz ↦ hub z (List.mem_cons_of_mem _ hz))
        hsub' h1
      simp only [List.length_cons] at hrec
      omega
    | cons_cons _ hsub' =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      have hx := h1 x (by simp)
      have hrec := sum_deg_le_of_sublist_deg1_9 (fun z hz ↦ hub z (List.mem_cons_of_mem _ hz))
        hsub' (fun z hz ↦ h1 z (List.mem_cons_of_mem _ hz))
      omega

private lemma tail_length_le_of_pairwise_lt9 {maxV : ℕ} :
    ∀ (tail : List ℕ) (nextV : ℕ), nextV ≤ maxV + 1 → tail.Pairwise (· < ·) →
      (∀ w ∈ tail, nextV ≤ w ∧ w ≤ maxV) → nextV + tail.length ≤ maxV + 1
  | [], _, h0, _, _ => by simp; omega
  | w :: ws, nextV, _, hpw, hbd => by
    rw [List.pairwise_cons] at hpw
    have hw := hbd w (by simp)
    have hrec := tail_length_le_of_pairwise_lt9 ws (w + 1) (by omega) hpw.2 fun z hz ↦
      ⟨by have := hpw.1 z hz; omega, (hbd z (List.mem_cons_of_mem _ hz)).2⟩
    simp only [List.length_cons]; omega

private lemma stepReach9_subset {b : ℕ} {xs acc : List ℕ} {y : ℕ}
    (hy : y ∈ stepReach9 b xs acc) : y ∈ xs := by
  rw [stepReach9_def, List.mem_filter] at hy; exact hy.1

private lemma mem_stepReach9_self {b : ℕ} {xs acc : List ℕ} {y : ℕ}
    (hyx : y ∈ xs) (hya : y ∈ acc) : y ∈ stepReach9 b xs acc := by
  rw [stepReach9_def, List.mem_filter]
  exact ⟨hyx, by simp [hasMem_iff_mem, hya]⟩

private lemma mem_reachIn9_mono {b : ℕ} {xs : List ℕ} :
    ∀ (k : ℕ) {acc : List ℕ} {y : ℕ}, y ∈ xs → y ∈ acc → y ∈ reachIn9 b xs k acc
  | 0, _, _, _, hya => hya
  | k + 1, _, _, hyx, hya =>
      mem_reachIn9_mono k hyx (mem_stepReach9_self hyx hya)

private lemma mem_stepReach9_adj {b : ℕ} {xs acc : List ℕ} {u w : ℕ}
    (hu : u ∈ acc) (hw : w ∈ xs) (hadj : adjTo b xs u w = true) :
    w ∈ stepReach9 b xs acc := by
  rw [stepReach9_def, List.mem_filter, Bool.or_eq_true, List.any_eq_true]
  exact ⟨hw, Or.inr ⟨u, hu, hadj⟩⟩

lemma isConnected9_true_of_labeling {b : ℕ} {L : Finset ℤ}
    (e : addIsolated (SimpleGraph.pathGraph 9) 1 ≃g inducedSumGraph L)
    (hL_eq : L = insert (b : ℤ) (vertexLabels e))
    (hS_pos : ∀ x ∈ vertexLabels e, (0 : ℤ) ≤ x)
    {xs : List ℕ} (hxs_ne : xs ≠ []) (hmem : ∀ x : ℕ, x ∈ xs ↔ (x : ℤ) ∈ vertexLabels e) :
    isConnected9 b xs = true := by
  rcases xs with _ | ⟨x0, rest⟩
  · exact absurd rfl hxs_ne
  let xs := x0 :: rest
  change xs.all (hasMem (reachIn9 b xs 8 [x0])) = true
  have hx0_mem : x0 ∈ xs := by simp [xs]
  obtain ⟨v₀, hv₀⟩ := (mem_vertexLabels_iff e (x0 : ℤ)).mp ((hmem x0).mp hx0_mem)
  have hwalk_reach : ∀ {u v : Fin 9} (q : (SimpleGraph.pathGraph 9).Walk u v) (k : ℕ)
      (acc : List ℕ), q.length ≤ k → (e (Sum.inl u)).1.toNat ∈ acc →
      (∀ y ∈ acc, y ∈ xs) → (e (Sum.inl v)).1.toNat ∈ reachIn9 b xs k acc := by
    intro u v q
    induction q with
    | nil =>
      intro k acc _ hu hall
      have hu_xs : (e (Sum.inl _)).1.toNat ∈ xs := hall _ hu
      exact mem_reachIn9_mono k hu_xs hu
    | @cons u w v h q ih =>
      intro k acc hk hu hall
      cases k with
      | zero => simp at hk
      | succ k' =>
        have hw_pos : 0 ≤ (e (Sum.inl w)).1 := hS_pos _ (mem_image_of_mem _ (mem_univ w))
        have hu_pos : 0 ≤ (e (Sum.inl u)).1 := hS_pos _ (mem_image_of_mem _ (mem_univ u))
        have hw_cast : (((e (Sum.inl w)).1.toNat : ℕ) : ℤ) = (e (Sum.inl w)).1 :=
          Int.toNat_of_nonneg hw_pos
        have hu_cast : (((e (Sum.inl u)).1.toNat : ℕ) : ℤ) = (e (Sum.inl u)).1 :=
          Int.toNat_of_nonneg hu_pos
        have hw_xs : (e (Sum.inl w)).1.toNat ∈ xs :=
          (hmem _).mpr (hw_cast.symm ▸ mem_image_of_mem _ (mem_univ w))
        have hadj_L := inducedSumGraph_adj.mp (e.map_adj_iff.mpr (addIsolated_adj_inl_inl.mpr h))
        have hsum_ins : (e (Sum.inl u)).1 + (e (Sum.inl w)).1 ∈
            insert (b : ℤ) (vertexLabels e) := hL_eq ▸ hadj_L.2
        rw [Finset.mem_insert] at hsum_ins
        have hadj_uw : adjTo b xs (e (Sum.inl u)).1.toNat (e (Sum.inl w)).1.toNat = true := by
          rw [adjTo_eq_true9]
          refine ⟨fun hEq ↦ hadj_L.1 (by omega), ?_⟩
          rcases hsum_ins with h1 | h2
          · left; omega
          · right; exact (hmem _).mpr (by convert h2 using 1; omega)
        refine ih k' (stepReach9 b xs acc) (by simp at hk; omega)
          (mem_stepReach9_adj hu hw_xs hadj_uw) (fun y hy ↦ stepReach9_subset hy)
  rw [List.all_eq_true]
  intro y hy
  rw [hasMem_iff_mem]
  obtain ⟨v, hv⟩ := (mem_vertexLabels_iff e (y : ℤ)).mp ((hmem y).mp hy)
  obtain ⟨w₀⟩ := (SimpleGraph.connected_pathGraph.mpr (by decide : 9 ≠ 0)).preconnected v₀ v
  let p := w₀.toPath
  have hlen : p.1.length ≤ 8 := by
    have hlt := p.2.length_lt
    rw [Fintype.card_fin] at hlt
    omega
  have hv0_toNat : (e (Sum.inl v₀)).1.toNat = x0 := by omega
  have hv_toNat : (e (Sum.inl v)).1.toNat = y := by omega
  rw [← hv_toNat]
  refine hwalk_reach p.1 8 [x0] hlen (by simp [hv0_toNat]) ?_
  intro z hz; rw [List.mem_singleton.mp hz]; exact hx0_mem

lemma searchLoop9_sound {b maxV : ℕ} (hmax_lt_b : maxV < b) :
    ∀ (fuel : ℕ) (pref degs : List ℕ) (nextV rem : ℕ) (tail : List ℕ),
      searchLoop9 b maxV fuel pref degs nextV rem = true →
      nextV ≤ maxV + 1 →
      maxV + 2 ≤ nextV + fuel →
      degs = degList b pref →
      pref ≠ [] →
      pref.Pairwise (· < ·) →
      (∀ u ∈ pref, 0 < u ∧ u < nextV) →
      tail.Pairwise (· < ·) →
      tail.length = rem →
      (∀ w ∈ tail, nextV ≤ w ∧ w ≤ maxV) →
      (∀ u ∈ pref ++ tail, 1 ≤ degIn b (pref ++ tail) u ∧ degIn b (pref ++ tail) u ≤ 2) →
      (degList b (pref ++ tail)).sum = 16 →
      (∀ u ∈ pref ++ tail, ∀ w ∈ pref ++ tail, u ≠ w →
        u + w = b ∨ u + w ∈ pref ++ tail → u + w ≤ b) →
      isConnected9 b (pref ++ tail) = true →
      (pref ++ tail).length = 9 →
      False
  | 0, _, _, nextV, _, _, _, hnext, hfuel, _, _, _, _, _, _, _, _, _, _, _, _ => by
    simp at hfuel; omega
  | fuel + 1, pref, degs, nextV, rem, tail, hloop, hnext, hfuel, hdegs, hp_ne,
      hpw_p, hbd_p, hpw_t, hlen_t, hbd_t, hdeg_xs, hsum_xs, hmax_xs, hconn, hlen_n => by
    have hxs_pw : (pref ++ tail).Pairwise (· < ·) :=
      List.pairwise_append.mpr ⟨hpw_p, hpw_t, fun u hu w hw ↦ by
        have := (hbd_p u hu).2; have := (hbd_t w hw).1; omega⟩
    have hxs_nd : (pref ++ tail).Nodup := hxs_pw.imp (fun h ↦ ne_of_lt h)
    have hp_nd : pref.Nodup := (List.nodup_append.mp hxs_nd).1
    have pickStep :
        (match updDegs b nextV pref pref degs 0 with
         | none => true
         | some ndegs =>
             searchLoop9 b maxV fuel (pref ++ [nextV]) ndegs (nextV + 1) (rem - 1)) = true →
        ∀ w₀ ws, tail = w₀ :: ws → w₀ = nextV → False := by
      intro hbranch w₀ ws htail heq_w₀
      subst htail; subst heq_w₀
      have hw₀_max : w₀ ≤ maxV := (hbd_t w₀ (by simp)).2
      have hupd := updDegs_spec9 hp_nd hbd_p (by omega) [] pref degs 0 rfl hdegs rfl
      have heq_assoc : pref ++ w₀ :: ws = (pref ++ [w₀]) ++ ws := by simp
      rw [heq_assoc] at hxs_nd hdeg_xs hsum_xs hmax_xs hconn hlen_n
      cases hres : updDegs b w₀ pref pref degs 0 with
      | none =>
        obtain ⟨u, hu, hgt2⟩ := hupd.2 hres
        have hle2 := (degIn_mono9 (fun z hz ↦ List.mem_append_left _ hz)
          (List.nodup_append.mp hxs_nd).1 u).trans (hdeg_xs u (List.mem_append_left _ hu)).2
        omega
      | some ndegs =>
        rw [hres] at hbranch
        obtain ⟨hndegs_eq, _⟩ := hupd.1 ndegs hres
        have hp'_pw : (pref ++ [w₀]).Pairwise (· < ·) :=
          List.pairwise_append.mpr ⟨hpw_p, List.pairwise_singleton _ _, fun u hu z hz ↦ by
            rw [List.mem_singleton.mp hz]; exact (hbd_p u hu).2⟩
        rw [List.pairwise_cons] at hpw_t
        have hrem_sub : ws.length = rem - 1 := by rw [List.length_cons] at hlen_t; omega
        exact searchLoop9_sound hmax_lt_b fuel (pref ++ [w₀]) ndegs (w₀ + 1)
          (rem - 1) ws hbranch (by omega) (by omega) hndegs_eq (by simp) hp'_pw
          (fun u hu ↦ by
            rcases List.mem_append.mp hu with h1 | h2
            · exact ⟨(hbd_p u h1).1, by have := (hbd_p u h1).2; omega⟩
            · rw [List.mem_singleton.mp h2]
              cases pref with
              | nil => exact absurd rfl hp_ne
              | cons x _ =>
                have := (hbd_p x (by simp)).1; have := (hbd_p x (by simp)).2
                exact ⟨by omega, by omega⟩)
          hpw_t.2 hrem_sub
          (fun z hz ↦ ⟨by have := hpw_t.1 z hz; omega, (hbd_t z (List.mem_cons_of_mem _ hz)).2⟩)
          hdeg_xs hsum_xs hmax_xs hconn hlen_n
    rw [searchLoop9_succ] at hloop
    by_cases hrem0 : (rem == 0) = true
    · simp only [hrem0, ↓reduceIte, Bool.not_eq_true', Bool.and_eq_false_iff,
        List.all_eq_false, decide_eq_false_iff_not] at hloop
      simp only [beq_iff_eq] at hrem0; subst hrem0
      have hnil : tail = [] := List.length_eq_zero_iff.mp hlen_t
      subst hnil; simp only [List.append_nil] at hdeg_xs hsum_xs hconn
      rcases hloop with (⟨d, hd, hbad⟩ | hbad) | hbad_c
      · rw [hdegs, degList_def9, List.mem_map] at hd; obtain ⟨u, hu, rfl⟩ := hd
        simp only [decide_eq_true_eq, not_and_or, not_le] at hbad
        have := hdeg_xs u hu; omega
      · rw [hdegs, degList_def9] at hbad; exact hbad hsum_xs
      · rw [hconn] at hbad_c; cases hbad_c
    simp only [hrem0, Bool.false_eq_true, ↓reduceIte] at hloop
    by_cases hcnt : maxV + 1 < nextV + rem
    · have hlen := tail_length_le_of_pairwise_lt9 tail nextV hnext hpw_t hbd_t
      omega
    simp only [hcnt, ↓reduceIte] at hloop
    have hfrozen_eq : ∀ u ∈ pref, b < u + nextV →
        (∀ w ∈ pref, w = u ∨ u + w < nextV ∨ b ≤ u + w) →
        degIn b (pref ++ tail) u = degIn b pref u := fun u hu_p hgt hall ↦ by
      have hsub_back : ∀ w ∈ (pref ++ tail).filter (adjTo b (pref ++ tail) u),
          w ∈ pref.filter (adjTo b pref u) := fun w hw ↦ by
        rw [List.mem_filter, adjTo_eq_true9] at hw ⊢
        obtain ⟨hw_xs, hne_uw, hadj_uw⟩ := hw
        have hle_b := hmax_xs u (List.mem_append_left _ hu_p) w hw_xs (Ne.symm hne_uw) hadj_uw
        rcases List.mem_append.mp hw_xs with hw_p | hw_t
        · refine ⟨hw_p, hne_uw, ?_⟩
          rcases hadj_uw with h1 | h2
          · exact Or.inl h1
          · rcases List.mem_append.mp h2 with h2p | h2t
            · exact Or.inr h2p
            · exfalso; have := hbd_t (u + w) h2t
              rcases hall w hw_p with rfl | hlt | hge
              · exact hne_uw rfl
              · omega
              · omega
        · exfalso; have := (hbd_t w hw_t).1; omega
      exact le_antisymm
        (List.Subperm.length_le (List.subperm_of_subset (hxs_nd.filter _) hsub_back))
        (degIn_mono9 (fun z hz ↦ List.mem_append_left _ hz) hp_nd u)
    by_cases hdead : deadOrTooManyLeaves b maxV nextV rem pref pref degs 0 = true
    · rcases deadOrTooManyLeaves_spec9 pref degs 0 (by omega) hdead hdegs with
        ⟨u, hu_p, hph⟩ | ⟨u, hu_p, hdu0, hgt, hall⟩ | ⟨L1, hsub_p, hlen_L1, hall⟩
      · have hph_le := tail_pigeonhole_bound9 hnext hpw_p hpw_t hbd_p hbd_t hu_p
          (hdeg_xs u (List.mem_append_left _ hu_p)).2
        omega
      · have hfeq := hfrozen_eq u hu_p hgt hall
        have hpos_deg := (hdeg_xs u (List.mem_append_left _ hu_p)).1
        omega
      · have hsub_xs : L1.Sublist (pref ++ tail) :=
          hsub_p.trans (List.sublist_append_left pref tail)
        have hsum_le := sum_deg_le_of_sublist_deg1_9 (f := degIn b (pref ++ tail))
          (fun u hu ↦ (hdeg_xs u hu).2) hsub_xs fun u hu ↦ by
            obtain ⟨hd1, hgt, hall_w⟩ := hall u hu
            rw [hfrozen_eq u (hsub_p.mem hu) hgt hall_w, hd1]
        rw [degList_def9] at hsum_xs
        omega
    simp only [hdead, Bool.false_eq_true, ↓reduceIte] at hloop
    set skipOk :=
      if nextV + rem ≤ maxV then searchLoop9 b maxV fuel pref degs (nextV + 1) rem
      else true
    have hskip_true : skipOk = true := by revert hloop; cases skipOk <;> simp
    have hmatch_true :
        (match updDegs b nextV pref pref degs 0 with
         | none => true
         | some ndegs =>
             searchLoop9 b maxV fuel (pref ++ [nextV]) ndegs
               (nextV + 1) (rem - 1)) = true := by
      revert hloop; cases skipOk
      · simp
      · exact id
    cases tail with
    | nil => rw [List.length_nil] at hlen_t; simp only [beq_iff_eq] at hrem0; omega
    | cons w₀ ws =>
      have hw₀ := hbd_t w₀ (by simp)
      by_cases hlt_w₀ : nextV < w₀
      · have hbd_t' : ∀ z ∈ w₀ :: ws, nextV + 1 ≤ z ∧ z ≤ maxV := fun z hz ↦ by
          rcases List.mem_cons.mp hz with rfl | hzs
          · exact ⟨by omega, hw₀.2⟩
          · rw [List.pairwise_cons] at hpw_t
            have := hpw_t.1 z hzs; exact ⟨by omega, (hbd_t z (List.mem_cons_of_mem _ hzs)).2⟩
        have hlen_ok : nextV + rem ≤ maxV := by
          have h1 := tail_length_le_of_pairwise_lt9 (w₀ :: ws) (nextV + 1) (by omega) hpw_t hbd_t'
          omega
        have hskip' : searchLoop9 b maxV fuel pref degs (nextV + 1) rem = true := by
          dsimp [skipOk] at hskip_true
          simp only [hlen_ok, ↓reduceIte] at hskip_true
          exact hskip_true
        exact searchLoop9_sound hmax_lt_b fuel pref degs (nextV + 1) rem (w₀ :: ws)
          hskip' (by omega) (by omega) hdegs hp_ne hpw_p
          (fun u hu ↦ ⟨(hbd_p u hu).1, by have := (hbd_p u hu).2; omega⟩)
          hpw_t hlen_t hbd_t' hdeg_xs hsum_xs hmax_xs hconn hlen_n
      · exact pickStep hmatch_true w₀ ws rfl (by omega)


end Papers.arxiv_2107_09025
