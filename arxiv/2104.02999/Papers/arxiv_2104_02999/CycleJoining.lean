module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gal Amram, Amir Rubin, Gera Weiss, "A Cycle
   Joining Construction of the Prefer-Max De Bruijn Sequence", arXiv:2104.02999 (v1),
   https://arxiv.org/abs/2104.02999. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_02999.KeyWordsAndCycles

import Mathlib.Data.List.Lex

/-!
# Cycle-Joining Construction for the Prefer-Max De Bruijn Sequence

This module formalizes the finite cycle-joining construction `D_m` and `D(n, k)` of Amram,
Rubin, and Weiss (`arXiv:2104.02999v1`), proves that `D(n, k)` is an `(n, k)`-De Bruijn
sequence ending in `(k - 1) 0^{n - 1}`, and shows that for `n = 1` the sequence order on
`D(1, k)` coincides with the natural order on `Fin k`.

## Main declarations

- `Papers.arxiv_2104_02999.insertAfter`:
  list insertion of a cycle immediately after a designated predecessor element.
- `Papers.arxiv_2104_02999.predOfKey`:
  cycle-joining predecessor `σ w 0^l` of a nonzero key-word `0^l (σ + 1) w`.
- `Papers.arxiv_2104_02999.cycleJoiningAux`, `Papers.arxiv_2104_02999.cycleJoiningStage`,
  `Papers.arxiv_2104_02999.cycleJoiningSeq`:
  inductive stages `D_m` and completed finite sequence `D(n, k) = D_{c(n, k) - 1}`.
- `Papers.arxiv_2104_02999.cycleJoiningSeq_isDeBruijnSeq`,
  `Papers.arxiv_2104_02999.cycleJoiningSeq_getLast`,
  `Papers.arxiv_2104_02999.listLt_cycleJoiningSeq_one_iff`,
  `Papers.arxiv_2104_02999.cycleJoiningSeq_one`:
  De Bruijn sequence correctness, terminal word `(k - 1) 0^{n - 1}` of `D(n, k)`, and the `n = 1`
  natural-order characterization.

## Source correspondence

Corresponds to Section 3.1 (``, ``,
``, and Section 3.2 `n = 1` remark on line 697) of
`Cycle-joining.tex` (`arXiv:2104.02999v1`).

## Formalization Notes

In Corollary `\ref{cor:Dnk-ends-in-k-1}` (`Cycle-joining.tex`, line 685), the statement writes
`(k - 1)0^n` instead of `(k - 1)0^{n - 1}`; `cycleJoiningSeq_getLast` formalizes the sharp
length-`n` statement `(k - 1)0^{n - 1}` matching the proof at line 688.
-/

@[expose] public section

namespace Papers.arxiv_2104_02999

/-! ### List Insertion Helper -/

section InsertAfter

/-- Insert `C` immediately after the first occurrence of `x` in `L` (leaving `L` unchanged
when `x ∉ L`). -/
def insertAfter {α : Type*} [DecidableEq α] : List α → α → List α → List α
  | [], _, _ => []
  | a :: t, x, C => if a = x then a :: (C ++ t) else a :: insertAfter t x C

lemma insertAfter_def {α : Type*} [DecidableEq α] (L : List α) (x : α) (C : List α) :
    insertAfter L x C = match L with
      | [] => []
      | a :: t => if a = x then a :: (C ++ t) else a :: insertAfter t x C := by
  cases L <;> rfl

@[simp, grind =]
lemma insertAfter_nil {α : Type*} [DecidableEq α] (x : α) (C : List α) :
    insertAfter [] x C = [] := rfl

@[simp, grind =]
lemma insertAfter_cons {α : Type*} [DecidableEq α] (a : α) (t : List α) (x : α) (C : List α) :
    insertAfter (a :: t) x C = if a = x then a :: (C ++ t) else a :: insertAfter t x C := rfl

@[simp, grind =]
lemma head?_insertAfter {α : Type*} [DecidableEq α] (L : List α) (x : α) (C : List α) :
    (insertAfter L x C).head? = L.head? := by
  cases L with
  | nil => rfl
  | cons a t => rw [insertAfter_cons]; split_ifs <;> rfl

@[simp]
lemma insertAfter_eq_nil_iff {α : Type*} [DecidableEq α] (L : List α) (x : α) (C : List α) :
    insertAfter L x C = [] ↔ L = [] := by
  cases L with
  | nil => simp
  | cons a t => rw [insertAfter_cons]; split_ifs <;> simp

lemma insertAfter_of_not_mem {α : Type*} [DecidableEq α] {L : List α} {x : α}
    (hx : x ∉ L) (C : List α) : insertAfter L x C = L := by
  induction L with
  | nil => rfl
  | cons a t ih =>
    simp only [List.mem_cons, not_or] at hx
    rw [insertAfter_cons, ite_eq_right (fun h ↦ absurd h.symm hx.1), ih hx.2]

private lemma insertAfter_eq_of_eq_append_of_not_mem {α : Type*} [DecidableEq α]
    {L p s : List α} {x : α} (hx : x ∉ p) (h : L = p ++ x :: s) (C : List α) :
    insertAfter L x C = p ++ x :: (C ++ s) := by
  subst h
  induction p with
  | nil => simp
  | cons a p' ih =>
    simp only [List.mem_cons, not_or] at hx
    rw [List.cons_append, insertAfter_cons, ite_eq_right (fun h ↦ absurd h.symm hx.1),
      ih hx.2, List.cons_append]

lemma insertAfter_eq_of_eq_append {α : Type*} [DecidableEq α] {L p s : List α} {x : α}
    (hnd : L.Nodup) (h : L = p ++ x :: s) (C : List α) :
    insertAfter L x C = p ++ x :: (C ++ s) := by
  have hx : x ∉ p := fun hmem ↦ by
    rw [h, List.nodup_append] at hnd
    exact hnd.2.2 x hmem x List.mem_cons_self rfl
  exact insertAfter_eq_of_eq_append_of_not_mem hx h C

lemma mem_insertAfter {α : Type*} [DecidableEq α] {L C : List α} {x u : α} (hx : x ∈ L) :
    u ∈ insertAfter L x C ↔ u ∈ L ∨ u ∈ C := by
  induction L with
  | nil => simp at hx
  | cons a t ih =>
    rw [insertAfter_cons]
    split_ifs with hax
    · subst hax; simp only [List.mem_cons, List.mem_append]; tauto
    · have hxt : x ∈ t := (List.mem_cons.mp hx).resolve_left (Ne.symm hax)
      simp only [List.mem_cons, ih hxt]; tauto

lemma nodup_insertAfter {α : Type*} [DecidableEq α] {L C : List α} {x : α}
    (hndL : L.Nodup) (hndC : C.Nodup) (hdisj : ∀ u ∈ C, u ∉ L) :
    (insertAfter L x C).Nodup := by
  by_cases hx : x ∈ L
  · obtain ⟨p, s, rfl⟩ := List.append_of_mem hx
    rw [insertAfter_eq_of_eq_append hndL rfl]
    rw [List.nodup_append] at hndL ⊢
    rcases hndL with ⟨hp, hxs, hdisj_pxs⟩
    rw [List.nodup_cons] at hxs
    refine ⟨hp, List.nodup_cons.mpr ⟨?_, List.nodup_append.mpr ⟨hndC, hxs.2, ?_⟩⟩, ?_⟩
    · rw [List.mem_append, not_or]
      exact ⟨fun hxC ↦ hdisj x hxC (by simp), hxs.1⟩
    · intro u huC v hus rfl; exact hdisj u huC (by simp [hus])
    · intro u hup v huCxs rfl
      simp only [List.mem_cons, List.mem_append] at huCxs
      rcases huCxs with rfl | huC | hus
      · exact hdisj_pxs u hup u List.mem_cons_self rfl
      · exact hdisj u huC (List.mem_append_left _ hup)
      · exact hdisj_pxs u hup u (List.mem_cons_of_mem x hus) rfl
  · rw [insertAfter_of_not_mem hx]; exact hndL

lemma sublist_insertAfter {α : Type*} [DecidableEq α] (L : List α) (x : α) (C : List α) :
    List.Sublist L (insertAfter L x C) := by
  induction L with
  | nil => simp
  | cons a t ih =>
    rw [insertAfter_cons]
    split_ifs
    · exact List.Sublist.cons_cons a (List.sublist_append_right C t)
    · exact List.Sublist.cons_cons a ih

private lemma sublist_listLt {α : Type*} {L₁ L₂ : List α} (hsub : List.Sublist L₁ L₂)
    {u v : α} (h : listLt L₁ u v) : listLt L₂ u v := by
  induction hsub generalizing u v with
  | slnil => rcases h with ⟨i, _, hi, _⟩; simp at hi
  | @cons _ _ a _ ih =>
    rcases ih h with ⟨i, j, hi, hj, rfl, rfl, hij⟩
    exact ⟨i + 1, j + 1, Nat.succ_lt_succ hi, Nat.succ_lt_succ hj, rfl, rfl,
      Nat.succ_lt_succ hij⟩
  | @cons_cons _ _ a hsub' ih =>
    rcases h with ⟨i, j, hi, hj, rfl, rfl, hij⟩
    rcases i with _ | i'
    · rcases j with _ | j'
      · omega
      · obtain ⟨k, hk, hk_eq⟩ :=
          List.getElem_of_mem (hsub'.mem (List.getElem_mem (Nat.lt_of_succ_lt_succ hj)))
        exact ⟨0, k + 1, Nat.zero_lt_succ _, Nat.succ_lt_succ hk, rfl, hk_eq, Nat.zero_lt_succ k⟩
    · rcases j with _ | j'
      · omega
      · rcases ih ⟨i', j', Nat.lt_of_succ_lt_succ hi, Nat.lt_of_succ_lt_succ hj,
          rfl, rfl, Nat.lt_of_succ_lt_succ hij⟩ with ⟨i'', j'', hi'', hj'', h1, h2, hij''⟩
        exact ⟨i'' + 1, j'' + 1, Nat.succ_lt_succ hi'', Nat.succ_lt_succ hj'', h1, h2,
          Nat.succ_lt_succ hij''⟩

lemma listLt_of_sublist {α : Type*} {L₁ L₂ : List α} (hsub : List.Sublist L₁ L₂)
    (hnd₂ : L₂.Nodup) {u v : α} (hu : u ∈ L₁) (hv : v ∈ L₁) (h : listLt L₂ u v) :
    listLt L₁ u v := by
  rcases listLt_trichotomy hu hv with huv | rfl | hvu
  · exact huv
  · exact absurd rfl (h.ne hnd₂)
  · exact absurd (sublist_listLt hsub hvu) (h.asymm hnd₂)

lemma listLt_insertAfter_of_listLt {α : Type*} [DecidableEq α] {L C : List α} {x u v : α}
    (h : listLt L u v) : listLt (insertAfter L x C) u v :=
  sublist_listLt (sublist_insertAfter L x C) h

private lemma lt_length_of_getElem?_eq_some {α : Type*} {L : List α} {i : ℕ} {a : α}
    (h : L[i]? = some a) : i < L.length := by
  by_contra hle
  rw [List.getElem?_eq_none (by omega)] at h
  contradiction

private lemma listLt_iff_getElem? {α : Type*} {L : List α} {u v : α} :
    listLt L u v ↔ ∃ i j : ℕ, L[i]? = some u ∧ L[j]? = some v ∧ i < j := by
  constructor
  · rintro ⟨i, j, hi, hj, rfl, rfl, hij⟩
    exact ⟨i, j, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj, hij⟩
  · rintro ⟨i, j, hi, hj, hij⟩
    have hi' := lt_length_of_getElem?_eq_some hi
    have hj' := lt_length_of_getElem?_eq_some hj
    exact ⟨i, j, hi', hj', Option.some.inj ((List.getElem?_eq_getElem hi').symm.trans hi),
      Option.some.inj ((List.getElem?_eq_getElem hj').symm.trans hj), hij⟩

private lemma listSucc_iff_getElem? {α : Type*} {L : List α} {u v : α} :
    listSucc L u v ↔ ∃ i : ℕ, L[i]? = some u ∧ L[i + 1]? = some v := by
  constructor
  · rintro ⟨i, hi, rfl, rfl⟩
    exact ⟨i, List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem hi⟩
  · rintro ⟨i, hi, hi1⟩
    have hi1' := lt_length_of_getElem?_eq_some hi1
    exact ⟨i, hi1', Option.some.inj ((List.getElem?_eq_getElem (by omega)).symm.trans hi),
      Option.some.inj ((List.getElem?_eq_getElem hi1').symm.trans hi1)⟩

private lemma getElem?_insertAfter_mid {α : Type*} (p C s : List α) (x : α) (ic : ℕ)
    (hic : ic < C.length) :
    (p ++ x :: (C ++ s))[p.length + 1 + ic]? = C[ic]? := by
  rw [List.getElem?_append_right (by omega)]
  have hidx : p.length + 1 + ic - p.length = ic + 1 := by omega
  rw [hidx, List.getElem?_cons_succ, List.getElem?_append_left hic]

private lemma getElem?_insertAfter_right {α : Type*} (p C s : List α) (x : α) (iv : ℕ) :
    (p ++ x :: (C ++ s))[p.length + 1 + C.length + iv]? = s[iv]? := by
  rw [List.getElem?_append_right (by omega)]
  have hidx1 : p.length + 1 + C.length + iv - p.length = (C.length + iv) + 1 := by omega
  rw [hidx1, List.getElem?_cons_succ, List.getElem?_append_right (by omega)]
  have hidx2 : C.length + iv - C.length = iv := by omega
  rw [hidx2]

lemma listLt_insertAfter_left_of_mem {α : Type*} [DecidableEq α] {L C : List α} {x u c : α}
    (hnd : L.Nodup) (hx : x ∈ L) (hux : listLe L u x) (hc : c ∈ C) :
    listLt (insertAfter L x C) u c := by
  obtain ⟨p, s, rfl⟩ := List.append_of_mem hx
  rw [insertAfter_eq_of_eq_append hnd rfl, listLt_iff_getElem?]
  obtain ⟨ic, hic, rfl⟩ := List.getElem_of_mem hc
  have hex : ∃ iu ≤ p.length, (p ++ x :: (C ++ s))[iu]? = some u := by
    rcases hux with ⟨i, j, hi, hj, rfl, hjx, hij⟩ | rfl
    · have hpx : (p ++ x :: s)[p.length]'(by simp) = x := by simp
      have hj_eq : j = p.length := (List.Nodup.getElem_inj_iff hnd).mp (hjx.trans hpx.symm)
      have hip : i < p.length := by omega
      exact ⟨i, hip.le, by
        rw [List.getElem?_append_left hip, List.getElem_append_left hip,
          List.getElem?_eq_getElem hip]⟩
    · exact ⟨p.length, le_rfl, by simp⟩
  rcases hex with ⟨iu, hiu_le, hiu_eq⟩
  refine ⟨iu, p.length + 1 + ic, hiu_eq, ?_, by omega⟩
  rw [getElem?_insertAfter_mid p C s x ic hic, List.getElem?_eq_getElem hic]

lemma listLt_insertAfter_right_of_mem {α : Type*} [DecidableEq α] {L C : List α} {x c v : α}
    (hnd : L.Nodup) (hxv : listLt L x v) (hc : c ∈ C) :
    listLt (insertAfter L x C) c v := by
  obtain ⟨p, s, rfl⟩ := List.append_of_mem hxv.mem_left
  rw [insertAfter_eq_of_eq_append hnd rfl, listLt_iff_getElem?]
  obtain ⟨ic, hic, rfl⟩ := List.getElem_of_mem hc
  rcases hxv with ⟨i, j, hi, hj, hix, rfl, hij⟩
  have hpx : (p ++ x :: s)[p.length]'(by simp) = x := by simp
  have hi_eq : i = p.length := (List.Nodup.getElem_inj_iff hnd).mp (hix.trans hpx.symm)
  obtain ⟨iv, rfl⟩ : ∃ iv, j = p.length + 1 + iv := ⟨j - (p.length + 1), by omega⟩
  have hv_eq : s[iv]? = some (p ++ x :: s)[p.length + 1 + iv] := by
    rw [← List.getElem?_eq_getElem hj, List.getElem?_append_right (by omega)]
    have hidx : p.length + 1 + iv - p.length = iv + 1 := by omega
    rw [hidx, List.getElem?_cons_succ]
  refine ⟨p.length + 1 + ic, p.length + 1 + C.length + iv, ?_, ?_, by omega⟩
  · rw [getElem?_insertAfter_mid p C s x ic hic, List.getElem?_eq_getElem hic]
  · rw [getElem?_insertAfter_right p C s x iv, hv_eq]

lemma listSucc_insertAfter_self {α : Type*} [DecidableEq α] {L C : List α} {x : α}
    (hnd : L.Nodup) (hx : x ∈ L) (hc : C ≠ []) :
    listSucc (insertAfter L x C) x (C.head hc) := by
  obtain ⟨p, s, rfl⟩ := List.append_of_mem hx
  rw [insertAfter_eq_of_eq_append hnd rfl, listSucc_iff_getElem?]
  have hlenC : 0 < C.length := List.length_pos_of_ne_nil hc
  refine ⟨p.length, by simp, ?_⟩
  have h1 := getElem?_insertAfter_mid p C s x 0 hlenC
  rw [Nat.add_zero] at h1
  rw [h1, List.getElem?_eq_getElem hlenC, List.head_eq_getElem]

lemma listSucc_insertAfter_last {α : Type*} [DecidableEq α] {L C : List α} {x y : α}
    (hnd : L.Nodup) (hxy : listSucc L x y) (hc : C ≠ []) :
    listSucc (insertAfter L x C) (C.getLast hc) y := by
  obtain ⟨p, s, rfl⟩ := List.append_of_mem hxy.listLt.mem_left
  rw [insertAfter_eq_of_eq_append hnd rfl, listSucc_iff_getElem?]
  rcases hxy with ⟨i, hi, hix, rfl⟩
  have hpx : (p ++ x :: s)[p.length]'(by simp) = x := by simp
  have hi_eq : i = p.length := (List.Nodup.getElem_inj_iff hnd).mp (hix.trans hpx.symm)
  have hs0 : s[0]? = some (p ++ x :: s)[i + 1] := by
    rw [← List.getElem?_eq_getElem hi, hi_eq, List.getElem?_append_right (by omega)]
    have hidx : p.length + 1 - p.length = 1 := by omega
    rw [hidx, List.getElem?_cons_succ]
  have hlenC : 0 < C.length := List.length_pos_of_ne_nil hc
  refine ⟨p.length + C.length, ?_, ?_⟩
  · have hidx : p.length + C.length = p.length + 1 + (C.length - 1) := by omega
    rw [hidx, getElem?_insertAfter_mid p C s x (C.length - 1) (by omega),
      List.getElem?_eq_getElem (by omega), List.getLast_eq_getElem hc]
  · have hidx : p.length + C.length + 1 = p.length + 1 + C.length + 0 := by omega
    rw [hidx, getElem?_insertAfter_right p C s x 0, hs0]

lemma listSucc_insertAfter_of_ne {α : Type*} [DecidableEq α] {L C : List α} {x u v : α}
    (hnd : L.Nodup) (huv : listSucc L u v) (hux : u ≠ x) :
    listSucc (insertAfter L x C) u v := by
  by_cases hx : x ∈ L
  · obtain ⟨p, s, rfl⟩ := List.append_of_mem hx
    rw [insertAfter_eq_of_eq_append hnd rfl, listSucc_iff_getElem?]
    obtain ⟨i, hui, hvi⟩ := listSucc_iff_getElem?.mp huv
    rcases lt_trichotomy i p.length with hip | rfl | hip
    · refine ⟨i, ?_, ?_⟩
      · rwa [List.getElem?_append_left hip, ← List.getElem?_append_left hip]
      · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hip) with hip1 | hip1
        · have hip1' : i + 1 = p.length := hip1
          rw [hip1'] at hvi ⊢; simpa using hvi
        · rwa [List.getElem?_append_left hip1, ← List.getElem?_append_left hip1]
    · exfalso; apply hux
      have h1 : (p ++ x :: s)[p.length]? = some x := by simp
      exact Option.some.inj (hui.symm.trans h1)
    · obtain ⟨j, rfl⟩ : ∃ j, i = p.length + 1 + j := ⟨i - (p.length + 1), by omega⟩
      have hus : s[j]? = some u := by
        rw [← hui, List.getElem?_append_right (by omega)]
        have hidx : p.length + 1 + j - p.length = j + 1 := by omega
        rw [hidx, List.getElem?_cons_succ]
      have hvs : s[j + 1]? = some v := by
        rw [← hvi, List.getElem?_append_right (by omega)]
        have hidx : p.length + 1 + j + 1 - p.length = (j + 1) + 1 := by omega
        rw [hidx, List.getElem?_cons_succ]
      refine ⟨p.length + 1 + C.length + j, ?_, ?_⟩
      · rw [getElem?_insertAfter_right p C s x j, hus]
      · have hidx : p.length + 1 + C.length + j + 1 = p.length + 1 + C.length + (j + 1) := by omega
        rw [hidx, getElem?_insertAfter_right p C s x (j + 1), hvs]
  · rw [insertAfter_of_not_mem hx]; exact huv

lemma isChain_insertAfter {α : Type*} [DecidableEq α] {R : α → α → Prop}
    {L C : List α} {x : α} (hL : L.IsChain R) (hC : C.IsChain R)
    (hhead : ∀ hc : C ≠ [], R x (C.head hc))
    (hlast : ∀ (hc : C ≠ []) (y : α), listSucc L x y → R (C.getLast hc) y) :
    (insertAfter L x C).IsChain R := by
  induction L with
  | nil => simp
  | cons a t ih =>
    rw [insertAfter_cons]
    split_ifs with hax
    · subst hax
      rcases C with _ | ⟨c₀, C'⟩
      · simpa using hL
      · have hc : c₀ :: C' ≠ [] := List.cons_ne_nil c₀ C'
        have hCt : ((c₀ :: C') ++ t).IsChain R := by
          rw [List.isChain_append]
          refine ⟨hC, hL.of_cons, fun u hu v hv ↦ ?_⟩
          rw [List.getLast?_eq_some_getLast hc, Option.mem_some_iff] at hu
          subst hu
          cases t with
          | nil => simp at hv
          | cons y t' =>
            simp only [List.head?_cons, Option.mem_some_iff] at hv
            subst hv
            exact hlast hc y ⟨0, by simp, rfl, rfl⟩
        rw [List.isChain_cons]
        refine ⟨fun b hb ↦ ?_, hCt⟩
        simp only [List.cons_append, List.head?_cons, Option.mem_some_iff] at hb
        subst hb
        exact hhead hc
    · rw [List.isChain_cons]
      refine ⟨fun b hb ↦ ?_, ih hL.of_cons (fun hc y hy ↦ ?_)⟩
      · rw [head?_insertAfter] at hb
        exact (List.isChain_cons.mp hL).1 b hb
      · rcases hy with ⟨i, hi, rfl, rfl⟩
        exact hlast hc _ ⟨i + 1, Nat.succ_lt_succ hi, rfl, rfl⟩

lemma getLast_insertAfter {α : Type*} [DecidableEq α] {L C : List α} {x : α}
    (hnd : L.Nodup) (hne : L ≠ []) (hc : C ≠ []) :
    (insertAfter L x C).getLast ((insertAfter_eq_nil_iff L x C).not.mpr hne) =
      if L.getLast hne = x then C.getLast hc else L.getLast hne := by
  split_ifs with hlast
  · have hsplit : L = L.dropLast ++ x :: [] := by
      rw [← hlast]; exact (List.dropLast_append_getLast hne).symm
    have heq : insertAfter L x C = L ++ C := by
      rw [insertAfter_eq_of_eq_append hnd hsplit, List.append_nil]
      conv_rhs => rw [hsplit]
      simp [List.append_assoc]
    simp_rw [heq]
    exact List.getLast_append_of_ne_nil _ hc
  · by_cases hx : x ∈ L
    · obtain ⟨p, s, hsplit⟩ := List.append_of_mem hx
      have hs : s ≠ [] := by
        rintro rfl
        apply hlast
        simp_rw [hsplit]
        simp
      have heq : insertAfter L x C = (p ++ x :: C) ++ s := by
        rw [insertAfter_eq_of_eq_append hnd hsplit]
        simp [List.append_assoc]
      simp_rw [heq]
      rw [List.getLast_append_of_ne_nil _ hs]
      simp_rw [hsplit]
      rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil x s), List.getLast_cons hs]
    · simp_rw [insertAfter_of_not_mem hx]

end InsertAfter

/-! ### Cycle-Joining Predecessor and Inductive Construction -/

section CycleJoiningConstruction

/-- Cycle-joining predecessor `σ w 0^l` of a nonzero key-word `0^l (σ + 1) w` (returning `u`
when `u = 0^n`). -/
def predOfKey {k n : ℕ} [NeZero k] (u : DeBruijnVertex (Fin k) n) : DeBruijnVertex (Fin k) n :=
  if u = allZeroVertex (Fin k) n then u else
    DeBruijnVertex.mk
      ((lastOfKey u).val.mapIdx fun i a ↦
        if i = 0 then ⟨a.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le a.1 1) a.2⟩ else a)
      ((lastOfKey u).val.length_mapIdx.trans (lastOfKey u).length_val)

lemma predOfKey_def {k n : ℕ} [NeZero k] (u : DeBruijnVertex (Fin k) n) :
    predOfKey u =
      if u = allZeroVertex (Fin k) n then u else
        DeBruijnVertex.mk
          ((lastOfKey u).val.mapIdx fun i a ↦
            if i = 0 then ⟨a.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le a.1 1) a.2⟩ else a)
          ((lastOfKey u).val.length_mapIdx.trans (lastOfKey u).length_val) :=
  rfl

private lemma mapIdx_add_one_eq {α : Type*} (g : ℕ → α → α) :
    ∀ (k : ℕ) (xs : List α),
      xs.mapIdx (fun i a ↦ if i + k + 1 = 0 then g (i + k + 1) a else a) = xs
  | _, [] => rfl
  | k, x :: xs => by
    rw [List.mapIdx_cons, ite_eq_right (fun h ↦ absurd h (by omega))]
    congr 1
    simpa only [Nat.add_right_comm, Nat.add_assoc] using mapIdx_add_one_eq g (k + 1) xs

/-- Explicit word form of `predOfKey u` when `u = 0^l (σ + 1) w`. -/
lemma predOfKey_eq_of_eq_replicate_zero_cons {k n l : ℕ} [NeZero k]
    {u : DeBruijnVertex (Fin k) n} {σ : Fin k} {hσ : σ.1 + 1 < k} {w : List (Fin k)}
    (hu : u.val = List.replicate l 0 ++ ⟨σ.1 + 1, hσ⟩ :: w) :
    (predOfKey u).val = σ :: w ++ List.replicate l 0 := by
  have hne : u ≠ allZeroVertex (Fin k) n := fun h0 ↦ by
    have hmem : (⟨σ.1 + 1, hσ⟩ : Fin k) ∈ u.val := by simp [hu]
    rw [h0, val_allZeroVertex] at hmem
    have := congrArg Fin.val (List.eq_of_mem_replicate hmem)
    simp at this
  have hlast : (lastOfKey u).val = ⟨σ.1 + 1, hσ⟩ :: (w ++ List.replicate l 0) := by
    simpa only [List.cons_append] using lastOfKey_eq_of_eq_replicate_zero_cons hu
  rw [predOfKey_def, ite_eq_right (fun h ↦ absurd h hne), DeBruijnVertex.val_mk, hlast,
    List.mapIdx_cons]
  have htail := mapIdx_add_one_eq
    (fun (_ : ℕ) (a : Fin k) ↦ ⟨a.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le a.1 1) a.2⟩)
    0 (w ++ List.replicate l 0)
  simp only [Nat.add_zero] at htail
  rw [htail]
  simp only [↓reduceIte, Nat.add_sub_cancel, Fin.eta, List.cons_append]

/-- For `u = 0^l (σ + 1) w`, `predOfKey u` is a rotation of the decremented key-word `0^l σ w`. -/
lemma predOfKey_isRotation_decrease {k n l : ℕ} [NeZero k]
    {u : DeBruijnVertex (Fin k) n} {σ : Fin k} {hσ : σ.1 + 1 < k} {w : List (Fin k)}
    (hu : u.val = List.replicate l 0 ++ ⟨σ.1 + 1, hσ⟩ :: w) :
    let u' : DeBruijnVertex (Fin k) n :=
      DeBruijnVertex.mk (List.replicate l 0 ++ σ :: w) (by
        have := congrArg List.length hu
        simp only [u.length_val, List.length_append, List.length_replicate, List.length_cons]
          at this ⊢
        omega)
    rotateVertex u' l = predOfKey u ∧ IsRotation u' (predOfKey u) := by
  intro u'
  have hrot : rotateVertex u' l = predOfKey u := by
    ext1
    rw [val_rotateVertex, predOfKey_eq_of_eq_replicate_zero_cons hu]
    have h1 := List.rotate_append_length_eq (List.replicate l (0 : Fin k)) (σ :: w)
    simp only [List.length_replicate] at h1
    exact h1.trans List.cons_append
  exact ⟨hrot, ⟨l, hrot⟩⟩

/-- Every nonzero key-word `u` has `keyOfVertex NeZero.one_le (predOfKey u) <_{co-lex} u`. -/
lemma keyOfVertex_predOfKey_lt {n k : ℕ} [NeZero k]
    {u : DeBruijnVertex (Fin k) n} (hkey : IsKeyWord u) (hne : u ≠ allZeroVertex (Fin k) n) :
    vertexColexLT (keyOfVertex NeZero.one_le (predOfKey u)) u := by
  obtain ⟨σ, hσ, w, _, hu⟩ := exists_eq_replicate_zero_cons_of_ne_allZero hne
  have hlen : (List.replicate (leadingZeros u) (0 : Fin k) ++ ⟨σ.1 + 1, hσ⟩ :: w).length = n :=
    hu ▸ u.length_val
  let u₀ : DeBruijnVertex (Fin k) n :=
    DeBruijnVertex.mk (List.replicate (leadingZeros u) (0 : Fin k) ++ ⟨σ.1 + 1, hσ⟩ :: w) hlen
  have hu₀_eq : u₀ = u := DeBruijnVertex.ext hu.symm
  have hkey_mk : IsKeyWord u₀ := hu₀_eq ▸ hkey
  have hu'_key := isKeyWord_decrease_by_one (leadingZeros u) σ hσ w hlen hkey_mk
  have hrot := (predOfKey_isRotation_decrease hu).2
  have hkey_eq := keyOfVertex_eq_of_isKeyWord_of_isRotation NeZero.one_le hu'_key
    (isRotation_symm hrot)
  rw [hkey_eq, vertexColexLT_iff,
    colexLT_iff_exists_of_length_eq (by rw [DeBruijnVertex.length_val, u.length_val])]
  exact ⟨List.replicate (leadingZeros u) 0, List.replicate (leadingZeros u) 0, σ, ⟨σ.1 + 1, hσ⟩, w,
    rfl, hu, Fin.lt_def.mpr (Nat.lt_succ_self σ.1)⟩

/-- Directed de Bruijn edge from `predOfKey u` to `firstOfKey u` for every `u ≠ 0^n`. -/
lemma deBruijnAdj_predOfKey_firstOfKey {k n : ℕ} [NeZero k]
    {u : DeBruijnVertex (Fin k) n} (hne : u ≠ allZeroVertex (Fin k) n) :
    DeBruijnAdj (predOfKey u) (firstOfKey u) := by
  obtain ⟨σ, hσ, w, _, hu⟩ := exists_eq_replicate_zero_cons_of_ne_allZero hne
  refine ⟨w ++ List.replicate (leadingZeros u) 0, σ, ⟨σ.1 + 1, hσ⟩, ?_, ?_⟩
  · exact predOfKey_eq_of_eq_replicate_zero_cons hu
  · exact firstOfKey_eq_of_eq_replicate_zero_cons hu

/-- Any de Bruijn edge out of `predOfKey u` (`u ≠ 0^n`) also exits `lastOfKey u`. -/
lemma deBruijnAdj_lastOfKey_of_deBruijnAdj_predOfKey {k n : ℕ} [NeZero k]
    {u y : DeBruijnVertex (Fin k) n} (hne : u ≠ allZeroVertex (Fin k) n)
    (hadj : DeBruijnAdj (predOfKey u) y) :
    DeBruijnAdj (lastOfKey u) y := by
  obtain ⟨σ, hσ, w, _, hu⟩ := exists_eq_replicate_zero_cons_of_ne_allZero hne
  rcases hadj with ⟨x, a, b, hpred, hy⟩
  rw [predOfKey_eq_of_eq_replicate_zero_cons hu, List.cons_append, List.cons.injEq] at hpred
  refine ⟨w ++ List.replicate (leadingZeros u) 0, ⟨σ.1 + 1, hσ⟩, b, ?_, ?_⟩
  · exact lastOfKey_eq_of_eq_replicate_zero_cons hu
  · rw [hy, hpred.2]

/-- Auxiliary recursion computing the `m`-th stage `D_m` of the cycle-joining construction. -/
def cycleJoiningAux (n k : ℕ) [NeZero k] : ℕ → List (DeBruijnVertex (Fin k) n)
  | 0 => [allZeroVertex (Fin k) n]
  | m + 1 =>
    if h : m + 1 < keyWordCount n k then
      insertAfter (cycleJoiningAux n k m)
        (predOfKey (keyAt n k (m + 1) h)) (cycleAt n k (m + 1) h)
    else
      cycleJoiningAux n k m

lemma cycleJoiningAux_zero (n k : ℕ) [NeZero k] :
    cycleJoiningAux n k 0 = [allZeroVertex (Fin k) n] :=
  rfl

lemma cycleJoiningAux_succ_of_lt {n k m : ℕ} [NeZero k] (h : m + 1 < keyWordCount n k) :
    cycleJoiningAux n k (m + 1) =
      insertAfter (cycleJoiningAux n k m)
        (predOfKey (keyAt n k (m + 1) h)) (cycleAt n k (m + 1) h) := by
  simp [cycleJoiningAux, h]

/-- Stage `D_m` (`m < c(n, k)`) of the cycle-joining construction over `Fin k`. -/
def cycleJoiningStage (n k : ℕ) (_hn : 1 ≤ n) (hk : 1 ≤ k) (m : ℕ)
    (_hm : m < keyWordCount n k) : List (DeBruijnVertex (Fin k) n) :=
  @cycleJoiningAux n k ⟨Nat.ne_of_gt hk⟩ m

lemma cycleJoiningStage_def (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) (m : ℕ)
    (hm : m < keyWordCount n k) :
    cycleJoiningStage n k hn hk m hm =
      @cycleJoiningAux n k ⟨Nat.ne_of_gt hk⟩ m :=
  rfl

/-- Completed finite cycle-joining sequence `D(n, k) = D_{c(n, k) - 1}` (`1 ≤ n`, `1 ≤ k`). -/
def cycleJoiningSeq (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) : List (DeBruijnVertex (Fin k) n) :=
  cycleJoiningStage n k hn hk (keyWordCount n k - 1)
    (Nat.sub_lt (keyWordCount_pos n k hk) Nat.one_pos)

lemma cycleJoiningSeq_def (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) :
    cycleJoiningSeq n k hn hk =
      cycleJoiningStage n k hn hk (keyWordCount n k - 1)
        (Nat.sub_lt (keyWordCount_pos n k hk) Nat.one_pos) :=
  rfl

private lemma cycleJoiningAux_invariants (n k : ℕ) [NeZero k] (hn : 1 ≤ n) :
    ∀ m, m < keyWordCount n k →
      (cycleJoiningAux n k m).Nodup ∧
      (∀ u : DeBruijnVertex (Fin k) n,
        u ∈ cycleJoiningAux n k m ↔ ∃ i ≤ m, ∃ hi : i < keyWordCount n k, u ∈ cycleAt n k i hi) ∧
      (cycleJoiningAux n k m).head? = some (allZeroVertex (Fin k) n) ∧
      (cycleJoiningAux n k m).IsChain DeBruijnAdj ∧
      (∃ hne : cycleJoiningAux n k m ≠ [],
        ∃ σ : Fin k, (cycleJoiningAux n k m).getLast hne =
          DeBruijnVertex.mk (σ :: List.replicate (n - 1) 0) (by simp; omega)) := by
  have hk : 1 ≤ k := NeZero.one_le
  intro m
  induction m with
  | zero =>
    intro hm0
    refine ⟨List.nodup_singleton _, fun u ↦ ?_, rfl, List.isChain_singleton _,
      List.cons_ne_nil _ _, 0, ?_⟩
    · rw [cycleJoiningAux_zero, List.mem_singleton]
      constructor
      · rintro rfl
        refine ⟨0, le_rfl, hm0, ?_⟩
        rw [cycleAt_def, keyAt_zero_allZeroVertex, cycleOfKey_allZeroVertex k n hn]
        exact List.mem_singleton.mpr rfl
      · rintro ⟨i, hi0, _, hu⟩
        obtain rfl : i = 0 := Nat.le_zero.mp hi0
        rw [cycleAt_def, keyAt_zero_allZeroVertex, cycleOfKey_allZeroVertex k n hn,
          List.mem_singleton] at hu
        exact hu
    · ext1
      simp only [cycleJoiningAux_zero, List.getLast_singleton, val_allZeroVertex,
        DeBruijnVertex.val_mk]
      rcases n with _ | n'
      · omega
      · rfl
  | succ m ih =>
    intro hm1
    have hm : m < keyWordCount n k := Nat.lt_of_succ_lt hm1
    rcases ih hm with ⟨hnd, hmem, hhead, hch, hne, σ, hlast⟩
    rw [cycleJoiningAux_succ_of_lt hm1]
    set keyM := keyAt n k (m + 1) hm1
    set predM := predOfKey keyM
    set cycM := cycleAt n k (m + 1) hm1
    have hkeyM_ne : keyM ≠ allZeroVertex (Fin k) n := by
      intro heq
      have h0 : keyAt n k (m + 1) hm1 = keyAt n k 0 (keyWordCount_pos n k hk) := by
        rw [keyAt_zero_allZeroVertex]; exact heq
      have hidx := (keyAt_eq_iff hm1 (keyWordCount_pos n k hk)).mp h0
      omega
    have hpred_mem : predM ∈ cycleJoiningAux n k m := by
      have hlt : vertexColexLT (keyOfVertex hk predM) keyM :=
        keyOfVertex_predOfKey_lt (isKeyWord_keyAt n k (m + 1) hm1) hkeyM_ne
      have hmem_list : keyOfVertex hk predM ∈ keyWordList n k :=
        mem_keyWordList_iff.mpr (keyOfVertex_isKeyWord hk predM)
      obtain ⟨i, hi, hi_eq⟩ := List.getElem_of_mem hmem_list
      have hi_lt : i < m + 1 := by
        rw [← hi_eq] at hlt
        exact (vertexColexLT_keyAt_iff hi hm1).mp hlt
      refine (hmem predM).mpr ⟨i, Nat.lt_succ_iff.mp hi_lt, hi, ?_⟩
      rw [mem_cycleAt_iff_keyOfVertex hn predM i hi]
      exact hi_eq.symm
    have hdisj : ∀ u ∈ cycM, u ∉ cycleJoiningAux n k m := by
      intro u huC huD
      obtain ⟨i, him, hi, huCi⟩ := (hmem u).mp huD
      rw [mem_cycleAt_iff_keyOfVertex hn u (m + 1) hm1] at huC
      rw [mem_cycleAt_iff_keyOfVertex hn u i hi] at huCi
      have hidx := (keyAt_eq_iff hm1 hi).mp (huC.symm.trans huCi)
      omega
    have hcyc_ne : cycM ≠ [] := cycleOfKey_ne_nil hn keyM
    have hnd_succ : (insertAfter (cycleJoiningAux n k m) predM cycM).Nodup :=
      nodup_insertAfter hnd (cycleOfKey_nodup keyM) hdisj
    refine ⟨hnd_succ, fun u ↦ ?_, ?_, ?_, ?_⟩
    · rw [mem_insertAfter hpred_mem, hmem u]
      constructor
      · rintro (⟨i, him, hi, hu⟩ | hu)
        · exact ⟨i, Nat.le_succ_of_le him, hi, hu⟩
        · exact ⟨m + 1, le_rfl, hm1, hu⟩
      · rintro ⟨i, him1, hi, hu⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp (Nat.lt_succ_of_le him1) with him | rfl
        · exact Or.inl ⟨i, Nat.lt_succ_iff.mp him, hi, hu⟩
        · exact Or.inr hu
    · rw [head?_insertAfter, hhead]
    · refine isChain_insertAfter hch (isChain_cycleOfKey hn keyM) (fun hc ↦ ?_) (fun hc y hy ↦ ?_)
      · have hhd : cycM.head hc = firstOfKey keyM := by
          have hhd_opt : cycM.head? = some (firstOfKey keyM) := head?_cycleOfKey hn keyM
          rw [List.head?_eq_some_head hc, Option.some.injEq] at hhd_opt
          exact hhd_opt
        rw [hhd]
        exact deBruijnAdj_predOfKey_firstOfKey hkeyM_ne
      · have hgl : cycM.getLast hc = lastOfKey keyM := getLast_cycleOfKey keyM hc
        rw [hgl]
        exact deBruijnAdj_lastOfKey_of_deBruijnAdj_predOfKey hkeyM_ne
          (hy.deBruijnAdj hch)
    · have hne_succ : insertAfter (cycleJoiningAux n k m) predM cycM ≠ [] :=
        (insertAfter_eq_nil_iff _ _ _).not.mpr hne
      refine ⟨hne_succ, ?_⟩
      rw [getLast_insertAfter hnd hne hcyc_ne]
      split_ifs with hlast_eq
      · change ∃ σ, (cycleOfKey keyM).getLast hcyc_ne = _
        rw [getLast_cycleOfKey keyM hcyc_ne]
        obtain ⟨τ, hτ, w, _, hkeyM_eq⟩ := exists_eq_replicate_zero_cons_of_ne_allZero hkeyM_ne
        have hpred_eq : (predOfKey keyM).val = τ :: w ++ List.replicate (leadingZeros keyM) 0 :=
          predOfKey_eq_of_eq_replicate_zero_cons hkeyM_eq
        have hval_eq : τ :: w ++ List.replicate (leadingZeros keyM) 0 =
            σ :: List.replicate (n - 1) 0 := by
          have h1 := congrArg DeBruijnVertex.val (hlast.symm.trans hlast_eq)
          simpa only [predM, DeBruijnVertex.val_mk, hpred_eq] using h1.symm
        have hw_nil : w = [] := by
          by_contra hw_ne
          have hkeyM_ne_nil : keyM.val ≠ [] := fun h0 ↦ by
            have := congrArg List.length h0
            rw [keyM.length_val, List.length_nil] at this
            omega
          have hlast_nz := getLast_ne_zero_of_isKeyWord
            (isKeyWord_keyAt n k (m + 1) hm1) hkeyM_ne hkeyM_ne_nil
          have hlast_key : keyM.val.getLast hkeyM_ne_nil = w.getLast hw_ne := by
            have hassoc : keyM.val =
                (List.replicate (leadingZeros keyM) 0 ++ [⟨τ.1 + 1, hτ⟩]) ++ w := by
              rw [hkeyM_eq, List.append_assoc, List.singleton_append]
            simp_rw [hassoc]
            exact List.getLast_append_of_ne_nil _ hw_ne
          have hmem_w : w.getLast hw_ne ∈ List.replicate (n - 1) (0 : Fin k) := by
            have htail := (List.cons.inj hval_eq).2
            rw [← htail]
            exact List.mem_append_left _ (List.getLast_mem hw_ne)
          exact hlast_nz (hlast_key.trans (List.eq_of_mem_replicate hmem_w))
        subst hw_nil
        have hl_eq : leadingZeros keyM = n - 1 := by
          have htail := (List.cons.inj hval_eq).2
          simpa using congrArg List.length htail
        refine ⟨⟨τ.1 + 1, hτ⟩, ?_⟩
        ext1
        rw [lastOfKey_eq_of_eq_replicate_zero_cons hkeyM_eq, hl_eq]
        rfl
      · exact ⟨σ, hlast⟩

lemma cycleJoiningStage_nodup (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) (m : ℕ)
    (hm : m < keyWordCount n k) : (cycleJoiningStage n k hn hk m hm).Nodup :=
  have : NeZero k := ⟨Nat.ne_of_gt hk⟩
  (cycleJoiningAux_invariants n k hn m hm).1

lemma mem_cycleJoiningStage_iff (n k : ℕ) [NeZero k] (hn : 1 ≤ n) (m : ℕ)
    (hm : m < keyWordCount n k) (u : DeBruijnVertex (Fin k) n) :
    u ∈ cycleJoiningStage n k hn NeZero.one_le m hm ↔
      ∃ i ≤ m, ∃ hi : i < keyWordCount n k, u ∈ cycleAt n k i hi :=
  (cycleJoiningAux_invariants n k hn m hm).2.1 u

lemma head?_cycleJoiningStage (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) (m : ℕ)
    (hm : m < keyWordCount n k) :
    (cycleJoiningStage n k hn hk m hm).head? =
      some (DeBruijnVertex.mk (List.replicate n ⟨0, hk⟩) List.length_replicate) := by
  have : NeZero k := ⟨Nat.ne_of_gt hk⟩
  have h := (cycleJoiningAux_invariants n k hn m hm).2.2.1
  rw [cycleJoiningStage_def, h]
  rfl

lemma isChain_cycleJoiningStage (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) (m : ℕ)
    (hm : m < keyWordCount n k) :
    (cycleJoiningStage n k hn hk m hm).IsChain DeBruijnAdj :=
  have : NeZero k := ⟨Nat.ne_of_gt hk⟩
  (cycleJoiningAux_invariants n k hn m hm).2.2.2.1

lemma predOfKey_mem_cycleJoiningStage (n k : ℕ) [NeZero k] (hn : 1 ≤ n) (m : ℕ)
    (hm : m + 1 < keyWordCount n k) :
    predOfKey (keyAt n k (m + 1) hm) ∈
      cycleJoiningStage n k hn NeZero.one_le m (Nat.lt_of_succ_lt hm) := by
  have hk : 1 ≤ k := NeZero.one_le
  set keyM := keyAt n k (m + 1) hm
  set predM := predOfKey keyM
  have hkeyM_ne : keyM ≠ allZeroVertex (Fin k) n := fun heq ↦ by
    have h0 : keyAt n k (m + 1) hm = keyAt n k 0 (keyWordCount_pos n k hk) := by
      rw [keyAt_zero_allZeroVertex]; exact heq
    have hidx := (keyAt_eq_iff hm (keyWordCount_pos n k hk)).mp h0
    omega
  have hlt : vertexColexLT (keyOfVertex hk predM) keyM :=
    keyOfVertex_predOfKey_lt (isKeyWord_keyAt n k (m + 1) hm) hkeyM_ne
  obtain ⟨i, hi, hi_eq⟩ := List.getElem_of_mem
    (mem_keyWordList_iff.mpr (keyOfVertex_isKeyWord hk predM))
  have hi_lt : i < m + 1 := by
    rw [← hi_eq] at hlt
    exact (vertexColexLT_keyAt_iff hi hm).mp hlt
  refine (mem_cycleJoiningStage_iff n k hn m (Nat.lt_of_succ_lt hm) predM).mpr
    ⟨i, Nat.lt_succ_iff.mp hi_lt, hi, ?_⟩
  exact (mem_cycleAt_iff_keyOfVertex hn predM i hi).mpr hi_eq.symm

lemma listLt_cycleJoiningAux_mono {n k : ℕ} [NeZero k] (m₁ m₂ : ℕ) (hle : m₁ ≤ m₂)
    {u v : DeBruijnVertex (Fin k) n} (h : listLt (cycleJoiningAux n k m₁) u v) :
    listLt (cycleJoiningAux n k m₂) u v := by
  induction hle with
  | refl => exact h
  | @step m₂ _ ih =>
    rw [cycleJoiningAux]
    split_ifs
    · exact listLt_insertAfter_of_listLt ih
    · exact ih

private lemma isKeyWord_replicate_zero_snoc (n k : ℕ) [NeZero k] (hn : 1 ≤ n) (a : Fin k) :
    IsKeyWord (DeBruijnVertex.mk (k := n) (List.replicate (n - 1) 0 ++ [a])
      (by simp; omega)) := by
  let z : DeBruijnVertex (Fin k) n :=
    DeBruijnVertex.mk (k := n) (List.replicate (n - 1) 0 ++ [a])
      (by simp; omega)
  change IsKeyWord z
  by_cases ha0 : a = 0
  · have hz : z = allZeroVertex (Fin k) n := by
      ext1
      simp only [z, DeBruijnVertex.val_mk, ha0]
      rw [← List.replicate_succ', Nat.sub_add_cancel hn]
      rfl
    rw [hz]
    exact isKeyWord_allZeroVertex k n
  · have ha_pos : 0 < a.1 := Nat.pos_of_ne_zero (fun h ↦ ha0 (Fin.ext h))
    intro r
    rw [← rotateVertex_mod z r]
    rcases Nat.eq_zero_or_pos (r % n) with hmod0 | hmod_pos
    · rw [hmod0, rotateVertex_zero]; exact vertexColexLE_refl z
    · set r' := r % n
      have hr'_lt : r' < n := Nat.mod_lt r hn
      have hr'_le : r' ≤ n - 1 := by omega
      have hsplit : List.replicate (n - 1) (0 : Fin k) =
          List.replicate r' 0 ++ List.replicate (n - 1 - r') 0 := by
        rw [← List.replicate_add, Nat.add_sub_cancel' hr'_le]
      have hrot_val : (rotateVertex z r').val =
          (List.replicate (n - 1 - r') 0 ++ [a]) ++ List.replicate r' 0 := by
        simp only [val_rotateVertex, z, DeBruijnVertex.val_mk, hsplit, List.append_assoc]
        have hrot := List.rotate_append_length_eq (List.replicate r' (0 : Fin k))
          (List.replicate (n - 1 - r') 0 ++ [a])
        simp only [List.length_replicate] at hrot
        rw [hrot, List.append_assoc]
      obtain ⟨r'', hr''⟩ := Nat.exists_eq_succ_of_ne_zero hmod_pos.ne'
      have hrep_r : List.replicate r' (0 : Fin k) =
          List.replicate r'' (0 : Fin k) ++ [0] := by
        rw [hr'', List.replicate_succ']
      refine Or.inl ((colexLT_iff_exists_of_length_eq
        (by rw [(rotateVertex z r').length_val, z.length_val])).mpr
        ⟨List.replicate (n - 1 - r') 0 ++ [a] ++ List.replicate r'' 0,
          List.replicate (n - 1) 0, 0, a, [],
          by simp [hrot_val, hrep_r, List.append_assoc], by simp [z],
          Fin.lt_def.mpr ha_pos⟩)

/-- `D(n, k)` is an `(n, k)`-De Bruijn sequence for every `1 ≤ n` and `1 ≤ k`. -/
theorem cycleJoiningSeq_isDeBruijnSeq (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) :
    IsDeBruijnSeq n k (cycleJoiningSeq n k hn hk) := by
  have : NeZero k := ⟨Nat.ne_of_gt hk⟩
  have hcnt : 0 < keyWordCount n k := keyWordCount_pos n k hk
  set lastIdx := keyWordCount n k - 1
  have hlastIdx : lastIdx < keyWordCount n k := Nat.sub_lt hcnt Nat.one_pos
  rcases cycleJoiningAux_invariants n k hn lastIdx hlastIdx with
    ⟨hnd, hmem, hhead, hch, _, σ, hlast⟩
  rw [cycleJoiningSeq_def, cycleJoiningStage_def]
  refine ⟨hnd, fun u ↦ ?_, hch, fun hne' ↦ ?_⟩
  · obtain ⟨i, ⟨hi, hu⟩, _⟩ := existsUnique_cycleAt_mem hn u
    exact (hmem u).mpr ⟨i, Nat.le_sub_one_of_lt hi, hi, hu⟩
  · have hlast_eq : (cycleJoiningAux n k lastIdx).getLast hne' =
        DeBruijnVertex.mk (σ :: List.replicate (n - 1) 0) (by simp; omega) := hlast
    have hhead_eq : (cycleJoiningAux n k lastIdx).head hne' = allZeroVertex (Fin k) n := by
      rw [List.head?_eq_some_head hne', Option.some.injEq] at hhead
      exact hhead
    rw [hlast_eq, hhead_eq]
    refine ⟨List.replicate (n - 1) 0, σ, 0, rfl, ?_⟩
    ext1
    simp only [val_allZeroVertex]
    rcases n with _ | n'
    · omega
    · simp [List.replicate_succ']

/-- `D(n, k)` ends in `(k - 1) 0^{n - 1}` for every `1 ≤ n` and `1 ≤ k`. -/
theorem cycleJoiningSeq_getLast (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k)
    (hne : cycleJoiningSeq n k hn hk ≠ []) :
    (cycleJoiningSeq n k hn hk).getLast hne =
      DeBruijnVertex.mk (⟨k - 1, by omega⟩ :: List.replicate (n - 1) ⟨0, hk⟩)
        (by simp; omega) := by
  have : NeZero k := ⟨Nat.ne_of_gt hk⟩
  have hcnt : 0 < keyWordCount n k := keyWordCount_pos n k hk
  set lastIdx := keyWordCount n k - 1
  have hlastIdx : lastIdx < keyWordCount n k := Nat.sub_lt hcnt Nat.one_pos
  rcases cycleJoiningAux_invariants n k hn lastIdx hlastIdx with
    ⟨hnd, _, _, _, _, σ, hlast⟩
  have hne' : cycleJoiningAux n k lastIdx ≠ [] := hne
  have hlast_eq : (cycleJoiningAux n k lastIdx).getLast hne' =
      DeBruijnVertex.mk (σ :: List.replicate (n - 1) 0) (by simp; omega) := hlast
  have hσ_eq : σ = ⟨k - 1, by omega⟩ := by
    by_contra hne_σ
    have hσ_lt : σ.1 + 1 < k := by
      have h1 : σ.1 ≠ k - 1 := fun h ↦ hne_σ (Fin.ext h)
      omega
    let u : DeBruijnVertex (Fin k) n :=
      DeBruijnVertex.mk (List.replicate (n - 1) 0 ++ [⟨σ.1 + 1, hσ_lt⟩]) (by simp; omega)
    have hu_key : IsKeyWord u := isKeyWord_replicate_zero_snoc n k hn ⟨σ.1 + 1, hσ_lt⟩
    obtain ⟨r, hr, hr_eq⟩ := List.getElem_of_mem (mem_keyWordList_iff.mpr hu_key)
    have hr_pos : 0 < r := by
      by_contra hr0
      obtain rfl : r = 0 := by omega
      have h0 : u = allZeroVertex (Fin k) n := by
        rw [← hr_eq]; exact keyAt_zero_allZeroVertex n k
      have hmem_last : (⟨σ.1 + 1, hσ_lt⟩ : Fin k) ∈ u.val := by simp [u]
      rw [h0, val_allZeroVertex] at hmem_last
      have := congrArg Fin.val (List.eq_of_mem_replicate hmem_last)
      simp at this
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr_pos.ne'
    have hpred_eq : predOfKey (keyAt n k (m + 1) hr) =
        DeBruijnVertex.mk (σ :: List.replicate (n - 1) 0) (by simp; omega) := by
      have hu_val : (keyAt n k (m + 1) hr).val =
          List.replicate (n - 1) 0 ++ ⟨σ.1 + 1, hσ_lt⟩ :: [] := by
        change (keyWordList n k)[m + 1].val = _
        rw [hr_eq]
        rfl
      ext1
      exact predOfKey_eq_of_eq_replicate_zero_cons hu_val
    have hpred_mem := predOfKey_mem_cycleJoiningStage n k hn m hr
    rw [cycleJoiningStage_def, hpred_eq] at hpred_mem
    have hnd_m := (cycleJoiningAux_invariants n k hn m (Nat.lt_of_succ_lt hr)).1
    have hcyc_ne := cycleOfKey_ne_nil hn (keyAt n k (m + 1) hr)
    have hsucc : listSucc (cycleJoiningAux n k (m + 1))
        (DeBruijnVertex.mk (σ :: List.replicate (n - 1) 0) (by simp; omega))
        ((cycleAt n k (m + 1) hr).head hcyc_ne) := by
      rw [cycleJoiningAux_succ_of_lt hr, hpred_eq]
      exact listSucc_insertAfter_self hnd_m hpred_mem hcyc_ne
    have hlt_last : listLt (cycleJoiningAux n k lastIdx)
        (DeBruijnVertex.mk (σ :: List.replicate (n - 1) 0) (by simp; omega))
        ((cycleAt n k (m + 1) hr).head hcyc_ne) :=
      listLt_cycleJoiningAux_mono (m + 1) lastIdx (Nat.le_sub_one_of_lt hr) hsucc.listLt
    rcases hlt_last with ⟨i, j, hi, hj, hi_eq, _, hij⟩
    have hi_last : i = (cycleJoiningAux n k lastIdx).length - 1 := by
      rw [← hlast_eq, List.getLast_eq_getElem] at hi_eq
      exact (List.Nodup.getElem_inj_iff hnd).mp hi_eq
    omega
  change (cycleJoiningAux n k lastIdx).getLast hne' = _
  rw [hlast_eq, hσ_eq]
  rfl

private lemma listLt_cycleJoiningSeq_one_succ {k : ℕ} (hk : 1 ≤ k) (a : Fin k)
    (ha : a.1 + 1 < k) :
    listLt (cycleJoiningSeq 1 k le_rfl hk)
      (DeBruijnVertex.mk [a] rfl) (DeBruijnVertex.mk [⟨a.1 + 1, ha⟩] rfl) := by
  have : NeZero k := ⟨Nat.ne_of_gt hk⟩
  let u : DeBruijnVertex (Fin k) 1 := DeBruijnVertex.mk [⟨a.1 + 1, ha⟩] rfl
  have hu_key : IsKeyWord u := fun r ↦ by
    rw [← rotateVertex_mod u r, Nat.mod_one, rotateVertex_zero]
    exact vertexColexLE_refl u
  obtain ⟨r, hr, hr_eq⟩ := List.getElem_of_mem (mem_keyWordList_iff.mpr hu_key)
  have hr_pos : 0 < r := by
    by_contra hr0
    obtain rfl : r = 0 := by omega
    have h0 : u = allZeroVertex (Fin k) 1 := (hr_eq : keyAt 1 k 0 hr = u).symm.trans
      (keyAt_zero_allZeroVertex 1 k)
    have h1 := congrArg (fun x : DeBruijnVertex (Fin k) 1 ↦ x.val[0]?) h0
    simp only [u, DeBruijnVertex.val_mk, val_allZeroVertex, List.replicate,
      List.getElem?_cons_zero, Option.some.injEq, Fin.ext_iff, Fin.val_zero] at h1
    omega
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr_pos.ne'
  have hu_val : (keyAt 1 k (m + 1) hr).val = List.replicate 0 0 ++ ⟨a.1 + 1, ha⟩ :: [] := by
    change (keyWordList 1 k)[m + 1].val = _; rw [hr_eq]; rfl
  have hpred_eq : predOfKey (keyAt 1 k (m + 1) hr) = DeBruijnVertex.mk [a] rfl := by
    ext1; exact predOfKey_eq_of_eq_replicate_zero_cons hu_val
  have hcyc_ne : cycleAt 1 k (m + 1) hr ≠ [] :=
    cycleOfKey_ne_nil (le_rfl : 1 ≤ 1) (keyAt 1 k (m + 1) hr)
  have hhead_eq : (cycleAt 1 k (m + 1) hr).head hcyc_ne = u := by
    have hhd : (cycleAt 1 k (m + 1) hr).head? = some (firstOfKey (keyAt 1 k (m + 1) hr)) :=
      head?_cycleOfKey (Nat.one_pos : 0 < 1) (keyAt 1 k (m + 1) hr)
    rw [List.head?_eq_some_head hcyc_ne, Option.some.injEq] at hhd
    rw [hhd]; ext1; exact firstOfKey_eq_of_eq_replicate_zero_cons hu_val
  have hpred_mem := predOfKey_mem_cycleJoiningStage 1 k le_rfl m hr
  rw [cycleJoiningStage_def, hpred_eq] at hpred_mem
  have hnd_m := (cycleJoiningAux_invariants 1 k le_rfl m (Nat.lt_of_succ_lt hr)).1
  have hsucc : listSucc (cycleJoiningAux 1 k (m + 1)) (DeBruijnVertex.mk [a] rfl) u := by
    rw [cycleJoiningAux_succ_of_lt hr, hpred_eq, ← hhead_eq]
    exact listSucc_insertAfter_self hnd_m hpred_mem hcyc_ne
  rw [cycleJoiningSeq_def, cycleJoiningStage_def]
  exact listLt_cycleJoiningAux_mono (m + 1) (keyWordCount 1 k - 1) (Nat.le_sub_one_of_lt hr)
    hsucc.listLt

private lemma listLt_cycleJoiningSeq_one_of_lt {k : ℕ} (hk : 1 ≤ k) {a b : Fin k} (hab : a < b) :
    listLt (cycleJoiningSeq 1 k le_rfl hk)
      (DeBruijnVertex.mk [a] rfl) (DeBruijnVertex.mk [b] rfl) := by
  have hnd := (cycleJoiningSeq_isDeBruijnSeq 1 k le_rfl hk).1
  obtain ⟨d, hd⟩ : ∃ d : ℕ, b.1 = a.1 + (d + 1) := ⟨b.1 - a.1 - 1, by omega⟩
  induction d generalizing b with
  | zero =>
    have hb_eq : b = ⟨a.1 + 1, by omega⟩ := Fin.ext hd
    rw [hb_eq]
    exact listLt_cycleJoiningSeq_one_succ hk a (by omega)
  | succ d ih =>
    let b' : Fin k := ⟨a.1 + (d + 1), by omega⟩
    have h1 : listLt (cycleJoiningSeq 1 k le_rfl hk)
        (DeBruijnVertex.mk [a] rfl) (DeBruijnVertex.mk [b'] rfl) :=
      ih (Fin.lt_def.mpr (by change a.1 < a.1 + (d + 1); omega)) rfl
    have hb_eq : b = ⟨b'.1 + 1, by change a.1 + (d + 1) + 1 < k; omega⟩ :=
      Fin.ext (by change b.1 = a.1 + (d + 1) + 1; omega)
    rw [hb_eq]
    exact h1.trans hnd (listLt_cycleJoiningSeq_one_succ hk b' _)

private lemma singleton_lt_singleton_iff {k : ℕ} {a b : Fin k} :
    ([a] : List (Fin k)) < [b] ↔ a < b :=
  (List.lt_iff_lex_lt [a] [b]).trans
    ⟨fun h ↦ (by cases h with | rel hab => exact hab | cons h0 => nomatch h0), List.Lex.rel⟩

/-- For `n = 1`, the sequence ordering `listLt` in `D(1, k)` coincides with the natural ordering
on `Fin k`. -/
theorem listLt_cycleJoiningSeq_one_iff (k : ℕ) (hk : 1 ≤ k)
    {u v : DeBruijnVertex (Fin k) 1} :
    listLt (cycleJoiningSeq 1 k le_rfl hk) u v ↔ u.val < v.val := by
  have hu_singleton : ∃ a : Fin k, u = DeBruijnVertex.mk [a] rfl := by
    rcases hu : u.val with _ | ⟨a, _ | _⟩
    · exact absurd (hu ▸ u.length_val) (by simp)
    · exact ⟨a, DeBruijnVertex.ext hu⟩
    · exact absurd (hu ▸ u.length_val) (by simp)
  have hv_singleton : ∃ b : Fin k, v = DeBruijnVertex.mk [b] rfl := by
    rcases hv : v.val with _ | ⟨b, _ | _⟩
    · exact absurd (hv ▸ v.length_val) (by simp)
    · exact ⟨b, DeBruijnVertex.ext hv⟩
    · exact absurd (hv ▸ v.length_val) (by simp)
  obtain ⟨a, rfl⟩ := hu_singleton
  obtain ⟨b, rfl⟩ := hv_singleton
  have hnd := (cycleJoiningSeq_isDeBruijnSeq 1 k le_rfl hk).1
  rw [DeBruijnVertex.val_mk, DeBruijnVertex.val_mk, singleton_lt_singleton_iff]
  refine ⟨fun hlt ↦ ?_, listLt_cycleJoiningSeq_one_of_lt hk⟩
  rcases lt_trichotomy a b with hab | rfl | hba
  · exact hab
  · exact absurd hlt (listLt.irrefl hnd _)
  · exact absurd (listLt_cycleJoiningSeq_one_of_lt hk hba) (hlt.asymm hnd)

private lemma eq_of_perm_of_strict_pairwise {α : Type*} {R : α → α → Prop}
    (hasym : ∀ a b : α, R a b → ¬ R b a) :
    ∀ {l₁ l₂ : List α}, l₁.Pairwise R → l₂.Pairwise R → l₁.Perm l₂ → l₁ = l₂
  | [], _, _, _, hperm => hperm.nil_eq
  | _ :: _, [], _, _, hperm => by have h := hperm.length_eq; simp at h
  | a :: _, b :: _, h1, h2, hperm => by
    by_cases hab : a = b
    · subst hab; congr 1
      exact eq_of_perm_of_strict_pairwise hasym h1.of_cons h2.of_cons hperm.cons_inv
    · have ha_s := (List.mem_cons.mp (hperm.mem_iff.mp List.mem_cons_self)).resolve_left hab
      have hb_t :=
        (List.mem_cons.mp (hperm.symm.mem_iff.mp List.mem_cons_self)).resolve_left (Ne.symm hab)
      exact absurd (List.rel_of_pairwise_cons h2 ha_s)
        (hasym a b (List.rel_of_pairwise_cons h1 hb_t))

/-- Explicit evaluation of `D(1, k)`: the 1-word cycle-joining sequence enumerates `[k]` in
increasing natural order `0, 1, ..., k - 1`. -/
theorem cycleJoiningSeq_one (k : ℕ) (hk : 1 ≤ k) :
    cycleJoiningSeq 1 k le_rfl hk =
      (List.finRange k).map (fun a ↦ DeBruijnVertex.mk [a] rfl) := by
  set L₁ := cycleJoiningSeq 1 k le_rfl hk
  set L₂ := (List.finRange k).map (fun a : Fin k ↦ DeBruijnVertex.mk [a] rfl)
  have hDB := cycleJoiningSeq_isDeBruijnSeq 1 k le_rfl hk
  have hnd₂ : L₂.Nodup := (List.nodup_finRange k).map fun a b h ↦ by
    simpa using congrArg DeBruijnVertex.val h
  have hperm : L₁.Perm L₂ := (List.perm_ext_iff_of_nodup hDB.1 hnd₂).mpr fun u ↦ by
    refine ⟨fun _ ↦ ?_, fun _ ↦ hDB.2.1 u⟩
    rcases hu : u.val with _ | ⟨a, _ | _⟩
    · exact absurd (hu ▸ u.length_val) (by simp)
    · rw [show u = DeBruijnVertex.mk [a] rfl from DeBruijnVertex.ext hu]
      exact List.mem_map_of_mem (List.mem_finRange a)
    · exact absurd (hu ▸ u.length_val) (by simp)
  have hp₁ : L₁.Pairwise (fun u v ↦ u.val < v.val) :=
    List.pairwise_iff_getElem.mpr fun i j hi hj hij ↦
      (listLt_cycleJoiningSeq_one_iff k hk).mp ⟨i, j, hi, hj, rfl, rfl, hij⟩
  have hp₂ : L₂.Pairwise (fun u v ↦ u.val < v.val) :=
    List.pairwise_iff_getElem.mpr fun i j hi hj hij ↦ by
      simp only [L₂, List.getElem_map, List.getElem_finRange, DeBruijnVertex.val_mk,
        singleton_lt_singleton_iff]
      exact Fin.lt_def.mpr hij
  exact eq_of_perm_of_strict_pairwise (fun _ _ h1 h2 ↦ lt_asymm h1 h2) hp₁ hp₂ hperm

end CycleJoiningConstruction

end Papers.arxiv_2104_02999
