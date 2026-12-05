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

public import Papers.arxiv_2104_02999.NestingStructure

import Mathlib.Tactic.FinCases

/-!
# Correctness of the Cycle-Joining Construction for Reversed Prefer-Max

This module formalizes Section 3.4 (``) and the `(3, 3)` / `(3, 2)`
constructions (``, ``) of Amram, Rubin, and Weiss
(`arXiv:2104.02999v1`), proving `τ w < (τ + 1) w` in `D(n, k)` (`reverse_rule`), deducing
`D(n, k) = rev_Pmax(n, k)` (`cycleJoiningSeq_eq_revPrefMax`), and verifying the concrete `(3, 3)`
and `(3, 2)` examples.

## Main declarations

- `Papers.arxiv_2104_02999.reverse_rule`:
  Proposition (``): `τ w < (τ + 1) w` in `D(n, k)` for every
  `w : List (Fin k)` of length `n - 1` and `τ + 1 < k`.
- `Papers.arxiv_2104_02999.cycleJoiningSeq_eq_revPrefMax`:
  Theorem (``): `D(n, k) = rev_Pmax(n, k)` for `1 ≤ n` and
  `1 ≤ k`.
- `Papers.arxiv_2104_02999.exmpConstruction_3_3`:
  Example 7 (``): verification of the `11` key-words for `n = k = 3` and
  `D(3, 3) = rev_Pmax(3, 3)`.
- `Papers.arxiv_2104_02999.exmpConstruction_3_2`,
  `Papers.arxiv_2104_02999.exmpConstruction_3_2_prefix`:
  Figure 1 (``): explicit 8-word sequence `D(3, 2)` and its prefix
  embedding into `D(3, 3)` via `castSuccVertex`.

## Source correspondence

Corresponds to Example 7 (``), Figure 1 (``), and
Section 3.4 (``, ``,
``) of `Cycle-joining.tex`
(`arXiv:2104.02999v1`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2104_02999

/-! ### Word Combinatorics, Zero Stripping, and Co-Lexicographic Cancellation -/

section CorrectnessHelpers

private lemma keyAt_ne_allZero_of_pos {n k r : ℕ} [NeZero k] (hr0 : 0 < r)
    (hr : r < keyWordCount n k) : keyAt n k r hr ≠ allZeroVertex (Fin k) n := by
  intro heq
  have h0 : keyAt n k r hr = keyAt n k 0 (keyWordCount_pos n k NeZero.one_le) := by
    rw [keyAt_zero_allZeroVertex]; exact heq
  have hidx := (keyAt_eq_iff hr (keyWordCount_pos n k NeZero.one_le)).mp h0
  omega

private lemma ne_allZero_of_mem_ne_zero {k n : ℕ} [NeZero k]
    {u : DeBruijnVertex (Fin k) n} {a : Fin k} (ha : a ∈ u.val) (ha0 : a ≠ 0) :
    u ≠ allZeroVertex (Fin k) n := by
  intro h0; rw [h0, val_allZeroVertex] at ha; exact ha0 (List.eq_of_mem_replicate ha)

private lemma colexLT_append_right {α : Type*} [LinearOrder α] {u v s : List α}
    (h : colexLT u v) : colexLT (u ++ s) (v ++ s) := by
  rcases colexLT_iff_strictSuffix_or_exists.mp h with ⟨⟨t, ht⟩, hne⟩ |
      ⟨y₁, y₂, a, b, x, hu, hv, hab⟩
  · refine colexLT_iff_strictSuffix_or_exists.mpr (Or.inl ⟨⟨t, by rw [← List.append_assoc, ht]⟩,
      fun heq ↦ hne (List.append_cancel_right heq)⟩)
  · exact colexLT_iff_strictSuffix_or_exists.mpr (Or.inr ⟨y₁, y₂, a, b, x ++ s,
      by simp [hu, List.append_assoc], by simp [hv, List.append_assoc], hab⟩)

private lemma colexLE_of_append_right_le {α : Type*} [LinearOrder α] {u v s : List α}
    (h : colexLE (u ++ s) (v ++ s)) : colexLE u v := by
  rcases lt_trichotomy u.reverse v.reverse with hlt | heq | hgt
  · exact Or.inl (colexLT_iff_lt_reverse.mpr hlt)
  · exact Or.inr (List.reverse_injective heq)
  · have hlt_rev :=
      colexLT_iff_lt_reverse.mp (colexLT_append_right (s := s) (colexLT_iff_lt_reverse.mpr hgt))
    exact False.elim (not_le_of_gt hlt_rev (colexLE_iff_le_reverse.mp h))

private lemma not_colexLE_nonzero_zeros {k : ℕ} [NeZero k]
    (A B : List (Fin k)) (a : Fin k) (ha : a ≠ 0) (l j : ℕ) (hlj : l < j) :
    ¬ colexLE (A ++ a :: List.replicate l 0) (B ++ List.replicate j 0) := by
  have ha_pos : (0 : Fin k) < a := Fin.lt_def.mpr (Nat.pos_of_ne_zero (fun h ↦ ha (Fin.ext h)))
  have hrep : List.replicate j (0 : Fin k) =
      List.replicate (j - 1 - l) 0 ++ 0 :: List.replicate l 0 := by
    rw [← List.replicate_succ, ← List.replicate_add]; congr 1; omega
  have hlt : colexLT (B ++ List.replicate j 0) (A ++ a :: List.replicate l 0) :=
    colexLT_iff_strictSuffix_or_exists.mpr
      (Or.inr ⟨B ++ List.replicate (j - 1 - l) 0, A, 0, a, List.replicate l 0,
        by rw [hrep, List.append_assoc], rfl, ha_pos⟩)
  intro hle
  exact not_le_of_gt (colexLT_iff_lt_reverse.mp hlt) (colexLE_iff_le_reverse.mp hle)

private lemma eq_replicate_zero_append_not_head_zero {k : ℕ} [NeZero k] (xs : List (Fin k)) :
    ∃ (j : ℕ) (w : List (Fin k)),
      xs = List.replicate j 0 ++ w ∧ (w = [] ∨ ∃ h : w ≠ [], w.head h ≠ 0) := by
  induction xs with
  | nil => exact ⟨0, [], rfl, Or.inl rfl⟩
  | cons a t ih =>
    by_cases ha : a = 0
    · subst ha; obtain ⟨j, w, ht, hw⟩ := ih
      exact ⟨j + 1, w, by rw [ht, List.replicate_succ, List.cons_append], hw⟩
    · exact ⟨0, a :: t, rfl, Or.inr ⟨List.cons_ne_nil a t, by simp [ha]⟩⟩

private lemma eq_append_replicate_zero_of_head_ne_zero {k : ℕ} [NeZero k] {xs : List (Fin k)}
    (hne : xs ≠ []) (hh : xs.head hne ≠ 0) :
    ∃ (w : List (Fin k)) (i : ℕ) (hw : w ≠ []),
      xs = w ++ List.replicate i 0 ∧ w.head hw ≠ 0 ∧ w.getLast hw ≠ 0 := by
  obtain ⟨i, yr, hyr_eq, hyr⟩ := eq_replicate_zero_append_not_head_zero xs.reverse
  have hyr_ne : yr ≠ [] := by
    intro h0; rw [h0, List.append_nil] at hyr_eq
    have hxs_rep : xs = List.replicate i 0 := by
      simpa only [List.reverse_reverse, List.reverse_replicate] using congrArg List.reverse hyr_eq
    rcases i with _ | i'
    · exact hne (by simpa using hxs_rep)
    · exact hh (by simp [hxs_rep, List.replicate_succ])
  let w := yr.reverse
  have hw_ne : w ≠ [] := List.reverse_ne_nil_iff.mpr hyr_ne
  have hxs_eq : xs = w ++ List.replicate i 0 := by
    simpa only [List.reverse_reverse, List.reverse_append, List.reverse_replicate, w] using
      congrArg List.reverse hyr_eq
  have hw_last : w.getLast hw_ne ≠ 0 := by
    simpa only [w, List.getLast_reverse] using (hyr.resolve_left hyr_ne).2
  have hw_hd : w.head hw_ne ≠ 0 := by
    have hhd_eq : xs.head hne = w.head hw_ne := by
      simp_rw [hxs_eq]; exact List.head_append_of_ne_nil hw_ne
    rwa [← hhd_eq]
  exact ⟨w, i, hw_ne, hxs_eq, hw_hd, hw_last⟩

private lemma not_lt_of_replicate_zero_append_eq {k : ℕ} [NeZero k]
    {xs ys : List (Fin k)} {a b : ℕ} (hlt : a < b)
    (heq : List.replicate a 0 ++ xs = List.replicate b 0 ++ ys)
    (hxs : xs = [] ∨ ∃ h : xs ≠ [], xs.head h ≠ 0) : False := by
  have hrep : List.replicate b (0 : Fin k) =
      List.replicate a 0 ++ List.replicate (b - a) 0 := by
    rw [← List.replicate_add, Nat.add_sub_cancel' hlt.le]
  rw [hrep, List.append_assoc] at heq
  have hcancel := List.append_cancel_left heq
  obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.sub_pos_of_lt hlt).ne'
  rw [hd, List.replicate_succ, List.cons_append] at hcancel
  have hne_xs : xs ≠ [] := fun h0 ↦ by rw [h0] at hcancel; exact List.cons_ne_nil _ _ hcancel.symm
  exact (hxs.resolve_left hne_xs).2 (by simp_rw [hcancel]; exact List.head_cons)

private lemma eq_of_replicate_zero_append_eq {k : ℕ} [NeZero k]
    {xs ys : List (Fin k)} {a b : ℕ}
    (heq : List.replicate a 0 ++ xs = List.replicate b 0 ++ ys)
    (hxs : xs = [] ∨ ∃ h : xs ≠ [], xs.head h ≠ 0)
    (hys : ys = [] ∨ ∃ h : ys ≠ [], ys.head h ≠ 0) : a = b ∧ xs = ys := by
  have hab : a = b := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact not_lt_of_replicate_zero_append_eq hlt heq hxs
    · exact not_lt_of_replicate_zero_append_eq hgt heq.symm hys
  subst hab; exact ⟨rfl, List.append_cancel_left heq⟩

private lemma eq_of_append_replicate_zero_eq {k : ℕ} [NeZero k]
    {xs ys : List (Fin k)} {a b : ℕ}
    (heq : xs ++ List.replicate a 0 = ys ++ List.replicate b 0)
    (hxs : xs = [] ∨ ∃ h : xs ≠ [], xs.getLast h ≠ 0)
    (hys : ys = [] ∨ ∃ h : ys ≠ [], ys.getLast h ≠ 0) : xs = ys ∧ a = b := by
  have hrev : List.replicate a 0 ++ xs.reverse = List.replicate b 0 ++ ys.reverse := by
    simpa only [List.reverse_append, List.reverse_replicate] using congrArg List.reverse heq
  have hxs_rev : xs.reverse = [] ∨ ∃ h : xs.reverse ≠ [], xs.reverse.head h ≠ 0 := by
    rcases hxs with rfl | ⟨hne, hlast⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨List.reverse_ne_nil_iff.mpr hne, by simpa [List.head_reverse] using hlast⟩
  have hys_rev : ys.reverse = [] ∨ ∃ h : ys.reverse ≠ [], ys.reverse.head h ≠ 0 := by
    rcases hys with rfl | ⟨hne, hlast⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨List.reverse_ne_nil_iff.mpr hne, by simpa [List.head_reverse] using hlast⟩
  obtain ⟨hab, hxy_rev⟩ := eq_of_replicate_zero_append_eq hrev hxs_rev hys_rev
  exact ⟨List.reverse_injective hxy_rev, hab⟩

private def repList {α : Type*} (p : List α) : ℕ → List α
  | 0 => []
  | q + 1 => p ++ repList p q

private lemma repList_append_comm {α : Type*} (p : List α) :
    ∀ q : ℕ, repList p q ++ p = p ++ repList p q
  | 0 => by simp [repList]
  | q + 1 => by simp only [repList, List.append_assoc]; rw [repList_append_comm p q]

private lemma exists_repList_of_bracket_eq {k : ℕ} [NeZero k] (l : ℕ) (a : Fin k) :
    ∀ (n : ℕ) (x : List (Fin k)) (b : Fin k), x.length ≤ n →
      (hx : x ≠ []) → x.getLast hx ≠ 0 →
      [a] ++ List.replicate l 0 ++ x = x ++ List.replicate l 0 ++ [b] →
      b = a ∧ ∃ q : ℕ, x = repList ([a] ++ List.replicate l 0) q ++ [a]
  | 0, _, _, _, hx, _, _ => absurd (List.length_pos_of_ne_nil hx) (by omega)
  | n + 1, x, b, hlen, hx, hx_last, heq => by
    by_cases hle : x.length ≤ l + 1
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt (List.length_pos_of_ne_nil hx)) with hx1 | hx2
      · obtain ⟨c, rfl⟩ := List.length_eq_one_iff.mp hx1.symm
        have hhd : a = c := by simpa using congrArg List.head? heq
        have hgl : c = b := by
          have h1 := congrArg List.reverse heq
          simp only [List.reverse_append, List.reverse_singleton, List.singleton_append,
            List.cons.injEq] at h1
          exact h1.1
        subst hhd; exact ⟨hgl.symm, 0, rfl⟩
      · exfalso
        have hxm : x.length - 1 = (x.length - 2) + 1 := by omega
        have h1 : x.length - 2 < l := by omega
        have hget_eq : ([a] ++ List.replicate l 0 ++ x)[x.length - 1]? =
            (x ++ List.replicate l 0 ++ [b])[x.length - 1]? := by rw [heq]
        have hlhs0 : ([a] ++ List.replicate l 0 ++ x)[x.length - 1]? = some 0 := by
          rw [hxm, List.append_assoc, List.singleton_append, List.getElem?_cons_succ,
            List.getElem?_append_left (by simp only [List.length_replicate]; exact h1),
            List.getElem?_replicate]
          simp [h1]
        have hrhs_last : (x ++ List.replicate l 0 ++ [b])[x.length - 1]? = some (x.getLast hx) := by
          rw [List.append_assoc, List.getElem?_append_left (by omega),
            List.getLast_eq_getElem hx, List.getElem?_eq_getElem (by omega)]
        exact hx_last (Option.some.inj (hrhs_last.symm.trans (hget_eq.symm.trans hlhs0)))
    · have hl_lt : l + 1 < x.length := by omega
      let P : List (Fin k) := [a] ++ List.replicate l 0
      have hP_len : P.length = l + 1 := by simp [P]
      have htake : x.take (l + 1) = P := by
        have h1 := congrArg (List.take (l + 1)) heq
        rw [List.take_left' hP_len, List.append_assoc, List.take_append_of_le_length hl_lt.le]
          at h1
        exact h1.symm
      let x' := x.drop (l + 1)
      have hx_split : x = P ++ x' := by rw [← htake, List.take_append_drop]
      have hx'_ne : x' ≠ [] := fun h0 ↦ by
        have h1 := congrArg List.length hx_split
        simp only [h0, List.append_nil, hP_len] at h1; omega
      have hx'_len : x'.length ≤ n := by
        have h1 := congrArg List.length hx_split; rw [List.length_append, hP_len] at h1; omega
      have hx'_last : x'.getLast hx'_ne ≠ 0 := by
        have hgl : x.getLast hx = x'.getLast hx'_ne := by
          simp_rw [hx_split]; exact List.getLast_append_of_ne_nil _ hx'_ne
        rwa [← hgl]
      have heq' : P ++ x' = x' ++ List.replicate l 0 ++ [b] := List.append_cancel_left (by
        calc P ++ (P ++ x') = P ++ x := by rw [← hx_split]
          _ = x ++ List.replicate l 0 ++ [b] := heq
          _ = P ++ (x' ++ List.replicate l 0 ++ [b]) := by rw [hx_split]; simp [List.append_assoc])
      obtain ⟨rfl, q, hq⟩ :=
        exists_repList_of_bracket_eq l a n x' b hx'_len hx'_ne hx'_last heq'
      refine ⟨rfl, q + 1, ?_⟩
      simp only [hx_split, hq, repList, P, List.append_assoc]

end CorrectnessHelpers

/-! ### Proof of Proposition `reverse_rule` -/

section ReverseRule

private lemma keyAt_lt_of_pred_succ_mem {n k m r : ℕ} [NeZero k] (hn : 1 ≤ n)
    {hm : m < keyWordCount n k} {hr : r < keyWordCount n k}
    {w : List (Fin k)} {τ : Fin k} {hτ : τ.1 + 1 < k}
    {v u : DeBruijnVertex (Fin k) n} (hv_val : v.val = τ :: w)
    (hu_val : u.val = ⟨τ.1 + 1, hτ⟩ :: w)
    (hv_mem : v ∈ cycleAt n k m hm) (hu_mem : u ∈ cycleAt n k r hr) :
    m < r := by
  have hv_rot : IsRotation v (keyAt n k m hm) := by
    rw [cycleAt_def, mem_cycleOfKey_iff hn] at hv_mem; exact isRotation_symm hv_mem
  obtain ⟨s, hs, hs_eq⟩ := (isRotation_iff_lt (by omega : 0 < n)).mp hv_rot
  have hlt_vu : vertexColexLT (keyAt n k m hm) (rotateVertex u s) := by
    rw [← hs_eq, vertexColexLT_iff, colexLT_iff_exists_of_length_eq (by simp)]
    rcases s with _ | s'
    · exact ⟨[], [], τ, ⟨τ.1 + 1, hτ⟩, w, by simp [hv_val], by simp [hu_val],
        Fin.lt_def.mpr (Nat.lt_succ_self τ.1)⟩
    · have hs'_le : s' ≤ w.length := by
        have hv_len : (τ :: w).length = n := hv_val ▸ v.length_val
        simp only [List.length_cons] at hv_len; omega
      have hlen_take : (w.take s').length = s' := List.length_take_of_le hs'_le
      refine ⟨w.drop s', w.drop s', τ, ⟨τ.1 + 1, hτ⟩, w.take s', ?_, ?_,
          Fin.lt_def.mpr (Nat.lt_succ_self τ.1)⟩
      · rw [val_rotateVertex, hv_val]
        conv_lhs => rw [← List.take_append_drop s' w]
        have hrot := List.rotate_append_length_eq (τ :: w.take s') (w.drop s')
        simp only [List.length_cons, hlen_take] at hrot
        rw [show τ :: (w.take s' ++ w.drop s') = (τ :: w.take s') ++ w.drop s' from rfl, hrot]
      · rw [val_rotateVertex, hu_val]
        conv_lhs => rw [← List.take_append_drop s' w]
        have hrot := List.rotate_append_length_eq (⟨τ.1 + 1, hτ⟩ :: w.take s') (w.drop s')
        simp only [List.length_cons, hlen_take] at hrot
        rw [show ⟨τ.1 + 1, hτ⟩ :: (w.take s' ++ w.drop s') =
          (⟨τ.1 + 1, hτ⟩ :: w.take s') ++ w.drop s' from rfl, hrot]
  have hrot_u : IsRotation (keyAt n k r hr) (rotateVertex u s) := by
    rw [cycleAt_def, mem_cycleOfKey_iff hn] at hu_mem; exact isRotation_trans hu_mem ⟨s, rfl⟩
  obtain ⟨t, ht_eq⟩ := hrot_u
  have hle_uk : vertexColexLE (rotateVertex u s) (keyAt n k r hr) := by
    rw [← ht_eq]; exact isKeyWord_keyAt n k r hr t
  have hlt_kr : vertexColexLT (keyAt n k m hm) (keyAt n k r hr) := by
    rcases hle_uk with hlt' | heq'
    · exact vertexColexLT_trans hlt_vu hlt'
    · exact (DeBruijnVertex.ext heq') ▸ hlt_vu
  exact (vertexColexLT_keyAt_iff hm hr).mp hlt_kr

private lemma reverse_rule_of_eq_last {n k r : ℕ} [NeZero k] (hn : 1 ≤ n) (hk : 1 ≤ k)
    (hr0 : 0 < r) (hr : r < keyWordCount n k)
    {w : List (Fin k)} {τ : Fin k} {hτ : τ.1 + 1 < k}
    {v u : DeBruijnVertex (Fin k) n} (hv_val : v.val = τ :: w)
    (hu_val : u.val = ⟨τ.1 + 1, hτ⟩ :: w)
    (hu_last : u = lastOfKey (keyAt n k r hr)) :
    listLt (cycleJoiningSeq n k hn hk) v u := by
  have hnd := (cycleJoiningSeq_isDeBruijnSeq n k hn hk).1
  obtain ⟨σ, hσ, w', _, hkr_eq⟩ :=
    exists_eq_replicate_zero_cons_of_ne_allZero (keyAt_ne_allZero_of_pos hr0 hr)
  have hlast_val := lastOfKey_eq_of_eq_replicate_zero_cons hkr_eq
  rw [← hu_last, hu_val, List.cons_append, List.cons.injEq] at hlast_val
  have hστ : σ = τ := Fin.ext (by
    have h1 := congrArg Fin.val hlast_val.1; simp only at h1; omega)
  have hpred_eq : predOfKey (keyAt n k r hr) = v := by
    ext1
    rw [predOfKey_eq_of_eq_replicate_zero_cons hkr_eq, List.cons_append, hv_val, hστ,
      ← hlast_val.2]
  have hsucc := listSucc_cycleJoiningSeq_predOfKey_firstOfKey n k hn hr0 hr
  rw [hpred_eq] at hsucc
  exact listLt_of_listLt_of_listLe hnd hsucc.listLt (hu_last ▸ firstOfKey_le_lastOfKey hn hr)

private lemma immediatelyEmbedded_and_zero_of_isCycleEmbedded {n k m r : ℕ} [NeZero k]
    (hn : 1 ≤ n) (hk : 1 ≤ k) {hm : m < keyWordCount n k} {hr : r < keyWordCount n k}
    {w : List (Fin k)} {τ : Fin k} {hτ : τ.1 + 1 < k}
    {v u : DeBruijnVertex (Fin k) n} (hv_val : v.val = τ :: w)
    (hu_val : u.val = ⟨τ.1 + 1, hτ⟩ :: w)
    (hv_mem : v ∈ cycleAt n k m hm) (hu_mem : u ∈ cycleAt n k r hr)
    (hemb : IsCycleEmbedded n k hn hk r m hr hm) :
    τ = 0 ∧ IsImmediatelyEmbedded n k hn hk r m hr hm := by
  obtain ⟨t, ht1, htemb⟩ := (isCycleEmbedded_iff_exists_isTEmbedded n k hn hk).mp hemb
  have hrot_km : IsRotation (keyAt n k m hm) v := by
    rw [cycleAt_def, mem_cycleOfKey_iff hn] at hv_mem; exact hv_mem
  have hrot_kr : IsRotation (keyAt n k r hr) u := by
    rw [cycleAt_def, mem_cycleOfKey_iff hn] at hu_mem; exact hu_mem
  have hcnt_v_u : v.val.count 0 = u.val.count 0 + t := by
    rw [← count_mem_rotateVertex _ _ hrot_km 0, ← count_mem_rotateVertex _ _ hrot_kr 0]
    exact (count_zero_keyAt_of_isTEmbedded n k hn htemb).2
  have hsucc_ne : (⟨τ.1 + 1, hτ⟩ : Fin k) ≠ 0 := fun h ↦ by
    have h1 := congrArg Fin.val h; simp at h1
  have hu_cnt : u.val.count 0 = w.count 0 := by rw [hu_val, List.count_cons]; simp [hsucc_ne]
  have hv_cnt : v.val.count 0 = w.count 0 + (if τ = 0 then 1 else 0) := by
    rw [hv_val, List.count_cons]; by_cases h0 : τ = 0 <;> simp [h0]
  rw [hu_cnt, hv_cnt] at hcnt_v_u
  have hτ0 : τ = 0 := by
    by_contra hne; rw [ite_eq_right (fun h ↦ absurd h hne)] at hcnt_v_u; omega
  have ht_eq : t = 1 := by rw [hτ0] at hcnt_v_u; simp only [↓reduceIte] at hcnt_v_u; omega
  rw [ht_eq] at htemb; exact ⟨hτ0, isTEmbedded_one_iff.mp htemb⟩

private lemma decomp_of_ne_last {n k r : ℕ} [NeZero k] (hn : 1 ≤ n)
    (hr0 : 0 < r) (hr : r < keyWordCount n k)
    {a : Fin k} (ha : a ≠ 0) {w : List (Fin k)}
    {u : DeBruijnVertex (Fin k) n} (hu_val : u.val = a :: w)
    (hu_mem : u ∈ cycleAt n k r hr) (hu_ne_last : u ≠ lastOfKey (keyAt n k r hr)) :
    ∃ (l : ℕ) (σ : Fin k) (hσ : σ.1 + 1 < k) (w₁ w₂ : List (Fin k)),
      (keyAt n k r hr).val = List.replicate l 0 ++ ⟨σ.1 + 1, hσ⟩ :: (w₁ ++ [a] ++ w₂) ∧
      w = w₂ ++ List.replicate l 0 ++ ⟨σ.1 + 1, hσ⟩ :: w₁ := by
  have hkr_ne := keyAt_ne_allZero_of_pos hr0 hr
  obtain ⟨σ, hσ, w₀, _, hkr_eq⟩ := exists_eq_replicate_zero_cons_of_ne_allZero hkr_ne
  set l := leadingZeros (keyAt n k r hr)
  have hrot : IsRotation (keyAt n k r hr) u := by
    rw [cycleAt_def, mem_cycleOfKey_iff hn] at hu_mem; exact hu_mem
  obtain ⟨s, hs_lt, hs_eq⟩ := (isRotation_iff_lt (by omega : 0 < n)).mp hrot
  have hs_le_len : s ≤ (keyAt n k r hr).val.length := by rw [(keyAt n k r hr).length_val]; omega
  have hu_rot : u.val = (keyAt n k r hr).val.drop s ++ (keyAt n k r hr).val.take s := by
    rw [← hs_eq, val_rotateVertex, List.rotate_eq_drop_append_take hs_le_len]
  have hs_ge : l ≤ s := by
    by_contra hlt
    have hrep : List.replicate l (0 : Fin k) =
        List.replicate s 0 ++ 0 :: List.replicate (l - 1 - s) 0 := by
      rw [← List.replicate_succ, ← List.replicate_add]; congr 1; omega
    have hdrop : (keyAt n k r hr).val.drop s =
        0 :: (List.replicate (l - 1 - s) 0 ++ ⟨σ.1 + 1, hσ⟩ :: w₀) := by
      rw [hkr_eq, hrep, List.append_assoc,
        List.drop_left' (List.length_replicate (n := s) (a := (0 : Fin k)))]
      rfl
    rw [hu_val, hdrop, List.cons_append, List.cons.injEq] at hu_rot
    exact ha hu_rot.1
  have hs_ne : s ≠ l := fun heq ↦ hu_ne_last (by
    rw [← hs_eq, heq, lastOfKey_def, ite_eq_right (fun h ↦ absurd h hkr_ne)])
  let s' := s - (l + 1)
  have hw₀_len : l + 1 + w₀.length = n := by
    have h1 := congrArg List.length hkr_eq
    simp only [(keyAt n k r hr).length_val, List.length_append, List.length_replicate,
      List.length_cons] at h1
    omega
  have hs'_lt : s' < w₀.length := by omega
  let w₁ := w₀.take s'
  let w₂ := w₀.drop (s' + 1)
  have hu_split : u.val = w₀.drop s' ++ List.replicate l 0 ++ ⟨σ.1 + 1, hσ⟩ :: w₁ := by
    have hpref_len : (List.replicate l (0 : Fin k) ++ ⟨σ.1 + 1, hσ⟩ :: w₁).length = s := by
      simp only [List.length_append, List.length_replicate, List.length_cons, w₁,
        List.length_take_of_le hs'_lt.le]
      omega
    have hkr_split : (keyAt n k r hr).val =
        (List.replicate l 0 ++ ⟨σ.1 + 1, hσ⟩ :: w₁) ++ w₀.drop s' := by
      rw [hkr_eq]; conv_lhs => rw [← List.take_append_drop s' w₀]
      simp only [w₁, List.append_assoc, List.cons_append]
    rw [← hs_eq, val_rotateVertex, hkr_split, ← hpref_len, List.rotate_append_length_eq]
    simp [List.append_assoc]
  rw [List.drop_eq_getElem_cons hs'_lt, List.cons_append, List.cons_append, hu_val,
    List.cons.injEq] at hu_split
  refine ⟨l, σ, hσ, w₁, w₂, ?_, hu_split.2⟩
  rw [hkr_eq]; conv_lhs => rw [← List.take_append_drop s' w₀, List.drop_eq_getElem_cons hs'_lt]
  rw [← hu_split.1]; simp only [w₁, w₂, List.append_assoc, List.cons_append, List.nil_append]

private lemma eq_of_bracket_zeros_eq {k : ℕ} [NeZero k]
    {L R : List (Fin k)} {a b c d : ℕ}
    (hL_ne : L ≠ []) (hL_hd : L.head hL_ne ≠ 0) (hL_last : L.getLast hL_ne ≠ 0)
    (hR_ne : R ≠ []) (hR_hd : R.head hR_ne ≠ 0) (hR_last : R.getLast hR_ne ≠ 0)
    (heq : List.replicate a 0 ++ L ++ List.replicate c 0 =
      List.replicate b 0 ++ R ++ List.replicate d 0) : a = b ∧ L = R ∧ c = d := by
  have heq' : List.replicate a 0 ++ (L ++ List.replicate c 0) =
      List.replicate b 0 ++ (R ++ List.replicate d 0) := by
    simpa only [List.append_assoc] using heq
  have hLc_ne : L ++ List.replicate c 0 ≠ [] := by simp [hL_ne]
  have hRd_ne : R ++ List.replicate d 0 ≠ [] := by simp [hR_ne]
  have hLc_hd : (L ++ List.replicate c 0).head hLc_ne ≠ 0 := by
    simpa only [List.head_append_of_ne_nil hL_ne] using hL_hd
  have hRd_hd : (R ++ List.replicate d 0).head hRd_ne ≠ 0 := by
    simpa only [List.head_append_of_ne_nil hR_ne] using hR_hd
  obtain ⟨hab, hmid⟩ := eq_of_replicate_zero_append_eq heq'
    (Or.inr ⟨hLc_ne, hLc_hd⟩) (Or.inr ⟨hRd_ne, hRd_hd⟩)
  obtain ⟨hLR, hcd⟩ := eq_of_append_replicate_zero_eq hmid
    (Or.inr ⟨hL_ne, hL_last⟩) (Or.inr ⟨hR_ne, hR_last⟩)
  exact ⟨hab, hLR, hcd⟩

private lemma not_isKeyWord_of_rotate_suffix {n k : ℕ} [NeZero k]
    {kr : DeBruijnVertex (Fin k) n} (hkr_key : IsKeyWord kr)
    (sh l j i p : ℕ) (c a : Fin k) (ha : a ≠ 0) (hpj : p < j) (S : List (Fin k))
    (hkr_S : kr.val = (List.replicate l 0 ++ [c] ++ List.replicate j 0) ++ S)
    (hrot_S : (rotateVertex kr sh).val =
      (List.replicate i 0 ++ [a] ++ List.replicate p 0) ++ S) : False := by
  have hle_S := hkr_key sh
  rw [vertexColexLE_iff, hrot_S, hkr_S] at hle_S
  have hle := colexLE_of_append_right_le hle_S
  rw [show List.replicate i (0 : Fin k) ++ [a] ++ List.replicate p 0 =
      List.replicate i 0 ++ a :: List.replicate p 0 by simp [List.append_assoc],
    show List.replicate l (0 : Fin k) ++ [c] ++ List.replicate j 0 =
      (List.replicate l 0 ++ [c]) ++ List.replicate j 0 by simp [List.append_assoc]] at hle
  exact not_colexLE_nonzero_zeros (List.replicate i 0) (List.replicate l 0 ++ [c]) a ha p j hpj hle

private lemma contradiction_subcase_tail1_ne {n k : ℕ} [NeZero k]
    {kr : DeBruijnVertex (Fin k) n} (hkr_key : IsKeyWord kr)
    {l j j₁ j₂ p : ℕ} {σ : Fin k} {hσ : σ.1 + 1 < k} {a : Fin k} (ha : a ≠ 0)
    {w₁' w₂' : List (Fin k)} (hw₁'_ne : w₁' ≠ []) (hw₁'_hd : w₁'.head hw₁'_ne ≠ 0)
    (hw₁'_last : w₁'.getLast hw₁'_ne ≠ 0) {i : ℕ}
    (hw₂'_spec : (p = 0 ∧ w₂' = []) ∨
      ∃ h : w₂' ≠ [], w₂'.head h ≠ 0 ∧ w₂'.getLast h ≠ 0)
    (hj : j₁ + j₂ = j)
    (hkr : kr.val = List.replicate l 0 ++
      ⟨σ.1 + 1, hσ⟩ :: (List.replicate j 0 ++ (w₁' ++ List.replicate i 0) ++
        [a] ++ (List.replicate p 0 ++ w₂')))
    (heq : List.replicate j₂ 0 ++ ((w₁' ++ List.replicate i 0) ++ [a] ++
        (List.replicate p 0 ++ w₂')) ++ List.replicate (l + 1 + j₁) 0 =
      0 :: ((List.replicate p 0 ++ w₂') ++ List.replicate l 0 ++
        ⟨σ.1 + 1, hσ⟩ :: (List.replicate j 0 ++ (w₁' ++ List.replicate i 0)))) :
    False := by
  have hσ_ne : (⟨σ.1 + 1, hσ⟩ : Fin k) ≠ 0 := fun h ↦ by
    have h1 := congrArg Fin.val h; simp at h1
  rcases hw₂'_spec with ⟨rfl, rfl⟩ | ⟨hw₂'_ne, hw₂'_hd, hw₂'_last⟩
  · let L := w₁' ++ List.replicate i 0 ++ [a]
    let R : List (Fin k) := (⟨σ.1 + 1, hσ⟩ : Fin k) :: List.replicate j 0 ++ w₁'
    have hL_ne : L ≠ [] := by simp [L]
    have hR_ne : R ≠ [] := by simp [R]
    have hL_hd : L.head hL_ne ≠ 0 := by
      have h : L = w₁' ++ (List.replicate i 0 ++ [a]) := by simp [L, List.append_assoc]
      simpa only [h, List.head_append_of_ne_nil hw₁'_ne] using hw₁'_hd
    have hR_last : R.getLast hR_ne ≠ 0 := by
      have h : R = ((⟨σ.1 + 1, hσ⟩ : Fin k) :: List.replicate j 0) ++ w₁' := by simp [R]
      simp_rw [h]; simpa only [List.getLast_append_of_ne_nil _ hw₁'_ne] using hw₁'_last
    have heq' : List.replicate j₂ 0 ++ L ++ List.replicate (l + 1 + j₁) 0 =
        List.replicate (l + 1) 0 ++ R ++ List.replicate i 0 := by
      simpa only [L, R, List.replicate_zero, List.nil_append, List.append_nil,
        List.replicate_succ, List.cons_append, List.append_assoc,
        show 1 + l = l + 1 by omega, ← List.replicate_add] using heq
    obtain ⟨hj₂_eq, hLR, hi_eq⟩ := eq_of_bracket_zeros_eq hL_ne hL_hd
      (by simpa [L] using ha) hR_ne (by simp [R]) hR_last heq'
    let sh := (List.replicate l (0 : Fin k) ++ R).length
    have hkr_R : kr.val = (List.replicate l 0 ++ [⟨σ.1 + 1, hσ⟩] ++ List.replicate j 0) ++ R := by
      rw [← hLR, hkr]; simp [L, List.append_assoc]
    have hrot_R :
        (rotateVertex kr sh).val = (List.replicate i 0 ++ [a] ++ List.replicate l 0) ++ R := by
      have hkr_split : kr.val = (List.replicate l 0 ++ R) ++ (List.replicate i 0 ++ [a]) := by
        rw [hkr]; simp [R, List.append_assoc]
      rw [val_rotateVertex]; conv_lhs => rw [hkr_split]
      rw [List.rotate_append_length_eq]; simp [R, List.append_assoc]
    exact not_isKeyWord_of_rotate_suffix hkr_key sh l j i l ⟨σ.1 + 1, hσ⟩ a ha (by omega) R
      hkr_R hrot_R
  · let L := w₁' ++ List.replicate i 0 ++ [a] ++ List.replicate p 0 ++ w₂'
    let R := w₂' ++ List.replicate l 0 ++ [⟨σ.1 + 1, hσ⟩] ++ List.replicate j 0 ++ w₁'
    have hL_ne : L ≠ [] := by simp [L]
    have hR_ne : R ≠ [] := by simp [R]
    have hL_hd : L.head hL_ne ≠ 0 := by
      have h : L = w₁' ++ (List.replicate i 0 ++ [a] ++ List.replicate p 0 ++ w₂') := by
        simp [L, List.append_assoc]
      simpa only [h, List.head_append_of_ne_nil hw₁'_ne] using hw₁'_hd
    have hR_hd : R.head hR_ne ≠ 0 := by
      have h : R = w₂' ++ (List.replicate l 0 ++ [⟨σ.1 + 1, hσ⟩] ++
          List.replicate j 0 ++ w₁') := by simp [R, List.append_assoc]
      simpa only [h, List.head_append_of_ne_nil hw₂'_ne] using hw₂'_hd
    have hL_last : L.getLast hL_ne ≠ 0 := by
      have h : L = (w₁' ++ List.replicate i 0 ++ [a] ++ List.replicate p 0) ++ w₂' := by
        simp [L, List.append_assoc]
      simp_rw [h]; simpa only [List.getLast_append_of_ne_nil _ hw₂'_ne] using hw₂'_last
    have hR_last : R.getLast hR_ne ≠ 0 := by
      have h : R = (w₂' ++ List.replicate l 0 ++ [⟨σ.1 + 1, hσ⟩] ++
          List.replicate j 0) ++ w₁' := by simp [R, List.append_assoc]
      simp_rw [h]; simpa only [List.getLast_append_of_ne_nil _ hw₁'_ne] using hw₁'_last
    have heq' : List.replicate j₂ 0 ++ L ++ List.replicate (l + 1 + j₁) 0 =
        List.replicate (p + 1) 0 ++ R ++ List.replicate i 0 := by
      simpa only [L, R, List.nil_append, List.replicate_succ, List.cons_append,
        List.append_assoc] using heq
    obtain ⟨hj₂_eq, hLR, _⟩ :=
      eq_of_bracket_zeros_eq hL_ne hL_hd hL_last hR_ne hR_hd hR_last heq'
    let pref := List.replicate l (0 : Fin k) ++ [⟨σ.1 + 1, hσ⟩] ++ List.replicate j 0 ++ w₁'
    let sh := pref.length
    have hkr_R : kr.val = (List.replicate l 0 ++ [⟨σ.1 + 1, hσ⟩] ++ List.replicate j 0) ++ R := by
      rw [← hLR]; simpa [L, List.append_assoc] using hkr
    have hrot_R : (rotateVertex kr sh).val =
        (List.replicate i 0 ++ [a] ++ List.replicate p 0) ++ R := by
      have hkr_split : kr.val =
          pref ++ (List.replicate i 0 ++ [a] ++ List.replicate p 0 ++ w₂') := by
        rw [hkr]; dsimp only [pref]; simp [List.append_assoc]
      rw [val_rotateVertex]; conv_lhs => rw [hkr_split]
      rw [List.rotate_append_length_eq]; simp [pref, R, List.append_assoc]
    exact not_isKeyWord_of_rotate_suffix hkr_key sh l j i p ⟨σ.1 + 1, hσ⟩ a ha (by omega) R
      hkr_R hrot_R

private lemma contradiction_subcase_tail1_nil {n k : ℕ} [NeZero k]
    {kr : DeBruijnVertex (Fin k) n} (hkr_key : IsKeyWord kr)
    {l j j₁ j₂ p : ℕ} {σ : Fin k} {hσ : σ.1 + 1 < k} {a : Fin k} (ha : a ≠ 0)
    {w₂' : List (Fin k)}
    (hw₂'_spec : (p = 0 ∧ w₂' = []) ∨
      ∃ h : w₂' ≠ [], w₂'.head h ≠ 0 ∧ w₂'.getLast h ≠ 0)
    (hj : j₁ + j₂ = j)
    (hkr : kr.val = List.replicate l 0 ++
      ⟨σ.1 + 1, hσ⟩ :: (List.replicate j 0 ++ [a] ++ (List.replicate p 0 ++ w₂')))
    (heq : List.replicate j₂ 0 ++ ([a] ++ (List.replicate p 0 ++ w₂')) ++
        List.replicate (l + 1 + j₁) 0 =
      0 :: ((List.replicate p 0 ++ w₂') ++ List.replicate l 0 ++
        ⟨σ.1 + 1, hσ⟩ :: List.replicate j 0)) :
    False := by
  have hσ_ne : (⟨σ.1 + 1, hσ⟩ : Fin k) ≠ 0 := fun h ↦ by
    have h1 := congrArg Fin.val h; simp at h1
  rcases hw₂'_spec with ⟨rfl, rfl⟩ | ⟨hw₂'_ne, hw₂'_hd, hw₂'_last⟩
  · have heq' : List.replicate j₂ 0 ++ (a :: List.replicate (l + 1 + j₁) 0) =
        List.replicate (l + 1) 0 ++ ((⟨σ.1 + 1, hσ⟩ : Fin k) :: List.replicate j 0) := by
      simpa only [List.replicate_zero, List.nil_append, List.append_nil, List.replicate_succ,
        List.cons_append, List.append_assoc,
        show 1 + l = l + 1 by omega, ← List.replicate_add] using heq
    obtain ⟨hj₂_eq, hmid⟩ := eq_of_replicate_zero_append_eq heq'
      (Or.inr ⟨List.cons_ne_nil _ _, by simp [ha]⟩)
      (Or.inr ⟨List.cons_ne_nil _ _, by simp [hσ_ne]⟩)
    have hσ_eq : (⟨σ.1 + 1, hσ⟩ : Fin k) = a := (List.cons.inj hmid).1.symm
    have hkr_a : kr.val = (List.replicate l 0 ++ [a] ++ List.replicate j 0) ++ [a] := by
      rw [hkr, hσ_eq]; simp [List.append_assoc]
    have hrot_a : (rotateVertex kr (l + 1)).val =
        (List.replicate j 0 ++ [a] ++ List.replicate l 0) ++ [a] := by
      have hkr_split : kr.val = (List.replicate l 0 ++ [a]) ++ (List.replicate j 0 ++ [a]) := by
        rw [hkr, hσ_eq]; simp [List.append_assoc]
      rw [val_rotateVertex]; conv_lhs => rw [hkr_split]
      have hrot := List.rotate_append_length_eq
        (List.replicate l (0 : Fin k) ++ [a]) (List.replicate j 0 ++ [a])
      simp only [List.length_append, List.length_replicate, List.length_singleton] at hrot
      rw [hrot]; simp [List.append_assoc]
    exact not_isKeyWord_of_rotate_suffix hkr_key (l + 1) l j j l a a ha (by omega) [a] hkr_a hrot_a
  · let L := [a] ++ List.replicate p 0 ++ w₂'
    let R := w₂' ++ List.replicate l 0 ++ [⟨σ.1 + 1, hσ⟩]
    have hL_ne : L ≠ [] := by simp [L]
    have hR_ne : R ≠ [] := by simp [R]
    have hR_hd : R.head hR_ne ≠ 0 := by
      have h : R = w₂' ++ (List.replicate l 0 ++ [⟨σ.1 + 1, hσ⟩]) := by simp [R, List.append_assoc]
      simpa only [h, List.head_append_of_ne_nil hw₂'_ne] using hw₂'_hd
    have hL_last : L.getLast hL_ne ≠ 0 := by
      have h : L = ([a] ++ List.replicate p 0) ++ w₂' := by simp [L, List.append_assoc]
      simp_rw [h]; simpa only [List.getLast_append_of_ne_nil _ hw₂'_ne] using hw₂'_last
    have heq' : List.replicate j₂ 0 ++ L ++ List.replicate (l + 1 + j₁) 0 =
        List.replicate (p + 1) 0 ++ R ++ List.replicate j 0 := by
      simpa only [L, R, List.nil_append, List.replicate_succ, List.cons_append,
        List.append_assoc] using heq
    obtain ⟨hj₂_eq, hLR, hj_eq⟩ := eq_of_bracket_zeros_eq hL_ne (by simpa [L] using ha) hL_last
      hR_ne hR_hd (by simp [R, List.append_assoc]) heq'
    have hp_eq : p = l := by omega
    have hbr : [a] ++ List.replicate l 0 ++ w₂' =
        w₂' ++ List.replicate l 0 ++ [⟨σ.1 + 1, hσ⟩] := by
      dsimp only [L, R] at hLR; rw [hp_eq] at hLR; simpa [List.append_assoc] using hLR
    obtain ⟨hσ_eq, q, hq⟩ := exists_repList_of_bracket_eq l a w₂'.length w₂' ⟨σ.1 + 1, hσ⟩
      le_rfl hw₂'_ne hw₂'_last hbr
    let P : List (Fin k) := [a] ++ List.replicate l 0
    let S : List (Fin k) := repList P (q + 1) ++ [a]
    have hkr_S : kr.val = (List.replicate l 0 ++ [a] ++ List.replicate j 0) ++ S := by
      rw [hkr, hσ_eq, hp_eq, hq]; simp [P, S, repList, List.append_assoc]
    have hrot_S : (rotateVertex kr (l + 1)).val =
        (List.replicate j 0 ++ [a] ++ List.replicate l 0) ++ S := by
      have hkr_split : kr.val = (List.replicate l 0 ++ [⟨σ.1 + 1, hσ⟩]) ++
          (List.replicate j 0 ++ [a] ++ List.replicate l 0 ++ w₂') := by
        rw [hkr, hp_eq]; simp [List.append_assoc]
      rw [val_rotateVertex]; conv_lhs => rw [hkr_split]
      have hrot := List.rotate_append_length_eq
        (List.replicate l (0 : Fin k) ++ [⟨σ.1 + 1, hσ⟩])
        (List.replicate j 0 ++ [a] ++ List.replicate l 0 ++ w₂')
      simp only [List.length_append, List.length_replicate, List.length_singleton] at hrot
      rw [hrot, hq]
      calc List.replicate j 0 ++ [a] ++ List.replicate l 0 ++ (repList P q ++ [a]) ++
            (List.replicate l 0 ++ [⟨σ.1 + 1, hσ⟩])
          = List.replicate j 0 ++ P ++ (repList P q ++ ([a] ++ List.replicate l 0)) ++ [a] := by
            rw [hσ_eq]; simp [P, List.append_assoc]
        _ = List.replicate j 0 ++ P ++ (P ++ repList P q) ++ [a] := by
            rw [repList_append_comm P q]
        _ = (List.replicate j 0 ++ [a] ++ List.replicate l 0) ++ S := by
            simp [P, S, repList, List.append_assoc]
    exact not_isKeyWord_of_rotate_suffix hkr_key (l + 1) l j j l a a ha (by omega) S hkr_S hrot_S

private lemma contradiction_of_lt_lastOfKey {n k r : ℕ} [NeZero k] (hn : 1 ≤ n) (hk : 1 ≤ k)
    {hr : r < keyWordCount n k} {m : ℕ} {hm : m < keyWordCount n k}
    (himm : IsImmediatelyEmbedded n k hn hk r m hr hm)
    {l : ℕ} {σ : Fin k} {hσ : σ.1 + 1 < k} {a : Fin k} (ha : a ≠ 0)
    {w₁ w₂ : List (Fin k)}
    (hkr : (keyAt n k r hr).val =
      List.replicate l 0 ++ ⟨σ.1 + 1, hσ⟩ :: (w₁ ++ [a] ++ w₂))
    {v : DeBruijnVertex (Fin k) n} (hv_mem : v ∈ cycleAt n k m hm)
    (hv_val : v.val = 0 :: (w₂ ++ List.replicate l 0 ++ ⟨σ.1 + 1, hσ⟩ :: w₁))
    (hlt_last : listLt (cycleJoiningSeq n k hn hk) (lastOfKey (keyAt n k r hr)) v) :
    False := by
  obtain ⟨j, tail₁, hw₁_eq, htail₁⟩ := eq_replicate_zero_append_not_head_zero w₁
  obtain ⟨p, w₂', hw₂_eq, hw₂'⟩ := eq_replicate_zero_append_not_head_zero w₂
  let tailW := tail₁ ++ [a] ++ w₂
  have htailW_ne : tailW ≠ [] := by rcases tail₁ with _ | _ <;> simp [tailW]
  have htailW_hd : tailW.head htailW_ne ≠ 0 := by
    rcases htail₁ with rfl | ⟨hne, hhd⟩
    · simpa [tailW] using ha
    · have hassoc : tailW = tail₁ ++ ([a] ++ w₂) := by simp [tailW, List.append_assoc]
      simpa only [hassoc, List.head_append_of_ne_nil hne] using hhd
  have hkr' : (keyAt n k r hr).val =
      List.replicate l 0 ++ ⟨σ.1 + 1, hσ⟩ :: (List.replicate j 0 ++ tailW) := by
    rw [hkr, hw₁_eq]; simp [tailW, List.append_assoc]
  obtain ⟨j₁, j₂, hj, hv_suff⟩ :=
    (keyAt_and_suffix_of_immediatelyEmbedded n k hn himm hkr'
      (Or.inr ⟨htailW_ne, htailW_hd⟩)).2 v hv_mem hlt_last
  have heq_v : List.replicate j₂ 0 ++ (tail₁ ++ [a] ++ w₂) ++
      List.replicate (l + 1 + j₁) 0 =
    0 :: (w₂ ++ List.replicate l 0 ++ ⟨σ.1 + 1, hσ⟩ :: w₁) := by rw [← hv_val, hv_suff]
  have hkr_ne : keyAt n k r hr ≠ allZeroVertex (Fin k) n :=
    ne_allZero_of_mem_ne_zero (by simp [hkr]) ha
  have hkr_ne_nil : (keyAt n k r hr).val ≠ [] := fun h0 ↦ by
    have hlen := congrArg List.length h0
    rw [(keyAt n k r hr).length_val, List.length_nil] at hlen; omega
  have hkr_last_nz := getLast_ne_zero_of_isKeyWord (isKeyWord_keyAt n k r hr) hkr_ne hkr_ne_nil
  have hw₂'_spec : (p = 0 ∧ w₂' = []) ∨
      ∃ h : w₂' ≠ [], w₂'.head h ≠ 0 ∧ w₂'.getLast h ≠ 0 := by
    by_cases hw₂'_nil : w₂' = []
    · refine Or.inl ⟨?_, hw₂'_nil⟩
      by_contra hp_ne
      obtain ⟨p', hp'⟩ := Nat.exists_eq_succ_of_ne_zero hp_ne
      have hkr_end : (keyAt n k r hr).val =
          (List.replicate l 0 ++ ⟨σ.1 + 1, hσ⟩ :: w₁ ++ [a] ++ List.replicate p' 0) ++ [0] := by
        rw [hkr, hw₂_eq, hw₂'_nil, List.append_nil, hp', List.replicate_succ']
        simp [List.append_assoc]
      exact hkr_last_nz (by simp_rw [hkr_end]; exact List.getLast_append_singleton _)
    · refine Or.inr ⟨hw₂'_nil, hw₂'.resolve_left hw₂'_nil |>.2, ?_⟩
      have hkr_end : (keyAt n k r hr).val =
          (List.replicate l 0 ++ ⟨σ.1 + 1, hσ⟩ :: w₁ ++ [a] ++ List.replicate p 0) ++ w₂' := by
        rw [hkr, hw₂_eq]; simp [List.append_assoc]
      have hgl : (keyAt n k r hr).val.getLast hkr_ne_nil = w₂'.getLast hw₂'_nil := by
        simp_rw [hkr_end]; exact List.getLast_append_of_ne_nil _ hw₂'_nil
      rwa [← hgl]
  rcases htail₁ with rfl | ⟨ht1_ne, ht1_hd⟩
  · have hkr_nil : (keyAt n k r hr).val = List.replicate l 0 ++
        ⟨σ.1 + 1, hσ⟩ :: (List.replicate j 0 ++ [a] ++ (List.replicate p 0 ++ w₂')) := by
      rw [hkr, hw₁_eq, hw₂_eq]; simp [List.append_assoc]
    have heq_nil : List.replicate j₂ 0 ++ ([a] ++ (List.replicate p 0 ++ w₂')) ++
        List.replicate (l + 1 + j₁) 0 =
      0 :: ((List.replicate p 0 ++ w₂') ++ List.replicate l 0 ++
        ⟨σ.1 + 1, hσ⟩ :: List.replicate j 0) := by
      simpa only [hw₁_eq, hw₂_eq, List.nil_append, List.append_nil, List.append_assoc] using heq_v
    exact contradiction_subcase_tail1_nil (isKeyWord_keyAt n k r hr) ha hw₂'_spec hj
      hkr_nil heq_nil
  · obtain ⟨w₁', i, hw₁'_ne, htail1_eq, hw₁'_hd, hw₁'_last⟩ :=
      eq_append_replicate_zero_of_head_ne_zero ht1_ne ht1_hd
    have hkr_ne_nil' : (keyAt n k r hr).val = List.replicate l 0 ++
        ⟨σ.1 + 1, hσ⟩ :: (List.replicate j 0 ++ (w₁' ++ List.replicate i 0) ++
          [a] ++ (List.replicate p 0 ++ w₂')) := by
      rw [hkr, hw₁_eq, htail1_eq, hw₂_eq]
    have heq_ne : List.replicate j₂ 0 ++ ((w₁' ++ List.replicate i 0) ++ [a] ++
        (List.replicate p 0 ++ w₂')) ++ List.replicate (l + 1 + j₁) 0 =
      0 :: ((List.replicate p 0 ++ w₂') ++ List.replicate l 0 ++
        ⟨σ.1 + 1, hσ⟩ :: (List.replicate j 0 ++ (w₁' ++ List.replicate i 0))) := by
      simpa only [hw₁_eq, htail1_eq, hw₂_eq, List.append_assoc] using heq_v
    exact contradiction_subcase_tail1_ne (isKeyWord_keyAt n k r hr) ha hw₁'_ne hw₁'_hd
      hw₁'_last hw₂'_spec hj hkr_ne_nil' heq_ne

/-- Reverse-rule ordering: in `D(n, k)` (`1 ≤ n`, `1 ≤ k`), for every word `w` of length `n - 1`
and symbol `τ` with `τ + 1 < k`, `τ w` precedes `(τ + 1) w`. -/
theorem reverse_rule (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k)
    (w : List (Fin k)) (hw : w.length = n - 1) (τ : Fin k) (hτ : τ.1 + 1 < k) :
    listLt (cycleJoiningSeq n k hn hk)
      (DeBruijnVertex.mk (τ :: w) (by simp [hw]; omega))
      (DeBruijnVertex.mk (⟨τ.1 + 1, hτ⟩ :: w) (by simp [hw]; omega)) := by
  have : NeZero k := ⟨Nat.ne_of_gt hk⟩
  have hnd := (cycleJoiningSeq_isDeBruijnSeq n k hn hk).1
  let v : DeBruijnVertex (Fin k) n := DeBruijnVertex.mk (τ :: w) (by simp [hw]; omega)
  let u : DeBruijnVertex (Fin k) n :=
    DeBruijnVertex.mk (⟨τ.1 + 1, hτ⟩ :: w) (by simp [hw]; omega)
  change listLt (cycleJoiningSeq n k hn hk) v u
  obtain ⟨m, ⟨hm, hv_mem⟩, _⟩ := existsUnique_cycleAt_mem hn v
  obtain ⟨r, ⟨hr, hu_mem⟩, _⟩ := existsUnique_cycleAt_mem hn u
  have hsucc_ne : (⟨τ.1 + 1, hτ⟩ : Fin k) ≠ 0 := fun h ↦ by
    have h1 := congrArg Fin.val h; simp at h1
  have hr0 : 0 < r := by
    by_contra hr_le; obtain rfl : r = 0 := by omega
    rw [cycleAt_def, keyAt_zero_allZeroVertex, cycleOfKey_allZeroVertex k n hn,
      List.mem_singleton] at hu_mem
    have hmem : (⟨τ.1 + 1, hτ⟩ : Fin k) ∈ u.val := by simp [u]
    rw [hu_mem, val_allZeroVertex] at hmem; exact hsucc_ne (List.eq_of_mem_replicate hmem)
  by_cases hu_last : u = lastOfKey (keyAt n k r hr)
  · exact reverse_rule_of_eq_last hn hk hr0 hr rfl rfl hu_last
  · have hmr : m < r := keyAt_lt_of_pred_succ_mem hn rfl rfl hv_mem hu_mem
    rcases parenthesis_property_or_embedded n k hn hmr hm hr with hdisj | hemb
    · exact listLt_of_listLe_of_listLt hnd (listLe_cycleJoiningSeq_lastOfKey hn hm hv_mem)
        (listLt_of_listLt_of_listLe hnd hdisj (listLe_cycleJoiningSeq_firstOfKey hn hr hu_mem))
    · obtain ⟨hτ0, himm⟩ :=
        immediatelyEmbedded_and_zero_of_isCycleEmbedded hn hk rfl rfl hv_mem hu_mem hemb
      by_contra hnot_lt
      have huv_ne : u ≠ v := fun heq ↦ by
        have hhd := congrArg (fun x : DeBruijnVertex (Fin k) n ↦ x.val.head?) heq
        simp only [u, v, DeBruijnVertex.val_mk, List.head?_cons, Option.some.injEq] at hhd
        exact hsucc_ne (hhd.trans hτ0)
      have hvu_lt : listLt (cycleJoiningSeq n k hn hk) u v := by
        rcases listLt_trichotomy ((cycleJoiningSeq_isDeBruijnSeq n k hn hk).2.1 v)
            ((cycleJoiningSeq_isDeBruijnSeq n k hn hk).2.1 u) with hlt | heq | hgt
        · exact absurd hlt hnot_lt
        · exact absurd heq huv_ne.symm
        · exact hgt
      have hfr_lt_v : listLt (cycleJoiningSeq n k hn hk) (firstOfKey (keyAt n k r hr)) v :=
        listLt_of_listLe_of_listLt hnd (listLe_cycleJoiningSeq_firstOfKey hn hr hu_mem) hvu_lt
      have hlast_lt_v : listLt (cycleJoiningSeq n k hn hk) (lastOfKey (keyAt n k r hr)) v := by
        rcases lt_first_or_last_lt_of_lt n k hn hmr hm hr hv_mem with hv_fr | hlr_v
        · exact absurd (hv_fr.trans hnd hfr_lt_v) (listLt.irrefl hnd _)
        · exact hlr_v
      obtain ⟨l, σ, hσ, w₁, w₂, hkr, hw_eq⟩ :=
        decomp_of_ne_last hn hr0 hr hsucc_ne rfl hu_mem hu_last
      have hv_val : v.val = 0 :: (w₂ ++ List.replicate l 0 ++ ⟨σ.1 + 1, hσ⟩ :: w₁) := by
        rw [← hw_eq, ← hτ0]; rfl
      exact contradiction_of_lt_lastOfKey hn hk himm hsucc_ne hkr hv_mem hv_val hlast_lt_v

end ReverseRule

/-! ### Correctness Theorem and Concrete Construction Examples -/

section MainTheoremAndExamples

/-- The cycle-joining sequence `D(n, k)` equals the reversed prefer-max sequence
`rev_Pmax(n, k)` for all `1 ≤ n` and `1 ≤ k`. -/
theorem cycleJoiningSeq_eq_revPrefMax (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) :
    cycleJoiningSeq n k hn hk = revPrefMax n k hn hk := by
  refine eq_revPrefMax_of_isDeBruijnSeq hn hk (cycleJoiningSeq_isDeBruijnSeq n k hn hk) ?_
    (reverse_rule n k hn hk)
  rw [cycleJoiningSeq_def]
  exact head?_cycleJoiningStage n k hn hk _ _

private lemma eq_of_perm_of_pairwise {α : Type*} {R : α → α → Prop}
    (hanti : ∀ a b : α, R a b → R b a → a = b) :
    ∀ {l₁ l₂ : List α}, l₁.Pairwise R → l₂.Pairwise R → l₁.Perm l₂ → l₁ = l₂
  | [], _, _, _, hperm => hperm.nil_eq
  | _ :: _, [], _, _, hperm => by have h := hperm.length_eq; simp at h
  | a :: _, b :: _, h1, h2, hperm => by
    by_cases hab : a = b
    · subst hab; congr 1
      exact eq_of_perm_of_pairwise hanti h1.of_cons h2.of_cons hperm.cons_inv
    · have ha_s := (List.mem_cons.mp (hperm.mem_iff.mp List.mem_cons_self)).resolve_left hab
      have hb_t :=
        (List.mem_cons.mp (hperm.symm.mem_iff.mp List.mem_cons_self)).resolve_left (Ne.symm hab)
      exact absurd (hanti a b (List.rel_of_pairwise_cons h1 hb_t)
        (List.rel_of_pairwise_cons h2 ha_s)) hab

private def expectedKeyWordList_3_3 : List (DeBruijnVertex (Fin 3) 3) :=
  [ mkWord3 0 0 0, mkWord3 0 0 1, mkWord3 0 1 1, mkWord3 1 1 1,
    mkWord3 0 0 2, mkWord3 1 0 2, mkWord3 0 1 2, mkWord3 1 1 2,
    mkWord3 0 2 2, mkWord3 1 2 2, mkWord3 2 2 2 ]

private lemma keyWordList_3_3_eq : keyWordList 3 3 = expectedKeyWordList_3_3 := by
  have hpair_kw : (keyWordList 3 3).Pairwise vertexColexLE := by
    rw [keyWordList_def]; exact Finset.pairwise_sort _ vertexColexLE
  have hpair_exp : expectedKeyWordList_3_3.Pairwise vertexColexLE := by decide
  have hnd_exp : expectedKeyWordList_3_3.Nodup := by decide
  have hperm : (keyWordList 3 3).Perm expectedKeyWordList_3_3 := by
    refine (List.perm_ext_iff_of_nodup (keyWordList_nodup 3 3) hnd_exp).mpr fun u ↦ ?_
    rw [mem_keyWordList_iff]
    rcases hu : u.val with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | d⟩⟩⟩
    · exact absurd (hu ▸ u.length_val) (by simp)
    · exact absurd (hu ▸ u.length_val) (by simp)
    · exact absurd (hu ▸ u.length_val) (by simp)
    · rw [show u = mkWord3 a b c from DeBruijnVertex.ext hu]
      fin_cases a <;> fin_cases b <;> fin_cases c <;> decide
    · exact absurd (hu ▸ u.length_val) (by simp)
  exact eq_of_perm_of_pairwise (fun _ _ ↦ vertexColexLE_antisymm) hpair_kw hpair_exp hperm

private lemma keyWordCount_3_3 : keyWordCount 3 3 = 11 := by
  rw [keyWordCount_def, keyWordList_3_3_eq]; rfl

/-- Explicit evaluation for `n = k = 3`: the `11` key-words in co-lexicographic order are
`000, 001, 011, 111, 002, 102, 012, 112, 022, 122, 222`, and `D(3, 3) = rev_Pmax(3, 3)`. -/
theorem exmpConstruction_3_3 :
    keyWordCount 3 3 = 11 ∧
      keyAt 3 3 0 (by rw [keyWordCount_3_3]; omega) = mkWord3 0 0 0 ∧
      keyAt 3 3 1 (by rw [keyWordCount_3_3]; omega) = mkWord3 0 0 1 ∧
      keyAt 3 3 2 (by rw [keyWordCount_3_3]; omega) = mkWord3 0 1 1 ∧
      keyAt 3 3 3 (by rw [keyWordCount_3_3]; omega) = mkWord3 1 1 1 ∧
      keyAt 3 3 4 (by rw [keyWordCount_3_3]; omega) = mkWord3 0 0 2 ∧
      keyAt 3 3 5 (by rw [keyWordCount_3_3]; omega) = mkWord3 1 0 2 ∧
      keyAt 3 3 6 (by rw [keyWordCount_3_3]; omega) = mkWord3 0 1 2 ∧
      keyAt 3 3 7 (by rw [keyWordCount_3_3]; omega) = mkWord3 1 1 2 ∧
      keyAt 3 3 8 (by rw [keyWordCount_3_3]; omega) = mkWord3 0 2 2 ∧
      keyAt 3 3 9 (by rw [keyWordCount_3_3]; omega) = mkWord3 1 2 2 ∧
      keyAt 3 3 10 (by rw [keyWordCount_3_3]; omega) = mkWord3 2 2 2 ∧
      cycleJoiningSeq 3 3 (by decide) (by decide) = revPrefMax 3 3 (by decide) (by decide) := by
  refine ⟨keyWordCount_3_3, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    cycleJoiningSeq_eq_revPrefMax 3 3 (by decide) (by decide)⟩ <;>
    (simp only [keyAt_def, keyWordList_3_3_eq, expectedKeyWordList_3_3]; rfl)

/-- Helper constructor for length-3 binary words over `Fin 2`. -/
def mkWord3Bin (a b c : Fin 2) : DeBruijnVertex (Fin 2) 3 :=
  DeBruijnVertex.mk [a, b, c] rfl

/-- Explicit 8-word evaluation of the binary length-3 cycle-joining sequence `D(3, 2)`. -/
theorem exmpConstruction_3_2 :
    cycleJoiningSeq 3 2 (by decide) (by decide) =
      [ mkWord3Bin 0 0 0, mkWord3Bin 0 0 1, mkWord3Bin 0 1 0, mkWord3Bin 1 0 1,
        mkWord3Bin 0 1 1, mkWord3Bin 1 1 1, mkWord3Bin 1 1 0, mkWord3Bin 1 0 0 ] := by
  rw [cycleJoiningSeq_eq_revPrefMax]
  decide

/-- `D(3, 2)` embeds as a prefix of `D(3, 3)` via `castSuccVertex`. -/
theorem exmpConstruction_3_2_prefix :
    (cycleJoiningSeq 3 2 (by decide) (by decide)).map castSuccVertex <+:
      cycleJoiningSeq 3 3 (by decide) (by decide) :=
  map_castSuccVertex_cycleJoiningSeq_prefix 3 2 (by decide) (by decide)

end MainTheoremAndExamples

end Papers.arxiv_2104_02999
