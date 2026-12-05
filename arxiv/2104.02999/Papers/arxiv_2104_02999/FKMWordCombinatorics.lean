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

public import Papers.arxiv_2104_02999.LyndonRoots
public import Papers.arxiv_2104_02999.CycleJoining
public import Mathlib.Data.List.Lex

import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fintype.BigOperators

/-!
# FKM Lyndon-Word Concatenation and Errata Counterexamples

This module defines the lexicographically ordered list of Lyndon words over `Fin k` whose lengths
divide `n` (`lyndonDividingList`), forms the FKM concatenation `fkmWord` and cyclic vertex sequence
`fkmCycleVertices`, proves that `fkmCycleVertices` is an `(n, k)`-De Bruijn sequence starting at
`(k - 1)^{n - 1} 0`, verifies equality with `Pmin(3, 3)`, and constructs the two `(3, 3)` errata
counterexamples for `Cycle-joining.tex`.

## Main declarations

- `Papers.arxiv_2104_02999.lyndonDividingList`:
  lexicographically sorted list of Lyndon words over `Fin k` whose length divides `n`.
- `Papers.arxiv_2104_02999.fkmWord`, `Papers.arxiv_2104_02999.fkmCycleWord`,
  `Papers.arxiv_2104_02999.fkmCycleVertices`:
  FKM Lyndon concatenation, its cyclic length-`n` extension, and the induced vertex sequence.
- `Papers.arxiv_2104_02999.length_fkmWord`,
  `Papers.arxiv_2104_02999.fkmCycleVertices_isDeBruijnSeq`,
  `Papers.arxiv_2104_02999.exmp_fkmCycleVertices_3_3`:
  length `k ^ n`, De Bruijn sequence correctness, and agreement with `Pmin(3, 3)`.
- `Papers.arxiv_2104_02999.erratum_cor_Dnk_ends_in_k_1`,
  `Papers.arxiv_2104_02999.erratum_fkm_next_domain`:
  concrete `(3, 3)` counterexamples documenting the two length-`n + 1` typographical errata.

## Source correspondence

Corresponds to Section 2 (``) and Section 4.3 (FKM theorem and `\mathit{next}`), as
well as Section 3.1 (``) of
`Cycle-joining.tex` (`arXiv:2104.02999v1`).

## Formalization Notes

Documents concrete `(3, 3)` counterexamples to the two length-`n + 1` typographical discrepancies in
`Cycle-joining.tex`: `(k - 1)0^n` at line 685 (`erratum_cor_Dnk_ends_in_k_1`) and `0(k - 1)^n` at
line 1107 (`erratum_fkm_next_domain`).
-/

@[expose] public section

namespace Papers.arxiv_2104_02999

/-! ### Lexicographically Ordered Dividing Lyndon Words -/

section LyndonDividingList

/-- Finset of all Lyndon words over `Fin k` whose length divides `n`. -/
def lyndonDividingFinset (n k : ℕ) : Finset (List (Fin k)) :=
  ((Finset.range (n + 1)).filter (· ∣ n)).biUnion (fun d ↦ List.lyndonWords (Fin k) d)

lemma lyndonDividingFinset_def (n k : ℕ) :
    lyndonDividingFinset n k =
      ((Finset.range (n + 1)).filter (· ∣ n)).biUnion (fun d ↦ List.lyndonWords (Fin k) d) :=
  rfl

/-- Lexicographically ordered list of all Lyndon words over `Fin k` whose length divides `n`. -/
def lyndonDividingList (n k : ℕ) : List (List (Fin k)) :=
  (lyndonDividingFinset n k).sort (· ≤ ·)

lemma lyndonDividingList_def (n k : ℕ) :
    lyndonDividingList n k = (lyndonDividingFinset n k).sort (· ≤ ·) :=
  rfl

lemma lyndonDividingList_nodup (n k : ℕ) : (lyndonDividingList n k).Nodup :=
  Finset.sort_nodup _ _

@[simp, grind =]
lemma mem_lyndonDividingList_iff {n k : ℕ} (hn : 1 ≤ n) {L : List (Fin k)} :
    L ∈ lyndonDividingList n k ↔ List.IsLyndon L ∧ L.length ∣ n := by
  rw [lyndonDividingList_def, Finset.mem_sort, lyndonDividingFinset_def, Finset.mem_biUnion]
  constructor
  · rintro ⟨d, hd, hL⟩
    rw [Finset.mem_filter] at hd
    rw [List.mem_lyndonWords_iff] at hL
    exact ⟨hL.2, hL.1 ▸ hd.2⟩
  · rintro ⟨hL, hdvd⟩
    refine ⟨L.length, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, hdvd⟩,
      List.mem_lyndonWords_iff.mpr ⟨rfl, hL⟩⟩
    exact Nat.lt_succ_of_le (Nat.le_of_dvd hn hdvd)

lemma lyndonDividingList_pairwise_le (n k : ℕ) :
    (lyndonDividingList n k).Pairwise (· ≤ ·) :=
  Finset.pairwise_sort _ (· ≤ ·)

lemma lyndonDividingList_pairwise_lt (n k : ℕ) :
    (lyndonDividingList n k).Pairwise (· < ·) := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  have hle : (lyndonDividingList n k)[i] ≤ (lyndonDividingList n k)[j] :=
    (List.pairwise_iff_getElem.mp (lyndonDividingList_pairwise_le n k)) i j hi hj hij
  have hne : (lyndonDividingList n k)[i] ≠ (lyndonDividingList n k)[j] := fun heq ↦ by
    have := ((lyndonDividingList_nodup n k).getElem_inj_iff).mp heq
    omega
  exact lt_of_le_of_ne hle hne

lemma singleton_zero_mem_lyndonDividingList {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    [⟨0, hk⟩] ∈ lyndonDividingList n k :=
  (mem_lyndonDividingList_iff hn).mpr ⟨List.isLyndon_singleton _, one_dvd n⟩

lemma singleton_last_mem_lyndonDividingList {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    [⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩] ∈ lyndonDividingList n k :=
  (mem_lyndonDividingList_iff hn).mpr ⟨List.isLyndon_singleton _, one_dvd n⟩

private lemma fin_le_last {k : ℕ} (hk : 1 ≤ k) (a : Fin k) :
    a ≤ ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ :=
  Fin.le_def.mpr (Nat.le_sub_one_of_lt a.isLt)

lemma lyndonDividingList_ne_nil {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    lyndonDividingList n k ≠ [] :=
  List.ne_nil_of_mem (singleton_zero_mem_lyndonDividingList hn hk)

lemma head?_lyndonDividingList {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    (lyndonDividingList n k).head? = some [⟨0, hk⟩] := by
  have hne := lyndonDividingList_ne_nil hn hk
  rw [List.head?_eq_some_head hne, Option.some.injEq]
  set h := (lyndonDividingList n k).head hne
  have hlyn : List.IsLyndon h := ((mem_lyndonDividingList_iff hn).mp (List.head_mem hne)).1
  have hle : h ≤ [⟨0, hk⟩] := by
    obtain ⟨j, hj, hj_eq⟩ := List.getElem_of_mem (singleton_zero_mem_lyndonDividingList hn hk)
    rcases Nat.eq_zero_or_pos j with rfl | hj_pos
    · exact le_of_eq ((List.head_eq_getElem hne).trans hj_eq)
    · have hrel := (List.pairwise_iff_getElem.mp (lyndonDividingList_pairwise_le n k)) 0 j
        (List.length_pos_of_ne_nil hne) hj hj_pos
      simpa only [← List.head_eq_getElem hne, hj_eq] using hrel
  rcases h with _ | ⟨a, t⟩
  · exact absurd rfl hlyn.ne_nil
  · have ha0 : a = ⟨0, hk⟩ := le_antisymm (not_lt.mp fun hlt ↦ not_le_of_gt
      (List.Lex.rel hlt) hle) (Fin.le_def.mpr (Nat.zero_le a.1))
    subst ha0
    rcases t with _ | ⟨b, bs⟩
    · rfl
    · exact absurd (List.Lex.cons List.Lex.nil) (not_lt_of_ge hle)

lemma getLast?_lyndonDividingList {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    (lyndonDividingList n k).getLast? = some [⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩] := by
  have hne := lyndonDividingList_ne_nil hn hk
  rw [List.getLast?_eq_some_getLast hne, Option.some.injEq]
  set z : Fin k := ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩
  set g := (lyndonDividingList n k).getLast hne
  have hlyn : List.IsLyndon g := ((mem_lyndonDividingList_iff hn).mp (List.getLast_mem hne)).1
  have hle : [z] ≤ g := by
    obtain ⟨i, hi, hi_eq⟩ := List.getElem_of_mem (singleton_last_mem_lyndonDividingList hn hk)
    have hlen : (lyndonDividingList n k).length - 1 < (lyndonDividingList n k).length :=
      Nat.sub_lt (List.length_pos_of_ne_nil hne) Nat.one_pos
    rcases eq_or_lt_of_le (Nat.le_sub_one_of_lt hi) with rfl | hi_lt
    · exact le_of_eq ((List.getLast_eq_getElem hne).trans hi_eq).symm
    · have hrel := (List.pairwise_iff_getElem.mp (lyndonDividingList_pairwise_le n k))
        i ((lyndonDividingList n k).length - 1) hi hlen hi_lt
      simpa only [← List.getLast_eq_getElem hne, hi_eq] using hrel
  rcases g with _ | ⟨a, t⟩
  · exact absurd rfl hlyn.ne_nil
  · have haz : a = z := le_antisymm (fin_le_last hk a)
      (not_lt.mp fun hlt ↦ not_le_of_gt (List.Lex.rel hlt) hle)
    subst haz
    rcases t with _ | ⟨b, bs⟩
    · rfl
    · exfalso
      have hrep : (z :: b :: bs) = List.replicate (b :: bs).length.succ z := by
        refine List.ext_getElem (by simp) fun i hi₁ _ ↦ ?_
        rw [List.getElem_replicate]
        rcases i with _ | i'
        · rfl
        · exact le_antisymm (fin_le_last hk _)
            (hlyn.head_le_of_mem (List.getElem_mem (by simp at hi₁ ⊢; omega)))
      exact hlyn.isPrimitive.2 1 Nat.one_pos (by simp) (by rw [hrep, List.rotate_replicate])

end LyndonDividingList

/-! ### FKM Word and Length Formula -/

section FKMWordSection

/-- FKM word over `Fin k` of order `n`: concatenation of all Lyndon words whose length divides
`n` in lexicographic order. -/
def fkmWord (n k : ℕ) : List (Fin k) :=
  (lyndonDividingList n k).flatten

lemma fkmWord_def (n k : ℕ) : fkmWord n k = (lyndonDividingList n k).flatten :=
  rfl

/-- Total length of `fkmWord n k` equals `k ^ n` for every `1 ≤ n` and `1 ≤ k`. -/
theorem length_fkmWord (n k : ℕ) (hn : 1 ≤ n) :
    (fkmWord n k).length = k ^ n := by
  rw [fkmWord_def, List.length_flatten]
  have hsum : ((lyndonDividingList n k).map List.length).sum =
      ∑ L ∈ lyndonDividingFinset n k, L.length := by
    rw [lyndonDividingList_def]
    simp only [Finset.sum_eq_multiset_sum, ← Finset.sort_eq (lyndonDividingFinset n k) (· ≤ ·),
      Multiset.map_coe, Multiset.sum_coe]
  rw [hsum, show ∑ L ∈ lyndonDividingFinset n k, L.length =
      ((lyndonDividingFinset n k).sigma (fun L ↦ Finset.range L.length)).card by
    rw [Finset.card_sigma]; simp]
  have hcard : ((lyndonDividingFinset n k).sigma (fun L ↦ Finset.range L.length)).card =
      (Finset.univ : Finset (DeBruijnVertex (Fin k) n)).card := by
    refine Finset.card_bij
      (fun x hx ↦
        have hxL : x.1 ∈ lyndonDividingList n k := by
          rw [lyndonDividingList_def, Finset.mem_sort]; exact (Finset.mem_sigma.mp hx).1
        have hspec := (mem_lyndonDividingList_iff hn).mp hxL
        DeBruijnVertex.mk (repeatList (x.1.rotate x.2) (n / x.1.length))
          (by rw [length_repeatList, List.length_rotate, Nat.div_mul_cancel hspec.2]))
      (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
    · intro ⟨L₁, r₁⟩ h₁ ⟨L₂, r₂⟩ h₂ heq
      have h₁_mem := Finset.mem_sigma.mp h₁
      have h₂_mem := Finset.mem_sigma.mp h₂
      have hL₁ := (mem_lyndonDividingList_iff hn).mp
        (by rw [lyndonDividingList_def, Finset.mem_sort]; exact h₁_mem.1)
      have hL₂ := (mem_lyndonDividingList_iff hn).mp
        (by rw [lyndonDividingList_def, Finset.mem_sort]; exact h₂_mem.1)
      have hval : repeatList (L₁.rotate r₁) (n / L₁.length) =
          repeatList (L₂.rotate r₂) (n / L₂.length) := congrArg DeBruijnVertex.val heq
      set w := repeatList (L₁.rotate r₁) (n / L₁.length)
      have hw_len : w.length = n := by
        rw [length_repeatList, List.length_rotate, Nat.div_mul_cancel hL₁.2]
      have hw_ne : w ≠ [] := fun h0 ↦ by
        have h := congrArg List.length h0; rw [hw_len, List.length_nil] at h; omega
      obtain ⟨_, _, huniq⟩ := existsUnique_lyndon_rotate_repeatList hw_ne
      have h1_u := huniq (⟨L₁, hL₁.1, by simp only [hw_len]; exact hL₁.2⟩, r₁)
        ⟨Finset.mem_range.mp h₁_mem.2, by simp only [hw_len, w]⟩
      have h2_u := huniq (⟨L₂, hL₂.1, by simp only [hw_len]; exact hL₂.2⟩, r₂)
        ⟨Finset.mem_range.mp h₂_mem.2, by simp only [hw_len, ← hval]⟩
      have hpair := h1_u.trans h2_u.symm
      exact Sigma.ext (congrArg (fun p ↦ p.1.1) hpair) (heq_of_eq (congrArg Prod.snd hpair))
    · intro u _
      have hu_ne : u.val ≠ [] := fun h0 ↦ by
        have h := congrArg List.length h0; rw [u.length_val, List.length_nil] at h; omega
      obtain ⟨⟨⟨L, hL_lyn, hL_dvd⟩, r⟩, ⟨hr_lt, hu_eq⟩, _⟩ :=
        existsUnique_lyndon_rotate_repeatList hu_ne
      have hL_dvd' : L.length ∣ n := u.length_val ▸ hL_dvd
      have hL_mem : L ∈ lyndonDividingFinset n k := by
        rw [← Finset.mem_sort (· ≤ ·), ← lyndonDividingList_def]
        exact (mem_lyndonDividingList_iff hn).mpr ⟨hL_lyn, hL_dvd'⟩
      refine ⟨⟨L, r⟩, Finset.mem_sigma.mpr ⟨hL_mem, Finset.mem_range.mpr hr_lt⟩, ?_⟩
      have hu_eq' : repeatList (L.rotate r) (n / L.length) = u.val := by
        simpa only [u.length_val] using hu_eq.symm
      ext1; rw [DeBruijnVertex.val_mk]; exact hu_eq'
  rw [hcard, Finset.card_univ, DeBruijnVertex.card, Fintype.card_fin]

end FKMWordSection

/-! ### Boundary Lyndon Words and Cyclic FKM Word -/

section FkmCycleWordSection

private lemma list_lt_of_getElem_lt' {α : Type*} [LinearOrder α] {A B : List α}
    (i : ℕ) (hiA : i < A.length) (hiB : i < B.length)
    (heq : ∀ (j : ℕ) (hj : j < i), A[j]'(Nat.lt_trans hj hiA) = B[j]'(Nat.lt_trans hj hiB))
    (hlt : A[i] < B[i]) : A < B := by
  have htake : A.take i = B.take i := by
    refine List.ext_getElem
      (by rw [List.length_take_of_le hiA.le, List.length_take_of_le hiB.le])
      fun j hj₁ _ ↦ ?_
    rw [List.length_take_of_le hiA.le] at hj₁
    simpa only [List.getElem_take] using heq j hj₁
  rw [← List.take_append_drop i A, List.drop_eq_getElem_cons hiA,
    ← List.take_append_drop i B, List.drop_eq_getElem_cons hiB, htake]
  exact List.Lex.append_left _ (List.Lex.rel hlt) _

private lemma exists_lt_getElem_of_lt_len {α : Type*} [LinearOrder α] {A B : List α}
    (hlen : A.length = B.length) (h : A < B) :
    ∃ i : ℕ, ∃ hi : i < A.length,
      (∀ (j : ℕ) (hj : j < i), A[j]'(Nat.lt_trans hj hi) = B[j]'(hlen ▸ Nat.lt_trans hj hi)) ∧
        A[i] < B[i]'(hlen ▸ hi) := by
  induction A generalizing B with
  | nil =>
    obtain rfl : B = [] := List.length_eq_zero_iff.mp hlen.symm
    exact absurd h (lt_irrefl _)
  | cons a as ih =>
    rcases B with _ | ⟨b, bs⟩
    · simp at hlen
    · cases (h : List.Lex (· < ·) (a :: as) (b :: bs)) with
      | rel hab => exact ⟨0, by simp, fun j hj ↦ by omega, hab⟩
      | cons has =>
        obtain ⟨i, hi, heq, hlt⟩ := ih (by simpa using hlen) has
        refine ⟨i + 1, by simpa using hi, fun j hj ↦ ?_, hlt⟩
        rcases j with _ | j'
        · rfl
        · exact heq j' (by omega)

private lemma append_lt_append_len {α : Type*} [LinearOrder α] {A B : List α}
    (hlen : A.length = B.length) (X Y : List α) (h : A < B) : A ++ X < B ++ Y := by
  obtain ⟨i, hi, heq, hlt⟩ := exists_lt_getElem_of_lt_len hlen h
  have hiB : i < B.length := hlen ▸ hi
  refine list_lt_of_getElem_lt' i (by simp; omega) (by simp; omega) (fun j hj ↦ ?_) ?_
  · rw [List.getElem_append_left (Nat.lt_trans hj hi),
      List.getElem_append_left (Nat.lt_trans hj hiB)]
    exact heq j hj
  · rw [List.getElem_append_left hi, List.getElem_append_left hiB]; exact hlt

private lemma cons_lt_cons_iff {α : Type*} [LinearOrder α] (a b : α) (as bs : List α) :
    a :: as < b :: bs ↔ a < b ∨ (a = b ∧ as < bs) :=
  ⟨fun h ↦ match h with | .rel hab => .inl hab | .cons has => .inr ⟨rfl, has⟩,
    fun h ↦ match h with | .inl hab => .rel hab | .inr ⟨rfl, has⟩ => .cons has⟩

private lemma repeatList_singleton {α : Type*} (a : α) (t : ℕ) :
    repeatList [a] t = List.replicate t a := by
  induction t with
  | zero => rfl
  | succ m ih => simp [repeatList_succ, ih, List.replicate_succ]

private lemma lyndonDividingList_one {n : ℕ} (hn : 1 ≤ n) :
    lyndonDividingList n 1 = [[(0 : Fin 1)]] := by
  have hk : 1 ≤ (1 : ℕ) := le_refl 1
  have hne := lyndonDividingList_ne_nil hn hk
  have hhd : (lyndonDividingList n 1).head hne = [0] := by
    have h := head?_lyndonDividingList hn hk
    rwa [List.head?_eq_some_head hne, Option.some.injEq] at h
  have hgl : (lyndonDividingList n 1).getLast hne = [0] := by
    have h := getLast?_lyndonDividingList hn hk
    rwa [List.getLast?_eq_some_getLast hne, Option.some.injEq] at h
  have hlen1 : (lyndonDividingList n 1).length = 1 := by
    by_contra hne1
    have := List.length_pos_of_ne_nil hne
    have hlt := (List.pairwise_iff_getElem.mp (lyndonDividingList_pairwise_lt n 1))
      0 ((lyndonDividingList n 1).length - 1) (by omega) (by omega) (by omega)
    rw [← List.head_eq_getElem hne, ← List.getLast_eq_getElem hne, hhd, hgl] at hlt
    exact lt_irrefl _ hlt
  obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp hlen1
  obtain rfl : [0] = x := List.mem_singleton.mp (hx ▸ singleton_zero_mem_lyndonDividingList hn hk)
  exact hx

private lemma isLyndon_cons_replicate {α : Type*} [LinearOrder α] {a b : α}
    (hab : a < b) (m : ℕ) : List.IsLyndon (a :: List.replicate m b) := by
  refine List.isLyndon_iff_lt_rotate.mpr ⟨List.cons_ne_nil a _, fun j hj0 hj ↦ ?_⟩
  simp only [List.length_cons, List.length_replicate] at hj
  refine list_lt_of_getElem_lt' 0 (by simp) (by simp) (fun _ ht ↦ by omega) ?_
  simp only [List.getElem_cons_zero, List.getElem_rotate, Nat.zero_add,
    List.length_cons, List.length_replicate, Nat.mod_eq_of_lt hj]
  rcases j with _ | j'
  · omega
  · simp [hab]

private def penultWord (n k : ℕ) (hk : 2 ≤ k) : List (Fin k) :=
  ⟨k - 2, by omega⟩ :: List.replicate (n - 1) ⟨k - 1, by omega⟩

private lemma penultWord_mem {n k : ℕ} (hn : 2 ≤ n) (hk : 2 ≤ k) :
    penultWord n k hk ∈ lyndonDividingList n k := by
  have hlen : (penultWord n k hk).length = n := by simp [penultWord]; omega
  exact (mem_lyndonDividingList_iff (by omega)).mpr
    ⟨isLyndon_cons_replicate (Fin.lt_def.mpr (show k - 2 < k - 1 by omega)) (n - 1),
      by rw [hlen]⟩

private lemma prefix_or_lt_replicate {k : ℕ} (hk : 1 ≤ k) :
    ∀ (m : ℕ) (t : List (Fin k)), t.length ≤ m →
      t <+: List.replicate m ⟨k - 1, by omega⟩ ∨ t < List.replicate m ⟨k - 1, by omega⟩ := by
  intro m t hlen
  induction t generalizing m with
  | nil => exact Or.inl List.nil_prefix
  | cons b bs ih =>
    rcases m with _ | m'
    · simp at hlen
    · simp only [List.length_cons, Nat.succ_le_succ_iff] at hlen
      rcases eq_or_lt_of_le (fin_le_last hk b) with rfl | hlt
      · rcases ih m' hlen with hpref | hlt_bs
        · exact Or.inl (by simpa [List.replicate_succ] using hpref)
        · exact Or.inr ((cons_lt_cons_iff _ _ _ _).mpr (Or.inr ⟨rfl, by simpa⟩))
      · exact Or.inr
          (by rw [List.replicate_succ]; exact (cons_lt_cons_iff _ _ _ _).mpr (Or.inl hlt))

private lemma exists_lt_of_isLyndon_ne_last {k : ℕ} (hk : 1 ≤ k) {M : List (Fin k)}
    (hM : List.IsLyndon M) (hne : M ≠ [⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩]) :
    ∃ a ∈ M, a < ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ := by
  set z : Fin k := ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩
  by_contra hno; push Not at hno
  have hrep : M = List.replicate M.length z := by
    refine List.ext_getElem (by simp) fun j hj _ ↦ ?_
    rw [List.getElem_replicate]
    exact le_antisymm (fin_le_last hk _) (hno _ (List.getElem_mem hj))
  have hlen1 : M.length = 1 := by
    by_contra hne1
    have h1_lt : 1 < M.length := by have := List.length_pos_of_ne_nil hM.ne_nil; omega
    exact hM.isPrimitive.2 1 Nat.one_pos h1_lt (by rw [hrep, List.rotate_replicate])
  exact hne (by rw [hrep, hlen1, List.replicate_one])

private lemma no_between_penultWord_last {n k : ℕ} (hn : 2 ≤ n) (hk : 2 ≤ k)
    {M : List (Fin k)} (hM : M ∈ lyndonDividingList n k)
    (hlt1 : penultWord n k hk < M) (hlt2 : M < [⟨k - 1, by omega⟩]) : False := by
  obtain ⟨hM_lyn, hM_dvd⟩ := (mem_lyndonDividingList_iff (by omega)).mp hM
  have hM_le : M.length ≤ n := Nat.le_of_dvd (by omega) hM_dvd
  set z : Fin k := ⟨k - 1, by omega⟩
  set c : Fin k := ⟨k - 2, by omega⟩
  rcases hM_eq : M with _ | ⟨a, t⟩
  · exact hM_lyn.ne_nil hM_eq
  · have hM_lyn' : List.IsLyndon (a :: t) := hM_eq ▸ hM_lyn
    have ha_lt_z : a < z := by
      rcases eq_or_lt_of_le (fin_le_last (by omega) a) with haz | hlt
      · exfalso
        have hne_z : a :: t ≠ [z] := hM_eq ▸ hlt2.ne
        obtain ⟨x, hx, hxz⟩ := exists_lt_of_isLyndon_ne_last (by omega) hM_lyn' hne_z
        rcases List.mem_cons.mp hx with rfl | hxt
        · exact hxz.ne haz
        · exact not_lt_of_ge (haz ▸ hM_lyn'.head_le_of_mem hxt) hxz
      · exact hlt
    have ha_eq : a = c := le_antisymm (Fin.le_def.mpr (by
      have : a.1 < z.1 := ha_lt_z; dsimp [z, c] at *; omega)) (not_lt.mp fun hlt ↦
      lt_asymm (hM_eq ▸ hlt1) ((cons_lt_cons_iff _ _ _ _).mpr (Or.inl hlt)))
    have ht_len : t.length ≤ n - 1 := by have := hM_le; rw [hM_eq, List.length_cons] at this; omega
    rcases prefix_or_lt_replicate (by omega) (n - 1) t ht_len with hpref | hlt_t
    · obtain ⟨s', hs'⟩ := List.cons_prefix_cons.mpr ⟨ha_eq, hpref⟩
      rcases s' with _ | ⟨x, xs⟩
      · simp only [List.append_nil] at hs'; exact (hM_eq ▸ hlt1).ne' hs'
      · have hgt : a :: t < penultWord n k hk := by
          dsimp only [penultWord]; rw [← hs']; conv_lhs => rw [← List.append_nil (a :: t)]
          exact List.Lex.append_left _ List.Lex.nil _
        exact lt_asymm (hM_eq ▸ hlt1) hgt
    · exact lt_asymm (hM_eq ▸ hlt1) ((cons_lt_cons_iff _ _ _ _).mpr (Or.inr ⟨ha_eq, hlt_t⟩))

private lemma suffix_two_of_pairwise_lt {α : Type*} [LinearOrder α] {L : List α}
    (hpair : L.Pairwise (· < ·)) (hne : L ≠ []) {x y : α}
    (hgetLast : L.getLast hne = y) (hx : x ∈ L) (hxy : x < y)
    (hno : ∀ m ∈ L, ¬ (x < m ∧ m < y)) : ∃ p : List α, L = p ++ [x, y] := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  have hi_lt_last : i < L.length - 1 := by
    rcases Nat.lt_or_eq_of_le (Nat.le_sub_one_of_lt hi) with h | h
    · exact h
    · exfalso; exact hxy.ne (by rw [← hgetLast, List.getLast_eq_getElem]; congr 1)
  have hi_eq : i + 1 = L.length - 1 := by
    by_contra hne_idx
    have hlt1 := (List.pairwise_iff_getElem.mp hpair) i (i + 1) hi (by omega) (Nat.lt_succ_self i)
    have hlt2 : L[i + 1] < y := by
      rw [← hgetLast, List.getLast_eq_getElem]
      exact (List.pairwise_iff_getElem.mp hpair) (i + 1) (L.length - 1) (by omega) (by omega)
        (by omega)
    exact hno L[i + 1] (List.getElem_mem (by omega)) ⟨hlt1, hlt2⟩
  refine ⟨L.take i, ?_⟩
  have hdrop : L.drop i = [L[i], y] := by
    rw [List.drop_eq_getElem_cons hi, List.drop_eq_getElem_cons (by omega),
      show L[i + 1]'(by omega) = y by rw [← hgetLast, List.getLast_eq_getElem]; congr 1,
      List.drop_eq_nil_of_le (by omega)]
  rw [← hdrop, List.take_append_drop]

private lemma replicate_suffix_fkmWord {n k : ℕ} (hn : 2 ≤ n) (hk : 2 ≤ k) :
    List.replicate n ⟨k - 1, by omega⟩ <:+ fkmWord n k := by
  have hne := lyndonDividingList_ne_nil (by omega : 1 ≤ n) (by omega : 1 ≤ k)
  have hgl : (lyndonDividingList n k).getLast hne = [⟨k - 1, by omega⟩] := by
    have h := getLast?_lyndonDividingList (by omega : 1 ≤ n) (by omega : 1 ≤ k)
    rwa [List.getLast?_eq_some_getLast hne, Option.some.injEq] at h
  obtain ⟨p, hp⟩ := suffix_two_of_pairwise_lt (lyndonDividingList_pairwise_lt n k) hne hgl
    (penultWord_mem hn hk)
    ((cons_lt_cons_iff _ _ _ _).mpr (Or.inl (Fin.lt_def.mpr (show k - 2 < k - 1 by omega))))
    (fun m hm ⟨h1, h2⟩ ↦ no_between_penultWord_last hn hk hm h1 h2)
  refine ⟨p.flatten ++ [⟨k - 2, by omega⟩], ?_⟩
  rw [fkmWord_def, hp, List.flatten_append, List.flatten_cons, List.flatten_cons,
    List.flatten_nil, List.append_nil]
  simp only [penultWord, List.append_assoc, List.cons_append, List.nil_append]
  conv_rhs => rw [← List.replicate_succ', Nat.sub_add_cancel (by omega)]


/-- Cyclic length-`n` extension of `fkmWord n k`, obtained by prepending the length-`(n - 1)`
cyclic suffix `(k - 1)^{n - 1}` before `fkmWord n k`. -/
def fkmCycleWord (n k : ℕ) (_hn : 1 ≤ n) (_hk : 1 ≤ k) : List (Fin k) :=
  (repeatList (fkmWord n k) (n - 1)).drop ((n - 1) * (fkmWord n k).length - (n - 1)) ++
    fkmWord n k

lemma fkmCycleWord_def (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) :
    fkmCycleWord n k hn hk =
      (repeatList (fkmWord n k) (n - 1)).drop ((n - 1) * (fkmWord n k).length - (n - 1)) ++
        fkmWord n k :=
  rfl

/-- `fkmCycleWord n k hn hk` equals `(k - 1)^{n - 1} ++ fkmWord n k` for all `1 ≤ n`, `1 ≤ k`. -/
theorem fkmCycleWord_eq_replicate_append (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) :
    fkmCycleWord n k hn hk = List.replicate (n - 1) ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ ++
      fkmWord n k := by
  rw [fkmCycleWord_def]; congr 1
  rcases eq_or_lt_of_le hn with rfl | hn2
  · simp
  · rcases eq_or_lt_of_le hk with rfl | hk2
    · rw [show fkmWord n 1 = [0] by simp [fkmWord_def, lyndonDividingList_one hn],
        repeatList_singleton]; simp
    · obtain ⟨p, hp⟩ := replicate_suffix_fkmWord hn2 hk2
      have hlen_fkm : (fkmWord n k).length = k ^ n := length_fkmWord n k hn
      have h2_pow : ∀ m : ℕ, m ≤ 2 ^ m := fun m ↦ by
        induction m with
        | zero => simp
        | succ m ih =>
          rcases Nat.eq_zero_or_pos m with rfl | _
          · decide
          · calc m + 1 ≤ 2 * m := by omega
              _ ≤ 2 * 2 ^ m := Nat.mul_le_mul_left 2 ih
              _ = 2 ^ (m + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
      have hpow : n ≤ k ^ n := (h2_pow n).trans (Nat.pow_le_pow_left hk2 _)
      have hrep_split : repeatList (fkmWord n k) (n - 1) =
          repeatList (fkmWord n k) (n - 2) ++ fkmWord n k := by
        conv_lhs => rw [show n - 1 = (n - 2) + 1 by omega, repeatList_succ']
      have hsub_len : (n - 1) * (fkmWord n k).length - (n - 1) =
          (repeatList (fkmWord n k) (n - 2)).length + ((fkmWord n k).length - (n - 1)) := by
        rw [length_repeatList, show n - 1 = (n - 2) + 1 by omega, Nat.add_mul, Nat.one_mul]; omega
      have hp' : p.length + n = (fkmWord n k).length := by
        have h := congrArg List.length hp
        simpa only [List.length_append, List.length_replicate] using h
      have hsub1 : (fkmWord n k).length - (n - 1) = p.length + 1 := by omega
      rw [hrep_split, hsub_len, ← List.drop_drop,
        List.drop_left' (rfl : (repeatList (fkmWord n k) (n - 2)).length = _), hsub1]
      conv_lhs => rw [← hp]
      rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append,
        show p.length + 1 - p.length = 1 by omega, List.drop_replicate]

/-- `fkmCycleWord n k hn hk` has exact length `n + (k ^ n - 1)`. -/
lemma length_fkmCycleWord (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) :
    (fkmCycleWord n k hn hk).length = n + (k ^ n - 1) := by
  rw [fkmCycleWord_eq_replicate_append, List.length_append, List.length_replicate,
    length_fkmWord n k hn]
  have hkn : 1 ≤ k ^ n := Nat.one_le_pow n k hk; omega

end FkmCycleWordSection

/-! ### FKM Cyclic Vertex Sequence -/

section FKMCycleVerticesSection

/-- Sequence of `k ^ n` length-`n` sliding-window vertices induced by `fkmCycleWord n k hn hk`. -/
def fkmCycleVertices (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) : List (DeBruijnVertex (Fin k) n) :=
  List.wordToDeBruijnVertices (fkmCycleWord n k hn hk) (length_fkmCycleWord n k hn hk)

lemma fkmCycleVertices_def (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) :
    fkmCycleVertices n k hn hk =
      List.wordToDeBruijnVertices (fkmCycleWord n k hn hk) (length_fkmCycleWord n k hn hk) :=
  rfl

@[simp, grind =]
lemma length_fkmCycleVertices (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) :
    (fkmCycleVertices n k hn hk).length = k ^ n := by
  rw [fkmCycleVertices_def, List.length_wordToDeBruijnVertices]
  have hkn : 1 ≤ k ^ n := Nat.one_le_pow n k hk; omega

lemma getElem_fkmCycleVertices (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) (i : ℕ)
    (hi : i < (fkmCycleVertices n k hn hk).length) :
    ((fkmCycleVertices n k hn hk)[i]'hi).val =
      ((fkmCycleWord n k hn hk).drop i).take n := by
  dsimp only [fkmCycleVertices]
  exact List.getElem_wordToDeBruijnVertices _ _ i _

/-- The FKM vertex sequence begins at `prefMinStart n k hn hk = (k - 1)^{n - 1} 0`. -/
lemma head?_fkmCycleVertices (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) :
    (fkmCycleVertices n k hn hk).head? = some (prefMinStart n k hn hk) := by
  have hkn : 1 ≤ k ^ n := Nat.one_le_pow n k hk
  have hne : fkmCycleVertices n k hn hk ≠ [] := fun h0 ↦ by
    have := congrArg List.length h0; rw [length_fkmCycleVertices, List.length_nil] at this; omega
  rw [List.head?_eq_some_head hne, Option.some.injEq, List.head_eq_getElem]
  ext1
  rw [getElem_fkmCycleVertices, List.drop_zero, fkmCycleWord_eq_replicate_append]
  obtain ⟨L₀, Lrest, hcons⟩ := List.exists_cons_of_ne_nil (lyndonDividingList_ne_nil hn hk)
  have hhd? := head?_lyndonDividingList hn hk
  rw [hcons, List.head?_cons, Option.some.injEq] at hhd?
  have hL₀ : L₀ = [⟨0, hk⟩] := hhd?
  rw [fkmWord_def, hcons, hL₀, List.flatten_cons, List.singleton_append]
  have hsplit : List.replicate (n - 1) (⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ : Fin k) ++
      (⟨0, hk⟩ :: Lrest.flatten) =
      (List.replicate (n - 1) ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ ++ [⟨0, hk⟩]) ++
        Lrest.flatten := by simp
  rw [hsplit, List.take_left' (by simp; omega)]
  rfl

/-- The FKM vertex sequence ends at `(k - 1) ^ n`. -/
lemma getLast?_fkmCycleVertices (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) :
    (fkmCycleVertices n k hn hk).getLast? =
      some (DeBruijnVertex.mk
        (List.replicate n ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩) List.length_replicate) := by
  have hkn : 1 ≤ k ^ n := Nat.one_le_pow n k hk
  have hne : fkmCycleVertices n k hn hk ≠ [] := fun h0 ↦ by
    have := congrArg List.length h0; rw [length_fkmCycleVertices, List.length_nil] at this; omega
  rw [List.getLast?_eq_some_getLast hne, Option.some.injEq, List.getLast_eq_getElem]
  ext1
  rw [getElem_fkmCycleVertices, length_fkmCycleVertices, DeBruijnVertex.val_mk]
  set z : Fin k := ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩
  have hdrop_len : ((fkmCycleWord n k hn hk).drop (k ^ n - 1)).length = n := by
    rw [List.length_drop, length_fkmCycleWord]; omega
  rw [List.take_of_length_le hdrop_len.le]
  rcases eq_or_lt_of_le hn with rfl | hn2
  · have hne_l := lyndonDividingList_ne_nil (le_refl 1) hk
    have hgl : (lyndonDividingList 1 k).getLast hne_l = [z] := by
      have h := getLast?_lyndonDividingList (le_refl 1) hk
      rwa [List.getLast?_eq_some_getLast hne_l, Option.some.injEq] at h
    have hdropLast : lyndonDividingList 1 k = (lyndonDividingList 1 k).dropLast ++ [[z]] := by
      rw [← hgl]; exact (List.dropLast_append_getLast hne_l).symm
    rw [fkmCycleWord_eq_replicate_append, Nat.sub_self, List.replicate_zero, List.nil_append,
      fkmWord_def]
    conv_lhs =>
      rw [hdropLast, List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil]
    have hp_len : ((lyndonDividingList 1 k).dropLast.flatten).length = k ^ 1 - 1 := by
      have hlen := length_fkmWord 1 k (le_refl 1); rw [fkmWord_def] at hlen
      conv_lhs at hlen =>
        rw [hdropLast, List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil]
      simp only [List.length_append, List.length_singleton] at hlen; omega
    rw [← hp_len, List.drop_left]; rfl
  · rcases eq_or_lt_of_le hk with rfl | hk2
    · rw [fkmCycleWord_eq_replicate_append, show (1 : ℕ) ^ n - 1 = 0 by simp, List.drop_zero,
        show fkmWord n 1 = [0] by simp [fkmWord_def, lyndonDividingList_one hn],
        show z = 0 from Fin.ext rfl,
        show (⟨1 - 1, Nat.sub_lt hk Nat.one_pos⟩ : Fin 1) = 0 from Fin.ext rfl,
        ← List.replicate_succ', Nat.sub_add_cancel hn]
    · obtain ⟨p, hp⟩ := replicate_suffix_fkmWord hn2 hk2
      rw [fkmCycleWord_eq_replicate_append, ← hp, ← List.append_assoc]
      have hpref_len : (List.replicate (n - 1) z ++ p).length = k ^ n - 1 := by
        have hp_len : p.length + n = k ^ n := by
          have h := congrArg List.length hp
          rwa [length_fkmWord n k hn, List.length_append, List.length_replicate] at h
        simp only [List.length_append, List.length_replicate]; omega
      rw [← hpref_len, List.drop_left]

/-- Mapping each vertex of `fkmCycleVertices n k hn hk` to its last symbol yields `fkmWord n k`.
-/
theorem map_getLast_fkmCycleVertices (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) :
    (fkmCycleVertices n k hn hk).map
      (fun v ↦ v.val.getLast (fun h0 ↦ by
        have := congrArg List.length h0; rw [v.length_val, List.length_nil] at this; omega)) =
      fkmWord n k := by
  refine List.ext_getElem (by simp [length_fkmWord n k hn]) fun i hi₁ hi₂ ↦ ?_
  have hval := getElem_fkmCycleVertices n k hn hk i
    (by rw [length_fkmCycleVertices, ← length_fkmWord n k hn]; exact hi₂)
  rw [List.getElem_map]
  simp only [List.getLast_eq_getElem, DeBruijnVertex.length_val]
  simp only [hval, List.getElem_take, List.getElem_drop, fkmCycleWord_eq_replicate_append]
  rw [List.getElem_append_right (by simp [List.length_replicate])]
  congr 1; simp only [List.length_replicate]; omega

/-- A vertex `u` belongs to `fkmCycleVertices n k hn hk` iff `u.val` is an infix of
`fkmCycleWord n k hn hk`. -/
lemma mem_fkmCycleVertices_iff_infix (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k)
    (u : DeBruijnVertex (Fin k) n) :
    u ∈ fkmCycleVertices n k hn hk ↔ u.val <:+: fkmCycleWord n k hn hk := by
  let w : { w : List (Fin k) // w.length = n + (k ^ n - 1) } :=
    ⟨fkmCycleWord n k hn hk, length_fkmCycleWord n k hn hk⟩
  let W := List.deBruijnWalkEquiv (Fin k) hn (k ^ n - 1) w
  have hiff := List.infix_deBruijnWalkToWord_iff_mem hn W u
  have hsymm : ((List.deBruijnWalkEquiv (Fin k) hn (k ^ n - 1)).symm W).1 = w.1 :=
    congrArg Subtype.val ((List.deBruijnWalkEquiv (Fin k) hn (k ^ n - 1)).symm_apply_apply w)
  rw [hsymm] at hiff
  exact hiff.symm

end FKMCycleVerticesSection

/-! ### De Bruijn Property of the FKM Cycle Sequence -/

section FKMDeBruijnSection

private lemma take_le_of_le_of_length_eq {α : Type*} [LinearOrder α] {A B : List α}
    (hlen : A.length = B.length) (hle : A ≤ B) (t : ℕ) : A.take t ≤ B.take t := by
  rcases eq_or_lt_of_le hle with rfl | hlt
  · exact le_rfl
  · obtain ⟨i, hi, heq, hlt_i⟩ := exists_lt_getElem_of_lt_len hlen hlt
    by_cases hit : i < t
    · refine le_of_lt (list_lt_of_getElem_lt' i (by simp; omega) (by simp; omega) ?_ ?_)
      · intro j hj; simp only [List.getElem_take]; exact heq j hj
      · simp only [List.getElem_take]; exact hlt_i
    · exact le_of_eq (List.ext_getElem (by simp [hlen]) fun j hj₁ _ ↦ by
        simp only [List.length_take] at hj₁; simp only [List.getElem_take]; exact heq j (by omega))

private lemma take_eq_of_le_of_le {α : Type*} [LinearOrder α] {W M C : List α}
    (hWM_len : W.length = M.length) (hMC_len : M.length = C.length)
    (hWM : W ≤ M) (hMC : M ≤ C) {p : ℕ} (hWC : W.take p = C.take p) :
    M.take p = W.take p :=
  le_antisymm (hWC ▸ take_le_of_le_of_length_eq hMC_len hMC p)
    (take_le_of_le_of_length_eq hWM_len hWM p)

private lemma list_rotate_mod' {α : Type*} (w : List α) (r : ℕ) :
    w.rotate (r % w.length) = w.rotate r := by
  have hmul : ∀ m, w.rotate (w.length * m) = w := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih => rw [Nat.mul_succ, ← List.rotate_rotate, ih, List.rotate_length]
  conv_rhs => rw [← Nat.div_add_mod r w.length, ← List.rotate_rotate, hmul]

private lemma le_rotate_repeatList' {α : Type*} [LinearOrder α] {L : List α}
    (hL : List.IsLyndon L) {q : ℕ} (hq : 1 ≤ q) (r : ℕ) :
    repeatList L q ≤ (repeatList L q).rotate r := by
  have hL_pos : 0 < L.length := List.length_pos_of_ne_nil hL.ne_nil
  rw [rotate_repeatList, ← list_rotate_mod' L r]
  set s := r % L.length
  rcases Nat.eq_zero_or_pos s with hs0 | hs_pos
  · simp [hs0]
  · obtain ⟨q', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0)
    simp only [repeatList_succ]
    exact le_of_lt (append_lt_append_len (by simp) _ _ (hL.lt_rotate hs_pos (Nat.mod_lt r hL_pos)))

private lemma repeatList_le_repeatList_of_isLyndon {α : Type*} [LinearOrder α]
    {n : ℕ} (hn : 1 ≤ n) {L₁ L₂ : List α} (hL₁ : List.IsLyndon L₁) (hL₂ : List.IsLyndon L₂)
    (hd₁ : L₁.length ∣ n) (hd₂ : L₂.length ∣ n) :
    L₁ ≤ L₂ ↔ repeatList L₁ (n / L₁.length) ≤ repeatList L₂ (n / L₂.length) := by
  constructor
  · intro hle
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact le_rfl
    · exact le_of_lt ((repeatList_lt_repeatList_of_isLyndon hn hL₁ hL₂ hd₁ hd₂).mp hlt)
  · intro hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · have hlt_iff := repeatList_lt_repeatList_of_isLyndon hn hL₁ hL₂ hd₁ hd₂
      by_contra hgt
      rcases lt_trichotomy L₁ L₂ with h | rfl | h
      · exact (hlt_iff.mp h).ne heq
      · exact hgt le_rfl
      · exact ((repeatList_lt_repeatList_of_isLyndon hn hL₂ hL₁ hd₂ hd₁).mp h).ne heq.symm
    · exact le_of_lt ((repeatList_lt_repeatList_of_isLyndon hn hL₁ hL₂ hd₁ hd₂).mpr hlt)

private lemma not_isLyndon_take_repeatList {α : Type*} [LinearOrder α] {L : List α}
    (hL : List.IsLyndon L) {e q : ℕ} (hle_lt : L.length < e) (hq : e ≤ q * L.length) :
    ¬ List.IsLyndon ((repeatList L q).take e) := by
  intro hP_lyn
  set P := (repeatList L q).take e
  have hP_len : P.length = e := List.length_take_of_le ((length_repeatList L q).symm ▸ hq)
  have hL_pos : 0 < L.length := List.length_pos_of_ne_nil hL.ne_nil
  have hP_get : ∀ (j : ℕ) (hj : j < e),
      P[j]'(hP_len ▸ hj) = L[j % L.length]'(Nat.mod_lt j hL_pos) := fun j hj ↦ by
    rw [List.getElem_take, getElem_repeatList]
  have hlt_rot : P < P.rotate L.length := hP_lyn.lt_rotate hL_pos (hP_len ▸ hle_lt)
  have hrot_left : ∀ (j : ℕ) (hj : j < e - L.length),
      (P.rotate L.length)[j]'(by simp [hP_len]; omega) = P[j]'(hP_len ▸ by omega) := fun j hj ↦ by
    have hmod : (j + L.length) % P.length = j + L.length := by
      rw [hP_len]; exact Nat.mod_eq_of_lt (by omega)
    simp only [List.getElem_rotate, hmod, hP_get (j + L.length) (by omega), hP_get j (by omega),
      Nat.add_mod_right]
  set r₀ := (e - L.length) % L.length
  rcases Nat.eq_zero_or_pos r₀ with hr0 | hr0_pos
  · have hrot_eq : P.rotate L.length = P := by
      refine List.ext_getElem (by simp [hP_len]) fun j hj₁ hj₂ ↦ ?_
      rw [hP_len] at hj₂
      by_cases hj : j < e - L.length
      · exact hrot_left j hj
      · have hmod : (j + L.length) % P.length = j - (e - L.length) := by
          rw [hP_len, show j + L.length = (j - (e - L.length)) + e by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        simp only [List.getElem_rotate, hmod, hP_get (j - (e - L.length)) (by omega), hP_get j hj₂]
        congr 1
        conv_rhs => rw [show j = (e - L.length) + (j - (e - L.length)) by omega, Nat.add_mod]
        dsimp only [r₀] at hr0; rw [hr0, Nat.zero_add, Nat.mod_mod]
    exact hlt_rot.ne' hrot_eq
  · obtain ⟨s₀, hs₀, heq_s, hlt_s⟩ :=
      exists_lt_getElem_of_lt_len (by simp) (hL.lt_rotate hr0_pos (Nat.mod_lt _ hL_pos))
    have hrot_right : ∀ (s : ℕ) (hs : s < L.length),
        (P.rotate L.length)[(e - L.length) + s]'(by simp [hP_len]; omega) = L[s]'hs ∧
        P[(e - L.length) + s]'(hP_len ▸ by omega) =
          (L.rotate r₀)[s]'(by simpa only [List.length_rotate] using hs) := fun s hs ↦ by
      refine ⟨?_, ?_⟩
      · have hmod : ((e - L.length) + s + L.length) % P.length = s := by
          rw [hP_len, show (e - L.length) + s + L.length = s + e by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (lt_trans hs hle_lt)]
        simp only [List.getElem_rotate, hmod, hP_get s (lt_trans hs hle_lt), Nat.mod_eq_of_lt hs]
      · simp only [hP_get ((e - L.length) + s) (by omega), List.getElem_rotate]
        congr 1; rw [Nat.add_mod, Nat.mod_eq_of_lt hs, Nat.add_comm]
    have hlt_P : P.rotate L.length < P := by
      have hi1 : (e - L.length) + s₀ < (P.rotate L.length).length := by simp [hP_len]; omega
      have hi2 : (e - L.length) + s₀ < P.length := by rw [hP_len]; omega
      refine list_lt_of_getElem_lt' ((e - L.length) + s₀) hi1 hi2 (fun j hj ↦ ?_) ?_
      · by_cases hj_left : j < e - L.length
        · exact hrot_left j hj_left
        · have hs : j - (e - L.length) < s₀ := by omega
          have hpair := hrot_right (j - (e - L.length)) (lt_trans hs hs₀)
          have h1 : (P.rotate L.length)[j]'(Nat.lt_trans hj hi1) =
              (P.rotate L.length)[(e - L.length) + (j - (e - L.length))]'(by
                simp [hP_len]; omega) := by congr 1; omega
          have h2 : P[(e - L.length) + (j - (e - L.length))]'(hP_len ▸ by omega) =
              P[j]'(Nat.lt_trans hj hi2) := by congr 1; omega
          exact h1.trans (hpair.1.trans ((heq_s _ hs).trans (hpair.2.symm.trans h2)))
      · exact (hrot_right s₀ hs₀).1.trans_lt (hlt_s.trans_eq (hrot_right s₀ hs₀).2.symm)
    exact lt_asymm hlt_rot hlt_P

private lemma split_last_lt_of_ne_replicate {k : ℕ} (hk : 1 ≤ k) {M : List (Fin k)}
    (hmem : ∃ a ∈ M, a < ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩) :
    ∃ M_pre : List (Fin k), ∃ c : Fin k, ∃ s : ℕ,
      c < ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ ∧
      M = M_pre ++ [c] ++ List.replicate s ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ := by
  set z : Fin k := ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩
  induction M using List.reverseRecOn with
  | nil => rcases hmem with ⟨_, h0, _⟩; simp at h0
  | append_singleton M' a ih =>
    rcases eq_or_lt_of_le (fin_le_last hk a) with rfl | hlt
    · have hmem' : ∃ x ∈ M', x < z := by
        rcases hmem with ⟨x, hx, hxz⟩
        rcases List.mem_append.mp hx with hxM | hx1
        · exact ⟨x, hxM, hxz⟩
        · simp only [List.mem_singleton] at hx1; subst hx1; exact absurd rfl hxz.ne
      obtain ⟨M_pre, c, s, hcz, rfl⟩ := ih hmem'
      exact ⟨M_pre, c, s + 1, hcz, by simp only [List.append_assoc, List.replicate_succ']; rfl⟩
    · exact ⟨M', a, 0, hlt, by simp⟩

private lemma isLyndon_W_cand {k : ℕ} (hk : 2 ≤ k) {L W_pre : List (Fin k)}
    (hL : List.IsLyndon L) {q s : ℕ} (hq : 1 ≤ q) {c : Fin k}
    (hc : c < ⟨k - 1, by omega⟩) (hW_pre : W_pre ≠ [])
    (hW_eq : repeatList L q = W_pre ++ [c] ++ List.replicate s ⟨k - 1, by omega⟩) :
    List.IsLyndon (W_pre ++ [⟨c.1 + 1, by have : c.1 < k - 1 := hc; omega⟩] ++
      List.replicate s ⟨k - 1, by omega⟩) := by
  set z : Fin k := ⟨k - 1, by omega⟩
  set c' : Fin k := ⟨c.1 + 1, by have : c.1 < k - 1 := hc; omega⟩
  set W := repeatList L q
  set W_cand := W_pre ++ [c'] ++ List.replicate s z
  refine List.isLyndon_iff_lt_suffix_append.mpr ⟨fun h0 ↦ by
    have := congrArg List.length h0; simp [W_cand] at this, fun A B hA hB hAB ↦ ?_⟩
  have hW_head_lt : W_pre.head hW_pre < z := by
    have hW_ne : W ≠ [] := fun h0 ↦ by
      have hlen := congrArg List.length h0
      simp only [W, length_repeatList, List.length_nil] at hlen
      have := List.length_pos_of_ne_nil hL.ne_nil
      rcases Nat.mul_eq_zero.mp hlen with h | h <;> omega
    have hc_mem_L : c ∈ L := by
      have hcW : c ∈ W := by rw [hW_eq]; simp
      obtain ⟨i, _, hi_eq⟩ := List.getElem_of_mem hcW
      rw [← hi_eq, getElem_repeatList]; exact List.getElem_mem _
    have hhead_eq : W_pre.head hW_pre = L.head hL.ne_nil := by
      have h1 : W.head hW_ne = W_pre.head hW_pre := by
        simp_rw [hW_eq, List.append_assoc]; exact List.head_append_of_ne_nil hW_pre
      have h2 : W.head hW_ne = L.head hL.ne_nil := by
        obtain ⟨q', hq'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0)
        simp only [W, hq', repeatList_succ]; exact List.head_append_of_ne_nil hL.ne_nil
      exact h1.symm.trans h2
    have hle_c : L.head hL.ne_nil ≤ c := by
      rcases List.exists_cons_of_ne_nil hL.ne_nil with ⟨l₀, ls, hl⟩
      rw [show L.head hL.ne_nil = l₀ by simp [hl]]
      rcases List.mem_cons.mp (hl ▸ hc_mem_L) with rfl | h
      · exact le_rfl
      · exact (hl ▸ hL).head_le_of_mem h
    exact lt_of_le_of_lt (hhead_eq ▸ hle_c) hc
  by_cases hA_le : A.length ≤ W_pre.length
  · have hA_eq : A = W_pre.take A.length := by
      have h1 : (A ++ B).take A.length = (W_pre ++ ([c'] ++ List.replicate s z)).take A.length := by
        rw [← hAB]; simp only [W_cand, List.append_assoc]
      rwa [List.take_left, List.take_append_of_le_length hA_le] at h1
    set D := W_pre.drop A.length
    have hAD : A ++ D = W_pre := by rw [hA_eq, List.take_append_drop]
    have hB_eq : B = D ++ [c'] ++ List.replicate s z := List.append_cancel_left (by
      rw [← hAB]; simp only [W_cand, ← hAD, List.append_assoc])
    set R := (D ++ [c] ++ List.replicate s z) ++ A
    have hR_eq : R = W.rotate A.length := by
      have hW_split : W = A ++ (D ++ [c] ++ List.replicate s z) := by
        rw [hW_eq, ← hAD]; simp only [List.append_assoc]
      conv_rhs => rw [hW_split, List.rotate_append_length_eq]
    set p := D.length
    have hpm : p + 1 ≤ W_pre.length := by
      have h1 := congrArg List.length hAD; have := List.length_pos_of_ne_nil hA
      rw [List.length_append] at h1; omega
    have htake_eq : W_cand.take (p + 1) = W.take (p + 1) := by
      simp only [W_cand, hW_eq, List.append_assoc]
      rw [List.take_append_of_le_length hpm, List.take_append_of_le_length hpm]
    have htake_le : W.take (p + 1) ≤ R.take (p + 1) :=
      take_le_of_le_of_length_eq (by rw [hR_eq, List.length_rotate])
        (hR_eq ▸ le_rotate_repeatList' hL hq A.length) (p + 1)
    have hR_take : R.take (p + 1) = D ++ [c] := by
      rw [show R = (D ++ [c]) ++ (List.replicate s z ++ A) by simp only [R, List.append_assoc]]
      exact List.take_left' (by simp [p])
    have hBA_take : (B ++ A).take (p + 1) = D ++ [c'] := by
      rw [show B ++ A = (D ++ [c']) ++ (List.replicate s z ++ A) by
        simp only [hB_eq, List.append_assoc]]
      exact List.take_left' (by simp [p])
    have hlt_c : D ++ [c] < D ++ [c'] :=
      List.Lex.append_left _ (List.Lex.rel (Fin.lt_def.mpr (by change c.1 < c.1 + 1; omega))) _
    have hlt_take : W_cand.take (p + 1) < (B ++ A).take (p + 1) := by
      rw [htake_eq, hBA_take]; exact lt_of_le_of_lt (hR_take ▸ htake_le) hlt_c
    have hlen_take : (W_cand.take (p + 1)).length = ((B ++ A).take (p + 1)).length := by
      have h1 := congrArg List.length hAB
      simp only [W_cand, List.length_append, List.length_singleton, List.length_replicate] at h1
      rw [List.length_take_of_le (by simp [W_cand]; omega),
        List.length_take_of_le (by rw [List.length_append]; omega)]
    rw [← List.take_append_drop (p + 1) W_cand, ← List.take_append_drop (p + 1) (B ++ A)]
    exact append_lt_append_len hlen_take _ _ hlt_take
  · have hB_head : B[0]'(List.length_pos_of_ne_nil hB) = z := by
      have hge : (W_pre ++ [c']).length ≤ A.length := by simp; omega
      have h1 : (A ++ B)[A.length]'(by simp [List.length_pos_of_ne_nil hB]) =
          B[0]'(List.length_pos_of_ne_nil hB) := by simp
      have h2 : (A ++ B)[A.length]'(by simp [List.length_pos_of_ne_nil hB]) =
          W_cand[A.length]'(by rw [hAB]; simp [List.length_pos_of_ne_nil hB]) := by simp_rw [← hAB]
      rw [← h1, h2]; simp only [W_cand, List.getElem_append_right hge, List.getElem_replicate]
    refine list_lt_of_getElem_lt' 0 (by simp [W_cand])
      (by simp [List.length_pos_of_ne_nil hB]) (fun _ ht ↦ by omega) ?_
    have h0 : W_cand[0]'(by simp [W_cand]) = W_pre.head hW_pre := by
      simp only [W_cand, List.append_assoc,
        List.getElem_append_left (List.length_pos_of_ne_nil hW_pre), List.head_eq_getElem]
    have h1 : (B ++ A)[0]'(by simp [List.length_pos_of_ne_nil hB]) = z := by
      rw [List.getElem_append_left (List.length_pos_of_ne_nil hB), hB_head]
    rwa [h0, h1]

private lemma lyndon_succ_prefix_fact {n k : ℕ} (hn : 2 ≤ n) (hk : 2 ≤ k) {i : ℕ}
    (hi1 : i + 1 < (lyndonDividingList n k).length)
    {M_pre : List (Fin k)} {c : Fin k} {s : ℕ} (hc : c < ⟨k - 1, by omega⟩)
    (hM_eq : (lyndonDividingList n k)[i]'(by omega) =
      M_pre ++ [c] ++ List.replicate s ⟨k - 1, by omega⟩) :
    let M := (lyndonDividingList n k)[i]'(by omega)
    let M_next := (lyndonDividingList n k)[i + 1]'hi1
    let W_pre := repeatList M (n / M.length - 1) ++ M_pre
    W_pre <+: repeatList M_next (n / M_next.length) ∧ W_pre <+: M_next := by
  intro M M_next W_pre
  have hM_mem : M ∈ lyndonDividingList n k := List.getElem_mem (by omega)
  have hM_spec := (mem_lyndonDividingList_iff (by omega : 1 ≤ n)).mp hM_mem
  have hMn_spec := (mem_lyndonDividingList_iff (by omega : 1 ≤ n)).mp (List.getElem_mem hi1)
  have hM_lyn := hM_spec.1; have hM_dvd := hM_spec.2
  have hMn_lyn := hMn_spec.1; have hMn_dvd := hMn_spec.2
  have hM_pos : 0 < M.length := List.length_pos_of_ne_nil hM_lyn.ne_nil
  have hq_pos : 0 < n / M.length := Nat.div_pos (Nat.le_of_dvd (by omega) hM_dvd) hM_pos
  have hqn_pos : 0 < n / M_next.length :=
    Nat.div_pos (Nat.le_of_dvd (by omega) hMn_dvd) (List.length_pos_of_ne_nil hMn_lyn.ne_nil)
  set z : Fin k := ⟨k - 1, by omega⟩
  have hne_l := lyndonDividingList_ne_nil (by omega : 1 ≤ n) (by omega : 1 ≤ k)
  have hM_lt_z : M < [z] := by
    have hgl : (lyndonDividingList n k).getLast hne_l = [z] := by
      have h := getLast?_lyndonDividingList (by omega : 1 ≤ n) (by omega : 1 ≤ k)
      rwa [List.getLast?_eq_some_getLast hne_l, Option.some.injEq] at h
    have hlt := (List.pairwise_iff_getElem.mp (lyndonDividingList_pairwise_lt n k))
      i ((lyndonDividingList n k).length - 1) (by omega) (by omega) (by omega)
    rwa [← List.getLast_eq_getElem hne_l, hgl] at hlt
  by_cases hpen : M = penultWord n k hk
  · have hM_len : M.length = n := by rw [hpen]; simp [penultWord]; omega
    have hMpre0 : M_pre = [] := by
      by_contra hne_p
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (List.length_pos_of_ne_nil hne_p).ne'
      have hlen_lt : M_pre.length < M.length := by
        have h1 := congrArg List.length hM_eq
        change M.length = _ at h1; simp at h1; omega
      have hz_at : M[M_pre.length]? = some z := by
        rw [hpen]; dsimp only [penultWord]
        rw [hm, List.getElem?_cons_succ, List.getElem?_replicate]
        simp [show m < n - 1 by omega]; rfl
      have hc_at : M[M_pre.length]? = some c := by
        dsimp only [M]; rw [hM_eq, List.append_assoc, List.getElem?_append_right (le_refl _),
          Nat.sub_self, List.cons_append, List.getElem?_cons_zero]
      exact hc.ne (Option.some.inj (hc_at.symm.trans hz_at))
    rw [show W_pre = [] by simp [W_pre, hM_len, Nat.div_self (by omega : 0 < n), hMpre0]]
    exact ⟨List.nil_prefix, List.nil_prefix⟩
  · have hM_lt : M < penultWord n k hk := by
      rcases lt_trichotomy M (penultWord n k hk) with h | h | h
      · exact h
      · exact absurd h hpen
      · exact absurd h (fun hlt ↦ no_between_penultWord_last hn hk hM_mem hlt hM_lt_z)
    set c' : Fin k := ⟨c.1 + 1, by have : c.1 < k - 1 := hc; omega⟩
    set W := repeatList M (n / M.length)
    set W_cand := W_pre ++ [c'] ++ List.replicate s z
    have hW_eq : W = W_pre ++ [c] ++ List.replicate s z := by
      conv_lhs =>
        dsimp only [W]; rw [show n / M.length = (n / M.length - 1) + 1 by omega, repeatList_succ']
        rhs; change (lyndonDividingList n k)[i]'(by omega); rw [hM_eq]
      simp only [W_pre, List.append_assoc]
    have hW_len : W.length = n := by rw [length_repeatList, Nat.div_mul_cancel hM_dvd]
    have hWcand_len : W_cand.length = n := by
      have h1 := congrArg List.length hW_eq; simpa [W_cand, hW_len] using h1.symm
    have hWcand_lyn : List.IsLyndon W_cand := by
      by_cases hpre : W_pre = []
      · have hq1 : n / M.length = 1 := by
          by_contra hne1
          have h1 : (repeatList M (n / M.length - 1)).length ≤ W_pre.length := by simp [W_pre]
          rw [hpre, List.length_nil, Nat.le_zero, length_repeatList] at h1
          rcases Nat.mul_eq_zero.mp h1 with h | h <;> omega
        have hMpre0 : M_pre = [] := by simpa [W_pre, hq1] using hpre
        have hs_eq : s = n - 1 := by
          have hlen := congrArg List.length hW_eq; simp [hW_len, hpre] at hlen; omega
        have hM_shape : M = c :: List.replicate (n - 1) z := by simpa [hMpre0, hs_eq] using hM_eq
        have hc_lt : c < ⟨k - 2, by omega⟩ := by
          rw [hM_shape] at hM_lt; dsimp [penultWord] at hM_lt; rw [cons_lt_cons_iff] at hM_lt
          exact hM_lt.elim id (fun h ↦ absurd h.2 (lt_irrefl _))
        have hc'_lt : c' < z := Fin.lt_def.mpr
          (by change c.1 + 1 < k - 1; have : c.1 < k - 2 := hc_lt; omega)
        simpa [W_cand, hpre, hs_eq] using isLyndon_cons_replicate hc'_lt (n - 1)
      · exact isLyndon_W_cand hk hM_lyn hq_pos hc hpre hW_eq
    have hWcand_mem : W_cand ∈ lyndonDividingList n k :=
      (mem_lyndonDividingList_iff (by omega : 1 ≤ n)).mpr ⟨hWcand_lyn, hWcand_len ▸ dvd_refl n⟩
    have hW_lt_cand : W < W_cand := by
      rw [hW_eq]; simp only [W_cand, List.append_assoc]
      exact List.Lex.append_left _
        (List.Lex.rel (Fin.lt_def.mpr (by change c.1 < c.1 + 1; omega))) _
    have hM_lt_cand : M < W_cand := by
      rw [repeatList_lt_repeatList_of_isLyndon (by omega : 1 ≤ n) hM_lyn hWcand_lyn hM_dvd
        (hWcand_len ▸ dvd_refl n), show n / W_cand.length = 1 by rw [hWcand_len, Nat.div_self
          (by omega)]]
      simpa [repeatList_succ, repeatList_zero] using hW_lt_cand
    have hMn_le_cand : M_next ≤ W_cand := by
      obtain ⟨j, hj, hj_eq⟩ := List.getElem_of_mem hWcand_mem
      have hij : i < j := by
        by_contra hle
        rcases eq_or_lt_of_le (Nat.le_of_not_lt hle) with rfl | hji
        · exact hM_lt_cand.ne hj_eq
        · exact lt_asymm hM_lt_cand (hj_eq ▸ (List.pairwise_iff_getElem.mp
            (lyndonDividingList_pairwise_lt n k)) j i hj (by omega) hji)
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hij) with rfl | hjgt
      · exact le_of_eq hj_eq
      · exact le_of_lt (hj_eq ▸ (List.pairwise_iff_getElem.mp (lyndonDividingList_pairwise_lt n k))
          (i + 1) j hi1 hj hjgt)
    set W_next := repeatList M_next (n / M_next.length)
    have hWnext_len : W_next.length = n := by rw [length_repeatList, Nat.div_mul_cancel hMn_dvd]
    have hM_lt_Mn : M < M_next :=
      (List.pairwise_iff_getElem.mp (lyndonDividingList_pairwise_lt n k)) i (i + 1) (by omega) hi1
        (Nat.lt_succ_self i)
    have hW_lt_next : W < W_next :=
      (repeatList_lt_repeatList_of_isLyndon (by omega : 1 ≤ n) hM_lyn hMn_lyn hM_dvd hMn_dvd).mp
        hM_lt_Mn
    have hWnext_le_cand : W_next ≤ W_cand := by
      have h := (repeatList_le_repeatList_of_isLyndon (by omega : 1 ≤ n) hMn_lyn hWcand_lyn
        hMn_dvd (hWcand_len ▸ dvd_refl n)).mp hMn_le_cand
      rw [show n / W_cand.length = 1 by rw [hWcand_len, Nat.div_self (by omega)]] at h
      simpa [repeatList_succ, repeatList_zero] using h
    have hWC_take : W.take W_pre.length = W_cand.take W_pre.length := by
      rw [hW_eq]; simp only [W_cand, List.append_assoc]; rw [List.take_left, List.take_left]
    have hWnext_take : W_next.take W_pre.length = W_pre := by
      have h := take_eq_of_le_of_le (hW_len.trans hWnext_len.symm)
        (hWnext_len.trans hWcand_len.symm) (le_of_lt hW_lt_next) hWnext_le_cand hWC_take
      rwa [hW_eq, List.append_assoc, List.take_left] at h
    have hpref_Wnext : W_pre <+: W_next := hWnext_take ▸ List.take_prefix W_pre.length W_next
    refine ⟨hpref_Wnext, ?_⟩
    have hMn_pref_Wnext : M_next <+: W_next := by
      obtain ⟨q', hq'⟩ := Nat.exists_eq_succ_of_ne_zero hqn_pos.ne'
      exact ⟨repeatList M_next q', by simp [W_next, hq', repeatList_succ]⟩
    have hlen_le : W_pre.length ≤ M_next.length := by
      by_contra hlt_len
      have hMn_lt : M_next.length < W_pre.length := Nat.lt_of_not_ge hlt_len
      have hMn_eq_W : M_next = W.take M_next.length := by
        have h1 : W_next.take M_next.length = M_next := by
          obtain ⟨t, ht⟩ := hMn_pref_Wnext; rw [← ht, List.take_left]
        have h2 : W.take M_next.length = W_next.take M_next.length := by
          have hW_take : W.take W_pre.length = W_pre := by
            rw [hW_eq, List.append_assoc, List.take_left]
          conv_lhs => rw [show M_next.length = min M_next.length W_pre.length by omega,
            ← List.take_take, hW_take]
          conv_rhs => rw [show M_next.length = min M_next.length W_pre.length by omega,
            ← List.take_take, hWnext_take]
        exact h1.symm.trans h2.symm
      have hM_lt_len : M.length < M_next.length := by
        by_contra hle_M
        have hMn_le_M : M_next.length ≤ M.length := Nat.le_of_not_gt hle_M
        have hM_pref_W : M <+: W := by
          obtain ⟨q', hq'⟩ := Nat.exists_eq_succ_of_ne_zero hq_pos.ne'
          exact ⟨repeatList M q', by simp [W, hq', repeatList_succ]⟩
        obtain ⟨t, ht⟩ : M_next <+: M := by
          obtain ⟨t', ht'⟩ := hM_pref_W
          rw [hMn_eq_W, ← ht', List.take_append_of_le_length hMn_le_M]; exact List.take_prefix _ _
        rcases t with _ | ⟨a, ts⟩
        · simp only [List.append_nil] at ht; exact hM_lt_Mn.ne ht.symm
        · have hgt : M_next < M := by
            rw [← ht]; conv_lhs => rw [← List.append_nil M_next]
            exact List.Lex.append_left _ List.Lex.nil _
          exact lt_asymm hM_lt_Mn hgt
      have hW_pre_lt : W_pre.length ≤ (n / M.length) * M.length := by
        have h1 := congrArg List.length hW_eq
        rw [hW_len] at h1; rw [Nat.div_mul_cancel hM_dvd]
        simp only [List.length_append, List.length_singleton, List.length_replicate] at h1; omega
      exact not_isLyndon_take_repeatList hM_lyn hM_lt_len (le_trans hMn_lt.le hW_pre_lt)
        (hMn_eq_W ▸ hMn_lyn)
    obtain ⟨t, ht⟩ := hpref_Wnext; obtain ⟨t', ht'⟩ := hMn_pref_Wnext
    have htake1 : W_next.take W_pre.length = W_pre := by rw [← ht, List.take_left]
    have htake2 : W_next.take W_pre.length = M_next.take W_pre.length := by
      rw [← ht', List.take_append_of_le_length hlen_le]
    rw [← htake1, htake2]; exact List.take_prefix _ _

private lemma take_append_repeatList_rotate_le {α : Type*} (L : List α) {r : ℕ}
    (hr : r ≤ L.length) :
    ∀ m : ℕ, L.take r ++ repeatList (L.rotate r) m = repeatList L m ++ L.take r := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 : L.take r ++ repeatList (L.rotate r) (m + 1) =
        (L.take r ++ L.drop r) ++ (L.take r ++ repeatList (L.rotate r) m) := by
      rw [repeatList_succ]; conv_lhs => rhs; lhs; rw [List.rotate_eq_drop_append_take hr]
      simp only [List.append_assoc]
    rw [h1, List.take_append_drop, ih, repeatList_succ, List.append_assoc]

private lemma repeatList_rotate_eq {α : Type*} (L : List α) {r q : ℕ}
    (hr : r ≤ L.length) (hq : 1 ≤ q) :
    repeatList (L.rotate r) q = L.drop r ++ repeatList L (q - 1) ++ L.take r := by
  conv_lhs =>
    rw [show q = (q - 1) + 1 by omega, repeatList_succ]; lhs
    rw [List.rotate_eq_drop_append_take hr]
  rw [List.append_assoc, List.append_assoc, take_append_repeatList_rotate_le L hr (q - 1)]

private lemma infix_flatten_two {α : Type*} {L : List (List α)} {i : ℕ} (hi1 : i + 1 < L.length) :
    L[i] ++ L[i + 1] <:+: L.flatten := by
  have h1 := List.drop_eq_getElem_cons (by omega : i < L.length)
  rw [List.drop_eq_getElem_cons hi1] at h1
  refine ⟨(L.take i).flatten, (L.drop (i + 2)).flatten, ?_⟩
  conv_rhs => rw [← List.take_append_drop i L, h1, List.flatten_append, List.flatten_cons,
    List.flatten_cons]
  simp only [List.append_assoc]

private lemma infix_flatten_three {α : Type*} {L : List (List α)} {i : ℕ}
    (hi2 : i + 2 < L.length) :
    L[i] ++ L[i + 1] ++ L[i + 2] <:+: L.flatten := by
  have h1 := List.drop_eq_getElem_cons (by omega : i < L.length)
  have h2 := List.drop_eq_getElem_cons (by omega : i + 1 < L.length)
  rw [List.drop_eq_getElem_cons hi2] at h2; rw [h2] at h1
  refine ⟨(L.take i).flatten, (L.drop (i + 3)).flatten, ?_⟩
  conv_rhs => rw [← List.take_append_drop i L, h1, List.flatten_append, List.flatten_cons,
    List.flatten_cons, List.flatten_cons]
  simp only [List.append_assoc]

private lemma lt_last_of_ne_last {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) {j : ℕ}
    (hj : j < (lyndonDividingList n k).length)
    (hne : (lyndonDividingList n k)[j] ≠ [⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩]) :
    j + 1 < (lyndonDividingList n k).length ∧
      (lyndonDividingList n k)[j] < [⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩] := by
  have hne_l := lyndonDividingList_ne_nil hn hk
  have hgl : (lyndonDividingList n k).getLast hne_l = [⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩] := by
    have h := getLast?_lyndonDividingList hn hk
    rwa [List.getLast?_eq_some_getLast hne_l, Option.some.injEq] at h
  have hj1 : j + 1 < (lyndonDividingList n k).length := by
    rcases Nat.lt_or_eq_of_le (Nat.le_sub_one_of_lt hj) with h | h
    · omega
    · exact absurd (by rw [← hgl, List.getLast_eq_getElem]; congr 1) hne
  have hlast := (List.pairwise_iff_getElem.mp (lyndonDividingList_pairwise_lt n k))
    j ((lyndonDividingList n k).length - 1) hj (by omega) (by omega)
  exact ⟨hj1, by rwa [← List.getLast_eq_getElem hne_l, hgl] at hlast⟩

private lemma replicate_prefix_fkmWord {n k : ℕ} (hn : 2 ≤ n) (hk : 2 ≤ k) :
    List.replicate n ⟨0, by omega⟩ <+: fkmWord n k := by
  have hne := lyndonDividingList_ne_nil (by omega : 1 ≤ n) (by omega : 1 ≤ k)
  have hhd : (lyndonDividingList n k).head hne = [⟨0, by omega⟩] := by
    have h := head?_lyndonDividingList (by omega : 1 ≤ n) (by omega : 1 ≤ k)
    rwa [List.head?_eq_some_head hne, Option.some.injEq] at h
  have h0_lt := lt_last_of_ne_last (by omega : 1 ≤ n) (by omega : 1 ≤ k)
    (List.length_pos_of_ne_nil hne) (by
      rw [← List.head_eq_getElem hne, hhd]; intro h
      have := congrArg (fun l : List (Fin k) ↦ l[0]?.map Fin.val) h
      simp at this; omega)
  have hM0 : (lyndonDividingList n k)[0]'(List.length_pos_of_ne_nil hne) =
      [] ++ [⟨0, by omega⟩] ++ List.replicate 0 ⟨k - 1, by omega⟩ := by
    rw [← List.head_eq_getElem hne, hhd]; rfl
  have hsucc := lyndon_succ_prefix_fact hn hk h0_lt.1
    (Fin.lt_def.mpr (show 0 < k - 1 by omega)) hM0
  have hpref : List.replicate (n - 1) ⟨0, by omega⟩ <+:
      (lyndonDividingList n k)[1]'h0_lt.1 := by
    simp only [← List.head_eq_getElem hne, hhd, List.length_singleton, Nat.div_one,
      repeatList_singleton, List.append_nil] at hsucc
    exact hsucc.2
  have hsplit : lyndonDividingList n k =
      [⟨0, by omega⟩] :: (lyndonDividingList n k)[1]'h0_lt.1 ::
        (lyndonDividingList n k).drop 2 := by
    have h1 := List.drop_eq_getElem_cons (List.length_pos_of_ne_nil hne)
    rw [← List.head_eq_getElem hne, hhd, List.drop_eq_getElem_cons h0_lt.1] at h1
    simpa only [List.drop_zero] using h1
  rw [fkmWord_def, hsplit, List.flatten_cons, List.flatten_cons, List.singleton_append]
  obtain ⟨t, ht⟩ := hpref
  refine ⟨t ++ ((lyndonDividingList n k).drop 2).flatten, ?_⟩
  rw [← ht, List.append_assoc, ← List.cons_append, ← List.replicate_succ,
    Nat.sub_add_cancel (by omega)]

private lemma fkmCycleVertices_all_mem (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k)
    (u : DeBruijnVertex (Fin k) n) : u ∈ fkmCycleVertices n k hn hk := by
  rw [mem_fkmCycleVertices_iff_infix]
  rcases eq_or_lt_of_le hn with rfl | hn2
  · obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp u.length_val
    obtain ⟨p, t, hpt⟩ := List.append_of_mem ((mem_lyndonDividingList_iff (le_refl 1)).mpr
      ⟨List.isLyndon_singleton a, one_dvd 1⟩)
    rw [ha, fkmCycleWord_eq_replicate_append, Nat.sub_self, List.replicate_zero, List.nil_append]
    exact ⟨p.flatten, t.flatten, by
      rw [fkmWord_def, hpt, List.flatten_append, List.flatten_cons]; simp only [List.append_assoc]⟩
  · rcases eq_or_lt_of_le hk with rfl | hk2
    · have hu_rep : u.val = List.replicate n 0 := List.ext_getElem (by simp) fun i _ _ ↦ by
        rw [List.getElem_replicate]; exact Fin.ext (by omega)
      have hfkm1 : fkmWord n 1 = [0] := by simp [fkmWord_def, lyndonDividingList_one hn]
      rw [hu_rep, fkmCycleWord_eq_replicate_append, hfkm1,
        show (⟨1 - 1, Nat.sub_lt hk Nat.one_pos⟩ : Fin 1) = 0 from Fin.ext rfl,
        ← List.replicate_succ', Nat.sub_add_cancel hn]
    · set z : Fin k := ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩
      by_cases hu_all : u.val = List.replicate n z
      · rw [hu_all, fkmCycleWord_eq_replicate_append]
        exact (replicate_suffix_fkmWord hn2 hk2).isInfix.trans (List.suffix_append _ _).isInfix
      · have hu_ne : u.val ≠ [] := fun h0 ↦ by
          have h := u.length_val; rw [h0, List.length_nil] at h; omega
        obtain ⟨⟨⟨L, hL_lyn, hL_dvd⟩, r⟩, ⟨hr_lt, hu_eq⟩, _⟩ :=
          existsUnique_lyndon_rotate_repeatList hu_ne
        change r < L.length at hr_lt
        have hL_dvd' : L.length ∣ n := u.length_val ▸ hL_dvd
        have hu_eq' : u.val = repeatList (L.rotate r) (n / L.length) := by
          simpa only [u.length_val] using hu_eq
        have hL_mem : L ∈ lyndonDividingList n k :=
          (mem_lyndonDividingList_iff (by omega : 1 ≤ n)).mpr ⟨hL_lyn, hL_dvd'⟩
        have hL_ne_z : L ≠ [z] := by
          rintro rfl; obtain rfl : r = 0 := by simpa using hr_lt
          rw [List.rotate_zero, List.length_singleton, Nat.div_one, repeatList_singleton] at hu_eq'
          exact hu_all hu_eq'
        obtain ⟨L_pre, c, s, hc, hL_eq⟩ :=
          split_last_lt_of_ne_replicate hk (exists_lt_of_isLyndon_ne_last hk hL_lyn hL_ne_z)
        obtain ⟨i, hi, hi_eq⟩ := List.getElem_of_mem hL_mem
        obtain ⟨hi1, _⟩ := lt_last_of_ne_last hn hk hi (hi_eq.symm ▸ hL_ne_z)
        have hL_len_eq : L.length = L_pre.length + 1 + s := by
          have h := congrArg List.length hL_eq
          simp only [List.length_append, List.length_singleton, List.length_replicate] at h; omega
        have hq_pos : 0 < n / L.length :=
          Nat.div_pos (Nat.le_of_dvd (by omega) hL_dvd') (List.length_pos_of_ne_nil hL_lyn.ne_nil)
        by_cases hr_split : r < L.length - s
        · have hr_le_pre : r ≤ L_pre.length := by omega
          have hsucc := lyndon_succ_prefix_fact hn2 hk2 hi1
            (by simpa [hi_eq] using hc) (hi_eq.symm ▸ hL_eq)
          have heq_take : L.take r ++ u.val = repeatList L (n / L.length) ++ L.take r := by
            rw [hu_eq']; exact take_append_repeatList_rotate_le L hr_lt.le (n / L.length)
          have htake_pref : L.take r <+: L_pre :=
            (by rw [hL_eq, List.append_assoc, List.take_append_of_le_length hr_le_pre] :
              L.take r = L_pre.take r) ▸ List.take_prefix _ _
          have hpref_Lnext : repeatList L (n / L.length) ++ L.take r <+:
              L ++ (lyndonDividingList n k)[i + 1]'hi1 := by
            have hW_split : repeatList L (n / L.length) = L ++ repeatList L (n / L.length - 1) := by
              conv_lhs => rw [show n / L.length = (n / L.length - 1) + 1 by omega, repeatList_succ]
            rw [hW_split, List.append_assoc]
            exact (List.prefix_append_right_inj L).mpr (((List.prefix_append_right_inj _).mpr
              htake_pref).trans (by simpa [hi_eq] using hsucc.2))
          have hinf_flat : L ++ (lyndonDividingList n k)[i + 1]'hi1 <:+: fkmWord n k := by
            rw [fkmWord_def, ← hi_eq]; exact infix_flatten_two hi1
          rw [fkmCycleWord_eq_replicate_append]
          exact ((List.suffix_append _ _).isInfix.trans (heq_take ▸ hpref_Lnext.isInfix)).trans
            (hinf_flat.trans (List.suffix_append _ _).isInfix)
        · have hr_ge : L.length - s ≤ r := Nat.le_of_not_lt hr_split
          set p := L.length - r
          have hp_pos : 1 ≤ p := by omega
          have hp_le_n1 : p ≤ n - 1 := by have := Nat.le_of_dvd (by omega) hL_dvd'; omega
          have hL_drop : L.drop r = List.replicate p z := by
            have hlen_pc : (L_pre ++ [c]).length = L.length - s := by simp [hL_len_eq]
            conv_lhs => rw [hL_eq, List.drop_append,
              List.drop_eq_nil_of_le (hlen_pc ▸ hr_ge), List.nil_append, List.drop_replicate]
            congr 1; omega
          set v := repeatList L (n / L.length - 1) ++ L.take r
          have hu_split : u.val = List.replicate p z ++ v := by
            rw [hu_eq', repeatList_rotate_eq L hr_lt.le hq_pos, hL_drop, List.append_assoc]
          have hv_len : v.length = n - p := by
            have h1 := congrArg List.length hu_split
            simp only [u.length_val, List.length_append, List.length_replicate] at h1; omega
          have hv_pos : 0 < v.length := by omega
          have hv_pref_W : v <+: repeatList L (n / L.length) := by
            have hW_split : repeatList L (n / L.length) = repeatList L (n / L.length - 1) ++ L := by
              conv_lhs => rw [show n / L.length = (n / L.length - 1) + 1 by omega, repeatList_succ']
            have hL_split : L = L.take r ++ L.drop r := (List.take_append_drop r L).symm
            conv_rhs => rw [hW_split]; rhs; rw [hL_split]
            rw [← List.append_assoc]; exact List.prefix_append _ _
          set F := (lyndonDividingList n k).filter (fun M ↦ v <+: repeatList M (n / M.length))
          have hF_ne : F ≠ [] :=
            List.ne_nil_of_mem (List.mem_filter.mpr ⟨hL_mem, decide_eq_true hv_pref_W⟩)
          set L' := F.head hF_ne
          have hL'_mem : L' ∈ lyndonDividingList n k :=
            (List.mem_filter.mp (List.head_mem hF_ne)).1
          have hv_pref_W' : v <+: repeatList L' (n / L'.length) :=
            of_decide_eq_true (List.mem_filter.mp (List.head_mem hF_ne)).2
          have hmin_F : ∀ M ∈ lyndonDividingList n k, M < L' →
              ¬ (v <+: repeatList M (n / M.length)) := fun M hM hML hpref ↦ by
            obtain ⟨m, hm, hm_eq⟩ :=
              List.getElem_of_mem (List.mem_filter.mpr ⟨hM, decide_eq_true hpref⟩ : M ∈ F)
            rcases Nat.eq_zero_or_pos m with rfl | hm_pos
            · exact hML.ne ((List.head_eq_getElem hF_ne).trans hm_eq).symm
            · have hlt := (List.pairwise_iff_getElem.mp
                ((lyndonDividingList_pairwise_lt n k).sublist List.filter_sublist)) 0 m
                (List.length_pos_of_ne_nil hF_ne) hm hm_pos
              rw [← List.head_eq_getElem hF_ne, hm_eq] at hlt; exact lt_asymm hlt hML
          obtain ⟨j, hj, hj_eq⟩ := List.getElem_of_mem hL'_mem
          have hne_l := lyndonDividingList_ne_nil hn hk
          rcases Nat.eq_zero_or_pos j with rfl | hj_pos
          · have hhd : (lyndonDividingList n k).head hne_l = [⟨0, hk⟩] := by
              have h := head?_lyndonDividingList hn hk
              rwa [List.head?_eq_some_head hne_l, Option.some.injEq] at h
            have hL'0 : L' = [⟨0, hk⟩] := by rw [← hj_eq, ← List.head_eq_getElem hne_l, hhd]
            rw [hL'0, List.length_singleton, Nat.div_one, repeatList_singleton] at hv_pref_W'
            obtain ⟨a₁, ha₁⟩ : List.replicate p z <:+ List.replicate (n - 1) z :=
              ⟨List.replicate (n - 1 - p) z, by rw [← List.replicate_add, Nat.sub_add_cancel
                hp_le_n1]⟩
            obtain ⟨b₁, hb₁⟩ := hv_pref_W'.trans (replicate_prefix_fkmWord hn2 hk2)
            rw [fkmCycleWord_eq_replicate_append]
            exact ⟨a₁, b₁, by rw [hu_split, ← ha₁, ← hb₁]; simp only [List.append_assoc]⟩
          · have hL'_ne_z : L' ≠ [z] := by
              intro hL'z
              rw [hL'z, List.length_singleton, Nat.div_one, repeatList_singleton] at hv_pref_W'
              have hv0_z : v[0]'hv_pos = z :=
                List.eq_of_mem_replicate (hv_pref_W'.mem (List.getElem_mem hv_pos))
              have hv0_W : v[0]'hv_pos = (repeatList L (n / L.length))[0]'(by
                  rw [length_repeatList, Nat.div_mul_cancel hL_dvd']; omega) :=
                hv_pref_W.getElem hv_pos
              have hW0_L0 : (repeatList L (n / L.length))[0]'(by
                  rw [length_repeatList, Nat.div_mul_cancel hL_dvd']; omega) =
                  L[0]'(List.length_pos_of_ne_nil hL_lyn.ne_nil) := by
                rw [getElem_repeatList]; simp only [Nat.zero_mod]
              have hL0_le_c : L[0]'(List.length_pos_of_ne_nil hL_lyn.ne_nil) ≤ c := by
                rcases List.exists_cons_of_ne_nil hL_lyn.ne_nil with ⟨l₀, ls, hl⟩
                have hc_mem : c ∈ L := by rw [hL_eq]; simp
                rcases List.mem_cons.mp (hl ▸ hc_mem) with rfl | h
                · simp [hl]
                · simpa [hl] using (hl ▸ hL_lyn).head_le_of_mem h
              exact (lt_of_le_of_lt hL0_le_c hc).ne (hW0_L0.symm.trans (hv0_W.symm.trans hv0_z))
            obtain ⟨hj1, hL'_lt_z⟩ := lt_last_of_ne_last hn hk hj (hj_eq.symm ▸ hL'_ne_z)
            set L_prev := (lyndonDividingList n k)[j - 1]'(by omega)
            have hLprev_mem : L_prev ∈ lyndonDividingList n k := List.getElem_mem (by omega)
            have hLprev_lt_L' : L_prev < L' := by
              rw [← hj_eq]
              exact (List.pairwise_iff_getElem.mp (lyndonDividingList_pairwise_lt n k))
                (j - 1) j (by omega) hj (by omega)
            have hLprev_spec := (mem_lyndonDividingList_iff (by omega : 1 ≤ n)).mp hLprev_mem
            obtain ⟨Lprev_pre, c_prev, s_prev, hc_prev, hLprev_eq⟩ :=
              split_last_lt_of_ne_replicate hk
                (exists_lt_of_isLyndon_ne_last hk hLprev_spec.1 (lt_trans hLprev_lt_L'
                  (hj_eq ▸ hL'_lt_z)).ne)
            have hsucc_prev := lyndon_succ_prefix_fact hn2 hk2
              (show (j - 1) + 1 < (lyndonDividingList n k).length by omega) hc_prev hLprev_eq
            have hWprev_pre_pref :
                repeatList L_prev (n / L_prev.length - 1) ++ Lprev_pre <+:
                  repeatList L' (n / L'.length) := by
              have h1 := hsucc_prev.1; have hidx : j - 1 + 1 = j := by omega
              simpa only [hidx, hj_eq] using h1
            have hqprev_pos : 0 < n / L_prev.length := Nat.div_pos
              (Nat.le_of_dvd (by omega) hLprev_spec.2)
              (List.length_pos_of_ne_nil hLprev_spec.1.ne_nil)
            have hWprev_eq : repeatList L_prev (n / L_prev.length) =
                (repeatList L_prev (n / L_prev.length - 1) ++ Lprev_pre) ++ [c_prev] ++
                  List.replicate s_prev z := by
              conv_lhs =>
                rw [show n / L_prev.length = (n / L_prev.length - 1) + 1 by omega,
                  repeatList_succ']
                rhs; rw [hLprev_eq]
              simp only [List.append_assoc]; rfl
            have hWprev_pre_len :
                (repeatList L_prev (n / L_prev.length - 1) ++ Lprev_pre).length =
                  n - 1 - s_prev := by
              have h1 := congrArg List.length hWprev_eq
              rw [length_repeatList, Nat.div_mul_cancel hLprev_spec.2] at h1
              simp only [List.length_append, List.length_singleton, List.length_replicate] at h1
              rw [List.length_append]; omega
            have hv_gt_prev :
                (repeatList L_prev (n / L_prev.length - 1) ++ Lprev_pre).length < v.length := by
              by_contra hle_prev
              have hv_le := Nat.le_of_not_gt hle_prev
              obtain ⟨t1, ht1⟩ := hv_pref_W'; obtain ⟨t2, ht2⟩ := hWprev_pre_pref
              have hv_pref_prev :
                  v <+: repeatList L_prev (n / L_prev.length - 1) ++ Lprev_pre := by
                have h1 : (repeatList L' (n / L'.length)).take v.length = v := by
                  rw [← ht1, List.take_left]
                have h2 : (repeatList L' (n / L'.length)).take v.length =
                    (repeatList L_prev (n / L_prev.length - 1) ++ Lprev_pre).take v.length := by
                  rw [← ht2, List.take_append_of_le_length hv_le]
                rw [← h1, h2]; exact List.take_prefix _ _
              exact hmin_F L_prev hLprev_mem hLprev_lt_L'
                (hv_pref_prev.trans (by
                  rw [hWprev_eq, List.append_assoc]; exact List.prefix_append _ _))
            have hp_le_sprev : p ≤ s_prev := by omega
            have hp_suf_Lprev : List.replicate p z <:+ L_prev := by
              refine ⟨(Lprev_pre ++ [c_prev]) ++ List.replicate (s_prev - p) z, ?_⟩
              rw [hLprev_eq, List.append_assoc, List.append_assoc, ← List.replicate_add,
                Nat.sub_add_cancel hp_le_sprev]
              simp only [List.append_assoc]; rfl
            set L'_next := (lyndonDividingList n k)[j + 1]'hj1
            have hv_pref_pair : v <+: L' ++ L'_next := by
              have hL'_spec := (mem_lyndonDividingList_iff (by omega : 1 ≤ n)).mp hL'_mem
              obtain ⟨L'_pre, c', s', hc', hL'_eq⟩ := split_last_lt_of_ne_replicate hk
                (exists_lt_of_isLyndon_ne_last hk hL'_spec.1 hL'_ne_z)
              have hsucc' := lyndon_succ_prefix_fact hn2 hk2 hj1
                (by simpa [hj_eq] using hc') (hj_eq.symm ▸ hL'_eq)
              have hq'_pos : 0 < n / L'.length := Nat.div_pos
                (Nat.le_of_dvd (by omega) hL'_spec.2)
                (List.length_pos_of_ne_nil hL'_spec.1.ne_nil)
              have hW'_pref : repeatList L' (n / L'.length) <+:
                  L' ++ (repeatList L' (n / L'.length - 1) ++ L'_pre) := by
                conv_lhs => rw [show n / L'.length = (n / L'.length - 1) + 1 by omega,
                  repeatList_succ]
                exact (List.prefix_append_right_inj L').mpr (List.prefix_append _ _)
              exact (hv_pref_W'.trans hW'_pref).trans
                ((List.prefix_append_right_inj L').mpr (by simpa [hj_eq] using hsucc'.2))
            have hu_inf_three : u.val <:+: L_prev ++ L' ++ L'_next := by
              obtain ⟨a₁, ha₁⟩ := hp_suf_Lprev; obtain ⟨b₁, hb₁⟩ := hv_pref_pair
              refine ⟨a₁, b₁, ?_⟩
              rw [hu_split]
              have h1 : a₁ ++ (List.replicate p z ++ v) ++ b₁ =
                  (a₁ ++ List.replicate p z) ++ (v ++ b₁) := by simp only [List.append_assoc]
              rw [← List.append_assoc, List.append_assoc a₁, h1, ha₁, hb₁, List.append_assoc]
            have hthree_inf : L_prev ++ L' ++ L'_next <:+: fkmWord n k := by
              rw [fkmWord_def]
              have hidx : (lyndonDividingList n k)[j - 1 + 1]'(by omega) = L' := by
                simp only [show j - 1 + 1 = j by omega, hj_eq]
              have hidx2 : (lyndonDividingList n k)[j - 1 + 2]'(by omega) = L'_next := by
                simp only [show j - 1 + 2 = j + 1 by omega]; rfl
              rw [← hidx, ← hidx2]; exact infix_flatten_three (by omega)
            rw [fkmCycleWord_eq_replicate_append]
            exact hu_inf_three.trans (hthree_inf.trans (List.suffix_append _ _).isInfix)

/-- `fkmCycleVertices n k hn hk` is an `(n, k)`-De Bruijn sequence for all `1 ≤ n` and `1 ≤ k`. -/
theorem fkmCycleVertices_isDeBruijnSeq (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) :
    IsDeBruijnSeq n k (fkmCycleVertices n k hn hk) := by
  have hall : ∀ u : DeBruijnVertex (Fin k) n, u ∈ fkmCycleVertices n k hn hk :=
    fkmCycleVertices_all_mem n k hn hk
  have hnd : (fkmCycleVertices n k hn hk).Nodup := by
    have huniv : (fkmCycleVertices n k hn hk).toFinset = Finset.univ :=
      Finset.eq_univ_iff_forall.mpr fun u ↦ List.mem_toFinset.mpr (hall u)
    have hcard := List.card_toFinset (fkmCycleVertices n k hn hk)
    rw [huniv, Finset.card_univ, DeBruijnVertex.card, Fintype.card_fin] at hcard
    rw [← (List.dedup_sublist (fkmCycleVertices n k hn hk)).eq_of_length
      (by rw [hcard.symm, length_fkmCycleVertices])]
    exact List.nodup_dedup _
  have hch : (fkmCycleVertices n k hn hk).IsChain DeBruijnAdj := by
    rw [fkmCycleVertices_def]; exact (List.isDeBruijnWalk_wordToDeBruijnVertices hn _ _).2
  refine ⟨hnd, hall, hch, fun hne ↦ ?_⟩
  have hhead : (fkmCycleVertices n k hn hk).head hne = prefMinStart n k hn hk := by
    have h := head?_fkmCycleVertices n k hn hk
    rwa [List.head?_eq_some_head hne, Option.some.injEq] at h
  have hlast : (fkmCycleVertices n k hn hk).getLast hne =
      DeBruijnVertex.mk (List.replicate n ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩)
        List.length_replicate := by
    have h := getLast?_fkmCycleVertices n k hn hk
    rwa [List.getLast?_eq_some_getLast hne, Option.some.injEq] at h
  rw [hlast, hhead]
  set z : Fin k := ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩
  refine ⟨List.replicate (n - 1) z, z, ⟨0, hk⟩, ?_, rfl⟩
  simp only [DeBruijnVertex.val_mk]
  conv_lhs => rw [show n = (n - 1) + 1 by omega, List.replicate_succ]

end FKMDeBruijnSection

/-! ### Concrete (3, 3) Verification and Source Discrepancy Counterexamples -/

section ExamplesAndErrataSection

/-- Concrete verification of the lexicographically ordered dividing Lyndon words for `n = 3,
k = 3`. -/
theorem exmp_lyndonDividingList_3_3 :
    lyndonDividingList 3 3 =
      [ [0], [0, 0, 1], [0, 0, 2], [0, 1, 1], [0, 1, 2], [0, 2, 1], [0, 2, 2],
        [1], [1, 1, 2], [1, 2, 2], [2] ] := by
  let L33 : List (List (Fin 3)) :=
    [ [0], [0, 0, 1], [0, 0, 2], [0, 1, 1], [0, 1, 2], [0, 2, 1], [0, 2, 2],
      [1], [1, 1, 2], [1, 2, 2], [2] ]
  have hfin : lyndonDividingFinset 3 3 = L33.toFinset := by decide
  have hnd : L33.Nodup := by decide
  have hpair : L33.Pairwise (· ≤ ·) := by decide
  rw [lyndonDividingList_def, hfin]
  exact (List.toFinset_sort (· ≤ ·) hnd).mpr hpair

/-- Concrete verification that the FKM Lyndon-concatenation vertex sequence equals `Pmin(3, 3)`. -/
theorem exmp_fkmCycleVertices_3_3 :
    fkmCycleVertices 3 3 (by decide) (by decide) = prefMin 3 3 (by decide) (by decide) := by
  rw [exmpPrefMin_3_3, fkmCycleVertices_def]
  simp_rw [fkmCycleWord_eq_replicate_append, fkmWord_def, exmp_lyndonDividingList_3_3]
  decide

/-- Concrete `(n = 3, k = 3)` witness that `(k - 1)0^n` has length `4 ≠ 3`, while the final
vertex of `D(3, 3)` is `(k - 1)0^{n - 1} = 200`. -/
theorem erratum_cor_Dnk_ends_in_k_1 :
    (([(⟨2, by decide⟩ : Fin 3)] ++ List.replicate 3 (0 : Fin 3)).length ≠ 3) ∧
      ∃ hne : cycleJoiningSeq 3 3 (by decide) (by decide) ≠ [],
        (cycleJoiningSeq 3 3 (by decide) (by decide)).getLast hne =
          DeBruijnVertex.mk [⟨2, by decide⟩, 0, 0] rfl ∧
        ((cycleJoiningSeq 3 3 (by decide) (by decide)).getLast hne).val ≠
          ([(⟨2, by decide⟩ : Fin 3)] ++ List.replicate 3 (0 : Fin 3)) := by
  have hne : cycleJoiningSeq 3 3 (by decide) (by decide) ≠ [] := by
    intro h0
    have hlen := (cycleJoiningSeq_isDeBruijnSeq 3 3 (by decide) (by decide)).length_eq
    rw [h0, List.length_nil] at hlen; omega
  have hgl' : (cycleJoiningSeq 3 3 (by decide) (by decide)).getLast hne =
      DeBruijnVertex.mk [⟨2, by decide⟩, 0, 0] rfl := by
    simpa using cycleJoiningSeq_getLast 3 3 (by decide) (by decide) hne
  refine ⟨by decide, hne, hgl', fun hval ↦ ?_⟩
  have hlen := congrArg List.length hval; rw [hgl'] at hlen; simp at hlen

/-- Concrete `(n = 3, k = 3)` witness that `0(k - 1)^n` has length `4 ≠ 3`, while the final
vertex of `rev_Pmin(3, 3)` is `0(k - 1)^{n - 1} = 022`. -/
theorem erratum_fkm_next_domain :
    (((0 : Fin 3) :: List.replicate 3 ⟨2, by decide⟩).length ≠ 3) ∧
      ∃ hne : revPrefMin 3 3 (by decide) (by decide) ≠ [],
        (revPrefMin 3 3 (by decide) (by decide)).getLast hne =
          DeBruijnVertex.mk [0, ⟨2, by decide⟩, ⟨2, by decide⟩] rfl ∧
        ((revPrefMin 3 3 (by decide) (by decide)).getLast hne).val ≠
          ((0 : Fin 3) :: List.replicate 3 ⟨2, by decide⟩) := by
  have hne : revPrefMin 3 3 (by decide) (by decide) ≠ [] := by
    rw [exmpRevPrefMin_3_3]; exact List.cons_ne_nil _ _
  have hgl? : (revPrefMin 3 3 (by decide) (by decide)).getLast? =
      some (DeBruijnVertex.mk [0, ⟨2, by decide⟩, ⟨2, by decide⟩] rfl) := by
    rw [exmpRevPrefMin_3_3]; decide
  have hgl : (revPrefMin 3 3 (by decide) (by decide)).getLast hne =
      DeBruijnVertex.mk [0, ⟨2, by decide⟩, ⟨2, by decide⟩] rfl := by
    rwa [List.getLast?_eq_some_getLast hne, Option.some.injEq] at hgl?
  refine ⟨by decide, hne, hgl, fun hval ↦ ?_⟩
  have hlen := congrArg List.length hval; rw [hgl] at hlen; simp at hlen

end ExamplesAndErrataSection

end Papers.arxiv_2104_02999
