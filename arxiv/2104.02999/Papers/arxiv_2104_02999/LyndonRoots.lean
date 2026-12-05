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

public import PaperLib.Combinatorics.Words.Lyndon
public import Papers.arxiv_2104_02999.Preliminaries
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Data.List.Lex

/-!
# Lyndon Roots and Periodic Lexicographic Order

This module develops finite list repetition `repeatList`, the unique Lyndon-root rotational
factorization of nonempty words, and lexicographic order preservation under periodic repetition for
words whose Lyndon-root length divides `n`.

## Main declarations

- `Papers.arxiv_2104_02999.repeatList`: `t`-fold concatenation of a finite word `w : List α`.
- `Papers.arxiv_2104_02999.existsUnique_lyndon_rotate_repeatList`: unique representation of every
  nonempty word `w` as `repeatList (L.rotate r) (w.length / L.length)` with `L` Lyndon,
  `L.length ∣ w.length`, and `r < L.length`.
- `Papers.arxiv_2104_02999.repeatList_lt_repeatList_of_isLyndon`: order isomorphism
  `L₁ < L₂ ↔ repeatList L₁ (n / L₁.length) < repeatList L₂ (n / L₂.length)` for dividing Lyndon
  words.

## Source correspondence

Supports the FKM-theorem and shift-rule implications in Section 4 (``) of
`Cycle-joining.tex` (`arXiv:2104.02999v1`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2104_02999

/-! ### List Repetition -/

section RepeatList

variable {α : Type*}

/-- Concatenate `t` copies of a finite list `w : List α` (`0 ↦ []`, `t + 1 ↦ w ++ repeatList w t`).
-/
def repeatList (w : List α) : ℕ → List α
  | 0 => []
  | t + 1 => w ++ repeatList w t

lemma repeatList_def (w : List α) (t : ℕ) :
    repeatList w t = match t with
      | 0 => []
      | s + 1 => w ++ repeatList w s := by
  cases t <;> rfl

@[simp, grind =]
lemma repeatList_zero (w : List α) : repeatList w 0 = [] :=
  rfl

@[simp, grind =]
lemma repeatList_succ (w : List α) (t : ℕ) : repeatList w (t + 1) = w ++ repeatList w t :=
  rfl

@[simp, grind =]
lemma length_repeatList (w : List α) (t : ℕ) : (repeatList w t).length = t * w.length := by
  induction t with
  | zero => simp
  | succ t ih => simp [ih, Nat.succ_mul, Nat.add_comm]

@[simp, grind =]
lemma repeatList_add (w : List α) (s t : ℕ) :
    repeatList w (s + t) = repeatList w s ++ repeatList w t := by
  induction s with
  | zero => simp
  | succ s ih => simp [Nat.succ_add, ih, List.append_assoc]

lemma repeatList_succ' (w : List α) (t : ℕ) : repeatList w (t + 1) = repeatList w t ++ w := by
  induction t with
  | zero => simp
  | succ t ih => conv_lhs => rw [repeatList_succ, ih, ← List.append_assoc, ← repeatList_succ]

@[simp]
lemma getElem_repeatList (w : List α) (t i : ℕ) (hi : i < (repeatList w t).length) :
    (repeatList w t)[i] =
      w[i % w.length]'(Nat.mod_lt i (Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hi)) := by
  have hw : 0 < w.length := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hi
  induction t generalizing i with
  | zero => simp at hi
  | succ t ih =>
    simp only [repeatList_succ]
    rw [List.getElem_append]
    split_ifs with h
    · simp [Nat.mod_eq_of_lt h]
    · have hi' : i - w.length < (repeatList w t).length := by
        rw [length_repeatList] at hi ⊢
        rw [Nat.succ_mul] at hi
        omega
      rw [ih (i - w.length) hi']
      congr 1
      rw [Nat.mod_eq_sub_mod (Nat.le_of_not_lt h)]

@[simp]
lemma rotate_repeatList (w : List α) (t r : ℕ) :
    (repeatList w t).rotate r = repeatList (w.rotate r) t := by
  rcases Nat.eq_zero_or_pos w.length with hw0 | hw
  · obtain rfl : w = [] := List.length_eq_zero_iff.mp hw0
    induction t <;> simp_all
  · refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
    rw [List.length_rotate, length_repeatList] at hi₁
    have ht : 0 < t := Nat.pos_of_ne_zero fun ht0 ↦ by simp [ht0] at hi₁
    rw [List.getElem_rotate, getElem_repeatList, getElem_repeatList, List.getElem_rotate]
    simp only [List.length_rotate, length_repeatList]
    congr 1
    rw [Nat.mod_mod_of_dvd _ (dvd_mul_left w.length t), Nat.mod_add_mod]

end RepeatList

/-! ### Unique Lyndon-Root Rotational Factorization -/

section LyndonRootFactorization

private lemma list_rotate_mul {α : Type*} {w : List α} {d : ℕ}
    (h : w.rotate d = w) (k : ℕ) : w.rotate (d * k) = w := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.mul_succ, ← List.rotate_rotate, ih, h]

private lemma list_rotate_mod {α : Type*} (w : List α) (r : ℕ) :
    w.rotate (r % w.length) = w.rotate r := by
  conv_rhs =>
    rw [← Nat.div_add_mod r w.length, ← List.rotate_rotate,
      list_rotate_mul (List.rotate_length w)]

private lemma list_rotate_gcd {α : Type*} {w : List α} :
    ∀ a b, w.rotate a = w → w.rotate b = w → w.rotate (Nat.gcd a b) = w := by
  intro a
  induction a using Nat.strong_induction_on with
  | ind a ih =>
    intro b ha hb
    rcases Nat.eq_zero_or_pos a with rfl | hpos
    · simpa using hb
    · rw [Nat.gcd_rec]
      have hmod : w.rotate (b % a) = w := by
        calc w.rotate (b % a)
            = (w.rotate (a * (b / a))).rotate (b % a) := by rw [list_rotate_mul ha]
          _ = w.rotate (a * (b / a) + b % a) := List.rotate_rotate w _ _
          _ = w.rotate b := by rw [Nat.div_add_mod]
          _ = w := hb
      exact ih (b % a) (Nat.mod_lt b hpos) a hmod ha

private lemma list_lt_of_getElem_lt {α : Type*} [LinearOrder α] {A B : List α}
    {i : ℕ} (hiA : i < A.length) (hiB : i < B.length)
    (heq : ∀ (j : ℕ) (hj : j < i), A[j]'(Nat.lt_trans hj hiA) = B[j]'(Nat.lt_trans hj hiB))
    (hlt : A[i] < B[i]) : A < B := by
  have htake : A.take i = B.take i := by
    refine List.ext_getElem
      (by rw [List.length_take_of_le hiA.le, List.length_take_of_le hiB.le])
      fun j hj₁ hj₂ ↦ ?_
    rw [List.length_take_of_le hiA.le] at hj₁
    simp only [List.getElem_take]
    exact heq j hj₁
  rw [← List.take_append_drop i A, List.drop_eq_getElem_cons hiA,
    ← List.take_append_drop i B, List.drop_eq_getElem_cons hiB, htake]
  exact (List.lt_iff_lex_lt _ _).mpr (List.Lex.append_left _ (List.Lex.rel hlt) _)

private lemma exists_lt_getElem_of_lt_of_length_eq {α : Type*} [LinearOrder α] {A B : List α}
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
    · have hlen' : as.length = bs.length := by simpa using hlen
      cases (List.lt_iff_lex_lt (a :: as) (b :: bs)).mp h with
      | rel hab => exact ⟨0, by simp, fun j hj ↦ by omega, hab⟩
      | cons has =>
        obtain ⟨i, hi, heq, hlt⟩ := ih hlen' ((List.lt_iff_lex_lt as bs).mpr has)
        refine ⟨i + 1, by simpa using hi, fun j hj ↦ ?_, hlt⟩
        rcases j with _ | j'
        · rfl
        · exact heq j' (by omega)

private lemma append_lt_append_of_length_eq {α : Type*} [LinearOrder α] {A B : List α}
    (hlen : A.length = B.length) (X Y : List α) (h : A < B) : A ++ X < B ++ Y := by
  obtain ⟨i, hi, heq, hlt⟩ := exists_lt_getElem_of_lt_of_length_eq hlen h
  have hiB : i < B.length := hlen ▸ hi
  have hiAX : i < (A ++ X).length := by simp only [List.length_append]; omega
  have hiBY : i < (B ++ Y).length := by simp only [List.length_append]; omega
  refine list_lt_of_getElem_lt hiAX hiBY (fun j hj ↦ ?_) ?_
  · rw [List.getElem_append_left (Nat.lt_trans hj hi),
      List.getElem_append_left (Nat.lt_trans hj hiB)]
    exact heq j hj
  · rw [List.getElem_append_left hi, List.getElem_append_left hiB]
    exact hlt

private lemma le_rotate_repeatList_of_isLyndon {α : Type*} [LinearOrder α]
    {L : List α} (hL : List.IsLyndon L) {t : ℕ} (ht : 0 < t) (k : ℕ) :
    repeatList L t ≤ (repeatList L t).rotate k ∧
      ((repeatList L t).rotate k = repeatList L t ↔ L.length ∣ k) := by
  have hL_pos : 0 < L.length := List.length_pos_of_ne_nil hL.ne_nil
  rw [rotate_repeatList, ← list_rotate_mod L k]
  set s := k % L.length
  have hs_lt : s < L.length := Nat.mod_lt k hL_pos
  rcases Nat.eq_zero_or_pos s with hs0 | hs_pos
  · have hdvd : L.length ∣ k := Nat.dvd_of_mod_eq_zero hs0
    refine ⟨by simp [hs0], ?_⟩
    simp only [hs0, List.rotate_zero, true_iff]
    exact hdvd
  · have hndvd : ¬ L.length ∣ k := fun hdvd ↦ by
      have h0 : s = 0 := Nat.mod_eq_zero_of_dvd hdvd
      omega
    have hlt_rot : L < L.rotate s := hL.lt_rotate hs_pos hs_lt
    obtain ⟨t', rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
    have hlt : repeatList L (t' + 1) < repeatList (L.rotate s) (t' + 1) := by
      simp only [repeatList_succ]
      exact append_lt_append_of_length_eq (by simp) _ _ hlt_rot
    exact ⟨hlt.le, ⟨fun heq ↦ absurd heq hlt.ne', fun h ↦ absurd h hndvd⟩⟩

/-- Every nonempty finite word `w : List α` over a linear order decomposes uniquely as
`w = repeatList (L.rotate r) (w.length / L.length)` where `L` is a Lyndon word with
`L.length ∣ w.length` and `r < L.length`. -/
theorem existsUnique_lyndon_rotate_repeatList {α : Type*} [LinearOrder α]
    {w : List α} (hw : w ≠ []) :
    ∃! x : { L : List α // List.IsLyndon L ∧ L.length ∣ w.length } × ℕ,
      x.2 < x.1.1.length ∧ w = repeatList (x.1.1.rotate x.2) (w.length / x.1.1.length) := by
  have hw_pos : 0 < w.length := List.length_pos_of_ne_nil hw
  let S : Finset (List α) := ((List.range w.length).map w.rotate).toFinset
  have hS_ne : S.Nonempty := ⟨w, List.mem_toFinset.mpr
    (List.mem_map.mpr ⟨0, List.mem_range.mpr hw_pos, List.rotate_zero w⟩)⟩
  let u := S.min' hS_ne
  obtain ⟨k, hk_lt, hk_eq⟩ : ∃ k < w.length, w.rotate k = u := by
    have hu_mem := List.mem_toFinset.mp (S.min'_mem hS_ne)
    simpa [List.mem_map, List.mem_range] using hu_mem
  have hu_len : u.length = w.length := by rw [← hk_eq, List.length_rotate]
  have hu_le : ∀ j : ℕ, u ≤ u.rotate j := fun j ↦ by
    have hmem : w.rotate ((k + j) % w.length) ∈ S := List.mem_toFinset.mpr
      (List.mem_map.mpr ⟨(k + j) % w.length, List.mem_range.mpr (Nat.mod_lt _ hw_pos), rfl⟩)
    have hmin : u ≤ w.rotate ((k + j) % w.length) := S.min'_le _ hmem
    rwa [list_rotate_mod, ← List.rotate_rotate, hk_eq] at hmin
  have hP : ∃ d : ℕ, 0 < d ∧ u.rotate d = u := ⟨u.length, by omega, List.rotate_length u⟩
  let d := Nat.find hP
  have hd_spec : 0 < d ∧ u.rotate d = u := Nat.find_spec hP
  have hd_pos : 0 < d := hd_spec.1
  have hd_rot : u.rotate d = u := hd_spec.2
  have hd_dvd_u : d ∣ u.length := by
    have hgcd := list_rotate_gcd d u.length hd_rot (List.rotate_length u)
    have hgcd_pos : 0 < Nat.gcd d u.length := Nat.gcd_pos_of_pos_left u.length hd_pos
    have hnot_lt : ¬ Nat.gcd d u.length < d := fun hlt ↦
      Nat.find_min hP hlt ⟨hgcd_pos, hgcd⟩
    have hle : Nat.gcd d u.length ≤ d := Nat.gcd_le_left u.length hd_pos
    have heq : Nat.gcd d u.length = d := le_antisymm hle (Nat.le_of_not_lt hnot_lt)
    rw [← heq]
    exact Nat.gcd_dvd_right d u.length
  have hd_dvd_w : d ∣ w.length := hu_len ▸ hd_dvd_u
  let L := u.take d
  have hL_len : L.length = d := List.length_take_of_le (Nat.le_of_dvd (by omega) hd_dvd_u)
  have hL_dvd : L.length ∣ w.length := hL_len ▸ hd_dvd_w
  set t := w.length / L.length
  have ht_pos : 0 < t := Nat.div_pos (Nat.le_of_dvd hw_pos hL_dvd) (by omega)
  have ht_mul : t * d = u.length := by
    rw [← hL_len, Nat.div_mul_cancel hL_dvd, hu_len]
  have hu_rep : u = repeatList L t := by
    refine List.ext_getElem (by simp [ht_mul, hL_len]) fun i hi₁ hi₂ ↦ ?_
    rw [getElem_repeatList]
    simp only [hL_len]
    have himod : i % d < d := Nat.mod_lt i hd_pos
    have himod_u : i % d < u.length := lt_of_lt_of_le himod (Nat.le_of_dvd (by omega) hd_dvd_u)
    have htake_get : L[i % d]'(by simp [hL_len, himod]) = u[i % d]'himod_u := List.getElem_take
    rw [htake_get]
    have hrot_mul : u.rotate ((i / d) * d) = u := by
      rw [Nat.mul_comm]
      exact list_rotate_mul hd_rot (i / d)
    have himod_rot : i % d < (u.rotate ((i / d) * d)).length := by simpa using himod_u
    have hget_rot : (u.rotate ((i / d) * d))[i % d]'himod_rot = u[i % d]'himod_u := by
      simp [hrot_mul]
    rw [← hget_rot, List.getElem_rotate]
    congr 1
    have hdiv_mod : i % d + (i / d) * d = i := by
      rw [Nat.mul_comm, Nat.add_comm, Nat.div_add_mod]
    rw [hdiv_mod, Nat.mod_eq_of_lt hi₁]
  have hL_lyn : List.IsLyndon L := by
    refine List.isLyndon_iff_lt_rotate.mpr ⟨by intro h0; simp [h0] at hL_len; omega,
      fun j hj0 hj ↦ ?_⟩
    rw [hL_len] at hj
    have hrot_u : u.rotate j = repeatList (L.rotate j) t := by
      rw [hu_rep, rotate_repeatList]
    rcases lt_trichotomy L (L.rotate j) with hlt | heq | hgt
    · exact hlt
    · exfalso
      have hrot_eq : u.rotate j = u := by rw [hrot_u, ← heq, ← hu_rep]
      exact Nat.find_min hP hj ⟨hj0, hrot_eq⟩
    · exfalso
      obtain ⟨t', ht'⟩ := Nat.exists_eq_succ_of_ne_zero ht_pos.ne'
      have hlt_u : u.rotate j < u := by
        rw [hrot_u, hu_rep, ht', repeatList_succ, repeatList_succ]
        exact append_lt_append_of_length_eq (by simp) _ _ hgt
      exact absurd hlt_u (not_lt_of_ge (hu_le j))
  let r := (w.length - k) % L.length
  have hr_lt : r < L.length := Nat.mod_lt _ (by omega)
  have hw_eq : w = repeatList (L.rotate r) t := by
    have hrot_w : u.rotate (w.length - k) = w := by
      rw [← hk_eq, List.rotate_rotate, Nat.add_sub_cancel' hk_lt.le, List.rotate_length]
    rw [← hrot_w, hu_rep, rotate_repeatList, ← list_rotate_mod L (w.length - k)]
  refine ⟨(⟨L, hL_lyn, hL_dvd⟩, r), ⟨hr_lt, hw_eq⟩, ?_⟩
  rintro ⟨⟨L', hL'_lyn, hL'_dvd⟩, r'⟩ ⟨hr'_lt, hw_eq'⟩
  dsimp only at hr'_lt hw_eq'
  have hL_pos : 0 < L.length := by omega
  have hL'_pos : 0 < L'.length := List.length_pos_of_ne_nil hL'_lyn.ne_nil
  set t' := w.length / L'.length
  have ht'_pos : 0 < t' := Nat.div_pos (Nat.le_of_dvd hw_pos hL'_dvd) hL'_pos
  have hrot_back : ∀ {A : List α} {s q : ℕ}, s < A.length →
      (repeatList (A.rotate s) q).rotate (A.length - s) = repeatList A q := by
    intro A s q hs
    rw [rotate_repeatList, List.rotate_rotate, Nat.add_sub_cancel' hs.le, List.rotate_length]
  have hu'_eq_rot : repeatList L' t' = (repeatList L t).rotate (r + (L'.length - r')) := by
    rw [← List.rotate_rotate, rotate_repeatList L t r, ← hw_eq, hw_eq', hrot_back hr'_lt]
  have hu_eq_rot' : repeatList L t = (repeatList L' t').rotate (r' + (L.length - r)) := by
    rw [← List.rotate_rotate, rotate_repeatList L' t' r', ← hw_eq', hw_eq, hrot_back hr_lt]
  have hu_eq_u' : repeatList L t = repeatList L' t' := by
    refine le_antisymm ?_ ?_
    · rw [hu'_eq_rot]; exact (le_rotate_repeatList_of_isLyndon hL_lyn ht_pos _).1
    · rw [hu_eq_rot']; exact (le_rotate_repeatList_of_isLyndon hL'_lyn ht'_pos _).1
  have hdvd1 : L.length ∣ L'.length := by
    have hself : (repeatList L t).rotate L'.length = repeatList L t := by
      rw [hu_eq_u', rotate_repeatList, List.rotate_length]
    exact (le_rotate_repeatList_of_isLyndon hL_lyn ht_pos L'.length).2.mp hself
  have hdvd2 : L'.length ∣ L.length := by
    have hself : (repeatList L' t').rotate L.length = repeatList L' t' := by
      rw [← hu_eq_u', rotate_repeatList, List.rotate_length]
    exact (le_rotate_repeatList_of_isLyndon hL'_lyn ht'_pos L.length).2.mp hself
  have hlen_eq : L.length = L'.length := Nat.dvd_antisymm hdvd1 hdvd2
  have htake_rep : ∀ {A : List α} {q : ℕ}, 0 < q → (repeatList A q).take A.length = A := by
    intro A q hq
    obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne'
    rw [repeatList_succ, List.take_left]
  have hL_eq : L = L' := by
    have htake := congrArg (List.take L.length) hu_eq_u'
    rwa [htake_rep ht_pos, hlen_eq, htake_rep ht'_pos] at htake
  have hr_eq : r = r' := by
    have hrot_eq : L.rotate r = L.rotate r' := by
      have h1 := htake_rep (A := L.rotate r) ht_pos
      have h2 := htake_rep (A := L'.rotate r') ht'_pos
      simp only [List.length_rotate] at h1 h2
      rw [← h1, ← hw_eq, hw_eq', hlen_eq, h2, hL_eq]
    by_contra hne
    have hprim := hL_lyn.isPrimitive.2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hself : L.rotate (r + (L.length - r')) = L := by
        rw [← List.rotate_rotate, hrot_eq, List.rotate_rotate,
          Nat.add_sub_cancel' (hlen_eq ▸ hr'_lt).le, List.rotate_length]
      exact hprim (r + (L.length - r')) (by omega) (by omega) hself
    · have hself : L.rotate (r' + (L.length - r)) = L := by
        rw [← List.rotate_rotate, ← hrot_eq, List.rotate_rotate,
          Nat.add_sub_cancel' hr_lt.le, List.rotate_length]
      exact hprim (r' + (L.length - r)) (by omega) (by omega) hself
  exact Prod.ext (Subtype.ext hL_eq.symm) hr_eq.symm

end LyndonRootFactorization

/-! ### Lexicographic Order under Periodic Repetition -/

section RepeatListOrder

private lemma exists_lt_getElem_of_lt_of_not_prefix {α : Type*} [LinearOrder α]
    {A B : List α} (h : A < B) (hnp : ¬ A <+: B) :
    ∃ i : ℕ, ∃ hiA : i < A.length, ∃ hiB : i < B.length,
      (∀ (j : ℕ) (hj : j < i),
        A[j]'(Nat.lt_trans hj hiA) = B[j]'(Nat.lt_trans hj hiB)) ∧
      A[i] < B[i] := by
  induction A generalizing B with
  | nil => exact absurd (List.nil_prefix) hnp
  | cons a as ih =>
    rcases B with _ | ⟨b, bs⟩
    · simp at h
    · cases (List.lt_iff_lex_lt (a :: as) (b :: bs)).mp h with
      | rel hab => exact ⟨0, by simp, by simp, fun j hj ↦ by omega, hab⟩
      | cons has =>
        obtain ⟨i, hiA, hiB, heq, hlt⟩ :=
          ih ((List.lt_iff_lex_lt as bs).mpr has)
            (fun hp ↦ hnp (List.cons_prefix_cons.mpr ⟨rfl, hp⟩))
        refine ⟨i + 1, by simpa using hiA, by simpa using hiB, fun j hj ↦ ?_, hlt⟩
        rcases j with _ | j'
        · rfl
        · exact heq j' (by omega)

private lemma getElem_congr_idx {α : Type*} {l : List α} {i j : ℕ}
    (h : i = j) (hi : i < l.length) (hj : j < l.length) : l[i]'hi = l[j]'hj := by
  subst h
  rfl

private lemma take_repeatList_lt_of_prefix_of_isLyndon {α : Type*} [LinearOrder α]
    {L₁ L₂ : List α} (hL₁ : List.IsLyndon L₁) (hL₂ : List.IsLyndon L₂)
    (hd₁₂ : L₁.length < L₂.length) (hpref : L₁ <+: L₂)
    {q : ℕ} (hq : L₂.length ≤ q * L₁.length) :
    (repeatList L₁ q).take L₂.length < L₂ := by
  set W₁ := repeatList L₁ q
  set P := W₁.take L₂.length
  have hW₁_len : W₁.length = q * L₁.length := length_repeatList L₁ q
  have hP_len : P.length = L₂.length := List.length_take_of_le (hW₁_len ▸ hq)
  have hL₁_pos : 0 < L₁.length := List.length_pos_of_ne_nil hL₁.ne_nil
  have hP_get : ∀ (j : ℕ) (hj : j < L₂.length),
      P[j]'(hP_len ▸ hj) = L₁[j % L₁.length]'(Nat.mod_lt j hL₁_pos) := by
    intro j hj
    have hjP : j < P.length := hP_len ▸ hj
    rw [List.getElem_take (h := hjP), getElem_repeatList]
  rcases lt_trichotomy P L₂ with hlt | heq | hgt
  · exact hlt
  · exfalso
    have hP_lyn : List.IsLyndon P := heq ▸ hL₂
    have hlt_rot : P < P.rotate L₁.length := hP_lyn.lt_rotate hL₁_pos (hP_len ▸ hd₁₂)
    have hrot_left : ∀ (j : ℕ) (hj : j < L₂.length - L₁.length),
        (P.rotate L₁.length)[j]'(by simp [hP_len]; omega) = P[j]'(hP_len ▸ by omega) := by
      intro j hj
      rw [List.getElem_rotate]
      have hmod : (j + L₁.length) % P.length = j + L₁.length := by
        rw [hP_len]; exact Nat.mod_eq_of_lt (by omega)
      have h2 := getElem_congr_idx hmod (Nat.mod_lt _ (by simp [hP_len]; omega))
        (hP_len ▸ by omega)
      exact h2.trans ((hP_get (j + L₁.length) (by omega)).trans
        ((getElem_congr_idx (Nat.add_mod_right j L₁.length) _ _).trans
          (hP_get j (by omega)).symm))
    set r₀ := (L₂.length - L₁.length) % L₁.length
    rcases Nat.eq_zero_or_pos r₀ with hr0 | hr0_pos
    · have hrot_eq : P.rotate L₁.length = P := by
        refine List.ext_getElem (by simp [hP_len]) fun j hj₁ hj₂ ↦ ?_
        rw [hP_len] at hj₂
        by_cases hj : j < L₂.length - L₁.length
        · exact hrot_left j hj
        · rw [List.getElem_rotate]
          have hmodL : (j + L₁.length) % P.length = j - (L₂.length - L₁.length) := by
            rw [hP_len]
            have h1 : j + L₁.length = (j - (L₂.length - L₁.length)) + L₂.length := by omega
            rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          have h2 := getElem_congr_idx hmodL (Nat.mod_lt _ (by simp [hP_len]; omega))
            (hP_len ▸ by omega)
          rw [h2, hP_get (j - (L₂.length - L₁.length)) (by omega), hP_get j hj₂]
          refine getElem_congr_idx ?_ _ _
          have h1 : j = (L₂.length - L₁.length) + (j - (L₂.length - L₁.length)) := by omega
          conv_rhs => rw [h1, Nat.add_mod]
          dsimp only [r₀] at hr0
          rw [hr0, Nat.zero_add, Nat.mod_mod]
      exact hlt_rot.ne' hrot_eq
    · have hr0_lt : r₀ < L₁.length := Nat.mod_lt _ hL₁_pos
      obtain ⟨s₀, hs₀, heq_s, hlt_s⟩ :=
        exists_lt_getElem_of_lt_of_length_eq (by simp) (hL₁.lt_rotate hr0_pos hr0_lt)
      have hrot_right : ∀ (s : ℕ) (hs : s < L₁.length),
          (P.rotate L₁.length)[(L₂.length - L₁.length) + s]'(by simp [hP_len]; omega) =
            L₁[s]'hs ∧
          P[(L₂.length - L₁.length) + s]'(hP_len ▸ by omega) =
            (L₁.rotate r₀)[s]'(by simpa only [List.length_rotate] using hs) := by
        intro s hs
        refine ⟨?_, ?_⟩
        · rw [List.getElem_rotate]
          have hmodL : ((L₂.length - L₁.length) + s + L₁.length) % P.length = s := by
            rw [hP_len]
            have h1 : (L₂.length - L₁.length) + s + L₁.length = s + L₂.length := by omega
            rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (lt_trans hs hd₁₂)]
          have h2 := getElem_congr_idx hmodL (Nat.mod_lt _ (by simp [hP_len]; omega))
            (hP_len ▸ lt_trans hs hd₁₂)
          rw [h2, hP_get s (lt_trans hs hd₁₂)]
          exact getElem_congr_idx (Nat.mod_eq_of_lt hs) _ _
        · rw [hP_get ((L₂.length - L₁.length) + s) (by omega), List.getElem_rotate]
          refine getElem_congr_idx ?_ _ _
          rw [Nat.add_mod, Nat.mod_eq_of_lt hs, Nat.add_comm]
      have hlt_P : P.rotate L₁.length < P := by
        have hi1 : (L₂.length - L₁.length) + s₀ < (P.rotate L₁.length).length := by
          simp [hP_len]; omega
        have hi2 : (L₂.length - L₁.length) + s₀ < P.length := by rw [hP_len]; omega
        refine list_lt_of_getElem_lt hi1 hi2 (fun j hj ↦ ?_) ?_
        · by_cases hj_left : j < L₂.length - L₁.length
          · exact hrot_left j hj_left
          · have hs : j - (L₂.length - L₁.length) < s₀ := by omega
            have hpair := hrot_right (j - (L₂.length - L₁.length)) (lt_trans hs hs₀)
            have hidx : (L₂.length - L₁.length) + (j - (L₂.length - L₁.length)) = j := by omega
            have h1 := getElem_congr_idx hidx.symm (Nat.lt_trans hj hi1)
              (by simp [hP_len]; omega)
            have h2 := getElem_congr_idx hidx (hP_len ▸ by omega) (Nat.lt_trans hj hi2)
            exact h1.trans (hpair.1.trans ((heq_s _ hs).trans (hpair.2.symm.trans h2)))
        · exact (hrot_right s₀ hs₀).1.trans_lt (hlt_s.trans_eq (hrot_right s₀ hs₀).2.symm)
      exact lt_asymm hlt_rot hlt_P
  · exfalso
    obtain ⟨i, hi, heq_i, hlt_i⟩ := exists_lt_getElem_of_lt_of_length_eq hP_len.symm hgt
    have hi_le : L₁.length ≤ i := by
      by_contra hlt_len
      have hj₁ : i < L₁.length := Nat.lt_of_not_ge hlt_len
      have h1 : L₂[i] = L₁[i] := (hpref.getElem hj₁).symm
      have h2 : P[i]'(hP_len ▸ hi) = L₁[i] := by
        rw [hP_get i hi]
        exact getElem_congr_idx (Nat.mod_eq_of_lt hj₁) _ _
      exact hlt_i.ne (h1.trans h2.symm)
    have hi' : i - L₁.length < L₂.length := by omega
    have hrot_lt : L₂.rotate L₁.length < L₂ := by
      refine list_lt_of_getElem_lt (by simp [hi']) hi' (fun j hj ↦ ?_) ?_
      · rw [List.getElem_rotate]
        have hmod : (j + L₁.length) % L₂.length = j + L₁.length :=
          Nat.mod_eq_of_lt (by omega)
        have h1 := getElem_congr_idx hmod (Nat.mod_lt _ (by omega))
          (by omega : j + L₁.length < L₂.length)
        rw [h1, heq_i (j + L₁.length) (by omega), hP_get (j + L₁.length) (by omega)]
        have h2 := getElem_congr_idx (Nat.add_mod_right j L₁.length)
          (Nat.mod_lt _ hL₁_pos) (Nat.mod_lt _ hL₁_pos)
        rw [h2, ← hP_get j (by omega), ← heq_i j (by omega)]
      · rw [List.getElem_rotate]
        have hidx : (i - L₁.length) + L₁.length = i := by omega
        have hmod : ((i - L₁.length) + L₁.length) % L₂.length = i := by
          rw [hidx, Nat.mod_eq_of_lt hi]
        have h1 := getElem_congr_idx hmod (Nat.mod_lt _ (by omega)) hi
        rw [h1]
        have hP_eq : P[i]'(hP_len ▸ hi) = P[i - L₁.length]'(hP_len ▸ hi') := by
          rw [hP_get i hi, hP_get (i - L₁.length) hi']
          refine getElem_congr_idx ?_ _ _
          conv_lhs => rw [← hidx, Nat.add_mod_right]
        rw [hP_eq, ← heq_i (i - L₁.length) (by omega)] at hlt_i
        exact hlt_i
    exact lt_asymm (hL₂.lt_rotate hL₁_pos hd₁₂) hrot_lt

/-- For Lyndon words `L₁, L₂` whose lengths divide `n ≥ 1`, lexicographic order is preserved by
repeating each word `n / Lᵢ.length` times to reach length `n`. -/
theorem repeatList_lt_repeatList_of_isLyndon {α : Type*} [LinearOrder α]
    {n : ℕ} (hn : 1 ≤ n) {L₁ L₂ : List α}
    (hL₁ : List.IsLyndon L₁) (hL₂ : List.IsLyndon L₂)
    (hd₁ : L₁.length ∣ n) (hd₂ : L₂.length ∣ n) :
    L₁ < L₂ ↔ repeatList L₁ (n / L₁.length) < repeatList L₂ (n / L₂.length) := by
  have hfwd : ∀ {A B : List α}, List.IsLyndon A → List.IsLyndon B →
      A.length ∣ n → B.length ∣ n → A < B →
      repeatList A (n / A.length) < repeatList B (n / B.length) := by
    intro A B hA hB hdA hdB hAB
    have hA_pos : 0 < A.length := List.length_pos_of_ne_nil hA.ne_nil
    have hB_pos : 0 < B.length := List.length_pos_of_ne_nil hB.ne_nil
    have hA_le : A.length ≤ n := Nat.le_of_dvd hn hdA
    have hB_le : B.length ≤ n := Nat.le_of_dvd hn hdB
    set WA := repeatList A (n / A.length)
    set WB := repeatList B (n / B.length)
    have hWA_len : WA.length = n := by rw [length_repeatList, Nat.div_mul_cancel hdA]
    have hWB_len : WB.length = n := by rw [length_repeatList, Nat.div_mul_cancel hdB]
    by_cases hpref : A <+: B
    · have hlen_lt : A.length < B.length :=
        lt_of_le_of_ne hpref.length_le fun hlen ↦ hAB.ne (hpref.eq_of_length hlen)
      have htake_lt : WA.take B.length < B :=
        take_repeatList_lt_of_prefix_of_isLyndon hA hB hlen_lt hpref
          (by rw [Nat.div_mul_cancel hdA]; exact hB_le)
      have htake_len : (WA.take B.length).length = B.length :=
        List.length_take_of_le (hWA_len ▸ hB_le)
      have hWB_take : WB.take B.length = B := by
        obtain ⟨q, hq⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.div_pos hB_le hB_pos).ne'
        rw [show WB = repeatList B (n / B.length) from rfl, hq, repeatList_succ, List.take_left]
      rw [← List.take_append_drop B.length WA, ← List.take_append_drop B.length WB, hWB_take]
      exact append_lt_append_of_length_eq htake_len _ _ htake_lt
    · obtain ⟨i, hiA, hiB, heq, hlt⟩ := exists_lt_getElem_of_lt_of_not_prefix hAB hpref
      refine list_lt_of_getElem_lt (hWA_len ▸ lt_of_lt_of_le hiA hA_le)
        (hWB_len ▸ lt_of_lt_of_le hiB hB_le) (fun j hj ↦ ?_) ?_
      · rw [getElem_repeatList, getElem_repeatList]
        have h1 := getElem_congr_idx (Nat.mod_eq_of_lt (Nat.lt_trans hj hiA))
          (Nat.mod_lt _ hA_pos) (Nat.lt_trans hj hiA)
        have h2 := getElem_congr_idx (Nat.mod_eq_of_lt (Nat.lt_trans hj hiB))
          (Nat.mod_lt _ hB_pos) (Nat.lt_trans hj hiB)
        exact h1.trans ((heq j hj).trans h2.symm)
      · rw [getElem_repeatList, getElem_repeatList]
        have h1 := getElem_congr_idx (Nat.mod_eq_of_lt hiA) (Nat.mod_lt _ hA_pos) hiA
        have h2 := getElem_congr_idx (Nat.mod_eq_of_lt hiB) (Nat.mod_lt _ hB_pos) hiB
        exact h1.trans_lt (hlt.trans_eq h2.symm)
  refine ⟨hfwd hL₁ hL₂ hd₁ hd₂, fun hrep ↦ ?_⟩
  rcases lt_trichotomy L₁ L₂ with hlt | rfl | hgt
  · exact hlt
  · exact absurd hrep (lt_irrefl _)
  · exact absurd (hfwd hL₂ hL₁ hd₂ hd₁ hgt) (lt_asymm hrep)

end RepeatListOrder

end Papers.arxiv_2104_02999
