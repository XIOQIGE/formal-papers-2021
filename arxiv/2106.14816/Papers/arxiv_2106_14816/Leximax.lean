module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hannaneh Akrami, Bhaskar Ray Chaudhury,
   Kurt Mehlhorn, Golnoosh Shahkarami, Quentin Vermande, "Nash Social Welfare for 2-value
   Instances", arXiv:2106.14816, https://arxiv.org/abs/2106.14816. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2106_14816.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.List.Sort
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Tactic.Linarith

/-!
# Sorted Utility Profiles, Leximax Order, and Water-Filling Uniqueness

Combinatorial theory of sorted utility profiles `sortedVec`, strict lexicographic dominance
`LexGt`, leximax transfer lemmas, existence of leximax heavy-only allocations, and uniqueness of
the water-filling utility profile under light-good allocation.

## Main results

* `LexGt.irrefl`, `LexGt.asymm`, `LexGt.trans`, `lexGt_trichotomy`: strict total order properties
  of `LexGt` on equal-length lists.
* `exists_perm_of_sortedVec_eq`: equal sorted profiles come from a permutation of agents.
* `sortedVec_getElem_le_of_le`, `lexGt_sortedVec_of_le_of_lt`: monotonicity of sorted profiles.
* `lexGt_sortedVec_of_transfer`, `sortedVec_eq_of_transfer_diff_one`: transferring `+1` from a
  larger coordinate to a smaller one strictly improves or preserves the sorted profile.
* `finite_bundleAllocation`, `exists_isLeximaxHeavyOfCard`, `exists_isLeximaxHeavy`: finiteness of
  `BundleAllocation n m` and finite existence of leximax heavy-only allocations.
* `waterFilling_sortedVec_eq`: any two allocations with the same heavy degrees, same total number
  of light goods, and light goods only on bundles of value `≤ min + 1` have identical sorted
  utility profiles.
-/

public section

namespace Papers.arxiv_2106_14816

open Cslib.GameTheory.FairDivision.Indivisible

/-! ### Sorted vectors `sortedVec` -/

section SortedVec

variable {n : ℕ} {α : Type*} [LinearOrder α] [DecidableLE α]

theorem sortedVec_perm (f : Fin n → α) :
    (sortedVec f).Perm ((List.finRange n).map f) := by
  rw [sortedVec_eq_mergeSort]
  exact List.mergeSort_perm _ _

theorem sortedVec_length (f : Fin n → α) : (sortedVec f).length = n := by
  rw [(sortedVec_perm f).length_eq, List.length_map, List.length_finRange]

theorem sortedVec_pairwise (f : Fin n → α) : (sortedVec f).Pairwise (· ≤ ·) := by
  rw [sortedVec_eq_mergeSort]
  have h : (((List.finRange n).map f).mergeSort (fun a b => decide (a ≤ b))).Pairwise
      (fun a b => decide (a ≤ b) = true) :=
    List.pairwise_mergeSort
      (fun a b c h1 h2 => decide_eq_true ((of_decide_eq_true h1).trans (of_decide_eq_true h2)))
      (fun a b => (Bool.or_eq_true _ _).mpr <|
        (le_total a b).imp decide_eq_true decide_eq_true)
      ((List.finRange n).map f)
  exact h.imp fun {a b} hab => of_decide_eq_true hab

theorem sortedVec_mono (f : Fin n → α) {i j : ℕ} (hi : i < (sortedVec f).length)
    (hj : j < (sortedVec f).length) (hij : i ≤ j) :
    (sortedVec f)[i] ≤ (sortedVec f)[j] := by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · exact List.pairwise_iff_getElem.1 (sortedVec_pairwise f) i j hi hj hlt

theorem sortedVec_eq_iff_perm {f g : Fin n → α} :
    sortedVec f = sortedVec g ↔ ((List.finRange n).map f).Perm ((List.finRange n).map g) := by
  constructor
  · intro h
    exact (sortedVec_perm f).symm.trans (h ▸ sortedVec_perm g)
  · intro h
    have hperm : (sortedVec f).Perm (sortedVec g) :=
      (sortedVec_perm f).trans (h.trans (sortedVec_perm g).symm)
    exact List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2)
      (sortedVec_pairwise f) (sortedVec_pairwise g) hperm

theorem sortedVec_eq_of_perm {f g : Fin n → α} (π : Equiv.Perm (Fin n))
    (h : ∀ i, f i = g (π i)) : sortedVec f = sortedVec g := by
  rw [sortedVec_eq_iff_perm]
  have h1 : (List.finRange n).map f = ((List.finRange n).map π).map g := by
    rw [List.map_map]
    exact List.map_congr_left fun i _ => h i
  rw [h1]
  have hperm : ((List.finRange n).map π).Perm (List.finRange n) := by
    refine (List.perm_ext_iff_of_nodup ?_ (List.nodup_finRange n)).2 fun x => ?_
    · exact (List.nodup_finRange n).map π.injective
    · simp only [List.mem_map, List.mem_finRange, true_and, iff_true]
      exact ⟨π.symm x, by simp⟩
  exact hperm.map g

private theorem filter_finRange_length_eq_card (p : Fin n → Bool) :
    ((List.finRange n).filter p).length =
      (Finset.univ.filter fun i : Fin n => p i = true).card := by
  have hnd : ((List.finRange n).filter p).Nodup := (List.nodup_finRange n).filter _
  rw [← List.toFinset_card_of_nodup hnd]
  congr 1
  ext i
  simp

omit [LinearOrder α] [DecidableLE α] in
private theorem count_map_finRange_eq_card [DecidableEq α] (u : Fin n → α) (a : α) :
    ((List.finRange n).map u).count a = (Finset.univ.filter fun i : Fin n => u i = a).card := by
  rw [List.count_eq_length_filter, List.filter_map, List.length_map, filter_finRange_length_eq_card]
  simp

theorem exists_perm_of_sortedVec_eq {f g : Fin n → α} (h : sortedVec f = sortedVec g) :
    ∃ π : Equiv.Perm (Fin n), ∀ i, f i = g (π i) := by
  classical
  have hperm : ((List.finRange n).map f).Perm ((List.finRange n).map g) :=
    sortedVec_eq_iff_perm.1 h
  have hcard (a : α) :
      (Finset.univ.filter fun i : Fin n => f i = a).card =
        (Finset.univ.filter fun i : Fin n => g i = a).card := by
    have hcnt := hperm.count_eq a
    simpa only [count_map_finRange_eq_card] using hcnt
  have hbij (a : α) :
      Nonempty ({ i : Fin n // f i = a } ≃ { i : Fin n // g i = a }) := by
    refine Fintype.card_eq.1 ?_
    simpa only [Fintype.card_subtype] using hcard a
  let e (a : α) : { i : Fin n // f i = a } ≃ { i : Fin n // g i = a } := Classical.choice (hbij a)
  let fwd : Fin n → Fin n := fun i => (e (f i) ⟨i, rfl⟩).1
  let bwd : Fin n → Fin n := fun j => ((e (g j)).symm ⟨j, rfl⟩).1
  have hfwd_g (i : Fin n) : g (fwd i) = f i := (e (f i) ⟨i, rfl⟩).2
  have hbwd_f (j : Fin n) : f (bwd j) = g j := ((e (g j)).symm ⟨j, rfl⟩).2
  refine ⟨⟨fwd, bwd, ?_, ?_⟩, fun i => (hfwd_g i).symm⟩
  · intro i
    have hcast : ∀ {a b : α} (hab : a = b) (x : { k : Fin n // g k = a }),
        ((e a).symm x).1 = ((e b).symm ⟨x.1, hab ▸ x.2⟩).1 := by
      rintro a _ rfl x; rfl
    calc bwd (fwd i) = ((e (g (fwd i))).symm ⟨fwd i, rfl⟩).1 := rfl
      _ = ((e (f i)).symm ⟨fwd i, hfwd_g i⟩).1 := hcast (hfwd_g i) ⟨fwd i, rfl⟩
      _ = i := congrArg Subtype.val ((e (f i)).symm_apply_apply ⟨i, rfl⟩)
  · intro j
    have hcast : ∀ {a b : α} (hab : a = b) (x : { k : Fin n // f k = a }),
        (e a x).1 = (e b ⟨x.1, hab ▸ x.2⟩).1 := by
      rintro a _ rfl x; rfl
    calc fwd (bwd j) = (e (f (bwd j)) ⟨bwd j, rfl⟩).1 := rfl
      _ = (e (g j) ⟨bwd j, hbwd_f j⟩).1 := hcast (hbwd_f j) ⟨bwd j, rfl⟩
      _ = j := congrArg Subtype.val ((e (g j)).apply_symm_apply ⟨j, rfl⟩)

theorem sortedVec_count_le (f : Fin n → α) (x : α) :
    ((sortedVec f).filter fun a => decide (a ≤ x)).length =
      (Finset.univ.filter fun i : Fin n => f i ≤ x).card := by
  have hperm := (sortedVec_perm f).filter (fun a => decide (a ≤ x))
  rw [hperm.length_eq, List.filter_map, List.length_map, filter_finRange_length_eq_card]
  simp

theorem sortedVec_count_lt (f : Fin n → α) (x : α) :
    ((sortedVec f).filter fun a => decide (a < x)).length =
      (Finset.univ.filter fun i : Fin n => f i < x).card := by
  have hperm := (sortedVec_perm f).filter (fun a => decide (a < x))
  rw [hperm.length_eq, List.filter_map, List.length_map, filter_finRange_length_eq_card]
  simp

theorem count_le_ge_succ_of_getElem (f : Fin n → α) {k : ℕ} (hk : k < n) :
    k + 1 ≤ (Finset.univ.filter fun i : Fin n =>
      f i ≤ (sortedVec f)[k]'(by rw [sortedVec_length]; exact hk)).card := by
  rw [← sortedVec_count_le]
  set x := (sortedVec f)[k]'(by rw [sortedVec_length]; exact hk)
  have htake : ((sortedVec f).take (k + 1)).filter (fun a => decide (a ≤ x)) =
      (sortedVec f).take (k + 1) := by
    rw [List.filter_eq_self]
    intro a ha
    rw [List.mem_iff_getElem] at ha
    obtain ⟨j, hj, rfl⟩ := ha
    rw [List.length_take, sortedVec_length, Nat.min_eq_left (Nat.succ_le_of_lt hk)] at hj
    rw [List.getElem_take]
    exact decide_eq_true (sortedVec_mono f (by rw [sortedVec_length]; omega)
      (by rw [sortedVec_length]; exact hk) (Nat.le_of_lt_succ hj))
  have hsub : ((sortedVec f).take (k + 1)).Sublist (sortedVec f) := List.take_sublist _ _
  calc k + 1 = ((sortedVec f).take (k + 1)).length := by
        rw [List.length_take, sortedVec_length, Nat.min_eq_left (Nat.succ_le_of_lt hk)]
    _ = (((sortedVec f).take (k + 1)).filter (fun a => decide (a ≤ x))).length := by rw [htake]
    _ ≤ ((sortedVec f).filter (fun a => decide (a ≤ x))).length :=
        (hsub.filter _).length_le

theorem count_lt_le_of_getElem (f : Fin n → α) {k : ℕ} (hk : k < n) :
    (Finset.univ.filter fun i : Fin n =>
      f i < (sortedVec f)[k]'(by rw [sortedVec_length]; exact hk)).card ≤ k := by
  rw [← sortedVec_count_lt]
  set x := (sortedVec f)[k]'(by rw [sortedVec_length]; exact hk)
  have hdrop : ((sortedVec f).drop k).filter (fun a => decide (a < x)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro a ha
    rw [List.mem_iff_getElem] at ha
    obtain ⟨j, hj, rfl⟩ := ha
    rw [List.length_drop, sortedVec_length] at hj
    rw [List.getElem_drop]
    have hle : x ≤ (sortedVec f)[k + j]'(by rw [sortedVec_length]; omega) :=
      sortedVec_mono f (by rw [sortedVec_length]; exact hk)
        (by rw [sortedVec_length]; omega) (Nat.le_add_right k j)
    exact fun hdec => not_lt_of_ge hle (of_decide_eq_true hdec)
  have hsplit := List.take_append_drop k (sortedVec f)
  calc ((sortedVec f).filter (fun a => decide (a < x))).length
      = (((sortedVec f).take k ++ (sortedVec f).drop k).filter (fun a => decide (a < x))).length :=
        by rw [hsplit]
    _ = (((sortedVec f).take k).filter (fun a => decide (a < x))).length := by
        rw [List.filter_append, hdrop, List.append_nil]
    _ ≤ ((sortedVec f).take k).length := List.length_filter_le _ _
    _ = k := by rw [List.length_take, sortedVec_length, Nat.min_eq_left hk.le]

theorem sortedVec_getElem_le_of_le {f g : Fin n → α} (h : ∀ i, f i ≤ g i)
    {k : ℕ} (hk : k < n) :
    (sortedVec f)[k]'(by rw [sortedVec_length]; exact hk) ≤
      (sortedVec g)[k]'(by rw [sortedVec_length]; exact hk) := by
  by_contra hlt
  push Not at hlt
  have h1 := count_le_ge_succ_of_getElem g hk
  have h2 := count_lt_le_of_getElem f hk
  have hsub : (Finset.univ.filter fun i : Fin n =>
        g i ≤ (sortedVec g)[k]'(by rw [sortedVec_length]; exact hk)) ⊆
      (Finset.univ.filter fun i : Fin n =>
        f i < (sortedVec f)[k]'(by rw [sortedVec_length]; exact hk)) := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact (h i).trans_lt (hi.trans_lt hlt)
  have h3 := Finset.card_le_card hsub
  omega

theorem sortedVec_map_strictMono {β : Type*} [LinearOrder β] [DecidableLE β]
    (φ : α → β) (hφ : StrictMono φ) (f : Fin n → α) :
    sortedVec (fun i => φ (f i)) = (sortedVec f).map φ := by
  have hperm : ((sortedVec f).map φ).Perm ((List.finRange n).map fun i => φ (f i)) := by
    have hp := (sortedVec_perm f).map φ
    rw [List.map_map] at hp
    exact hp
  have hpw : ((sortedVec f).map φ).Pairwise (· ≤ ·) := by
    rw [List.pairwise_map]
    exact (sortedVec_pairwise f).imp fun h => hφ.monotone h
  exact List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2)
    (sortedVec_pairwise _) hpw ((sortedVec_perm _).trans hperm.symm)

theorem sortedVec_sum_eq (f : Fin n → ℕ) : (sortedVec f).sum = ∑ i : Fin n, f i := by
  rw [(sortedVec_perm f).sum_eq, ← Fin.sum_univ_def]

end SortedVec

/-! ### Strict total order `LexGt` and transfer lemmas -/

section LexGtOrder

variable {α : Type*} [LinearOrder α]

theorem LexGt.irrefl (l : List α) : ¬ LexGt l l := by
  rw [lexGt_iff]
  rintro ⟨_, hlex⟩
  clear ‹l.length = l.length›
  induction l with
  | nil => cases hlex
  | cons a t ih =>
    cases hlex with
    | rel h => exact lt_irrefl a h
    | cons h => exact ih h

theorem LexGt.asymm {l₁ l₂ : List α} (h : LexGt l₁ l₂) : ¬ LexGt l₂ l₁ := by
  rw [lexGt_iff] at h ⊢
  rintro ⟨_, h21⟩
  obtain ⟨_, h12⟩ := h
  clear ‹l₁.length = l₂.length› ‹l₂.length = l₁.length›
  induction h12 with
  | nil => cases h21
  | rel hba =>
    cases h21 with
    | rel hab => exact lt_asymm hba hab
    | cons _ => exact lt_irrefl _ hba
  | cons _ ih =>
    cases h21 with
    | rel haa => exact lt_irrefl _ haa
    | cons htail2 => exact ih htail2

theorem LexGt.trans {l₁ l₂ l₃ : List α} (h₁₂ : LexGt l₁ l₂) (h₂₃ : LexGt l₂ l₃) :
    LexGt l₁ l₃ := by
  rw [lexGt_iff] at h₁₂ h₂₃ ⊢
  obtain ⟨hlen12, hl12⟩ := h₁₂
  obtain ⟨hlen23, hl23⟩ := h₂₃
  refine ⟨hlen12.trans hlen23, ?_⟩
  induction l₁ generalizing l₂ l₃ with
  | nil => cases hl12
  | cons a t₁ ih =>
    cases l₂ with
    | nil => cases hlen12
    | cons b t₂ =>
      cases l₃ with
      | nil => cases hlen23
      | cons c t₃ =>
        cases hl12 with
        | rel hba =>
          cases hl23 with
          | rel hcb => exact List.Lex.rel (hcb.trans hba)
          | cons _ => exact List.Lex.rel hba
        | cons ht12 =>
          cases hl23 with
          | rel hca => exact List.Lex.rel hca
          | cons ht23 =>
            exact List.Lex.cons (ih (Nat.succ.inj hlen12) ht12 (Nat.succ.inj hlen23) ht23)

theorem lexGt_trichotomy {l₁ l₂ : List α} (hlen : l₁.length = l₂.length) :
    LexGt l₁ l₂ ∨ l₁ = l₂ ∨ LexGt l₂ l₁ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => exact Or.inr (Or.inl rfl)
    | cons _ _ => cases hlen
  | cons a t₁ ih =>
    cases l₂ with
    | nil => cases hlen
    | cons b t₂ =>
      rcases lt_trichotomy a b with hab | rfl | hba
      · exact Or.inr (Or.inr (lexGt_iff.2 ⟨hlen.symm, List.Lex.rel hab⟩))
      · rcases ih (Nat.succ.inj hlen) with h1 | rfl | h2
        · exact Or.inl (lexGt_iff.2 ⟨hlen, List.Lex.cons (lexGt_iff.1 h1).2⟩)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (lexGt_iff.2 ⟨hlen.symm, List.Lex.cons (lexGt_iff.1 h2).2⟩))
      · exact Or.inl (lexGt_iff.2 ⟨hlen, List.Lex.rel hba⟩)

theorem lexGt_iff_exists_first_diff {l₁ l₂ : List α} :
    LexGt l₁ l₂ ↔
      l₁.length = l₂.length ∧
        ∃ (k : ℕ) (hk₁ : k < l₁.length) (hk₂ : k < l₂.length),
          (∀ (j : ℕ) (hj₁ : j < l₁.length) (hj₂ : j < l₂.length), j < k → l₁[j] = l₂[j]) ∧
          l₂[k] < l₁[k] := by
  rw [lexGt_iff]
  constructor
  · rintro ⟨hlen, hlex⟩
    refine ⟨hlen, ?_⟩
    induction l₁ generalizing l₂ with
    | nil => cases hlex
    | cons a t₁ ih =>
      cases l₂ with
      | nil => cases hlen
      | cons b t₂ =>
        cases hlex with
        | rel hba =>
          exact ⟨0, Nat.zero_lt_succ _, Nat.zero_lt_succ _,
            fun j _ _ hj => absurd hj (Nat.not_lt_zero j), hba⟩
        | cons htail =>
          obtain ⟨k, hk1, hk2, hpref, hlt⟩ := ih (Nat.succ.inj hlen) htail
          refine ⟨k + 1, Nat.succ_lt_succ hk1, Nat.succ_lt_succ hk2, ?_, hlt⟩
          intro j hj1 hj2 hj
          cases j with
          | zero => rfl
          | succ j' =>
            exact hpref j' (Nat.lt_of_succ_lt_succ hj1) (Nat.lt_of_succ_lt_succ hj2)
              (Nat.lt_of_succ_lt_succ hj)
  · rintro ⟨hlen, k, hk1, hk2, hpref, hlt⟩
    refine ⟨hlen, ?_⟩
    induction l₁ generalizing l₂ k with
    | nil => cases hk1
    | cons a t₁ ih =>
      cases l₂ with
      | nil => cases hlen
      | cons b t₂ =>
        cases k with
        | zero =>
          exact List.Lex.rel hlt
        | succ k' =>
          have hab : a = b := hpref 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
          subst hab
          refine List.Lex.cons (ih (Nat.succ.inj hlen) k' (Nat.lt_of_succ_lt_succ hk1)
            (Nat.lt_of_succ_lt_succ hk2) ?_ hlt)
          intro j hj1 hj2 hj
          exact hpref (j + 1) (Nat.succ_lt_succ hj1) (Nat.succ_lt_succ hj2) (Nat.succ_lt_succ hj)

theorem lexGt_map_strictMono {β : Type*} [LinearOrder β] (φ : α → β) (hφ : StrictMono φ)
    {l₁ l₂ : List α} :
    LexGt (l₁.map φ) (l₂.map φ) ↔ LexGt l₁ l₂ := by
  rw [lexGt_iff_exists_first_diff, lexGt_iff_exists_first_diff]
  simp only [List.length_map, List.getElem_map]
  constructor
  · rintro ⟨hlen, k, hk1, hk2, hpref, hlt⟩
    exact ⟨hlen, k, hk1, hk2, fun j hj1 hj2 hj => hφ.injective (hpref j hj1 hj2 hj),
      hφ.lt_iff_lt.1 hlt⟩
  · rintro ⟨hlen, k, hk1, hk2, hpref, hlt⟩
    exact ⟨hlen, k, hk1, hk2, fun j hj1 hj2 hj => congrArg φ (hpref j hj1 hj2 hj), hφ hlt⟩

theorem lexGt_sortedVec_of_le_of_lt {n : ℕ} [DecidableLE α] {f g : Fin n → α}
    (hle : ∀ i, f i ≤ g i) (hlt : ∃ i, f i < g i) :
    LexGt (sortedVec g) (sortedVec f) := by
  have hne : sortedVec g ≠ sortedVec f := by
    intro heq
    obtain ⟨i₀, hi₀⟩ := hlt
    have hcnt := congrArg (fun l => (l.filter fun a => decide (a ≤ f i₀)).length) heq
    rw [sortedVec_count_le, sortedVec_count_le] at hcnt
    have hsub : (Finset.univ.filter fun i : Fin n => g i ≤ f i₀) ⊂
        (Finset.univ.filter fun i : Fin n => f i ≤ f i₀) := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨fun i hi => ?_, fun hEq => ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        exact (hle i).trans hi
      · have hmem : i₀ ∈ Finset.univ.filter (fun i : Fin n => f i ≤ f i₀) := by simp
        rw [← hEq] at hmem
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
        exact not_lt_of_ge hmem hi₀
    exact (Finset.card_lt_card hsub).ne hcnt
  have hlen : (sortedVec g).length = (sortedVec f).length := by
    rw [sortedVec_length, sortedVec_length]
  rcases lexGt_trichotomy hlen with h1 | h2 | h3
  · exact h1
  · exact absurd h2 hne
  · exfalso
    rw [lexGt_iff_exists_first_diff] at h3
    obtain ⟨_, k, hk1, hk2, _, hkl⟩ := h3
    have hkn : k < n := by rwa [sortedVec_length] at hk1
    exact not_lt_of_ge (sortedVec_getElem_le_of_le hle hkn) hkl

/-- Transferring `+1` from a coordinate `j` to a coordinate `i` with `f i + 2 ≤ f j` strictly
improves the sorted profile in the lexicographic order. -/
theorem lexGt_sortedVec_of_transfer {n : ℕ} {f g : Fin n → ℕ} {i j : Fin n} (hij : i ≠ j)
    (hgi : g i = f i + 1) (hgj : g j + 1 = f j)
    (hother : ∀ k, k ≠ i → k ≠ j → g k = f k)
    (hgap : f i + 2 ≤ f j) :
    LexGt (sortedVec g) (sortedVec f) := by
  have hle_lt : (Finset.univ.filter fun k : Fin n => g k ≤ f i).card <
      (Finset.univ.filter fun k : Fin n => f k ≤ f i).card := by
    refine Finset.card_lt_card ?_
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨fun k hk => ?_, fun hEq => ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      by_cases hki : k = i
      · subst hki; omega
      · by_cases hkj : k = j
        · subst hkj; omega
        · rw [← hother k hki hkj]; exact hk
    · have hi_mem : i ∈ Finset.univ.filter (fun k : Fin n => f k ≤ f i) := by simp
      rw [← hEq] at hi_mem
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi_mem
      omega
  have hlen : (sortedVec g).length = (sortedVec f).length := by
    rw [sortedVec_length, sortedVec_length]
  have hne : sortedVec g ≠ sortedVec f := by
    intro heq
    have hcnt := congrArg (fun l => (l.filter fun a => decide (a ≤ f i)).length) heq
    rw [sortedVec_count_le, sortedVec_count_le] at hcnt
    exact hle_lt.ne hcnt
  rcases lexGt_trichotomy hlen with h1 | h2 | h3
  · exact h1
  · exact absurd h2 hne
  · exfalso
    rw [lexGt_iff_exists_first_diff] at h3
    obtain ⟨_, r, hr1, hr2, hpref, hlt_r⟩ := h3
    have hrn : r < n := by rwa [sortedVec_length] at hr1
    set x := (sortedVec f)[r]'hr1
    set y := (sortedVec g)[r]'hr2
    have hylt : y < x := hlt_r
    by_cases hy : y ≤ f i
    · have hcnt_y : (Finset.univ.filter fun k : Fin n => g k ≤ y).card ≤
          (Finset.univ.filter fun k : Fin n => f k ≤ y).card := by
        refine Finset.card_le_card fun k hk => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
        by_cases hki : k = i
        · subst hki; omega
        · by_cases hkj : k = j
          · subst hkj; omega
          · rw [← hother k hki hkj]; exact hk
      have h1 := count_le_ge_succ_of_getElem g hrn
      have h2 := count_lt_le_of_getElem f hrn
      have hsub : (Finset.univ.filter fun k : Fin n => f k ≤ y) ⊆
          (Finset.univ.filter fun k : Fin n => f k < x) := fun k hk => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
        exact hk.trans_lt hylt
      have h3 := Finset.card_le_card hsub
      change r + 1 ≤ (Finset.univ.filter fun k : Fin n => g k ≤ y).card at h1
      change (Finset.univ.filter fun k : Fin n => f k < x).card ≤ r at h2
      omega
    · have hfi_lt_y : f i < y := not_le.1 hy
      have hfi_lt_x : f i < x := hfi_lt_y.trans hylt
      have hdrop_eq (u : Fin n → ℕ)
          (hu : f i < (sortedVec u)[r]'(by rw [sortedVec_length]; exact hrn)) :
          ((sortedVec u).filter fun a => decide (a ≤ f i)).length =
            (((sortedVec u).take r).filter fun a => decide (a ≤ f i)).length := by
        have hdrop : ((sortedVec u).drop r).filter (fun a => decide (a ≤ f i)) = [] := by
          rw [List.filter_eq_nil_iff]
          intro a ha
          rw [List.mem_iff_getElem] at ha
          obtain ⟨q, hq, rfl⟩ := ha
          rw [List.length_drop, sortedVec_length] at hq
          rw [List.getElem_drop]
          have hmono := sortedVec_mono u (by rw [sortedVec_length]; exact hrn)
            (by rw [sortedVec_length]; omega) (Nat.le_add_right r q)
          exact fun hdec => not_le_of_gt (hu.trans_le hmono) (of_decide_eq_true hdec)
        conv_lhs => rw [← List.take_append_drop r (sortedVec u)]
        rw [List.filter_append, hdrop, List.append_nil]
      have htake_eq : (sortedVec f).take r = (sortedVec g).take r := by
        refine List.ext_getElem ?_ fun q hq1 _ => ?_
        · rw [List.length_take, List.length_take, sortedVec_length, sortedVec_length]
        · rw [List.length_take, sortedVec_length, Nat.min_eq_left hrn.le] at hq1
          rw [List.getElem_take, List.getElem_take]
          exact hpref q (by omega) (by omega) hq1
      have hcnt_eq : (Finset.univ.filter fun k : Fin n => g k ≤ f i).card =
          (Finset.univ.filter fun k : Fin n => f k ≤ f i).card := by
        rw [← sortedVec_count_le, ← sortedVec_count_le, hdrop_eq g hfi_lt_y, hdrop_eq f hfi_lt_x,
          htake_eq]
      exact hle_lt.ne hcnt_eq

/-- Transferring `+1` from `j` to `i` when `f j = f i + 1` simply swaps the values at `i` and `j`,
preserving the sorted profile. -/
theorem sortedVec_eq_of_transfer_diff_one {n : ℕ} {f g : Fin n → ℕ} {i j : Fin n} (hij : i ≠ j)
    (hgi : g i = f i + 1) (hgj : g j + 1 = f j)
    (hother : ∀ k, k ≠ i → k ≠ j → g k = f k)
    (hdiff : f j = f i + 1) :
    sortedVec g = sortedVec f := by
  refine sortedVec_eq_of_perm (Equiv.swap i j) fun k => ?_
  by_cases hki : k = i
  · subst hki; simp [Equiv.swap_apply_left, hgi, hdiff]
  · by_cases hkj : k = j
    · subst hkj; simp [Equiv.swap_apply_right]; omega
    · simp [Equiv.swap_apply_of_ne_of_ne hki hkj, hother k hki hkj]

end LexGtOrder

/-! ### Bridging `heavyProfile`, `utilityProfile`, and finite existence of leximax allocations -/

section HeavyProfileAPI

variable {n m : ℕ} {R : Type*} [CommRing R] [LinearOrder R] [DecidableEq R]

theorem heavyProfile_length (W : AdditiveValuation n m R) (p : R)
    (A : BundleAllocation n m) : (heavyProfile W p A).length = n := by
  rw [heavyProfile_eq_sortedVec]
  exact sortedVec_length _

theorem heavyProfile_sum (W : AdditiveValuation n m R) (p : R)
    (A : BundleAllocation n m) : (heavyProfile W p A).sum = heavyCard W p A := by
  rw [heavyProfile_eq_sortedVec, sortedVec_sum_eq, heavyCard_eq_sum_heavyDegree]

theorem utilityProfile_of_isHeavyOnly [IsStrictOrderedRing R] [DecidableLE R]
    {W : AdditiveValuation n m R} {p : R} (hp : 0 < p)
    {A : BundleAllocation n m} (hA : IsHeavyOnly W p A) :
    utilityProfile W A = (heavyProfile W p A).map fun d : ℕ => (d : R) * p := by
  have hfn : (fun i : Fin n => W.bundleVal i (A.bundle i)) =
      (fun i : Fin n => ((heavyDegree W p A i : R) * p)) :=
    funext fun i => bundleVal_of_isHeavyOnly hA i
  rw [utilityProfile_eq_sortedVec, hfn, heavyProfile_eq_sortedVec]
  exact sortedVec_map_strictMono (fun d : ℕ => (d : R) * p)
    (fun a b hab => mul_lt_mul_of_pos_right (Nat.cast_lt.2 hab) hp) _

theorem lexGt_utilityProfile_iff_heavyProfile [IsStrictOrderedRing R] [DecidableLE R]
    {W : AdditiveValuation n m R} {p : R} (hp : 0 < p)
    {A B : BundleAllocation n m} (hA : IsHeavyOnly W p A) (hB : IsHeavyOnly W p B) :
    LexGt (utilityProfile W A) (utilityProfile W B) ↔
      LexGt (heavyProfile W p A) (heavyProfile W p B) := by
  rw [utilityProfile_of_isHeavyOnly hp hA, utilityProfile_of_isHeavyOnly hp hB]
  exact lexGt_map_strictMono (fun d : ℕ => (d : R) * p)
    (fun a b hab => mul_lt_mul_of_pos_right (Nat.cast_lt.2 hab) hp)

theorem isLeximaxHeavyOfCard_iff_isLeximaxIn [IsStrictOrderedRing R] [DecidableLE R]
    {W : AdditiveValuation n m R} {p : R} (hp : 0 < p) {A : BundleAllocation n m} :
    IsLeximaxHeavyOfCard W p A ↔
      IsLeximaxIn W
        { B | IsHeavyOnly W p B ∧ B.allocatedGoods.card = A.allocatedGoods.card } A := by
  rw [isLeximaxHeavyOfCard_iff, isLeximaxIn_iff]
  constructor
  · rintro ⟨hA, hmax⟩
    refine ⟨⟨hA, rfl⟩, fun B ⟨hB, hcard⟩ hlex => hmax B hB hcard ?_⟩
    exact (lexGt_utilityProfile_iff_heavyProfile hp hB hA).1 hlex
  · rintro ⟨⟨hA, _⟩, hmax⟩
    refine ⟨hA, fun B hB hcard hlex => hmax B ⟨hB, hcard⟩ ?_⟩
    exact (lexGt_utilityProfile_iff_heavyProfile hp hB hA).2 hlex

theorem isLeximaxHeavy_iff_isLeximaxIn [IsStrictOrderedRing R] [DecidableLE R]
    {W : AdditiveValuation n m R} {p : R} (hp : 0 < p) {A : BundleAllocation n m} :
    IsLeximaxHeavy W p A ↔ IsLeximaxIn W { B | IsHeavyOnly W p B } A := by
  rw [isLeximaxHeavy_iff, isLeximaxIn_iff]
  constructor
  · rintro ⟨hA, hmax⟩
    refine ⟨hA, fun B hB hlex => hmax B hB ?_⟩
    exact (lexGt_utilityProfile_iff_heavyProfile hp hB hA).1 hlex
  · rintro ⟨hA, hmax⟩
    refine ⟨hA, fun B hB hlex => hmax B hB ?_⟩
    exact (lexGt_utilityProfile_iff_heavyProfile hp hB hA).2 hlex

theorem heavyProfile_eq_of_isLeximaxHeavyOfCard {W : AdditiveValuation n m R} {p : R}
    {A B : BundleAllocation n m}
    (hA : IsLeximaxHeavyOfCard W p A) (hB : IsLeximaxHeavyOfCard W p B)
    (hcard : A.allocatedGoods.card = B.allocatedGoods.card) :
    heavyProfile W p A = heavyProfile W p B := by
  rw [isLeximaxHeavyOfCard_iff] at hA hB
  have hlen : (heavyProfile W p A).length = (heavyProfile W p B).length := by
    rw [heavyProfile_length, heavyProfile_length]
  rcases lexGt_trichotomy hlen with h1 | h2 | h3
  · exact absurd h1 (hB.2 A hA.1 hcard)
  · exact h2
  · exact absurd h3 (hA.2 B hB.1 hcard.symm)

theorem heavyProfile_eq_of_isLeximaxHeavy {W : AdditiveValuation n m R} {p : R}
    {A B : BundleAllocation n m}
    (hA : IsLeximaxHeavy W p A) (hB : IsLeximaxHeavy W p B) :
    heavyProfile W p A = heavyProfile W p B := by
  rw [isLeximaxHeavy_iff] at hA hB
  have hlen : (heavyProfile W p A).length = (heavyProfile W p B).length := by
    rw [heavyProfile_length, heavyProfile_length]
  rcases lexGt_trichotomy hlen with h1 | h2 | h3
  · exact absurd h1 (hB.2 A hA.1)
  · exact h2
  · exact absurd h3 (hA.2 B hB.1)

/-- `BundleAllocation n m` is finite (since `bundle : Fin n → Finset (Fin m)` is injective). -/
theorem finite_bundleAllocation (n m : ℕ) : Finite (BundleAllocation n m) :=
  Finite.of_injective BundleAllocation.bundle fun _ _ h => BundleAllocation.ext h

/-- Any nonempty set `S` of `BundleAllocation n m` contains an element whose `heavyProfile` is
lexicographically maximal in `S`. -/
theorem exists_max_heavyProfile (W : AdditiveValuation n m R) (p : R)
    (S : Set (BundleAllocation n m)) (hne : S.Nonempty) :
    ∃ A ∈ S, ∀ B ∈ S, ¬ LexGt (heavyProfile W p B) (heavyProfile W p A) := by
  classical
  have _ : Finite (BundleAllocation n m) := finite_bundleAllocation n m
  have _ : Fintype (BundleAllocation n m) := Fintype.ofFinite _
  have hfin : (Finset.univ.filter fun A : BundleAllocation n m => A ∈ S).Nonempty := by
    obtain ⟨A₀, hA₀⟩ := hne
    exact ⟨A₀, Finset.mem_filter.2 ⟨Finset.mem_univ A₀, hA₀⟩⟩
  suffices ∀ T : Finset (BundleAllocation n m), T.Nonempty →
      ∃ A ∈ T, ∀ B ∈ T, ¬ LexGt (heavyProfile W p B) (heavyProfile W p A) by
    obtain ⟨A, hA, hmax⟩ := this _ hfin
    exact ⟨A, (Finset.mem_filter.1 hA).2, fun B hB =>
      hmax B (Finset.mem_filter.2 ⟨Finset.mem_univ B, hB⟩)⟩
  intro T
  induction T using Finset.induction with
  | empty => intro h; exact absurd h Finset.not_nonempty_empty
  | insert x s _ ih =>
    intro _
    rcases s.eq_empty_or_nonempty with rfl | hs
    · exact ⟨x, Finset.mem_singleton_self x, fun B hB => by
        rw [Finset.mem_singleton.1 hB]; exact LexGt.irrefl _⟩
    · obtain ⟨y, hy, hymax⟩ := ih hs
      have hlen : (heavyProfile W p x).length = (heavyProfile W p y).length := by
        rw [heavyProfile_length, heavyProfile_length]
      rcases lexGt_trichotomy hlen with hxy | heq | hyx
      · refine ⟨x, Finset.mem_insert_self x s, fun B hB hBx => ?_⟩
        rcases Finset.mem_insert.1 hB with rfl | hBs
        · exact LexGt.irrefl _ hBx
        · exact hymax B hBs (hBx.trans hxy)
      · refine ⟨y, Finset.mem_insert_of_mem hy, fun B hB hBy => ?_⟩
        rcases Finset.mem_insert.1 hB with rfl | hBs
        · rw [heq] at hBy; exact LexGt.irrefl _ hBy
        · exact hymax B hBs hBy
      · refine ⟨y, Finset.mem_insert_of_mem hy, fun B hB hBy => ?_⟩
        rcases Finset.mem_insert.1 hB with rfl | hBs
        · exact LexGt.asymm hyx hBy
        · exact hymax B hBs hBy

theorem exists_isLeximaxHeavyOfCard (W : AdditiveValuation n m R) (p : R)
    {A₀ : BundleAllocation n m} (hA₀ : IsHeavyOnly W p A₀) :
    ∃ C : BundleAllocation n m,
      IsLeximaxHeavyOfCard W p C ∧ C.allocatedGoods.card = A₀.allocatedGoods.card := by
  obtain ⟨C, ⟨hCH, hCcard⟩, hmax⟩ := exists_max_heavyProfile W p
    { B | IsHeavyOnly W p B ∧ B.allocatedGoods.card = A₀.allocatedGoods.card } ⟨A₀, hA₀, rfl⟩
  exact ⟨C, isLeximaxHeavyOfCard_iff.2 ⟨hCH, fun B hB hcard => hmax B ⟨hB, hcard.trans hCcard⟩⟩,
    hCcard⟩

theorem exists_isLeximaxHeavy (W : AdditiveValuation n m R) (p : R) :
    ∃ C : BundleAllocation n m, IsLeximaxHeavy W p C := by
  obtain ⟨C, hCH, hmax⟩ := exists_max_heavyProfile W p { B | IsHeavyOnly W p B }
    ⟨BundleAllocation.empty, isHeavyOnly_empty W p⟩
  exact ⟨C, isLeximaxHeavy_iff.2 ⟨hCH, hmax⟩⟩

end HeavyProfileAPI

/-! ### Water-filling uniqueness for light-good allocation -/

section WaterFilling

variable {n : ℕ}

/-- Water-filling deficit `F(T) = ∑ i, (T - h i)`. -/
private def deficit (h : Fin n → ℕ) (T : ℕ) : ℕ :=
  ∑ i : Fin n, (T - h i)

private theorem deficit_mono (h : Fin n → ℕ) {T₁ T₂ : ℕ} (hT : T₁ ≤ T₂) :
    deficit h T₁ ≤ deficit h T₂ :=
  Finset.sum_le_sum fun i _ => Nat.sub_le_sub_right hT (h i)

/-- If two light-good allocations `ℓ₁, ℓ₂` on the same heavy-utility vector `h` have the same
total number of light goods and both place light goods only on agents whose final utility is at
most `min + 1`, then they induce the exact same sorted utility profile. -/
theorem waterFilling_sortedVec_eq (hn : 0 < n) (h ℓ₁ ℓ₂ : Fin n → ℕ)
    (hsum : ∑ i : Fin n, ℓ₁ i = ∑ i : Fin n, ℓ₂ i)
    (h1 : ∀ i, 0 < ℓ₁ i →
      h i + ℓ₁ i ≤ (Finset.univ.inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ fun j => h j + ℓ₁ j) + 1)
    (h2 : ∀ i, 0 < ℓ₂ i →
      h i + ℓ₂ i ≤ (Finset.univ.inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ fun j => h j + ℓ₂ j) + 1) :
    sortedVec (fun i => h i + ℓ₁ i) = sortedVec (fun i => h i + ℓ₂ i) := by
  set m₁ := Finset.univ.inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ fun j => h j + ℓ₁ j
  set m₂ := Finset.univ.inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ fun j => h j + ℓ₂ j
  set L := ∑ i : Fin n, ℓ₁ i
  have hbounds (ℓ : Fin n → ℕ) (m₀ : ℕ)
      (hm_le : ∀ i, m₀ ≤ h i + ℓ i)
      (hm_ex : ∃ i, h i + ℓ i = m₀)
      (hlight : ∀ i, 0 < ℓ i → h i + ℓ i ≤ m₀ + 1) :
      deficit h m₀ ≤ ∑ i : Fin n, ℓ i ∧ ∑ i : Fin n, ℓ i < deficit h (m₀ + 1) := by
    constructor
    · exact Finset.sum_le_sum fun i _ => by have := hm_le i; omega
    · obtain ⟨i₀, hi₀⟩ := hm_ex
      refine Finset.sum_lt_sum (fun i _ => ?_) ⟨i₀, Finset.mem_univ i₀, by omega⟩
      by_cases hpos : 0 < ℓ i
      · have := hlight i hpos; omega
      · omega
  have hb1 := hbounds ℓ₁ m₁
    (fun i => Finset.inf'_le (f := fun j => h j + ℓ₁ j) (Finset.mem_univ i))
    (by
      obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_inf'
        (s := (Finset.univ : Finset (Fin n))) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
        (fun j => h j + ℓ₁ j)
      exact ⟨i, hi.symm⟩)
    h1
  have hb2 := hbounds ℓ₂ m₂
    (fun i => Finset.inf'_le (f := fun j => h j + ℓ₂ j) (Finset.mem_univ i))
    (by
      obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_inf'
        (s := (Finset.univ : Finset (Fin n))) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
        (fun j => h j + ℓ₂ j)
      exact ⟨i, hi.symm⟩)
    h2
  rw [← hsum] at hb2
  have hm_eq : m₁ = m₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := deficit_mono h (show m₁ + 1 ≤ m₂ by omega)
      omega
    · have := deficit_mono h (show m₂ + 1 ≤ m₁ by omega)
      omega
  set m₀ := m₁
  have hm1_le : ∀ i, m₀ ≤ h i + ℓ₁ i :=
    fun i => Finset.inf'_le (f := fun j => h j + ℓ₁ j) (Finset.mem_univ i)
  have hm2_le : ∀ i, m₀ ≤ h i + ℓ₂ i := fun i =>
    hm_eq ▸ Finset.inf'_le (f := fun j => h j + ℓ₂ j) (Finset.mem_univ i)
  have h1' : ∀ i, 0 < ℓ₁ i → h i + ℓ₁ i ≤ m₀ + 1 := h1
  have h2' : ∀ i, 0 < ℓ₂ i → h i + ℓ₂ i ≤ m₀ + 1 := fun i hi => hm_eq ▸ h2 i hi
  have hzero (ℓ : Fin n → ℕ) (hl : ∀ i, 0 < ℓ i → h i + ℓ i ≤ m₀ + 1)
      {i : Fin n} (hgt : m₀ < h i) : ℓ i = 0 := by
    by_contra hne
    have := hl i (Nat.pos_of_ne_zero hne)
    omega
  have hband (ℓ : Fin n → ℕ) (hle : ∀ i, m₀ ≤ h i + ℓ i)
      (hl : ∀ i, 0 < ℓ i → h i + ℓ i ≤ m₀ + 1) {i : Fin n} (hi : h i ≤ m₀) :
      h i + ℓ i = m₀ ∨ h i + ℓ i = m₀ + 1 := by
    have hlow := hle i
    by_cases hpos : 0 < ℓ i
    · have hhi := hl i hpos; omega
    · omega
  have hcount_top (ℓ : Fin n → ℕ) (hle : ∀ i, m₀ ≤ h i + ℓ i)
      (hl : ∀ i, 0 < ℓ i → h i + ℓ i ≤ m₀ + 1) :
      (Finset.univ.filter fun i : Fin n => h i ≤ m₀ ∧ h i + ℓ i = m₀ + 1).card + deficit h m₀ =
        ∑ i : Fin n, ℓ i := by
    have hpt : ∀ i : Fin n,
        (if h i ≤ m₀ ∧ h i + ℓ i = m₀ + 1 then 1 else 0) + (m₀ - h i) = ℓ i := by
      intro i
      by_cases hi : h i ≤ m₀
      · rcases hband ℓ hle hl hi with heq | heq
        · rw [ite_eq_right (by omega)]; omega
        · rw [ite_eq_left ⟨hi, heq⟩]; omega
      · have hz := hzero ℓ hl (not_le.1 hi)
        rw [ite_eq_right (by omega)]; omega
    calc (Finset.univ.filter fun i : Fin n => h i ≤ m₀ ∧ h i + ℓ i = m₀ + 1).card + deficit h m₀
        = (∑ i : Fin n, if h i ≤ m₀ ∧ h i + ℓ i = m₀ + 1 then 1 else 0) +
            ∑ i : Fin n, (m₀ - h i) := by
          simp [deficit]
      _ = ∑ i : Fin n, ((if h i ≤ m₀ ∧ h i + ℓ i = m₀ + 1 then 1 else 0) + (m₀ - h i)) := by
          rw [← Finset.sum_add_distrib]
      _ = ∑ i : Fin n, ℓ i := Finset.sum_congr rfl fun i _ => hpt i
  have htop_eq :
      (Finset.univ.filter fun i : Fin n => h i ≤ m₀ ∧ h i + ℓ₁ i = m₀ + 1).card =
        (Finset.univ.filter fun i : Fin n => h i ≤ m₀ ∧ h i + ℓ₂ i = m₀ + 1).card := by
    have c1 := hcount_top ℓ₁ hm1_le h1'
    have c2 := hcount_top ℓ₂ hm2_le h2'
    omega
  rw [sortedVec_eq_iff_perm, List.perm_iff_count]
  intro v
  rw [count_map_finRange_eq_card, count_map_finRange_eq_card]
  by_cases hv_lt : v < m₀
  · have he1 : (Finset.univ.filter fun i : Fin n => h i + ℓ₁ i = v) = ∅ :=
      Finset.filter_eq_empty_iff.2 fun i _ => by have := hm1_le i; omega
    have he2 : (Finset.univ.filter fun i : Fin n => h i + ℓ₂ i = v) = ∅ :=
      Finset.filter_eq_empty_iff.2 fun i _ => by have := hm2_le i; omega
    rw [he1, he2]
  · by_cases hv_eq : v = m₀
    · subst hv_eq
      have hpart (ℓ : Fin n → ℕ) (hle : ∀ i, m₀ ≤ h i + ℓ i)
          (hl : ∀ i, 0 < ℓ i → h i + ℓ i ≤ m₀ + 1) :
          (Finset.univ.filter fun i : Fin n => h i + ℓ i = m₀).card +
            (Finset.univ.filter fun i : Fin n => h i ≤ m₀ ∧ h i + ℓ i = m₀ + 1).card =
            (Finset.univ.filter fun i : Fin n => h i ≤ m₀).card := by
        rw [← Finset.card_union_of_disjoint]
        · congr 1
          ext i
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro (heq | ⟨hi, _⟩)
            · omega
            · exact hi
          · intro hi
            rcases hband ℓ hle hl hi with heq | heq
            · exact Or.inl heq
            · exact Or.inr ⟨hi, heq⟩
        · exact Finset.disjoint_left.2 fun i h1i h2i => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1i h2i; omega
      have p1 := hpart ℓ₁ hm1_le h1'
      have p2 := hpart ℓ₂ hm2_le h2'
      omega
    · by_cases hv_s : v = m₀ + 1
      · subst hv_s
        have hpart (ℓ : Fin n → ℕ) (hl : ∀ i, 0 < ℓ i → h i + ℓ i ≤ m₀ + 1) :
            (Finset.univ.filter fun i : Fin n => h i + ℓ i = m₀ + 1).card =
              (Finset.univ.filter fun i : Fin n => h i ≤ m₀ ∧ h i + ℓ i = m₀ + 1).card +
                (Finset.univ.filter fun i : Fin n => h i = m₀ + 1).card := by
          rw [← Finset.card_union_of_disjoint]
          · congr 1
            ext i
            simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · intro heq
              by_cases hi : h i ≤ m₀
              · exact Or.inl ⟨hi, heq⟩
              · right
                have hz := hzero ℓ hl (i := i) (not_le.1 hi)
                omega
            · rintro (⟨_, heq⟩ | heq)
              · exact heq
              · have hz := hzero ℓ hl (i := i) (by omega)
                omega
          · exact Finset.disjoint_left.2 fun i h1i h2i => by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1i h2i; omega
        rw [hpart ℓ₁ h1', hpart ℓ₂ h2', htop_eq]
      · have hEqSet (ℓ : Fin n → ℕ) (hl : ∀ i, 0 < ℓ i → h i + ℓ i ≤ m₀ + 1) :
            (Finset.univ.filter fun i : Fin n => h i + ℓ i = v) =
              Finset.univ.filter fun i : Fin n => h i = v := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro heq
            by_cases hpos : 0 < ℓ i
            · have := hl i hpos; omega
            · omega
          · intro heq
            have hz := hzero ℓ hl (i := i) (by omega)
            omega
        rw [hEqSet ℓ₁ h1', hEqSet ℓ₂ h2']

end WaterFilling

end Papers.arxiv_2106_14816
