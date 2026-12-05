module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Coopman, Martin Rubey, "An
   equidistribution involving invisible inversions", arXiv:2111.02973 (v1),
   https://arxiv.org/abs/2111.02973. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_02973.Runs
public import Papers.arxiv_2111_02973.Statistics

/-!
# Descent Views (`31*2`), Multiplicity Formulas, and `13-2(runsort(reverse(π)))`

This module formalizes descent views (`31*2`) of `π : Equiv.Perm (Fin n)` and their multiplicity
`dv_π(v)` (`dvCount`):
1. Descent views, `dvCount`, run- and `descRunSet`-filtering formulas, and `runBottomSet` case.
2. Upper bound and strict rank bound on `dvCount` for `v ∉ π.runBottomSet`.
3. Equivalence of `descentViewBottoms` / `descentViewCount` with
   `(π * Fin.revPerm).runsort.vincular132Bottoms` / `vincular132Count`.
4. Left-to-right maxima (`idxOf = 0` in `remainingDescRuns`) and left-neighbor run bottoms.
5. Non-vacuity witnesses and the `Fin 9` running example `[4, 1, 8, 5, 7, 6, 2, 0, 3]`.

All results are proved under standard Lean axioms.

## Main declarations

- `IsDescentView`, `descentViews`, `descentViewCount`,
  `descentViewBottoms`, `dvCount`, `dvCount_eq_countP_descRuns`,
  `dvCount_eq_card_filter_descRunSet`, `dvCount_eq_of_descRunSet_eq`,
  `descentViewBottoms_eq_of_descRunSet_eq`,
  `dvCount_eq_card_filter_runBottomSet_of_mem`.
- `dvCount_le_card_filter_gt_notMem_runBottomSet`,
  `card_filter_lt_runTopSet_add_runs_eq_card_filter_lt_runBottomSet`,
  `dvCount_lt_card_runs_straddling_of_notMem`,
  `dvCount_add_card_filter_lt_runTopSet_lt`.
- `descentViewBottoms_eq_vincular132Bottoms_runsort_reverse`,
  `descentViewCount_eq_vincular132Count_runsort_reverse`.
- `mem_leftToRightMaxValues_iff_idxOf_remainingDescRuns_zero`,
  `prev_idx_lt_length_remainingDescRuns`,
  `descRunOf_ne_prev_remainingDescRuns`, `getLast_prev_remainingDescRuns_lt`,
  `getLast_prev_remainingDescRuns_mem_runBottomSet`,
  `lt_runTopOf_getLast_prev_remainingDescRuns`,
  `getLast_prev_remainingDescRuns_ne_runBottomOf`.

## Source correspondence

`invisible-inversions.tex` (`arXiv:2111.02973v1`):
- Section 1: `IsDescentView`, `descentViews`, `descentViewCount`, `descentViewBottoms`,
  `descentViewBottoms_eq_vincular132Bottoms_runsort_reverse`,
  `descentViewCount_eq_vincular132Count_runsort_reverse`.
- Section 3 (``, ``, ``): `dvCount`,
  `dvCount_eq_countP_descRuns`, `dvCount_eq_card_filter_descRunSet`, `dvCount_eq_of_descRunSet_eq`,
  `descentViewBottoms_eq_of_descRunSet_eq`, `dvCount_eq_card_filter_runBottomSet_of_mem`,
  `dvCount_le_card_filter_gt_notMem_runBottomSet`,
  `card_filter_lt_runTopSet_add_runs_eq_card_filter_lt_runBottomSet`,
  `dvCount_lt_card_runs_straddling_of_notMem`, `dvCount_add_card_filter_lt_runTopSet_lt`.
- Section 4: `mem_leftToRightMaxValues_iff_idxOf_remainingDescRuns_zero`,
  `prev_idx_lt_length_remainingDescRuns`, `descRunOf_ne_prev_remainingDescRuns`,
  `getLast_prev_remainingDescRuns_lt`, `getLast_prev_remainingDescRuns_mem_runBottomSet`,
  `lt_runTopOf_getLast_prev_remainingDescRuns`,
  `getLast_prev_remainingDescRuns_ne_runBottomOf`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2111_02973

open Equiv Equiv.Perm

section Helpers

private lemma count_map_snd_filter {n : ℕ} (π : Perm (Fin n)) (P : Fin n × Fin n → Prop)
    [DecidablePred P] (v : Fin n) :
    ((Finset.univ.filter P).val.map (fun p ↦ π p.2)).count v =
      (Finset.univ.filter fun i : Fin n ↦ P (i, π.symm v)).card := by
  rw [Multiset.count_map, ← Finset.filter_val, Finset.card_val]; symm
  refine Finset.card_bij (fun i _ ↦ (i, π.symm v)) ?_ (fun _ _ _ _ h ↦ (Prod.mk.inj h).1) ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact ⟨hi, by simp⟩
  · rintro ⟨i, j⟩ hij; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hij
    have hj : j = π.symm v := (π.eq_symm_apply).mpr hij.2.symm
    subst hj; exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij.1⟩, rfl⟩

private lemma isChain_gt_bounds {α : Type*} [LinearOrder α] {r : List α}
    (hc : r.IsChain (· > ·)) (hr : r ≠ []) {x : α} (hx : x ∈ r) :
    r.getLast hr ≤ x ∧ x ≤ r.head hr := by
  induction r generalizing x with
  | nil => exact absurd rfl hr
  | cons a l ih => cases l with
    | nil => simp only [List.mem_singleton] at hx; subst hx; simp
    | cons b xs =>
      rw [List.isChain_cons_cons] at hc; rw [List.getLast_cons_cons, List.head_cons]
      have ih_b := ih hc.2 (List.cons_ne_nil _ _) List.mem_cons_self
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact ⟨ih_b.1.trans hc.1.le, le_rfl⟩
      · have hx_b := ih hc.2 (List.cons_ne_nil _ _) hx'; exact ⟨hx_b.1, hx_b.2.trans hc.1.le⟩

private lemma isChain_lt_bounds {α : Type*} [LinearOrder α] {s : List α}
    (hc : s.IsChain (· < ·)) (hs : s ≠ []) {x : α} (hx : x ∈ s) :
    s.head hs ≤ x ∧ x ≤ s.getLast hs := by
  simpa [List.getLast_reverse, List.head_reverse] using
    isChain_gt_bounds (List.isChain_reverse.mpr hc) (List.reverse_ne_nil_iff.mpr hs)
      (List.mem_reverse.mpr hx)

private lemma min'_toFinset_eq_getLast {α : Type*} [LinearOrder α] [DecidableEq α] {r : List α}
    (hc : r.IsChain (· > ·)) (hr : r ≠ []) (hfs : r.toFinset.Nonempty) :
    r.toFinset.min' hfs = r.getLast hr :=
  (Finset.min'_eq_iff _ _ _).mpr ⟨List.mem_toFinset.mpr (List.getLast_mem hr),
    fun _ hb ↦ (isChain_gt_bounds hc hr (List.mem_toFinset.mp hb)).1⟩

private lemma max'_toFinset_eq_head {α : Type*} [LinearOrder α] [DecidableEq α] {r : List α}
    (hc : r.IsChain (· > ·)) (hr : r ≠ []) (hfs : r.toFinset.Nonempty) :
    r.toFinset.max' hfs = r.head hr :=
  (Finset.max'_eq_iff _ _ _).mpr ⟨List.mem_toFinset.mpr (List.head_mem hr),
    fun _ hb ↦ (isChain_gt_bounds hc hr (List.mem_toFinset.mp hb)).2⟩

private lemma isChain_lt_infix_dichotomy {α : Type*} [LinearOrder α] {s : List α}
    (hc : s.IsChain (· < ·)) {a b : α} (hinf : [a, b] <:+: s) {x : α} (hx : x ∈ s) :
    x ≤ a ∨ b ≤ x := by
  rcases hinf with ⟨p, q, hpq⟩
  have hs_eq : (p ++ [a]) ++ (b :: q) = s := by simpa [List.append_assoc] using hpq
  rw [← hs_eq, List.mem_append] at hx
  rcases hx with hxa | hxb
  · left; simpa using (isChain_lt_bounds (hc.prefix ⟨b :: q, hs_eq⟩)
      (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)) hxa).2
  · exact Or.inr (isChain_lt_bounds (hc.suffix ⟨p ++ [a], hs_eq⟩) (List.cons_ne_nil _ _) hxb).1

private lemma exists_adj_lt_gt_of_isChain_lt {α : Type*} [LinearOrder α] {s : List α}
    (hc : s.IsChain (· < ·)) (hs : s ≠ []) {v : α}
    (hmin : s.head hs < v) (hmax : v < s.getLast hs) (hv : v ∉ s) :
    ∃ (k : ℕ) (hk : k + 1 < s.length), s[k] < v ∧ v < s[k + 1] := by
  induction s with
  | nil => exact absurd rfl hs
  | cons a l ih => cases l with
    | nil => simp only [List.head_cons, List.getLast_singleton] at hmin hmax
             exact absurd (hmin.trans hmax) (lt_irrefl _)
    | cons b xs =>
      rw [List.isChain_cons_cons] at hc
      rcases lt_or_gt_of_ne (fun h ↦ hv (by simp [h]) : v ≠ b) with hvb | hbv
      · exact ⟨0, by simp, by simpa using hmin, by simpa using hvb⟩
      · obtain ⟨k, hk, h1, h2⟩ := ih hc.2 (List.cons_ne_nil _ _) hbv
          (by simpa [List.getLast_cons_cons] using hmax) (fun h ↦ hv (List.mem_cons_of_mem _ h))
        exact ⟨k + 1, Nat.succ_lt_succ hk, h1, h2⟩

private lemma flatten_eq_infix_pair_cases {α : Type*} {L : List (List α)}
    (hne : ∀ r ∈ L, r ≠ []) {l₁ l₂ : List α} {a b : α}
    (hflat : L.flatten = l₁ ++ a :: b :: l₂) :
    (∃ r ∈ L, [a, b] <:+: r) ∨
      ∃ r₁ r₂ : List α, [r₁, r₂] <:+: L ∧ ∃ h₁ h₂, r₁.getLast h₁ = a ∧ r₂.head h₂ = b := by
  induction L generalizing l₁ with
  | nil => simp at hflat
  | cons r rs ih =>
    have hrne := hne r List.mem_cons_self
    have hrs_ne : ∀ s ∈ rs, s ≠ [] := fun s hs ↦ hne s (List.mem_cons_of_mem _ hs)
    have lift : ∀ {l' : List α}, rs.flatten = l' ++ a :: b :: l₂ →
        (∃ r' ∈ r :: rs, [a, b] <:+: r') ∨ ∃ r₁ r₂ : List α,
          [r₁, r₂] <:+: r :: rs ∧ ∃ h₁ h₂, r₁.getLast h₁ = a ∧ r₂.head h₂ = b := fun h ↦
      (ih hrs_ne h).elim (fun ⟨r', hr', hi⟩ ↦ Or.inl ⟨r', List.mem_cons_of_mem _ hr', hi⟩)
        fun ⟨r₁, r₂, ⟨p, q, hpq⟩, h₁, h₂, ha, hb⟩ ↦
          Or.inr ⟨r₁, r₂, ⟨r :: p, q, by simp [hpq]⟩, h₁, h₂, ha, hb⟩
    rw [List.flatten_cons, List.append_eq_append_iff] at hflat
    rcases hflat with ⟨_, _, htail⟩ | ⟨s, hr, htail⟩
    · exact lift htail
    · rcases s with _ | ⟨_, _ | ⟨_, s''⟩⟩
      · simp only [List.nil_append] at htail; exact lift (l' := []) htail.symm
      · simp only [List.singleton_append, List.cons.injEq] at htail
        rcases htail with ⟨rfl, hflat_rs⟩; rcases rs with _ | ⟨r₂, rs'⟩
        · simp at hflat_rs
        · have hr₂ := hrs_ne r₂ List.mem_cons_self
          rcases r₂ with _ | ⟨b', r₂'⟩
          · exact absurd rfl hr₂
          · rw [List.flatten_cons, List.cons_append] at hflat_rs
            have hb' := (List.cons.inj hflat_rs).1; subst hb'
            exact Or.inr ⟨r, b :: r₂', ⟨[], rs', by simp⟩, hrne, hr₂, by simp [hr], rfl⟩
      · simp only [List.cons_append, List.cons.injEq] at htail
        rcases htail with ⟨rfl, rfl, _⟩
        exact Or.inl ⟨r, List.mem_cons_self, ⟨l₁, s'', by simp [hr]⟩⟩

private lemma list_eq_take_cons_cons_drop {α : Type*} {l : List α} {k : ℕ}
    (hk : k + 1 < l.length) : l = l.take k ++ l[k] :: l[k + 1] :: l.drop (k + 2) := by
  conv_lhs => rw [← List.take_append_drop k l]
  rw [List.drop_eq_getElem_cons (Nat.lt_of_succ_lt hk), List.drop_eq_getElem_cons hk]

private lemma idxOf_lt_idxOf_flatten_of_idxOf_lt {α : Type*} [BEq α] [LawfulBEq α]
    {L : List (List α)} (hnd : L.flatten.Nodup) {r₁ r₂ : List α}
    (hr₁ : r₁ ∈ L) (hr₂ : r₂ ∈ L) (hlt : L.idxOf r₁ < L.idxOf r₂)
    {x y : α} (hx : x ∈ r₁) (hy : y ∈ r₂) : L.flatten.idxOf x < L.flatten.idxOf y := by
  induction L with
  | nil => simp at hr₁
  | cons r rs ih =>
    rw [List.flatten_cons] at hnd ⊢
    have hnot : ∀ {u : List α} {z : α}, u ∈ rs → z ∈ u → z ∉ r := fun hu hz hzr ↦
      (List.nodup_append.mp hnd).2.2 _ hzr _ (List.mem_flatten.mpr ⟨_, hu, hz⟩) rfl
    by_cases h1 : r = r₁
    · subst h1; rw [List.idxOf_cons_self] at hlt
      have hne2 : r ≠ r₂ := fun heq ↦ by subst heq; simp at hlt
      rw [List.idxOf_append, ite_eq_left hx, List.idxOf_append,
        ite_eq_right (hnot ((List.mem_cons.mp hr₂).resolve_left hne2.symm) hy)]
      exact lt_of_lt_of_le (List.idxOf_lt_length_iff.mpr hx) (Nat.le_add_left _ _)
    · have hr₁' := (List.mem_cons.mp hr₁).resolve_left (Ne.symm h1)
      have hne2 : r ≠ r₂ := fun heq ↦ by
        subst heq; rw [List.idxOf_cons_self, List.idxOf_cons_ne rs h1] at hlt; omega
      have hr₂' := (List.mem_cons.mp hr₂).resolve_left (Ne.symm hne2)
      rw [List.idxOf_cons_ne rs h1, List.idxOf_cons_ne rs hne2] at hlt
      rw [List.idxOf_append, ite_eq_right (hnot hr₁' hx),
        List.idxOf_append, ite_eq_right (hnot hr₂' hy)]
      exact Nat.add_lt_add_right
        (ih (List.nodup_append.mp hnd).2.1 hr₁' hr₂' (Nat.lt_of_succ_lt_succ hlt)) r.length

private lemma idxOf_lt_of_idxOf_flatten_lt {α : Type*} [BEq α] [LawfulBEq α]
    {L : List (List α)} (hnd : L.flatten.Nodup) {r₁ r₂ : List α}
    (hr₁ : r₁ ∈ L) (hr₂ : r₂ ∈ L) (hne : r₁ ≠ r₂)
    {x y : α} (hx : x ∈ r₁) (hy : y ∈ r₂) (hlt : L.flatten.idxOf x < L.flatten.idxOf y) :
    L.idxOf r₁ < L.idxOf r₂ := by
  rcases lt_trichotomy (L.idxOf r₁) (L.idxOf r₂) with hlt' | heq | hgt
  · exact hlt'
  · have hc : L[L.idxOf r₁]'(List.idxOf_lt_length_iff.mpr hr₁) =
        L[L.idxOf r₂]'(List.idxOf_lt_length_iff.mpr hr₂) := by simp_rw [heq]
    exact absurd ((List.getElem_idxOf _).symm.trans (hc.trans (List.getElem_idxOf _))) hne
  · exact absurd (idxOf_lt_idxOf_flatten_of_idxOf_lt hnd hr₂ hr₁ hgt hy hx) (lt_asymm hlt)

private lemma sublist_idxOf_lt_iff {α : Type*} [BEq α] [LawfulBEq α] {l₁ l₂ : List α}
    (hsub : List.Sublist l₁ l₂) (hnd : l₂.Nodup) {a b : α} (ha : a ∈ l₁) (hb : b ∈ l₁) :
    l₁.idxOf a < l₁.idxOf b ↔ l₂.idxOf a < l₂.idxOf b := by
  induction hsub with
  | slnil => simp at ha
  | cons x hsub' ih =>
    rw [List.nodup_cons] at hnd
    simp_rw [List.idxOf_cons_ne _ (fun h ↦ hnd.1 (h ▸ hsub'.subset ha) : x ≠ a),
      List.idxOf_cons_ne _ (fun h ↦ hnd.1 (h ▸ hsub'.subset hb) : x ≠ b), Nat.succ_lt_succ_iff]
    exact ih hnd.2 ha hb
  | cons_cons x hsub' ih =>
    rw [List.nodup_cons] at hnd
    by_cases hxa : x = a <;> by_cases hxb : x = b
    · subst hxa hxb; simp [List.idxOf_cons_self]
    · subst hxa; simp [List.idxOf_cons_self, List.idxOf_cons_ne _ hxb]
    · subst hxb; simp [List.idxOf_cons_self, List.idxOf_cons_ne _ hxa]
    · simp_rw [List.idxOf_cons_ne _ hxa, List.idxOf_cons_ne _ hxb, Nat.succ_lt_succ_iff]
      exact ih hnd.2 ((List.mem_cons.mp ha).resolve_left (Ne.symm hxa))
        ((List.mem_cons.mp hb).resolve_left (Ne.symm hxb))

private lemma idxOf_toWord_apply {n : ℕ} (π : Perm (Fin n)) (i : Fin n) :
    π.toWord.idxOf (π i) = i.val := by
  have hlen : i.val < π.toWord.length := by rw [length_toWord]; exact i.isLt
  conv_lhs => rw [← (getElem_toWord π i.val hlen)]
  exact π.nodup_toWord.idxOf_getElem i.val hlen

private lemma idxOf_toWord_val {n : ℕ} (π : Perm (Fin n)) (v : Fin n) :
    π.toWord.idxOf v = (π.symm v).val := by
  simpa only [apply_symm_apply] using idxOf_toWord_apply π (π.symm v)

end Helpers

/-! ### 1. Descent views `31*2` and multiplicity `dv_π(v)` -/

section DescentViews

variable {n : ℕ}

/-- A pair `p = (i, j) : Fin n × Fin n` is a descent view (`31*2` occurrence) of `π` if
`i + 1 < n`, `π(i + 1) < π j < π i`, and the run bottom of `π i` is strictly smaller than the
run bottom of `π j`. -/
def IsDescentView (π : Perm (Fin n)) (p : Fin n × Fin n) : Prop :=
  ∃ h : p.1.val + 1 < n,
    π ⟨p.1.val + 1, h⟩ < π p.2 ∧ π p.2 < π p.1 ∧ (runBottomOf π) (π p.1) < (runBottomOf π) (π p.2)

/-- Decidability of `IsDescentView` on `Fin n × Fin n`. -/
instance instDecidableIsDescentView (π : Perm (Fin n)) (p : Fin n × Fin n) :
    Decidable (IsDescentView π p) :=
  inferInstanceAs (Decidable (∃ h : p.1.val + 1 < n,
    π ⟨p.1.val + 1, h⟩ < π p.2 ∧ π p.2 < π p.1 ∧ (runBottomOf π) (π p.1) < (runBottomOf π) (π p.2)))

@[simp, grind =] theorem isDescentView_iff (π : Perm (Fin n)) (p : Fin n × Fin n) :
    (IsDescentView π) p ↔ ∃ h : p.1.val + 1 < n,
      π ⟨p.1.val + 1, h⟩ < π p.2 ∧ π p.2 < π p.1 ∧
        (runBottomOf π) (π p.1) < (runBottomOf π) (π p.2) := Iff.rfl

/-- The finset $\mathrm{31\mstar 2}(\pi)$ of descent-view pairs of `π : Perm (Fin n)`. -/
def descentViews (π : Perm (Fin n)) : Finset (Fin n × Fin n) := Finset.univ.filter (IsDescentView π)

/-- Filtering representation of `descentViews`. -/
theorem descentViews_def (π : Perm (Fin n)) :
    (descentViews π) = Finset.univ.filter (IsDescentView π) := rfl

@[simp, grind =] theorem mem_descentViews_iff (π : Perm (Fin n)) (p : Fin n × Fin n) :
    p ∈ (descentViews π) ↔ ∃ h : p.1.val + 1 < n,
      π ⟨p.1.val + 1, h⟩ < π p.2 ∧ π p.2 < π p.1 ∧
        (runBottomOf π) (π p.1) < (runBottomOf π) (π p.2) := by simp [descentViews_def]

@[simp, grind =] theorem descentViews_zero (π : Perm (Fin 0)) : (descentViews π) = ∅ :=
  Finset.eq_empty_of_isEmpty _

@[simp, grind =] theorem descentViews_one (π : Perm (Fin 1)) : (descentViews π) = ∅ := by
  ext p; simp only [mem_descentViews_iff, Finset.notMem_empty, iff_false, not_exists]; omega

variable (n) in
@[simp, grind =] theorem descentViews_perm_one : (descentViews (1 : Perm (Fin n))) = ∅ := by
  ext p
  simp only [mem_descentViews_iff, Perm.one_apply, Finset.notMem_empty, iff_false, not_exists]
  intro _ ⟨h1, h2, _⟩; have h1' : p.1.val + 1 < p.2.val := by simpa [Fin.lt_def] using h1
  have h2' := Fin.lt_def.mp h2; omega

/-- The number of descent views $|\mathrm{31\mstar 2}(\pi)|$ of `π : Perm (Fin n)`. -/
def descentViewCount (π : Perm (Fin n)) : ℕ := (descentViews π).card
/-- Definitional equality `(descentViewCount π) = (descentViews π).card`. -/
theorem descentViewCount_def (π : Perm (Fin n)) :
    descentViewCount π = (descentViews π).card := rfl
@[simp, grind =] theorem descentViewCount_zero (π : Perm (Fin 0)) : (descentViewCount π) = 0 := by
  simp [descentViewCount_def]
@[simp, grind =] theorem descentViewCount_one (π : Perm (Fin 1)) : (descentViewCount π) = 0 := by
  simp [descentViewCount_def]
variable (n) in
@[simp, grind =] theorem descentViewCount_perm_one : (descentViewCount (1 : Perm (Fin n))) = 0 := by
  simp [descentViewCount_def]

/-- The multiset $\{\{\pi(j) \mid (i, j) \in \mathrm{31\mstar 2}(\pi)\}\}$ of descent-view
bottom values of `π`. -/
def descentViewBottoms (π : Perm (Fin n)) : Multiset (Fin n) :=
  (descentViews π).val.map (fun p ↦ π p.2)
/-- Definitional expansion of `descentViewBottoms`. -/
theorem descentViewBottoms_def (π : Perm (Fin n)) :
    (descentViewBottoms π) = (descentViews π).val.map (fun p ↦ π p.2) := rfl
/-- The total cardinality of `descentViewBottoms π` equals `descentViewCount π`. -/
@[simp, grind =] theorem card_descentViewBottoms (π : Perm (Fin n)) :
    Multiset.card (descentViewBottoms π) = (descentViewCount π) := by
  rw [descentViewBottoms_def, Multiset.card_map, Finset.card_val, descentViewCount_def]

/-- The descent-view multiplicity $d_\pi(v)$ of a value `v : Fin n` in `descentViewBottoms π`. -/
def dvCount (π : Perm (Fin n)) (v : Fin n) : ℕ := (descentViewBottoms π).count v
/-- Definitional equality `(dvCount π) v = (descentViewBottoms π).count v`. -/
theorem dvCount_def (π : Perm (Fin n)) (v : Fin n) :
    (dvCount π) v = (descentViewBottoms π).count v := rfl

/-- Position-filtering formula for `(dvCount π) v`. -/
theorem dvCount_eq_card_filter (π : Perm (Fin n)) (v : Fin n) :
    (dvCount π) v =
      (Finset.univ.filter fun i : Fin n ↦
        ∃ h : i.val + 1 < n,
          π ⟨i.val + 1, h⟩ < v ∧ v < π i ∧ (runBottomOf π) (π i) < (runBottomOf π) v).card := by
  rw [dvCount_def, descentViewBottoms_def, descentViews_def,
    count_map_snd_filter π (IsDescentView π) v]
  exact congrArg Finset.card (Finset.filter_congr fun i _ ↦ by simp [isDescentView_iff])

private def dvRunPred (π : Perm (Fin n)) (v : Fin n) (r : List (Fin n)) : Bool :=
  decide (∃ hr : r ≠ [], r.getLast hr < v ∧ v < r.head hr ∧ r.getLast hr < (runBottomOf π) v)

private lemma mem_toFinset_filter_dvRunPred {π : Perm (Fin n)} {v : Fin n} {r : List (Fin n)} :
    r ∈ ((descRuns π).filter (dvRunPred π v)).toFinset ↔ r ∈ (descRuns π) ∧
      ∃ hr : r ≠ [], r.getLast hr < v ∧ v < r.head hr ∧ r.getLast hr < (runBottomOf π) v := by
  simp [dvRunPred]

/-- Run-filtering formula for `(dvCount π) v`: the number of descending runs `r` of `π` satisfying
`r.getLast < v < r.head` and `r.getLast < (runBottomOf π) v`. -/
theorem dvCount_eq_countP_descRuns (π : Perm (Fin n)) (v : Fin n) :
    (dvCount π) v =
      ((descRuns π).filter fun r ↦
        ∃ hr : r ≠ [],
          r.getLast hr < v ∧ v < r.head hr ∧ r.getLast hr < (runBottomOf π) v).length := by
  rw [dvCount_eq_card_filter]; change _ = ((descRuns π).filter (dvRunPred π v)).length
  rw [← List.toFinset_card_of_nodup ((nodup_descRuns π).filter _)]
  refine Finset.card_bij (fun i _ ↦ (descRunOf π) (π i)) ?_ ?_ ?_
  · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    rcases hi with ⟨h, hlt1, hlt2, hbot⟩
    have hrmem := (descRunOf_mem_descRuns π) (π i); have hrne := ne_nil_of_mem_descRuns hrmem
    exact mem_toFinset_filter_dvRunPred.mpr ⟨hrmem, hrne, by
        rw [← runBottomOf_def, ← runBottomOf_succ_eq_of_lt h (hlt1.trans hlt2)]
        exact lt_of_le_of_lt (runBottomOf_le_self π _) hlt1,
      by rw [← runTopOf_def]; exact lt_of_lt_of_le hlt2 (self_le_runTopOf π _),
      by rw [← runBottomOf_def]; exact hbot⟩
  · intro i₁ hi₁ i₂ hi₂ heq; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
    rcases hi₁ with ⟨h₁, h₁a, h₁b, h₁bot⟩; rcases hi₂ with ⟨h₂, h₂a, h₂b, _⟩
    have hrmem := (descRunOf_mem_descRuns π) (π i₁); have hrne := ne_nil_of_mem_descRuns hrmem
    have hnotv : v ∉ (descRunOf π) (π i₁) := fun hv ↦ h₁bot.ne
      (by simp only [runBottomOf_def, ← eq_descRunOf_of_mem hrmem hv])
    obtain ⟨u, _, huuniq⟩ := existsUnique_descent_between_of_mem_descRuns hrmem
      (by rw [← runBottomOf_def, ← runBottomOf_succ_eq_of_lt h₁ (h₁a.trans h₁b)]
          exact lt_of_le_of_lt (runBottomOf_le_self π _) h₁a)
      (by rw [← runTopOf_def]; exact lt_of_lt_of_le h₁b (self_le_runTopOf π _)) hnotv
    exact (huuniq i₁ ⟨(mem_descRunOf_self π) (π i₁), h₁, by
        rw [← descRunOf_succ_eq_of_lt h₁ (h₁a.trans h₁b)]; exact (mem_descRunOf_self π) _,
        h₁a, h₁b⟩).trans
      (huuniq i₂ ⟨heq ▸ (mem_descRunOf_self π) (π i₂), h₂, by
        rw [heq, ← descRunOf_succ_eq_of_lt h₂ (h₂a.trans h₂b)]; exact (mem_descRunOf_self π) _,
        h₂a, h₂b⟩).symm
  · intro r hr; rcases mem_toFinset_filter_dvRunPred.mp hr with ⟨hrmem, hrne, hmin, hmax, hbot⟩
    have hnotv : v ∉ r := fun hv ↦ hbot.ne
      (by simp only [runBottomOf_def, ← eq_descRunOf_of_mem hrmem hv])
    obtain ⟨i, ⟨himem, hi_lt, _, hi_1, hi_2⟩, _⟩ :=
      existsUnique_descent_between_of_mem_descRuns hrmem hmin hmax hnotv
    have hr_eq := (eq_descRunOf_of_mem hrmem himem).symm
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi_lt, hi_1, hi_2,
      by simpa only [runBottomOf_def, hr_eq] using hbot⟩, hr_eq⟩

private lemma dvCount_eq_card_toFinset_dvRunPred (π : Perm (Fin n)) (v : Fin n) :
    (dvCount π) v = ((descRuns π).filter (dvRunPred π v)).toFinset.card := by
  rw [dvCount_eq_countP_descRuns]
  exact (List.toFinset_card_of_nodup ((nodup_descRuns π).filter _)).symm

/-- Set-of-runs formula for `(dvCount π) v` in terms of `descRunSet π`. -/
theorem dvCount_eq_card_filter_descRunSet (π : Perm (Fin n)) (v : Fin n) :
    (dvCount π) v = ((descRunSet π).filter fun r ↦
        ∃ hr : r.Nonempty, r.min' hr < v ∧ v < r.max' hr ∧ r.min' hr < (runBottomOf π) v).card := by
  rw [dvCount_eq_card_toFinset_dvRunPred]
  refine Finset.card_bij (fun r _ ↦ r.toFinset) ?_
    (fun _ h₁ _ h₂ heq ↦ eq_of_toFinset_eq_of_mem_descRuns
      (mem_toFinset_filter_dvRunPred.mp h₁).1 (mem_toFinset_filter_dvRunPred.mp h₂).1 heq) ?_
  · intro r hr; rcases mem_toFinset_filter_dvRunPred.mp hr with ⟨hrmem, hrne, hmin, hmax, hbot⟩
    have hfs : r.toFinset.Nonempty := ⟨r.head hrne, List.mem_toFinset.mpr (List.head_mem hrne)⟩
    have hc := isChain_gt_of_mem_descRuns hrmem; rw [Finset.mem_filter, mem_descRunSet_iff]
    exact ⟨⟨r, hrmem, rfl⟩, hfs, (min'_toFinset_eq_getLast hc hrne hfs).symm ▸ hmin,
      (max'_toFinset_eq_head hc hrne hfs).symm ▸ hmax,
      (min'_toFinset_eq_getLast hc hrne hfs).symm ▸ hbot⟩
  · intro s hs; rw [Finset.mem_filter, mem_descRunSet_iff] at hs
    rcases hs with ⟨⟨r, hrmem, rfl⟩, hfs, hmin, hmax, hbot⟩
    have hrne := ne_nil_of_mem_descRuns hrmem; have hc := isChain_gt_of_mem_descRuns hrmem
    rw [min'_toFinset_eq_getLast hc hrne hfs] at hmin hbot
    rw [max'_toFinset_eq_head hc hrne hfs] at hmax
    exact ⟨r, mem_toFinset_filter_dvRunPred.mpr ⟨hrmem, hrne, hmin, hmax, hbot⟩, rfl⟩

/-- Permutations with the same `descRunSet` have identical `dvCount` at every value `v`. -/
theorem dvCount_eq_of_descRunSet_eq {π₁ π₂ : Perm (Fin n)}
    (hset : (descRunSet π₁) = (descRunSet π₂)) (v : Fin n) : (dvCount π₁) v = (dvCount π₂) v := by
  have hbot : (runBottomOf π₁) v = (runBottomOf π₂) v := by
    simp only [runBottomOf_def, descRunOf_eq_of_descRunSet_eq hset v]
  rw [dvCount_eq_card_filter_descRunSet, dvCount_eq_card_filter_descRunSet, hset, hbot]

/-- Permutations with the same `descRunSet` have identical `descentViewBottoms` multisets. -/
theorem descentViewBottoms_eq_of_descRunSet_eq {π₁ π₂ : Perm (Fin n)}
    (hset : descRunSet π₁ = descRunSet π₂) : descentViewBottoms π₁ = descentViewBottoms π₂ :=
  Multiset.ext.mpr fun v ↦ by
    rw [← dvCount_def, ← dvCount_def]; exact dvCount_eq_of_descRunSet_eq hset v

/-- When `v ∈ (runBottomSet π)`, `(dvCount π) v` counts the run bottoms `w < v` whose corresponding
run top `(runTopOf π) w` exceeds `v`. -/
theorem dvCount_eq_card_filter_runBottomSet_of_mem (π : Perm (Fin n)) {v : Fin n}
    (hv : v ∈ (runBottomSet π)) :
    (dvCount π) v =
      (Finset.univ.filter fun w : Fin n ↦
        w < v ∧ w ∈ runBottomSet π ∧ v < runTopOf π w).card := by
  rw [dvCount_eq_card_toFinset_dvRunPred]
  have hbotv : (runBottomOf π) v = v := (runBottomOf_eq_self_iff π v).mpr hv
  refine Finset.card_bij
    (fun r hr ↦ r.getLast (ne_nil_of_mem_descRuns (mem_toFinset_filter_dvRunPred.mp hr).1))
    ?_ (fun _ h₁ _ h₂ heq ↦ eq_of_mem_descRuns π (mem_toFinset_filter_dvRunPred.mp h₁).1
      (mem_toFinset_filter_dvRunPred.mp h₂).1 (List.getLast_mem _)
      (by rw [heq]; exact List.getLast_mem _)) ?_
  · intro r hr; rcases mem_toFinset_filter_dvRunPred.mp hr with ⟨hrmem, hrne, hmin, hmax, _⟩
    have htop_eq : (runTopOf π) (r.getLast hrne) = r.head hrne := by
      simp only [runTopOf_def, ← eq_descRunOf_of_mem hrmem (List.getLast_mem hrne)]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmin,
      (mem_runBottomSet_iff_exists π _).mpr ⟨r, hrmem, rfl⟩, by rw [htop_eq]; exact hmax⟩
  · intro w hw; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
    rcases hw with ⟨hwlt, hwbot, hvtop⟩
    have hrmem := (descRunOf_mem_descRuns π) w; have hrne := ne_nil_of_mem_descRuns hrmem
    have hlast : (descRunOf π w).getLast hrne = w := by
      rw [← runBottomOf_def]; exact (runBottomOf_eq_self_iff π w).mpr hwbot
    refine ⟨(descRunOf π) w, mem_toFinset_filter_dvRunPred.mpr
      ⟨hrmem, hrne, by rw [hlast]; exact hwlt, by rw [← runTopOf_def]; exact hvtop,
        by rw [hlast, hbotv]; exact hwlt⟩, hlast⟩

end DescentViews

/-! ### 2. Upper bound and strict rank bound for `dvCount` -/

section Bounds

variable {n : ℕ}

/-- Upper bound for `dvCount`: every descending run contributing to `(dvCount π) v` has a unique
run top strictly larger than `v` which is not a run bottom. -/
theorem dvCount_le_card_filter_gt_notMem_runBottomSet (π : Perm (Fin n)) (v : Fin n) :
    (dvCount π) v ≤ (Finset.univ.filter fun w : Fin n ↦ v < w ∧ w ∉ (runBottomSet π)).card := by
  rw [dvCount_eq_card_toFinset_dvRunPred]
  refine Finset.card_le_card_of_injOn (fun r ↦ r.head?.getD v) ?_ ?_
  · intro r hr; rw [Finset.mem_coe] at hr
    rcases mem_toFinset_filter_dvRunPred.mp hr with ⟨hrmem, hrne, hmin, hmax, _⟩
    rw [Finset.mem_coe, Finset.mem_filter]; dsimp only
    rw [List.head?_eq_some_head hrne, Option.getD_some]
    refine ⟨Finset.mem_univ _, hmax, fun hbot ↦ ?_⟩
    have hreq : r = [r.head hrne] := (eq_descRunOf_of_mem hrmem (List.head_mem hrne)).trans
      ((descRunOf_eq_singleton_iff π _).mpr
        (Finset.mem_inter.mpr ⟨(mem_runTopSet_iff_exists π _).mpr ⟨r, hrmem, rfl⟩, hbot⟩))
    have hm : r.getLast hrne ∈ [r.head hrne] := hreq ▸ List.getLast_mem hrne
    rw [List.mem_singleton] at hm; exact (hmin.trans (hm ▸ hmax)).false
  · intro r₁ hr₁ r₂ hr₂ heq; rw [Finset.mem_coe] at hr₁ hr₂
    have hm₁ := (mem_toFinset_filter_dvRunPred.mp hr₁).1
    have hm₂ := (mem_toFinset_filter_dvRunPred.mp hr₂).1
    have h₁ := ne_nil_of_mem_descRuns hm₁; have h₂ := ne_nil_of_mem_descRuns hm₂
    dsimp only at heq; rw [List.head?_eq_some_head h₁, List.head?_eq_some_head h₂,
      Option.getD_some, Option.getD_some] at heq
    exact eq_of_mem_descRuns π hm₁ hm₂ (List.head_mem h₁) (heq ▸ List.head_mem h₂)

private lemma card_filter_lt_runSet_eq {π : Perm (Fin n)} {v : Fin n}
    {S : Finset (Fin n)} {p : List (Fin n) → Bool}
    (hfwd : ∀ w ∈ S, w < v → (descRunOf π) w ∈ ((descRuns π).filter p).toFinset)
    (hback : ∀ r ∈ ((descRuns π).filter p).toFinset, ∃ w ∈ S, w < v ∧ r = (descRunOf π) w)
    (hinj : ∀ w₁ ∈ S, ∀ w₂ ∈ S, (descRunOf π) w₁ = (descRunOf π) w₂ → w₁ = w₂) :
    (Finset.univ.filter fun w : Fin n ↦ w < v ∧ w ∈ S).card =
      ((descRuns π).filter p).toFinset.card :=
  Finset.card_bij (fun w _ ↦ (descRunOf π) w)
    (fun w hw ↦ let h := (Finset.mem_filter.mp hw).2; hfwd w h.2 h.1)
    (fun w₁ hw₁ w₂ hw₂ heq ↦
      hinj w₁ (Finset.mem_filter.mp hw₁).2.2 w₂ (Finset.mem_filter.mp hw₂).2.2 heq)
    (fun r hr ↦ let ⟨w, hwS, hwv, heq⟩ := hback r hr
      ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwv, hwS⟩, heq.symm⟩)

/-- Exact run-counting balance identity: the number of run tops below `v` plus the number of
descending runs straddling `v` (`min(r) < v ≤ max(r)`) equals the number of run bottoms below
`v`. -/
theorem card_filter_lt_runTopSet_add_runs_eq_card_filter_lt_runBottomSet
    (π : Perm (Fin n)) (v : Fin n) :
    (Finset.univ.filter fun w : Fin n ↦ w < v ∧ w ∈ (runTopSet π)).card +
      ((descRuns π).filter fun r ↦ ∃ hr : r ≠ [], r.getLast hr < v ∧ v ≤ r.head hr).length =
      (Finset.univ.filter fun w : Fin n ↦ w < v ∧ w ∈ (runBottomSet π)).card := by
  let pStr : List (Fin n) → Bool := fun r ↦ decide (∃ hr : r ≠ [], r.getLast hr < v ∧ v ≤ r.head hr)
  let pTop : List (Fin n) → Bool := fun r ↦ decide (∃ hr : r ≠ [], r.head hr < v)
  let pBot : List (Fin n) → Bool := fun r ↦ decide (∃ hr : r ≠ [], r.getLast hr < v)
  let RStr := ((descRuns π).filter pStr).toFinset
  let RTop := ((descRuns π).filter pTop).toFinset; let RBot := ((descRuns π).filter pBot).toFinset
  have hStr_len := (List.toFinset_card_of_nodup ((nodup_descRuns π).filter pStr)).symm
  have hTop_card :
      (Finset.univ.filter fun w : Fin n ↦ w < v ∧ w ∈ runTopSet π).card = RTop.card :=
    card_filter_lt_runSet_eq
      (fun w hw hwv ↦ List.mem_toFinset.mpr (List.mem_filter.mpr ⟨(descRunOf_mem_descRuns π) w,
        decide_eq_true ⟨ne_nil_of_mem_descRuns (descRunOf_mem_descRuns π w),
          by rw [← runTopOf_def, (runTopOf_eq_self_iff π w).mpr hw]; exact hwv⟩⟩))
      (fun r hr ↦ by
        rcases List.mem_filter.mp (List.mem_toFinset.mp hr) with ⟨hm, hp⟩
        rw [decide_eq_true_eq] at hp; rcases hp with ⟨hrne, hh⟩
        exact ⟨r.head hrne, (mem_runTopSet_iff_exists π _).mpr ⟨r, hm, rfl⟩,
          hh, eq_descRunOf_of_mem hm (List.head_mem hrne)⟩)
      (fun w₁ hw₁ w₂ hw₂ heq ↦ by
        rw [← (runTopOf_eq_self_iff π w₁).mpr hw₁, ← (runTopOf_eq_self_iff π w₂).mpr hw₂]
        simp only [runTopOf_def, heq])
  have hBot_card :
      (Finset.univ.filter fun w : Fin n ↦ w < v ∧ w ∈ (runBottomSet π)).card = RBot.card :=
    card_filter_lt_runSet_eq
      (fun w hw hwv ↦ List.mem_toFinset.mpr (List.mem_filter.mpr ⟨(descRunOf_mem_descRuns π) w,
        decide_eq_true ⟨ne_nil_of_mem_descRuns (descRunOf_mem_descRuns π w),
          by rw [← runBottomOf_def, (runBottomOf_eq_self_iff π w).mpr hw]; exact hwv⟩⟩))
      (fun r hr ↦ by
        rcases List.mem_filter.mp (List.mem_toFinset.mp hr) with ⟨hm, hp⟩
        rw [decide_eq_true_eq] at hp; rcases hp with ⟨hrne, hl⟩
        exact ⟨r.getLast hrne, (mem_runBottomSet_iff_exists π _).mpr ⟨r, hm, rfl⟩,
          hl, eq_descRunOf_of_mem hm (List.getLast_mem hrne)⟩)
      (fun w₁ hw₁ w₂ hw₂ heq ↦ by
        rw [← (runBottomOf_eq_self_iff π w₁).mpr hw₁, ← (runBottomOf_eq_self_iff π w₂).mpr hw₂]
        simp only [runBottomOf_def, heq])
  have hunion : RTop ∪ RStr = RBot := by
    ext r; simp only [Finset.mem_union, List.mem_toFinset, List.mem_filter, decide_eq_true_eq,
      RTop, RStr, RBot, pTop, pStr, pBot]
    refine ⟨fun h ↦ h.elim (fun ⟨hm, hrne, hh⟩ ↦ ⟨hm, hrne, lt_of_le_of_lt
      (isChain_gt_bounds (isChain_gt_of_mem_descRuns hm) hrne (List.head_mem hrne)).1 hh⟩)
      (fun ⟨hm, hrne, hl, _⟩ ↦ ⟨hm, hrne, hl⟩), fun ⟨hm, hrne, hl⟩ ↦ ?_⟩
    by_cases hlt : r.head hrne < v; · exact Or.inl ⟨hm, hrne, hlt⟩
    · exact Or.inr ⟨hm, hrne, hl, not_lt.mp hlt⟩
  have hdisj : _root_.Disjoint RTop RStr := Finset.disjoint_left.mpr fun r hr1 hr2 ↦ by
    simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq,
      RTop, RStr, pTop, pStr] at hr1 hr2
    exact absurd hr1.2.choose_spec (not_lt_of_ge hr2.2.choose_spec.2)
  rw [hTop_card, hStr_len, hBot_card, ← hunion, Finset.card_union_of_disjoint hdisj]

/-- When `v ∉ (runBottomSet π)`, `(dvCount π) v` is strictly smaller than the number of descending
runs straddling `v` (`min(r) < v ≤ max(r)`). -/
theorem dvCount_lt_card_runs_straddling_of_notMem (π : Perm (Fin n)) {v : Fin n}
    (hv : v ∉ (runBottomSet π)) :
    (dvCount π) v <
      ((descRuns π).filter fun r ↦ ∃ hr : r ≠ [], r.getLast hr < v ∧ v ≤ r.head hr).length := by
  rw [dvCount_eq_card_toFinset_dvRunPred]
  let pStr : List (Fin n) → Bool := fun r ↦ decide (∃ hr : r ≠ [], r.getLast hr < v ∧ v ≤ r.head hr)
  rw [← List.toFinset_card_of_nodup ((nodup_descRuns π).filter pStr)]
  refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset ?_).mpr ?_)
  · intro r hr; rcases mem_toFinset_filter_dvRunPred.mp hr with ⟨hm, hrne, hmin, hmax, _⟩
    exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hm, decide_eq_true ⟨hrne, hmin, hmax.le⟩⟩)
  · let r0 := (descRunOf π) v
    have hr0_mem := (descRunOf_mem_descRuns π) v; have hr0_ne := ne_nil_of_mem_descRuns hr0_mem
    have hbot_lt : r0.getLast hr0_ne < v := by
      rw [← runBottomOf_def]; exact lt_of_le_of_ne (runBottomOf_le_self π v)
        (fun heq ↦ hv ((runBottomOf_eq_self_iff π v).mp heq))
    refine ⟨r0, List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hr0_mem, decide_eq_true
      ⟨hr0_ne, hbot_lt, by rw [← runTopOf_def]; exact (self_le_runTopOf π) v⟩⟩), ?_⟩
    intro hr0; rcases mem_toFinset_filter_dvRunPred.mp hr0 with ⟨_, hrne', _, _, hlt_bot⟩
    exact lt_irrefl _
      ((by simp only [runBottomOf_def, r0] : r0.getLast hrne' = (runBottomOf π) v) ▸ hlt_bot)

/-- Strict rank bound when `v ∉ (runBottomSet π)`: `dv_π(v)` plus the number of run tops below `v`
is strictly less than the number of run bottoms below `v`. -/
theorem dvCount_add_card_filter_lt_runTopSet_lt (π : Perm (Fin n)) {v : Fin n}
    (hv : v ∉ (runBottomSet π)) :
    (dvCount π) v + (Finset.univ.filter fun w : Fin n ↦ w < v ∧ w ∈ (runTopSet π)).card <
      (Finset.univ.filter fun w : Fin n ↦ w < v ∧ w ∈ (runBottomSet π)).card := by
  have h1 := (dvCount_lt_card_runs_straddling_of_notMem π) hv
  have h2 := (card_filter_lt_runTopSet_add_runs_eq_card_filter_lt_runBottomSet π) v; omega

end Bounds

/-! ### 3. Equivalence of `desview(π)` and `13-2(runsort(reverse(π)))` -/

section Vincular132Equiv

variable {n : ℕ}

private lemma mem_sortedAscRuns_mul_revPerm_iff (π : Perm (Fin n)) (s : List (Fin n)) :
    s ∈ (sortedAscRuns (π * Fin.revPerm).toWord) ↔ s.reverse ∈ (descRuns π) := by
  have hperm := perm_sortedAscRuns (π * Fin.revPerm).toWord
  rw [hperm.mem_iff, ← ascRuns_def, ascRuns_mul_revPerm, List.mem_map]
  exact ⟨fun ⟨r, hr, hrev⟩ ↦ hrev ▸ by simpa using List.mem_reverse.mp hr,
    fun hs ↦ ⟨s.reverse, List.mem_reverse.mpr hs, by simp⟩⟩

private lemma sortedAscRuns_idxOf_lt_iff (π : Perm (Fin n)) {s₁ s₂ : List (Fin n)}
    (hs₁ : s₁ ∈ (sortedAscRuns (π * Fin.revPerm).toWord))
    (hs₂ : s₂ ∈ (sortedAscRuns (π * Fin.revPerm).toWord)) (h₁ : s₁ ≠ []) (h₂ : s₂ ≠ []) :
    (sortedAscRuns (π * Fin.revPerm).toWord).idxOf s₁ <
      (sortedAscRuns (π * Fin.revPerm).toWord).idxOf s₂ ↔ s₁.head h₁ < s₂.head h₂ := by
  let L := (sortedAscRuns (π * Fin.revPerm).toWord)
  have hpw := List.pairwise_iff_getElem.mp
    (pairwise_lt_sortedAscRuns_of_nodup (π * Fin.revPerm).nodup_toWord)
  have hhead_step : ∀ {a b : List (Fin n)} (ha : a ≠ []) (hb : b ≠ []),
      a ∈ L → b ∈ L → L.idxOf a < L.idxOf b → a.head ha < b.head hb := by
    intro a b ha hb hma hmb hlt
    have hla := List.idxOf_lt_length_iff.mpr hma; have hlb := List.idxOf_lt_length_iff.mpr hmb
    have hstep := hpw (L.idxOf a) (L.idxOf b) hla hlb hlt
      ((List.getElem_idxOf hla).symm ▸ ha) ((List.getElem_idxOf hlb).symm ▸ hb)
    have hc : ∀ {l₁ l₂ : List (Fin n)} (he : l₁ = l₂) (h₁ : l₁ ≠ []) (h₂ : l₂ ≠ []),
        l₁.head h₁ = l₂.head h₂ := fun he _ _ ↦ by subst he; rfl
    rw [hc (List.getElem_idxOf hla) _ ha, hc (List.getElem_idxOf hlb) _ hb] at hstep; exact hstep
  refine ⟨hhead_step h₁ h₂ hs₁ hs₂, fun hhead ↦ ?_⟩
  rcases lt_trichotomy (L.idxOf s₁) (L.idxOf s₂) with hlt | heq | hgt
  · exact hlt
  · have hl₁ := List.idxOf_lt_length_iff.mpr hs₁; have hl₂ := List.idxOf_lt_length_iff.mpr hs₂
    have hs_eq : s₁ = s₂ := (List.getElem_idxOf hl₁).symm.trans
      ((by simp_rw [heq] : L[L.idxOf s₁]'hl₁ = L[L.idxOf s₂]'hl₂).trans (List.getElem_idxOf hl₂))
    subst hs_eq; exact absurd hhead (lt_irrefl _)
  · exact absurd (hhead.trans (hhead_step h₂ h₁ hs₂ hs₁ hgt)) (lt_irrefl _)

private lemma infix_pair_mem_sortedAscRuns_of_vincular132 (π : Perm (Fin n)) {v i : Fin n}
    (hi_lt : i < (runsort (π * Fin.revPerm)).symm v) {hsucc : i.val + 1 < n}
    (hv_lt : v < (runsort (π * Fin.revPerm)) ⟨i.val + 1, hsucc⟩) :
    ∃ s ∈ (sortedAscRuns (π * Fin.revPerm).toWord),
      [(runsort (π * Fin.revPerm)) i, (runsort (π * Fin.revPerm)) ⟨i.val + 1, hsucc⟩] <:+: s := by
  let σ := (runsort (π * Fin.revPerm)); let L := (sortedAscRuns (π * Fin.revPerm).toWord)
  have hflat_L : L.flatten = σ.toWord := by rw [toWord_runsort, runSortList_def]
  have hne_L : ∀ s ∈ L, s ≠ [] := fun _ h ↦ ne_nil_of_mem_sortedAscRuns h
  have hlen : i.val + 1 < σ.toWord.length := by simpa using hsucc
  have hflat_pair : L.flatten =
      σ.toWord.take i.val ++ σ i :: σ ⟨i.val + 1, hsucc⟩ :: σ.toWord.drop (i.val + 2) := by
    rw [hflat_L]; simpa [getElem_toWord] using list_eq_take_cons_cons_drop hlen
  rcases flatten_eq_infix_pair_cases hne_L hflat_pair with h | ⟨_, s₂, hsub, _, h₂, _, hb⟩
  · exact h
  · have hs₂_mem : s₂ ∈ L := hsub.subset (by simp)
    let s_v := (descRunOf π v).reverse
    have hs_v_mem : s_v ∈ L := (mem_sortedAscRuns_mul_revPerm_iff π s_v).mpr
      (by simpa [s_v] using (descRunOf_mem_descRuns π) v)
    have hs_v_ne := hne_L s_v hs_v_mem
    have hv_mem_sv : v ∈ s_v := List.mem_reverse.mpr (mem_descRunOf_self π v)
    have hisucc_lt : i.val + 1 < (σ.symm v).val := lt_of_le_of_ne (Fin.lt_def.mp hi_lt) fun heq ↦
      hv_lt.ne (by rw [(Fin.ext heq : (⟨i.val + 1, hsucc⟩ : Fin n) = σ.symm v), apply_symm_apply])
    have hflat_idx_lt : L.flatten.idxOf (s₂.head h₂) < L.flatten.idxOf v := by
      rw [hflat_L, hb, idxOf_toWord_apply, idxOf_toWord_val]; exact hisucc_lt
    by_cases heqs : s₂ = s_v
    · exact absurd (lt_of_lt_of_le (hb.symm ▸ hv_lt) (isChain_lt_bounds
        (isChain_lt_of_mem_sortedAscRuns hs₂_mem) h₂ (heqs ▸ hv_mem_sv)).1) (lt_irrefl _)
    · exact absurd (lt_of_lt_of_le ((hb.symm ▸ hv_lt).trans
        ((sortedAscRuns_idxOf_lt_iff π hs₂_mem hs_v_mem h₂ hs_v_ne).mp
          (idxOf_lt_of_idxOf_flatten_lt (hflat_L ▸ σ.nodup_toWord) hs₂_mem hs_v_mem heqs
            (List.head_mem h₂) hv_mem_sv hflat_idx_lt)))
        (isChain_lt_bounds (isChain_lt_of_mem_sortedAscRuns hs_v_mem) hs_v_ne hv_mem_sv).1)
        (lt_irrefl _)

private lemma exists_idx_of_mem_sortedAscRuns_infix (π : Perm (Fin n))
    {s : List (Fin n)} (hs : s ∈ (sortedAscRuns (π * Fin.revPerm).toWord))
    {k : ℕ} (hk : k + 1 < s.length) :
    ∃ (i : Fin n) (hi : i.val + 1 < n), (runsort (π * Fin.revPerm)) i = s[k] ∧
      (runsort (π * Fin.revPerm)) ⟨i.val + 1, hi⟩ = s[k + 1] := by
  let σ := (runsort (π * Fin.revPerm)); let L := (sortedAscRuns (π * Fin.revPerm).toWord)
  have hflat_L : L.flatten = σ.toWord := by rw [toWord_runsort, runSortList_def]
  obtain ⟨l₁, l₂, hL⟩ := List.mem_iff_append.mp hs
  have hflat : L.flatten = l₁.flatten ++ s ++ l₂.flatten := by dsimp only [L]; rw [hL]; simp
  have hlen : L.flatten.length = n := by rw [hflat_L, length_toWord]
  have hp_n : l₁.flatten.length + k + 1 < n := lt_of_lt_of_eq (by
    rw [show L.flatten.length = l₁.flatten.length + s.length + l₂.flatten.length by
      rw [hflat]; simp [List.length_append, Nat.add_assoc]]; omega) hlen
  have hget : ∀ m (hm' : l₁.flatten.length + m < n) (_hm : m < s.length),
      σ ⟨l₁.flatten.length + m, hm'⟩ = s[m] := fun m hm' _ ↦ by
    have hw : σ.toWord[l₁.flatten.length + m]'(by rw [length_toWord]; exact hm') =
        L.flatten[l₁.flatten.length + m]'(lt_of_lt_of_eq hm' hlen.symm) := by simp [hflat_L]
    rw [getElem_toWord] at hw; rw [hw]; simp_rw [hflat]
    rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by omega)]; simp
  exact ⟨⟨l₁.flatten.length + k, Nat.lt_of_succ_lt hp_n⟩, hp_n,
    hget k _ (Nat.lt_of_succ_lt hk), hget (k + 1) _ hk⟩

/-- The multiset of descent-view bottom values of `π` equals the multiset of `13-2` bottom
values of `(runsort (π * Fin.revPerm))`. -/
theorem descentViewBottoms_eq_vincular132Bottoms_runsort_reverse (π : Perm (Fin n)) :
    (descentViewBottoms π) = (vincular132Bottoms (runsort (π * Fin.revPerm))) := by
  refine Multiset.ext.mpr fun v ↦ ?_
  let σ := (runsort (π * Fin.revPerm)); let L := (sortedAscRuns (π * Fin.revPerm).toWord)
  have hflat_L : L.flatten = σ.toWord := by rw [toWord_runsort, runSortList_def]
  have hnd_L : L.flatten.Nodup := hflat_L ▸ σ.nodup_toWord
  have hne_L : ∀ s ∈ L, s ≠ [] := fun _ h ↦ ne_nil_of_mem_sortedAscRuns h
  let s_v := (descRunOf π v).reverse
  have hs_v_mem : s_v ∈ L := (mem_sortedAscRuns_mul_revPerm_iff π s_v).mpr
    (by simpa [s_v] using (descRunOf_mem_descRuns π) v)
  have hs_v_ne := hne_L s_v hs_v_mem
  have hsv_head_eq : s_v.head hs_v_ne = (runBottomOf π) v := by
    rw [runBottomOf_def]; exact List.head_reverse hs_v_ne
  rw [← dvCount_def, dvCount_eq_card_toFinset_dvRunPred, count_vincular132Bottoms]; symm
  refine Finset.card_bij (fun i _ ↦ (descRunOf π) (σ i)) ?_ ?_ ?_
  · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    rcases hi with ⟨hi_lt_v, _, hσ_lt, hv_lt⟩
    obtain ⟨s, hs_mem, hinf⟩ := infix_pair_mem_sortedAscRuns_of_vincular132 π hi_lt_v hv_lt
    have hs_ne := hne_L s hs_mem; have hs_ch := isChain_lt_of_mem_sortedAscRuns hs_mem
    have hr_mem := (mem_sortedAscRuns_mul_revPerm_iff π s).mp hs_mem
    have hr_ne := ne_nil_of_mem_descRuns hr_mem
    have hnotv : v ∉ s := fun hv_s ↦ (isChain_lt_infix_dichotomy hs_ch hinf hv_s).elim
      (fun h ↦ absurd (lt_of_lt_of_le hσ_lt h) (lt_irrefl _))
      (fun h ↦ absurd (lt_of_le_of_lt h hv_lt) (lt_irrefl _))
    have hidx_L := idxOf_lt_of_idxOf_flatten_lt hnd_L hs_mem hs_v_mem
      (fun heq ↦ hnotv (heq ▸ List.mem_reverse.mpr (mem_descRunOf_self π v)))
      (hinf.subset List.mem_cons_self) (List.mem_reverse.mpr (mem_descRunOf_self π v))
      (by rw [hflat_L, idxOf_toWord_apply, idxOf_toWord_val]; exact Fin.lt_def.mp hi_lt_v)
    rw [(eq_descRunOf_of_mem hr_mem (List.mem_reverse.mpr (hinf.subset List.mem_cons_self))).symm]
    exact mem_toFinset_filter_dvRunPred.mpr ⟨hr_mem, hr_ne,
      (List.getLast_reverse hr_ne).symm ▸ lt_of_le_of_lt
        (isChain_lt_bounds hs_ch hs_ne (hinf.subset List.mem_cons_self)).1 hσ_lt,
      (List.head_reverse hr_ne).symm ▸ lt_of_lt_of_le hv_lt
        (isChain_lt_bounds hs_ch hs_ne (hinf.subset (List.mem_cons_of_mem _ List.mem_cons_self))).2,
      (List.getLast_reverse hr_ne).symm ▸ hsv_head_eq ▸
        (sortedAscRuns_idxOf_lt_iff π hs_mem hs_v_mem hs_ne hs_v_ne).mp hidx_L⟩
  · intro i₁ hi₁ i₂ hi₂ heq; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
    rcases hi₁ with ⟨hi₁_lt_v, _, hσ₁_lt, hv₁_lt⟩; rcases hi₂ with ⟨hi₂_lt_v, _, hσ₂_lt, hv₂_lt⟩
    obtain ⟨s₁, hs₁_mem, hinf₁⟩ := infix_pair_mem_sortedAscRuns_of_vincular132 π hi₁_lt_v hv₁_lt
    obtain ⟨s₂, hs₂_mem, hinf₂⟩ := infix_pair_mem_sortedAscRuns_of_vincular132 π hi₂_lt_v hv₂_lt
    have hs_eq : s₁ = s₂ := by
      have hr₁ := eq_descRunOf_of_mem ((mem_sortedAscRuns_mul_revPerm_iff π s₁).mp hs₁_mem)
        (List.mem_reverse.mpr (hinf₁.subset List.mem_cons_self))
      have hr₂ := eq_descRunOf_of_mem ((mem_sortedAscRuns_mul_revPerm_iff π s₂).mp hs₂_mem)
        (List.mem_reverse.mpr (hinf₂.subset List.mem_cons_self))
      simpa using congrArg List.reverse (hr₁.trans (heq.trans hr₂.symm))
    subst hs_eq
    have hle_of : ∀ {a b : Fin n} {h : a.val + 1 < n} {h' : b.val + 1 < n},
        σ a < v → v < σ ⟨b.val + 1, h'⟩ → [σ a, σ ⟨a.val + 1, h⟩] <:+: s₁ →
        [σ b, σ ⟨b.val + 1, h'⟩] <:+: s₁ → σ a ≤ σ b := fun h1 h2 ha hb ↦
      (isChain_lt_infix_dichotomy (isChain_lt_of_mem_sortedAscRuns hs₁_mem) hb
        (ha.subset List.mem_cons_self)).resolve_right
        fun hge ↦ absurd (lt_of_lt_of_le h1 (h2.le.trans hge)) (lt_irrefl _)
    exact σ.injective (le_antisymm (hle_of hσ₁_lt hv₂_lt hinf₁ hinf₂)
      (hle_of hσ₂_lt hv₁_lt hinf₂ hinf₁))
  · intro r hr; rcases mem_toFinset_filter_dvRunPred.mp hr with ⟨hrmem, hrne, hmin, hmax, hbot⟩
    have hs_mem : r.reverse ∈ L :=
      (mem_sortedAscRuns_mul_revPerm_iff π r.reverse).mpr (by simpa using hrmem)
    have hs_ne := hne_L r.reverse hs_mem
    obtain ⟨k, hk, hsk1, hsk2⟩ := exists_adj_lt_gt_of_isChain_lt
      (isChain_lt_of_mem_sortedAscRuns hs_mem) hs_ne
      ((List.head_reverse hs_ne).symm ▸ hmin) ((List.getLast_reverse hs_ne).symm ▸ hmax)
      fun hv_s ↦ hbot.ne
        (by simp only [runBottomOf_def, ← eq_descRunOf_of_mem hrmem (List.mem_reverse.mp hv_s)])
    obtain ⟨i, hi_n, hσi, hσisucc⟩ := exists_idx_of_mem_sortedAscRuns_infix π hs_mem hk
    have hflat_lt := idxOf_lt_idxOf_flatten_of_idxOf_lt hnd_L hs_mem hs_v_mem
      ((sortedAscRuns_idxOf_lt_iff π hs_mem hs_v_mem hs_ne hs_v_ne).mpr
        (by rw [List.head_reverse hs_ne, hsv_head_eq]; exact hbot))
      (hσi ▸ List.getElem_mem _) (List.mem_reverse.mpr (mem_descRunOf_self π v))
    rw [hflat_L, idxOf_toWord_apply, idxOf_toWord_val] at hflat_lt
    refine ⟨i, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, Fin.lt_def.mpr hflat_lt, hi_n, hσi ▸ hsk1, hσisucc ▸ hsk2⟩,
      (eq_descRunOf_of_mem hrmem (List.mem_reverse.mp (hσi ▸ List.getElem_mem _))).symm⟩

/-- The number of descent views of `π` equals the number of `13-2` occurrences in
`(runsort (π * Fin.revPerm))`. -/
theorem descentViewCount_eq_vincular132Count_runsort_reverse (π : Perm (Fin n)) :
    (descentViewCount π) = (vincular132Count (runsort (π * Fin.revPerm))) := by
  rw [← card_descentViewBottoms, descentViewBottoms_eq_vincular132Bottoms_runsort_reverse,
    card_vincular132Bottoms]

end Vincular132Equiv

/-! ### 4. Left-to-right maximum values and remaining descending runs -/

section LeftToRightMaxAndRemainingRuns

variable {n : ℕ}

/-- If `t ∈ (runTopSet π)`, `(descRunOf π) t` belongs to `(remainingDescRuns π) t.val`. -/
theorem descRunOf_mem_remainingDescRuns {π : Perm (Fin n)} {t : Fin n} (ht : t ∈ (runTopSet π)) :
    (descRunOf π) t ∈ (remainingDescRuns π) t.val :=
  (mem_remainingDescRuns_iff π t.val _).mpr ⟨(descRunOf_mem_descRuns π) t,
    ne_nil_of_mem_descRuns (descRunOf_mem_descRuns π t),
    by rw [← runTopOf_def, (runTopOf_eq_self_iff π t).mpr ht]⟩

/-- When `t ∈ (runTopSet π)`, `(remainingDescRuns π t.val).idxOf (descRunOf π t)` is strictly less
than `(remainingDescRuns π t.val).length`. -/
theorem idxOf_descRunOf_lt_length_remainingDescRuns {π : Perm (Fin n)} {t : Fin n}
    (ht : t ∈ (runTopSet π)) :
    (remainingDescRuns π t.val).idxOf (descRunOf π t) < (remainingDescRuns π t.val).length :=
  List.idxOf_lt_length_iff.mpr (descRunOf_mem_remainingDescRuns ht)

/-- When `t ∈ (runTopSet π)`, `(remainingDescRuns π t.val).idxOf (descRunOf π t) - 1` is strictly
less than `(remainingDescRuns π t.val).length`. -/
theorem prev_idx_lt_length_remainingDescRuns {π : Perm (Fin n)} {t : Fin n}
    (ht : t ∈ (runTopSet π)) :
    (remainingDescRuns π t.val).idxOf (descRunOf π t) - 1 < (remainingDescRuns π t.val).length :=
  Nat.lt_of_le_of_lt (Nat.sub_le _ 1) (idxOf_descRunOf_lt_length_remainingDescRuns ht)

/-- A value `v : Fin n` is a left-to-right maximum value of `π` if and only if `v ∈ (runTopSet π)`
and `(descRunOf π) v` is the first run (index `0`) in `(remainingDescRuns π) v.val`. -/
theorem mem_leftToRightMaxValues_iff_idxOf_remainingDescRuns_zero
    (π : Perm (Fin n)) (v : Fin n) :
    v ∈ (leftToRightMaxValues π) ↔
      v ∈ (runTopSet π) ∧ (remainingDescRuns π v.val).idxOf (descRunOf π v) = 0 := by
  have hsub : List.Sublist (remainingDescRuns π v.val) (descRuns π) := by
    rw [remainingDescRuns_def]; exact List.filter_sublist
  have hflat_nd : (descRuns π).flatten.Nodup := by rw [flatten_descRuns]; exact π.nodup_toWord
  constructor
  · intro hv; rw [mem_leftToRightMaxValues_iff] at hv
    have hv_top : v ∈ (runTopSet π) := by
      rw [mem_runTopSet_iff]; rcases Nat.eq_zero_or_pos (π.symm v).val with h0 | hpos
      · exact Or.inl h0
      · refine Or.inr ⟨hpos, ?_⟩; rw [isDescentAt_iff]; rintro ⟨_, hlt⟩
        let j : Fin n := ⟨(π.symm v).val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) (π.symm v).isLt⟩
        have hj_succ_lt : j.val + 1 < n := Nat.lt_of_lt_of_le (by dsimp [j]; omega) (π.symm v).isLt
        have hv_eq : π ⟨j.val + 1, hj_succ_lt⟩ = v := by
          rw [(Fin.ext (by dsimp [j]; omega) : (⟨j.val + 1, hj_succ_lt⟩ : Fin n) = π.symm v),
            apply_symm_apply]
        exact absurd (lt_trans (hv_eq ▸ hlt) (hv j (Fin.lt_def.mpr (by dsimp [j]; omega))))
          (lt_irrefl _)
    refine ⟨hv_top, ?_⟩; by_contra hpos
    have h0_lt : 0 < (remainingDescRuns π v.val).length :=
      lt_trans (Nat.pos_of_ne_zero hpos) (idxOf_descRunOf_lt_length_remainingDescRuns hv_top)
    let r0 := (remainingDescRuns π v.val)[0]'h0_lt
    have hr0_eq : r0 = (remainingDescRuns π v.val)[0]'h0_lt := rfl
    rcases (mem_remainingDescRuns_iff π v.val r0).mp (List.getElem_mem h0_lt) with
      ⟨hr0_runs, hr0_ne, hr0_ge⟩
    have hr0_ne_v : r0 ≠ (descRunOf π) v := fun heq ↦ by
      have hidx0 := (nodup_remainingDescRuns π v.val).idxOf_getElem 0 h0_lt
      rw [← hr0_eq, heq] at hidx0; omega
    have hflat_lt := idxOf_lt_idxOf_flatten_of_idxOf_lt hflat_nd hr0_runs
      (descRunOf_mem_descRuns π v) ((sublist_idxOf_lt_iff hsub (nodup_descRuns π)
        (List.getElem_mem h0_lt) (descRunOf_mem_remainingDescRuns hv_top)).mp (by
          rw [(nodup_remainingDescRuns π v.val).idxOf_getElem 0 h0_lt]; omega))
      (List.head_mem hr0_ne) (mem_descRunOf_self π v)
    rw [flatten_descRuns, idxOf_toWord_val, idxOf_toWord_val] at hflat_lt
    have hlt_val := hv (π.symm (r0.head hr0_ne)) (Fin.lt_def.mpr hflat_lt)
    rw [apply_symm_apply] at hlt_val
    exact absurd ((lt_of_le_of_ne (Fin.le_def.mpr hr0_ge) fun heq ↦
      hr0_ne_v (eq_descRunOf_of_mem hr0_runs (heq ▸ List.head_mem hr0_ne))).trans hlt_val)
      (lt_irrefl _)
  · rintro ⟨hv_top, hidx0⟩; rw [mem_leftToRightMaxValues_iff]; intro i hi
    by_cases hrun : (descRunOf π) (π i) = (descRunOf π) v
    · have hle_v : π i ≤ v := by
        rw [← (runTopOf_eq_self_iff π v).mpr hv_top,
          ← (by simp only [runTopOf_def, hrun] : (runTopOf π) (π i) = (runTopOf π) v)]
        exact (self_le_runTopOf π) (π i)
      exact lt_of_le_of_ne hle_v fun heq ↦
        hi.ne (π.injective (heq.trans (π.apply_symm_apply v).symm))
    · have hr_idx := idxOf_lt_of_idxOf_flatten_lt hflat_nd (descRunOf_mem_descRuns π (π i))
        (descRunOf_mem_descRuns π v) hrun (mem_descRunOf_self π (π i)) (mem_descRunOf_self π v)
        (by rw [flatten_descRuns, idxOf_toWord_apply, idxOf_toWord_val]; exact Fin.lt_def.mp hi)
      by_contra hge; rw [not_lt] at hge
      have hidx_rem := (sublist_idxOf_lt_iff hsub (nodup_descRuns π)
        ((mem_remainingDescRuns_iff π v.val _).mpr ⟨(descRunOf_mem_descRuns π) (π i),
          ne_nil_of_mem_descRuns (descRunOf_mem_descRuns π (π i)),
          by rw [← runTopOf_def]; exact Fin.le_def.mp (hge.trans (self_le_runTopOf π (π i)))⟩)
        (descRunOf_mem_remainingDescRuns hv_top)).mpr hr_idx
      rw [hidx0] at hidx_rem; exact Nat.not_lt_zero _ hidx_rem

/-- When `t ∈ (runTopSet π)` and `0 < (remainingDescRuns π t.val).idxOf (descRunOf π t)`,
`(descRunOf π) t` is distinct from the immediately preceding run `r_prev` in
`(remainingDescRuns π) t.val`. -/
theorem descRunOf_ne_prev_remainingDescRuns {π : Perm (Fin n)} {t : Fin n}
    (ht : t ∈ (runTopSet π)) (hidx : 0 < (remainingDescRuns π t.val).idxOf (descRunOf π t)) :
    (descRunOf π) t ≠
      (remainingDescRuns π t.val)[(remainingDescRuns π t.val).idxOf (descRunOf π t) - 1]'
        (prev_idx_lt_length_remainingDescRuns ht) := by
  have hlt := idxOf_descRunOf_lt_length_remainingDescRuns ht; intro heq
  have hinj := (nodup_remainingDescRuns π t.val).getElem_inj_iff.mp
    ((List.getElem_idxOf hlt).trans heq)
  omega

/-- When `t ∈ (runTopSet π)` and `0 < (remainingDescRuns π t.val).idxOf (descRunOf π t)`, the run
bottom `a` of the immediately preceding run in `(remainingDescRuns π) t.val` satisfies `a < t`. -/
theorem getLast_prev_remainingDescRuns_lt {π : Perm (Fin n)} {t : Fin n}
    (ht : t ∈ (runTopSet π)) (hidx : 0 < (remainingDescRuns π t.val).idxOf (descRunOf π t)) :
    ((remainingDescRuns π t.val)[(remainingDescRuns π t.val).idxOf (descRunOf π t) - 1]'
      (prev_idx_lt_length_remainingDescRuns ht)).getLast
      (ne_nil_of_mem_remainingDescRuns (List.getElem_mem _)) < t := by
  let L := (remainingDescRuns π) t.val
  have hlt : L.idxOf (descRunOf π t) < L.length := idxOf_descRunOf_lt_length_remainingDescRuns ht
  have hidx' : 0 < L.idxOf (descRunOf π t) := hidx
  have hlt1 : (L.idxOf (descRunOf π t) - 1) + 1 < L.length := by
    dsimp only [L] at hlt hidx' ⊢; omega
  have hget : L[(L.idxOf (descRunOf π t) - 1) + 1]'hlt1 = (descRunOf π) t := by
    have heq : (L.idxOf (descRunOf π t) - 1) + 1 = L.idxOf (descRunOf π t) := by omega
    simp_rw [heq]; exact List.getElem_idxOf hlt
  have hne_rhs := ne_nil_of_mem_remainingDescRuns (List.getElem_mem hlt1)
  have hstep := (List.isChain_iff_getElem.mp (chain_last_lt_head_remainingDescRuns π t.val))
    (L.idxOf (descRunOf π t) - 1) hlt1 (ne_nil_of_mem_remainingDescRuns (List.getElem_mem _))
    hne_rhs
  have hc : ∀ {l₁ l₂ : List (Fin n)} (he : l₁ = l₂) (h₁ : l₁ ≠ []) (h₂ : l₂ ≠ []),
      l₁.head h₁ = l₂.head h₂ := fun he _ _ ↦ by subst he; rfl
  exact hstep.trans_eq ((hc hget hne_rhs _).trans
    (by rw [← runTopOf_def]; exact (runTopOf_eq_self_iff π t).mpr ht))

/-- The run bottom `a` of the immediately preceding run in `(remainingDescRuns π) t.val` lies in
`runBottomSet π`. -/
theorem getLast_prev_remainingDescRuns_mem_runBottomSet {π : Perm (Fin n)} {t : Fin n}
    (ht : t ∈ (runTopSet π)) :
    ((remainingDescRuns π t.val)[(remainingDescRuns π t.val).idxOf (descRunOf π t) - 1]'
      (prev_idx_lt_length_remainingDescRuns ht)).getLast
      (ne_nil_of_mem_remainingDescRuns (List.getElem_mem _)) ∈ (runBottomSet π) :=
  (mem_runBottomSet_iff_exists π _).mpr ⟨_, ((mem_remainingDescRuns_iff π t.val _).mp
    (List.getElem_mem (prev_idx_lt_length_remainingDescRuns ht))).1, rfl⟩

/-- When `t ∈ (runTopSet π)` and `0 < (remainingDescRuns π t.val).idxOf (descRunOf π t)`, the run
bottom `a` of the immediately preceding run in `(remainingDescRuns π) t.val` satisfies
`t < (runTopOf π) a`. -/
theorem lt_runTopOf_getLast_prev_remainingDescRuns {π : Perm (Fin n)} {t : Fin n}
    (ht : t ∈ (runTopSet π)) (hidx : 0 < (remainingDescRuns π t.val).idxOf (descRunOf π t)) :
    t < (runTopOf π)
      (((remainingDescRuns π t.val)[(remainingDescRuns π t.val).idxOf (descRunOf π t) - 1]'
        (prev_idx_lt_length_remainingDescRuns ht)).getLast
        (ne_nil_of_mem_remainingDescRuns (List.getElem_mem _))) := by
  let r_prev := (remainingDescRuns π t.val)[(remainingDescRuns π t.val).idxOf (descRunOf π t) - 1]'
    (prev_idx_lt_length_remainingDescRuns ht)
  rcases (mem_remainingDescRuns_iff π t.val r_prev).mp
    (List.getElem_mem (prev_idx_lt_length_remainingDescRuns ht)) with ⟨hr_desc, hr_ne, hhead_ge⟩
  let a := r_prev.getLast
    (ne_nil_of_mem_remainingDescRuns (List.getElem_mem (prev_idx_lt_length_remainingDescRuns ht)))
  have hr_eq : r_prev = (descRunOf π) a := eq_descRunOf_of_mem hr_desc (List.getLast_mem _)
  have htop_eq : (runTopOf π) a = r_prev.head hr_ne := by simp only [runTopOf_def, ← hr_eq]
  refine lt_of_le_of_ne (htop_eq.symm ▸ Fin.le_def.mpr hhead_ge) fun heq ↦ ?_
  have ht_mem : t ∈ r_prev := hr_eq ▸ heq ▸ (runTopOf_mem_descRunOf π) a
  exact (descRunOf_ne_prev_remainingDescRuns ht hidx).symm (eq_descRunOf_of_mem hr_desc ht_mem)

/-- When `t ∈ (runTopSet π)` and `0 < (remainingDescRuns π t.val).idxOf (descRunOf π t)`, the run
bottom `a` of the immediately preceding run in `(remainingDescRuns π) t.val` differs from
`(runBottomOf π) t`. -/
theorem getLast_prev_remainingDescRuns_ne_runBottomOf {π : Perm (Fin n)} {t : Fin n}
    (ht : t ∈ (runTopSet π)) (hidx : 0 < (remainingDescRuns π t.val).idxOf (descRunOf π t)) :
    ((remainingDescRuns π t.val)[(remainingDescRuns π t.val).idxOf (descRunOf π t) - 1]'
      (prev_idx_lt_length_remainingDescRuns ht)).getLast
      (ne_nil_of_mem_remainingDescRuns (List.getElem_mem _)) ≠ (runBottomOf π) t := by
  have hmem_desc := ((mem_remainingDescRuns_iff π t.val _).mp
    (List.getElem_mem (prev_idx_lt_length_remainingDescRuns ht))).1
  intro heq
  exact (descRunOf_ne_prev_remainingDescRuns ht hidx).symm (eq_of_mem_descRuns π hmem_desc
    (descRunOf_mem_descRuns π t) (List.getLast_mem _) (heq ▸ (runBottomOf_mem_descRunOf π) t))

end LeftToRightMaxAndRemainingRuns

/-! ### 5. Non-vacuity and concrete witnesses -/

section Witnesses

/-- Positive witness for `descentViews` on `Fin 3`. -/
theorem exists_mem_descentViews :
    ∃ (π : Perm (Fin 3)) (p : Fin 3 × Fin 3), p ∈ (descentViews π) :=
  ⟨ofWord [2, 0, 1] (by decide), (0, 2), by decide⟩

/-- Negative witness for `descentViews` on `Fin 3`. -/
theorem exists_not_mem_descentViews :
    ∃ (π : Perm (Fin 3)) (p : Fin 3 × Fin 3), p ∉ (descentViews π) :=
  ⟨Equiv.swap (0 : Fin 3) 2, (0, 1), by decide⟩

/-- Concrete `Fin 9` witness matching the Coopman–Rubey running example `52 96 8731 4`
(0-indexed `[4, 1, 8, 5, 7, 6, 2, 0, 3]`), verifying `descentViewBottoms`, `dvCount` values,
`descentViewCount_eq_vincular132Count_runsort_reverse`, and left-to-right maxima vs
`remainingDescRuns`. -/
theorem descentViews_witness_fin9 :
    let w : List (Fin 9) := [4, 1, 8, 5, 7, 6, 2, 0, 3]
    have hw : w.Perm (List.finRange 9) := by decide
    let π := Equiv.Perm.ofWord w hw
    (descentViewBottoms π) = ({1, 3, 3, 4, 5} : Multiset (Fin 9)) ∧
      (dvCount π) 4 = 1 ∧ (dvCount π) 2 = 0 ∧ (dvCount π) 3 = 2 ∧
      (descentViewCount π) = (vincular132Count (runsort (π * Fin.revPerm))) ∧
      (leftToRightMaxValues π) = {4, 8} ∧
      (remainingDescRuns π 3).idxOf (descRunOf π 3) = 3 ∧
      (remainingDescRuns π 4).idxOf (descRunOf π 4) = 0 := by
  decide

end Witnesses

end Papers.arxiv_2111_02973
