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

public import Papers.arxiv_2111_02973.ListRuns

/-!
# Permutation Descending/Ascending Runs, Run Tops/Bottoms, and Runsort

On `Equiv.Perm (Fin n)`, this module formalizes `descRuns`, `ascRuns`, `runsort`, `descRunSet`,
`runTopSet`, `runBottomSet`, exact descent characterizations, `descRunOf`, `runBottomOf`,
`runTopOf`, `runPair`, adjacent-descent containment, unique bracketing descents, and remaining-runs
reconstruction (`descRuns_eq_of_same_left_neighbor`) under standard Lean axioms.

## Main declarations

- `descRuns`, `ascRuns`, `runsort`: permutation run decompositions and `runsort` on `Perm (Fin n)`.
- `descRunSet`, `runTopSet`, `runBottomSet`: run set, run-top and run-bottom sets, descent
  characterizations (`mem_runBottomSet_iff`, `mem_runTopSet_iff`), and
  `card_runBottomSet_eq_card_runTopSet`.
- `descRunOf`, `runBottomOf`, `runTopOf`, `runPair`: run lookup, top/bottom pairing, and
  `existsUnique_descent_between_of_mem_descRuns`.
- `remainingDescRuns`, `chain_last_lt_head_remainingDescRuns`, `descRuns_injective`,
  `descRuns_eq_of_same_left_neighbor`: remaining descending runs and left-neighbor reconstruction.

## Source correspondence

Sections 1–4 of `invisible-inversions.tex` (`arXiv:2111.02973v1`):
- Section 1: `ascRuns`, `runsort`, `ascRuns_mul_revPerm`.
- Section 2: `descRuns`, `descRunSet`, `runTopSet`, `runBottomSet`, `mem_runBottomSet_iff`,
  `mem_runTopSet_iff`.
- Section 3: `descRunOf`, `runBottomOf`, `runTopOf`,
  `existsUnique_descent_between_of_mem_descRuns`, `descRuns_injective`.
- Section 4: `runPair`, `remainingDescRuns`, `chain_last_lt_head_remainingDescRuns`,
  `descRuns_eq_of_same_left_neighbor`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2111_02973

open Equiv Equiv.Perm

section Helpers

private lemma nodup_of_nodup_flatten {α : Type*} {L : List (List α)}
    (hnd : L.flatten.Nodup) (hne : ∀ r ∈ L, r ≠ []) : L.Nodup := by
  induction L with
  | nil => exact .nil
  | cons r rs ih =>
    rw [List.flatten_cons, List.nodup_append] at hnd
    rw [List.nodup_cons]
    refine ⟨fun hmem ↦ ?_, ih hnd.2.1 fun s hs ↦ hne s (List.mem_cons_of_mem _ hs)⟩
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil r (hne r List.mem_cons_self)
    exact hnd.2.2 x hx x (List.mem_flatten.mpr ⟨r, hmem, hx⟩) rfl

private lemma list_eq_take_cons_cons_drop {α : Type*} {l : List α} {k : ℕ}
    (hk : k + 1 < l.length) :
    l = l.take k ++ l[k] :: l[k + 1] :: l.drop (k + 2) := by
  conv_lhs => rw [← List.take_append_drop k l]
  rw [List.drop_eq_getElem_cons (Nat.lt_of_succ_lt hk), List.drop_eq_getElem_cons hk]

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
    rw [List.flatten_cons, List.append_eq_append_iff] at hflat
    rcases hflat with ⟨s, _, htail⟩ | ⟨s, hr, htail⟩
    · rcases ih hrs_ne htail with ⟨r', hr', hinf⟩ | ⟨r₁, r₂, ⟨p, q, hpq⟩, h₁, h₂, ha, hb⟩
      · exact Or.inl ⟨r', List.mem_cons_of_mem _ hr', hinf⟩
      · exact Or.inr ⟨r₁, r₂, ⟨r :: p, q, by simp [hpq]⟩, h₁, h₂, ha, hb⟩
    · rcases s with _ | ⟨x, _ | ⟨y, s''⟩⟩
      · simp only [List.nil_append] at htail
        rcases ih hrs_ne (l₁ := []) htail.symm with
            ⟨r', hr', hinf⟩ | ⟨r₁, r₂, ⟨p, q, hpq⟩, h₁, h₂, ha, hb⟩
        · exact Or.inl ⟨r', List.mem_cons_of_mem _ hr', hinf⟩
        · exact Or.inr ⟨r₁, r₂, ⟨r :: p, q, by simp [hpq]⟩, h₁, h₂, ha, hb⟩
      · simp only [List.singleton_append, List.cons.injEq] at htail
        rcases htail with ⟨rfl, hflat_rs⟩
        rcases rs with _ | ⟨r₂, rs'⟩
        · simp at hflat_rs
        · have hr₂ := hrs_ne r₂ List.mem_cons_self
          rcases r₂ with _ | ⟨b', r₂'⟩
          · exact absurd rfl hr₂
          · rw [List.flatten_cons, List.cons_append] at hflat_rs
            have hb' : b = b' := (List.cons.inj hflat_rs).1; subst hb'
            exact Or.inr ⟨r, b :: r₂', ⟨[], rs', by simp⟩, hrne, hr₂, by simp [hr], rfl⟩
      · simp only [List.cons_append, List.cons.injEq] at htail
        rcases htail with ⟨rfl, rfl, _⟩
        exact Or.inl ⟨r, List.mem_cons_self, ⟨l₁, s'', by simp [hr]⟩⟩

private lemma unique_mem_of_nodup_flatten {α : Type*} {L : List (List α)}
    (hnd : L.flatten.Nodup) {r₁ r₂ : List α} (hr₁ : r₁ ∈ L) (hr₂ : r₂ ∈ L)
    {v : α} (hv₁ : v ∈ r₁) (hv₂ : v ∈ r₂) : r₁ = r₂ := by
  induction L with
  | nil => simp at hr₁
  | cons r rs ih =>
    rw [List.flatten_cons, List.nodup_append] at hnd
    rcases List.mem_cons.mp hr₁ with rfl | hr₁'
    · rcases List.mem_cons.mp hr₂ with rfl | hr₂'
      · rfl
      · exact absurd rfl (hnd.2.2 v hv₁ v (List.mem_flatten.mpr ⟨r₂, hr₂', hv₂⟩))
    · rcases List.mem_cons.mp hr₂ with rfl | hr₂'
      · exact absurd rfl (hnd.2.2 v hv₂ v (List.mem_flatten.mpr ⟨r₁, hr₁', hv₁⟩))
      · exact ih hnd.2.1 hr₁' hr₂'

private lemma isChain_gt_bounds {α : Type*} [LinearOrder α] {r : List α}
    (hc : r.IsChain (· > ·)) (hr : r ≠ []) {x : α} (hx : x ∈ r) :
    r.getLast hr ≤ x ∧ x ≤ r.head hr := by
  induction r generalizing x with
  | nil => exact absurd rfl hr
  | cons a l ih => cases l with
    | nil => simp only [List.mem_singleton] at hx; subst hx; simp
    | cons b xs =>
      rw [List.isChain_cons_cons] at hc
      have ih_b := ih hc.2 (List.cons_ne_nil _ _) List.mem_cons_self
      rw [List.getLast_cons_cons, List.head_cons]
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact ⟨ih_b.1.trans (le_of_lt hc.1), le_rfl⟩
      · have hx_b := ih hc.2 (List.cons_ne_nil _ _) hx'
        exact ⟨hx_b.1, hx_b.2.trans (le_of_lt hc.1)⟩

private lemma isChain_gt_pairwise {α : Type*} [LinearOrder α] {r : List α}
    (hc : r.IsChain (· > ·)) : r.Pairwise (· > ·) := by
  induction r with
  | nil => exact .nil
  | cons a l ih => cases l with
    | nil => simp
    | cons b xs =>
      rw [List.isChain_cons_cons] at hc
      exact List.pairwise_cons.mpr
        ⟨fun x hx ↦ lt_of_le_of_lt (isChain_gt_bounds hc.2 (List.cons_ne_nil _ _) hx).2 hc.1,
          ih hc.2⟩

private lemma eq_of_isChain_gt_of_mem_iff {α : Type*} [LinearOrder α] {r₁ r₂ : List α}
    (hc₁ : r₁.IsChain (· > ·)) (hc₂ : r₂.IsChain (· > ·)) (hmem : ∀ x, x ∈ r₁ ↔ x ∈ r₂) :
    r₁ = r₂ := by
  have hirr : Std.Irrefl (α := α) (· > ·) := ⟨lt_irrefl⟩
  have hanti : Std.Antisymm (α := α) (· > ·) := ⟨fun _ _ h₁ h₂ ↦ absurd (h₁.trans h₂) (lt_irrefl _)⟩
  exact (isChain_gt_pairwise hc₁).eq_of_mem_iff (isChain_gt_pairwise hc₂) hmem

private lemma not_isChain_gt_getLast_of_infix {α : Type*} [LinearOrder α] {r : List α}
    (hc : r.IsChain (· > ·)) (hr : r ≠ []) {a b : α} (hinf : [a, b] <:+: r) :
    r.getLast hr < a := by
  rcases hinf with ⟨p, q, hpq⟩
  have hpq' : p ++ a :: b :: q = r := by simpa [List.append_assoc] using hpq
  have hsub := hc.suffix ⟨p, hpq'⟩
  rw [List.isChain_cons_cons] at hsub
  have hmem : r.getLast hr ∈ b :: q := by
    have hne : b :: q ≠ [] := List.cons_ne_nil _ _
    have heq : r.getLast hr = (b :: q).getLast hne := by
      have : r = (p ++ [a]) ++ (b :: q) := by rw [← hpq']; simp
      simp_rw [this]; rw [List.getLast_append_of_ne_nil _ hne]
    exact heq ▸ List.getLast_mem hne
  exact lt_of_le_of_lt (isChain_gt_bounds hsub.2 (List.cons_ne_nil _ _) hmem).2 hsub.1

private lemma not_isChain_gt_head_of_infix {α : Type*} [LinearOrder α] {r : List α}
    (hc : r.IsChain (· > ·)) (hr : r ≠ []) {a b : α} (hinf : [a, b] <:+: r) :
    b < r.head hr := by
  rcases hinf with ⟨p, q, hpq⟩
  have hpq' : p ++ a :: b :: q = r := by simpa [List.append_assoc] using hpq
  have hsub := hc.suffix ⟨p, hpq'⟩
  rw [List.isChain_cons_cons] at hsub
  exact lt_of_lt_of_le hsub.1 (isChain_gt_bounds hc hr (hpq' ▸ by simp)).2

private lemma existsUnique_idx_between_of_isChain_gt {α : Type*} [LinearOrder α]
    {r : List α} (hc : r.IsChain (· > ·)) (hr : r ≠ []) {v : α}
    (hmin : r.getLast hr < v) (hmax : v < r.head hr) (hv : v ∉ r) :
    ∃! k : ℕ, ∃ hk : k + 1 < r.length, r[k + 1] < v ∧ v < r[k] := by
  induction r with
  | nil => exact absurd rfl hr
  | cons a l ih => cases l with
    | nil =>
      simp only [List.getLast_singleton, List.head_cons] at hmin hmax
      exact absurd (hmin.trans hmax) (lt_irrefl _)
    | cons b xs =>
      rw [List.isChain_cons_cons] at hc
      have hne_vb : v ≠ b := fun h ↦ hv (by simp [h])
      rcases lt_or_gt_of_ne hne_vb with hvb | hbv
      · have hmin' : (b :: xs).getLast (List.cons_ne_nil b xs) < v := by
          simpa [List.getLast_cons_cons] using hmin
        obtain ⟨k, ⟨hk, hlt1, hlt2⟩, hkuniq⟩ :=
          ih hc.2 (List.cons_ne_nil b xs) hmin' hvb fun h ↦ hv (List.mem_cons_of_mem _ h)
        refine ⟨k + 1, ⟨Nat.succ_lt_succ hk, hlt1, hlt2⟩, ?_⟩
        intro k' ⟨hk'len, hk'1, hk'2⟩
        cases k' with
        | zero =>
          simp only [Nat.zero_add, List.getElem_cons_succ] at hk'1
          exact absurd (hvb.trans hk'1) (lt_irrefl _)
        | succ k'' =>
          exact congrArg Nat.succ (hkuniq k'' ⟨Nat.lt_of_succ_lt_succ hk'len, hk'1, hk'2⟩)
      · refine ⟨0, ⟨by simp, by simp [hbv], by simpa using hmax⟩, ?_⟩
        intro k' ⟨hk'len, _, hk'2⟩
        cases k' with
        | zero => rfl
        | succ k'' =>
          have hk'' : k'' < (b :: xs).length := Nat.lt_of_succ_lt (by simpa using hk'len)
          have hle_b := (isChain_gt_bounds hc.2 (List.cons_ne_nil b xs) (List.getElem_mem hk'')).2
          exact absurd ((lt_of_le_of_lt hle_b hbv).trans hk'2) (lt_irrefl _)

end Helpers

section PermRuns

variable {n : ℕ}

/-- The list of maximal contiguous descending runs of `π : Perm (Fin n)`. -/
def descRuns (π : Perm (Fin n)) : List (List (Fin n)) := splitDescRuns π.toWord
/-- Definitional equality for `descRuns`. -/
theorem descRuns_def (π : Perm (Fin n)) : descRuns π = splitDescRuns π.toWord := rfl
/-- Flattening `(descRuns π)` recovers `π.toWord`. -/
@[simp, grind =] theorem flatten_descRuns (π : Perm (Fin n)) : (descRuns π).flatten = π.toWord :=
  flatten_splitDescRuns π.toWord
/-- `(descRuns π)` is empty iff `n = 0`. -/
@[simp, grind =] theorem descRuns_eq_nil_iff (π : Perm (Fin n)) : descRuns π = [] ↔ n = 0 := by
  rw [descRuns_def, splitDescRuns_eq_nil_iff, ← List.length_eq_zero_iff, length_toWord]
/-- Every permutation on `Fin 0` has no descending runs. -/
@[simp, grind =] theorem descRuns_zero (π : Perm (Fin 0)) : descRuns π = [] :=
  (descRuns_eq_nil_iff π).mpr rfl
/-- Every descending run of `π` is nonempty. -/
theorem ne_nil_of_mem_descRuns {π : Perm (Fin n)} {r : List (Fin n)} (hr : r ∈ descRuns π) :
    r ≠ [] := ne_nil_of_mem_splitDescRuns hr
/-- Every descending run of `π` is strictly decreasing. -/
theorem isChain_gt_of_mem_descRuns {π : Perm (Fin n)} {r : List (Fin n)}
    (hr : r ∈ descRuns π) : r.IsChain (· > ·) := isChain_gt_of_mem_splitDescRuns hr
/-- Adjacent descending runs `r₁, r₂` of `π` satisfy `r₁.getLast < r₂.head`. -/
theorem isChain_descRuns (π : Perm (Fin n)) :
    (descRuns π).IsChain (fun r₁ r₂ ↦ ∀ h₁ h₂, r₁.getLast h₁ < r₂.head h₂) :=
  isChain_splitDescRuns_of_nodup π.nodup_toWord
/-- The list `(descRuns π)` has no duplicate runs. -/
theorem nodup_descRuns (π : Perm (Fin n)) : (descRuns π).Nodup :=
  nodup_of_nodup_flatten (by simpa using π.nodup_toWord) fun _ h ↦ ne_nil_of_mem_descRuns h
/-- Every element `v : Fin n` belongs to some descending run of `π`. -/
theorem exists_mem_descRuns (π : Perm (Fin n)) (v : Fin n) : ∃ r ∈ descRuns π, v ∈ r :=
  List.mem_flatten.mp (by simp [π.mem_toWord v])
/-- Two descending runs of `π` sharing an element are equal. -/
theorem eq_of_mem_descRuns (π : Perm (Fin n)) {r₁ r₂ : List (Fin n)}
    (hr₁ : r₁ ∈ descRuns π) (hr₂ : r₂ ∈ descRuns π) {v : Fin n}
    (hv₁ : v ∈ r₁) (hv₂ : v ∈ r₂) : r₁ = r₂ :=
  unique_mem_of_nodup_flatten (by simpa using π.nodup_toWord) hr₁ hr₂ hv₁ hv₂
/-- Two descending runs of `π` with the same `Finset` of elements are equal. -/
theorem eq_of_toFinset_eq_of_mem_descRuns {π : Perm (Fin n)} {r₁ r₂ : List (Fin n)}
    (hr₁ : r₁ ∈ descRuns π) (hr₂ : r₂ ∈ descRuns π) (hset : r₁.toFinset = r₂.toFinset) :
    r₁ = r₂ :=
  eq_of_isChain_gt_of_mem_iff (isChain_gt_of_mem_descRuns hr₁)
    (isChain_gt_of_mem_descRuns hr₂) fun x ↦ by
      simpa only [List.mem_toFinset] using Finset.ext_iff.mp hset x

/-- The list of maximal contiguous ascending runs of `π : Perm (Fin n)`. -/
def ascRuns (π : Perm (Fin n)) : List (List (Fin n)) := splitAscRuns π.toWord
/-- Definitional equality for `ascRuns`. -/
theorem ascRuns_def (π : Perm (Fin n)) : ascRuns π = splitAscRuns π.toWord := rfl
/-- Flattening `(ascRuns π)` recovers `π.toWord`. -/
@[simp, grind =] theorem flatten_ascRuns (π : Perm (Fin n)) : (ascRuns π).flatten = π.toWord :=
  flatten_splitAscRuns π.toWord
/-- Every ascending run of `π` is nonempty. -/
theorem ne_nil_of_mem_ascRuns {π : Perm (Fin n)} {r : List (Fin n)} (hr : r ∈ ascRuns π) :
    r ≠ [] := ne_nil_of_mem_splitAscRuns hr
/-- Every ascending run of `π` is strictly increasing. -/
theorem isChain_lt_of_mem_ascRuns {π : Perm (Fin n)} {r : List (Fin n)}
    (hr : r ∈ ascRuns π) : r.IsChain (· < ·) := isChain_lt_of_mem_splitAscRuns hr
/-- Adjacent ascending runs `r₁, r₂` of `π` satisfy `r₂.head < r₁.getLast`. -/
theorem isChain_ascRuns (π : Perm (Fin n)) :
    (ascRuns π).IsChain (fun r₁ r₂ ↦ ∀ h₁ h₂, r₂.head h₂ < r₁.getLast h₁) :=
  isChain_splitAscRuns_of_nodup π.nodup_toWord
/-- Reversal duality: ascending runs of `π * Fin.revPerm` are reversed descending runs. -/
theorem ascRuns_mul_revPerm (π : Perm (Fin n)) :
    ascRuns (π * Fin.revPerm) = (descRuns π).reverse.map List.reverse := by
  rw [ascRuns_def, toWord_mul_revPerm, splitAscRuns_reverse, descRuns_def]
/-- Reversal duality: descending runs of `π * Fin.revPerm` are reversed ascending runs. -/
theorem descRuns_mul_revPerm (π : Perm (Fin n)) :
    descRuns (π * Fin.revPerm) = (ascRuns π).reverse.map List.reverse := by
  rw [descRuns_def, toWord_mul_revPerm, splitDescRuns_reverse, ascRuns_def]

/-- Sort the ascending runs of `π` in increasing order of their minimal elements. -/
def runsort (π : Perm (Fin n)) : Perm (Fin n) :=
  ofWord (runSortList π.toWord) ((perm_runSortList π.toWord).trans π.perm_toWord_finRange)
/-- Definitional equality for `runsort`. -/
theorem runsort_def (π : Perm (Fin n)) :
    runsort π = ofWord (runSortList π.toWord)
      ((perm_runSortList π.toWord).trans π.perm_toWord_finRange) := rfl
/-- The one-line word of `(runsort π)` equals `runSortList π.toWord`. -/
@[simp, grind =] theorem toWord_runsort (π : Perm (Fin n)) :
    (runsort π).toWord = runSortList π.toWord := toWord_ofWord _ _
/-- Every permutation on `Fin 0` is fixed by `runsort`. -/
@[simp, grind =] theorem runsort_zero (π : Perm (Fin 0)) : runsort π = 1 := Subsingleton.elim _ _
/-- Every permutation on `Fin 1` is fixed by `runsort`. -/
@[simp, grind =] theorem runsort_one (π : Perm (Fin 1)) : runsort π = 1 := Subsingleton.elim _ _

end PermRuns

section RunSets

variable {n : ℕ}

private lemma infix_pair_mem_descRuns_of_lt {π : Perm (Fin n)} {l₁ l₂ : List (Fin n)}
    {a b : Fin n} (hflat : (descRuns π).flatten = l₁ ++ a :: b :: l₂) (hlt : b < a) :
    ∃ r ∈ descRuns π, [a, b] <:+: r := by
  rcases flatten_eq_infix_pair_cases (fun _ h ↦ ne_nil_of_mem_descRuns h) hflat with
      h | ⟨r₁, r₂, hsub, h₁, h₂, rfl, rfl⟩
  · exact h
  · exact absurd (hlt.trans (List.isChain_pair.mp ((isChain_descRuns π).infix hsub) h₁ h₂))
      (lt_irrefl _)

private lemma infix_runs_of_le {π : Perm (Fin n)} {l₁ l₂ : List (Fin n)}
    {a b : Fin n} (hflat : (descRuns π).flatten = l₁ ++ a :: b :: l₂) (hle : a ≤ b) :
    ∃ r₁ r₂ : List (Fin n),
      [r₁, r₂] <:+: descRuns π ∧ ∃ h₁ h₂, r₁.getLast h₁ = a ∧ r₂.head h₂ = b := by
  rcases flatten_eq_infix_pair_cases (fun _ h ↦ ne_nil_of_mem_descRuns h) hflat with
      ⟨r, hr, ⟨p, q, hpq⟩⟩ | h
  · have hpq' : p ++ a :: b :: q = r := by simpa [List.append_assoc] using hpq
    have hsub := (isChain_gt_of_mem_descRuns hr).suffix ⟨p, hpq'⟩
    exact absurd (List.isChain_cons_cons.mp hsub).1 (not_lt_of_ge hle)
  · exact h

private lemma descRuns_flatten_eq_take_drop (π : Perm (Fin n)) {i : Fin n} (hi : i.val + 1 < n) :
    (descRuns π).flatten =
      π.toWord.take i.val ++ π i :: π ⟨i.val + 1, hi⟩ :: π.toWord.drop (i.val + 2) := by
  have hlen : i.val + 1 < π.toWord.length := by simpa using hi
  rw [flatten_descRuns]
  simpa [getElem_toWord] using list_eq_take_cons_cons_drop hlen

private lemma card_toFinset_filterMap_descRuns {π : Perm (Fin n)}
    (f : List (Fin n) → Option (Fin n)) (hf : ∀ r ∈ descRuns π, ∃ x ∈ r, f r = some x) :
    ((descRuns π).filterMap f).toFinset.card = (descRuns π).length := by
  have haux : ∀ L : List (List (Fin n)), L.flatten.Nodup →
      (∀ r ∈ L, ∃ x ∈ r, f r = some x) →
      (L.filterMap f).Nodup ∧ (L.filterMap f).length = L.length := by
    intro L hnd hL
    induction L with
    | nil => simp
    | cons r rs ih =>
      rw [List.flatten_cons, List.nodup_append] at hnd
      obtain ⟨x, hxr, hfr⟩ := hL r List.mem_cons_self
      obtain ⟨ih_nd, ih_len⟩ := ih hnd.2.1 fun s hs ↦ hL s (List.mem_cons_of_mem _ hs)
      rw [List.filterMap_cons, hfr]
      refine ⟨List.nodup_cons.mpr ⟨fun hmem ↦ ?_, ih_nd⟩, by simp [ih_len]⟩
      rcases List.mem_filterMap.mp hmem with ⟨s, hs, hfs⟩
      obtain ⟨y, hys, hfs'⟩ := hL s (List.mem_cons_of_mem _ hs)
      rw [hfs'] at hfs; have hxy := Option.some.inj hfs; subst hxy
      exact hnd.2.2 y hxr y (List.mem_flatten.mpr ⟨s, hs, hys⟩) rfl
  obtain ⟨hnd, hlen⟩ := haux (descRuns π) (by simpa using π.nodup_toWord) hf
  rw [List.toFinset_card_of_nodup hnd, hlen]

/-- The set of descending runs of `π : Perm (Fin n)`, viewed as `Finset (Fin n)`s. -/
def descRunSet (π : Perm (Fin n)) : Finset (Finset (Fin n)) :=
  ((descRuns π).map List.toFinset).toFinset
/-- Definitional equality for `descRunSet`. -/
theorem descRunSet_def (π : Perm (Fin n)) :
    descRunSet π = ((descRuns π).map List.toFinset).toFinset := rfl
/-- Membership characterization for `descRunSet`. -/
@[simp, grind =] theorem mem_descRunSet_iff (π : Perm (Fin n)) (s : Finset (Fin n)) :
    s ∈ descRunSet π ↔ ∃ r ∈ descRuns π, r.toFinset = s := by simp [descRunSet_def]

/-- The finset of run tops (maximal / head elements of descending runs) of `π`. -/
def runTopSet (π : Perm (Fin n)) : Finset (Fin n) := ((descRuns π).filterMap List.head?).toFinset
/-- Definitional equality for `runTopSet`. -/
theorem runTopSet_def (π : Perm (Fin n)) :
    runTopSet π = ((descRuns π).filterMap List.head?).toFinset := rfl
/-- Existential characterization of `v ∈ runTopSet π` via descending runs. -/
theorem mem_runTopSet_iff_exists (π : Perm (Fin n)) (v : Fin n) :
    v ∈ runTopSet π ↔
      ∃ (r : List (Fin n)) (hr : r ∈ descRuns π), r.head (ne_nil_of_mem_descRuns hr) = v := by
  simp only [runTopSet_def, List.mem_toFinset, List.mem_filterMap]
  refine ⟨?_, fun ⟨r, hr, h⟩ ↦ ⟨r, hr, h ▸ List.head?_eq_some_head _⟩⟩
  rintro ⟨r, hr, hhead⟩
  rw [List.head?_eq_some_head (ne_nil_of_mem_descRuns hr), Option.some.injEq] at hhead
  exact ⟨r, hr, hhead⟩

/-- The finset of run bottoms (minimal / last elements of descending runs) of `π`. -/
def runBottomSet (π : Perm (Fin n)) : Finset (Fin n) :=
  ((descRuns π).filterMap List.getLast?).toFinset
/-- Definitional equality for `runBottomSet`. -/
theorem runBottomSet_def (π : Perm (Fin n)) :
    runBottomSet π = ((descRuns π).filterMap List.getLast?).toFinset := rfl
/-- Existential characterization of `v ∈ runBottomSet π` via descending runs. -/
theorem mem_runBottomSet_iff_exists (π : Perm (Fin n)) (v : Fin n) :
    v ∈ runBottomSet π ↔
      ∃ (r : List (Fin n)) (hr : r ∈ descRuns π),
        r.getLast (ne_nil_of_mem_descRuns hr) = v := by
  simp only [runBottomSet_def, List.mem_toFinset, List.mem_filterMap]
  refine ⟨?_, fun ⟨r, hr, h⟩ ↦ ⟨r, hr, h ▸ List.getLast?_eq_some_getLast _⟩⟩
  rintro ⟨r, hr, hlast⟩
  rw [List.getLast?_eq_some_getLast (ne_nil_of_mem_descRuns hr), Option.some.injEq] at hlast
  exact ⟨r, hr, hlast⟩

/-- `v` is a run bottom of `π` if and only if `π⁻¹(v)` is not a descent position of `π`. -/
theorem mem_runBottomSet_iff (π : Perm (Fin n)) (v : Fin n) :
    v ∈ runBottomSet π ↔ ¬ π.IsDescentAt (π.symm v) := by
  rw [mem_runBottomSet_iff_exists, isDescentAt_iff]
  let i : Fin n := π.symm v
  have hpi : π i = v := π.apply_symm_apply v
  change (∃ (r : List (Fin n)) (hr : r ∈ descRuns π),
      r.getLast (ne_nil_of_mem_descRuns hr) = v) ↔
    ¬ ∃ h : i.val + 1 < n, π ⟨i.val + 1, h⟩ < π i
  by_cases hi : i.val + 1 < n
  · have hflat := descRuns_flatten_eq_take_drop π hi; rw [hpi] at hflat
    constructor
    · rintro ⟨r, hr, rfl⟩ ⟨_, hlt⟩; rw [hpi] at hlt
      obtain ⟨r', hr', hinf⟩ := infix_pair_mem_descRuns_of_lt hflat hlt
      have hr'_eq := eq_of_mem_descRuns π hr' hr (hinf.subset List.mem_cons_self)
        (List.getLast_mem (ne_nil_of_mem_descRuns hr))
      subst hr'_eq
      exact lt_irrefl _ (not_isChain_gt_getLast_of_infix (isChain_gt_of_mem_descRuns hr) _ hinf)
    · intro hnot; push Not at hnot
      obtain ⟨r₁, _, ⟨p, q, hpq⟩, _, _, ha, _⟩ := infix_runs_of_le hflat (hpi ▸ hnot hi)
      exact ⟨r₁, by simp [← hpq], ha⟩
  · refine ⟨fun _ ⟨h, _⟩ ↦ hi h, fun _ ↦ ?_⟩
    have hn_pos : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
    have hi_last : i.val = n - 1 := by omega
    have hruns_ne : descRuns π ≠ [] := by rw [ne_eq, descRuns_eq_nil_iff]; omega
    have hlast_run := List.getLast_mem hruns_ne
    refine ⟨(descRuns π).getLast hruns_ne, hlast_run, ?_⟩
    have hflat_ne : (descRuns π).flatten ≠ [] := by
      rw [flatten_descRuns, ne_eq, List.eq_nil_iff_length_eq_zero, length_toWord]; omega
    rw [← List.getLast_flatten_eq_getLast_getLast hflat_ne (ne_nil_of_mem_descRuns hlast_run),
      List.getLast_eq_getElem]; simp_rw [flatten_descRuns]; rw [getElem_toWord]
    simp [← hi_last, i, hpi]

/-- `v` is a run top of `π` if and only if `π⁻¹(v) = 0` or `π⁻¹(v) - 1` is not a descent
position of `π`. -/
theorem mem_runTopSet_iff (π : Perm (Fin n)) (v : Fin n) :
    v ∈ runTopSet π ↔ (π.symm v).val = 0 ∨ ∃ h : 0 < (π.symm v).val, ¬ π.IsDescentAt
      ⟨(π.symm v).val - 1, Nat.lt_trans (Nat.sub_lt h Nat.zero_lt_one) (π.symm v).isLt⟩ := by
  rw [mem_runTopSet_iff_exists]
  let i : Fin n := π.symm v
  have hpi : π i = v := π.apply_symm_apply v
  change (∃ (r : List (Fin n)) (hr : r ∈ descRuns π),
      r.head (ne_nil_of_mem_descRuns hr) = v) ↔
    i.val = 0 ∨ ∃ h : 0 < i.val,
      ¬ π.IsDescentAt ⟨i.val - 1, Nat.lt_trans (Nat.sub_lt h Nat.zero_lt_one) i.isLt⟩
  rcases Nat.eq_zero_or_pos i.val with hi0 | hipos
  · refine ⟨fun _ ↦ Or.inl hi0, fun _ ↦ ?_⟩
    have hn_pos : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
    have hruns_ne : descRuns π ≠ [] := by rw [ne_eq, descRuns_eq_nil_iff]; omega
    have hhead_run := List.head_mem hruns_ne
    refine ⟨(descRuns π).head hruns_ne, hhead_run, ?_⟩
    have hflat_ne : (descRuns π).flatten ≠ [] := by
      rw [flatten_descRuns, ne_eq, List.eq_nil_iff_length_eq_zero, length_toWord]; omega
    rw [← List.head_flatten_eq_head_head hflat_ne (ne_nil_of_mem_descRuns hhead_run),
      List.head_eq_getElem]; simp_rw [flatten_descRuns]; rw [getElem_toWord]
    simpa [show (⟨0, hn_pos⟩ : Fin n) = i from Fin.ext hi0.symm] using hpi
  · let j : Fin n := ⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩
    have hj_lt : j.val + 1 < n := by simp [j, Nat.sub_add_cancel hipos]
    have hjsucc : (⟨j.val + 1, hj_lt⟩ : Fin n) = i :=
      Fin.ext (by simp [j, Nat.sub_add_cancel hipos])
    have hflat := descRuns_flatten_eq_take_drop π hj_lt; rw [hjsucc, hpi] at hflat
    constructor
    · rintro ⟨r, hr, rfl⟩; refine Or.inr ⟨hipos, ?_⟩; rw [isDescentAt_iff]
      rintro ⟨_, hlt⟩; rw [hjsucc, hpi] at hlt
      obtain ⟨r', hr', hinf⟩ := infix_pair_mem_descRuns_of_lt hflat hlt
      have hr'_eq := eq_of_mem_descRuns π hr' hr (hinf.subset (by simp))
        (List.head_mem (ne_nil_of_mem_descRuns hr))
      subst hr'_eq
      exact lt_irrefl _ (not_isChain_gt_head_of_infix (isChain_gt_of_mem_descRuns hr) _ hinf)
    · rintro (hi0 | ⟨_, hnot⟩)
      · omega
      · rw [isDescentAt_iff] at hnot; push Not at hnot
        have hle := hnot hj_lt; rw [hjsucc, hpi] at hle
        obtain ⟨_, r₂, ⟨p, q, hpq⟩, _, _, _, hb⟩ := infix_runs_of_le hflat hle
        exact ⟨r₂, by simp [← hpq], hb⟩

/-- The number of run tops equals the number of descending runs. -/
theorem card_runTopSet (π : Perm (Fin n)) : (runTopSet π).card = (descRuns π).length :=
  card_toFinset_filterMap_descRuns List.head? fun r hr ↦
    ⟨r.head (ne_nil_of_mem_descRuns hr), List.head_mem _, List.head?_eq_some_head _⟩
/-- The number of run bottoms equals the number of descending runs. -/
theorem card_runBottomSet (π : Perm (Fin n)) : (runBottomSet π).card = (descRuns π).length :=
  card_toFinset_filterMap_descRuns List.getLast? fun r hr ↦
    ⟨r.getLast (ne_nil_of_mem_descRuns hr), List.getLast_mem _, List.getLast?_eq_some_getLast _⟩
/-- The run-bottom set and run-top set of `π` have equal cardinality. -/
theorem card_runBottomSet_eq_card_runTopSet (π : Perm (Fin n)) :
    (runBottomSet π).card = (runTopSet π).card := by rw [card_runBottomSet, card_runTopSet]
/-- The number of descending runs in `(descRunSet π)` equals `(descRuns π).length`. -/
theorem card_descRunSet (π : Perm (Fin n)) : (descRunSet π).card = (descRuns π).length := by
  rw [descRunSet_def, List.toFinset_card_of_nodup, List.length_map]
  exact (nodup_descRuns π).map_on
    fun _ hr₁ _ hr₂ hset ↦ eq_of_toFinset_eq_of_mem_descRuns hr₁ hr₂ hset

end RunSets

section RunLookup

variable {n : ℕ}

/-- The unique descending run of `π` containing `v`. -/
def descRunOf (π : Perm (Fin n)) (v : Fin n) : List (Fin n) :=
  ((descRuns π).find? fun r ↦ decide (v ∈ r)).getD []
/-- Definitional equality for `descRunOf`. -/
theorem descRunOf_def (π : Perm (Fin n)) (v : Fin n) :
    descRunOf π v = ((descRuns π).find? fun r ↦ decide (v ∈ r)).getD [] := rfl

private lemma find?_descRuns_eq_some (π : Perm (Fin n)) (v : Fin n) :
    ∃ r, ((descRuns π).find? fun r ↦ decide (v ∈ r)) = some r := by
  cases h : (descRuns π).find? fun r ↦ decide (v ∈ r) with
  | none =>
    obtain ⟨r, hr, hv⟩ := exists_mem_descRuns π v
    have hfalse := List.find?_eq_none.mp h r hr; simp [hv] at hfalse
  | some r => exact ⟨r, rfl⟩

/-- `(descRunOf π) v` is a member of `(descRuns π)`. -/
theorem descRunOf_mem_descRuns (π : Perm (Fin n)) (v : Fin n) : descRunOf π v ∈ descRuns π := by
  obtain ⟨r, hr⟩ := find?_descRuns_eq_some π v
  rw [descRunOf_def, hr]; exact List.mem_of_find?_eq_some hr
/-- `v` belongs to `(descRunOf π) v`. -/
theorem mem_descRunOf_self (π : Perm (Fin n)) (v : Fin n) : v ∈ descRunOf π v := by
  obtain ⟨r, hr⟩ := find?_descRuns_eq_some π v
  rw [descRunOf_def, hr]
  exact of_decide_eq_true (List.find?_some (p := fun r ↦ decide (v ∈ r)) hr)
/-- Any descending run of `π` containing `v` equals `(descRunOf π) v`. -/
theorem eq_descRunOf_of_mem {π : Perm (Fin n)} {r : List (Fin n)} {v : Fin n}
    (hr : r ∈ descRuns π) (hv : v ∈ r) : r = descRunOf π v :=
  eq_of_mem_descRuns π hr (descRunOf_mem_descRuns π v) hv (mem_descRunOf_self π v)
/-- Characterization of `(descRunOf π) v = r`. -/
theorem descRunOf_eq_iff {π : Perm (Fin n)} {r : List (Fin n)} {v : Fin n} :
    descRunOf π v = r ↔ r ∈ descRuns π ∧ v ∈ r :=
  ⟨fun h ↦ h ▸ ⟨(descRunOf_mem_descRuns π) v, mem_descRunOf_self π v⟩,
    fun ⟨hr, hv⟩ ↦ (eq_descRunOf_of_mem hr hv).symm⟩
/-- `w` lies in the descending run of `v` iff `w` and `v` have the same descending run. -/
theorem mem_descRunOf_iff (π : Perm (Fin n)) (w v : Fin n) :
    w ∈ descRunOf π v ↔ descRunOf π w = descRunOf π v :=
  ⟨fun hw ↦ (eq_descRunOf_of_mem (descRunOf_mem_descRuns π v) hw).symm,
    fun heq ↦ heq ▸ mem_descRunOf_self π w⟩

/-- The run bottom (minimal element) of the descending run of `π` containing `v`. -/
def runBottomOf (π : Perm (Fin n)) (v : Fin n) : Fin n :=
  (descRunOf π v).getLast (ne_nil_of_mem_descRuns (descRunOf_mem_descRuns π v))
/-- Definitional equality for `runBottomOf`. -/
theorem runBottomOf_def (π : Perm (Fin n)) (v : Fin n) :
    runBottomOf π v =
      (descRunOf π v).getLast (ne_nil_of_mem_descRuns (descRunOf_mem_descRuns π v)) := rfl

/-- The run top (maximal element) of the descending run of `π` containing `v`. -/
def runTopOf (π : Perm (Fin n)) (v : Fin n) : Fin n :=
  (descRunOf π v).head (ne_nil_of_mem_descRuns (descRunOf_mem_descRuns π v))
/-- Definitional equality for `runTopOf`. -/
theorem runTopOf_def (π : Perm (Fin n)) (v : Fin n) :
    runTopOf π v =
      (descRunOf π v).head (ne_nil_of_mem_descRuns (descRunOf_mem_descRuns π v)) := rfl

/-- The run pairing `ρ : RB → RT` sending each run bottom `b` to its corresponding run top. -/
def runPair (π : Perm (Fin n)) (b : Fin n) : Fin n := runTopOf π b
/-- Definitional equality for `runPair`. -/
theorem runPair_def (π : Perm (Fin n)) (b : Fin n) : runPair π b = runTopOf π b := rfl

/-- `(runBottomOf π) v` belongs to `(descRunOf π) v`. -/
theorem runBottomOf_mem_descRunOf (π : Perm (Fin n)) (v : Fin n) :
    runBottomOf π v ∈ descRunOf π v := List.getLast_mem _
/-- `(runTopOf π) v` belongs to `(descRunOf π) v`. -/
theorem runTopOf_mem_descRunOf (π : Perm (Fin n)) (v : Fin n) :
    runTopOf π v ∈ descRunOf π v := List.head_mem _
/-- `(runBottomOf π) v ≤ v`. -/
theorem runBottomOf_le_self (π : Perm (Fin n)) (v : Fin n) : runBottomOf π v ≤ v :=
  (isChain_gt_bounds (isChain_gt_of_mem_descRuns (descRunOf_mem_descRuns π v))
    (ne_nil_of_mem_descRuns (descRunOf_mem_descRuns π v)) (mem_descRunOf_self π v)).1
/-- `v ≤ runTopOf π v`. -/
theorem self_le_runTopOf (π : Perm (Fin n)) (v : Fin n) : v ≤ runTopOf π v :=
  (isChain_gt_bounds (isChain_gt_of_mem_descRuns (descRunOf_mem_descRuns π v))
    (ne_nil_of_mem_descRuns (descRunOf_mem_descRuns π v)) (mem_descRunOf_self π v)).2
/-- `(runBottomOf π) v` lies in `(runBottomSet π)`. -/
theorem runBottomOf_mem_runBottomSet (π : Perm (Fin n)) (v : Fin n) :
    runBottomOf π v ∈ runBottomSet π :=
  (mem_runBottomSet_iff_exists π _).mpr ⟨(descRunOf π) v, descRunOf_mem_descRuns π v, rfl⟩
/-- `(runTopOf π) v` lies in `(runTopSet π)`. -/
theorem runTopOf_mem_runTopSet (π : Perm (Fin n)) (v : Fin n) :
    runTopOf π v ∈ runTopSet π :=
  (mem_runTopSet_iff_exists π _).mpr ⟨(descRunOf π) v, descRunOf_mem_descRuns π v, rfl⟩

/-- `(runBottomOf π) v = v` if and only if `v ∈ runBottomSet π`. -/
theorem runBottomOf_eq_self_iff (π : Perm (Fin n)) (v : Fin n) :
    runBottomOf π v = v ↔ v ∈ runBottomSet π := by
  refine ⟨fun h ↦ h ▸ runBottomOf_mem_runBottomSet π v, fun hv ↦ ?_⟩
  obtain ⟨r, hr, rfl⟩ := (mem_runBottomSet_iff_exists π v).mp hv
  have heq : descRunOf π (r.getLast (ne_nil_of_mem_descRuns hr)) = r :=
    (eq_descRunOf_of_mem hr (List.getLast_mem _)).symm
  simp [runBottomOf_def, heq]

/-- `(runTopOf π) v = v` if and only if `v ∈ runTopSet π`. -/
theorem runTopOf_eq_self_iff (π : Perm (Fin n)) (v : Fin n) :
    runTopOf π v = v ↔ v ∈ runTopSet π := by
  refine ⟨fun h ↦ h ▸ runTopOf_mem_runTopSet π v, fun hv ↦ ?_⟩
  obtain ⟨r, hr, rfl⟩ := (mem_runTopSet_iff_exists π v).mp hv
  have heq : descRunOf π (r.head (ne_nil_of_mem_descRuns hr)) = r :=
    (eq_descRunOf_of_mem hr (List.head_mem _)).symm
  simp [runTopOf_def, heq]

/-- The run top of the run bottom of `v` equals the run top of `v`. -/
@[simp, grind =] theorem runTopOf_runBottomOf (π : Perm (Fin n)) (v : Fin n) :
    runTopOf π (runBottomOf π v) = runTopOf π v := by
  have heq := (mem_descRunOf_iff π _ v).mp (runBottomOf_mem_descRunOf π v)
  simp [runTopOf_def, heq]
/-- The run bottom of the run top of `v` equals the run bottom of `v`. -/
@[simp, grind =] theorem runBottomOf_runTopOf (π : Perm (Fin n)) (v : Fin n) :
    runBottomOf π (runTopOf π v) = runBottomOf π v := by
  have heq := (mem_descRunOf_iff π _ v).mp (runTopOf_mem_descRunOf π v)
  simp [runBottomOf_def, heq]
/-- `(runBottomOf π)` is idempotent. -/
@[simp, grind =] theorem runBottomOf_runBottomOf (π : Perm (Fin n)) (v : Fin n) :
    runBottomOf π (runBottomOf π v) = runBottomOf π v :=
  (runBottomOf_eq_self_iff π _).mpr (runBottomOf_mem_runBottomSet π v)
/-- `(runTopOf π)` is idempotent. -/
@[simp, grind =] theorem runTopOf_runTopOf (π : Perm (Fin n)) (v : Fin n) :
    runTopOf π (runTopOf π v) = runTopOf π v :=
  (runTopOf_eq_self_iff π _).mpr (runTopOf_mem_runTopSet π v)

/-- `(runPair π) b` lies in `(runTopSet π)`. -/
theorem runPair_mem_runTopSet (π : Perm (Fin n)) (b : Fin n) : runPair π b ∈ runTopSet π :=
  runTopOf_mem_runTopSet π b
/-- `runBottomOf` is left-inverse to `runPair` on `(runBottomSet π)`. -/
theorem runBottomOf_runPair {π : Perm (Fin n)} {b : Fin n} (hb : b ∈ runBottomSet π) :
    runBottomOf π (runPair π b) = b := by
  rw [runPair_def, runBottomOf_runTopOf, (runBottomOf_eq_self_iff π b).mpr hb]
/-- `runPair` is left-inverse to `runBottomOf` on `(runTopSet π)`. -/
theorem runPair_runBottomOf {π : Perm (Fin n)} {t : Fin n} (ht : t ∈ runTopSet π) :
    runPair π (runBottomOf π t) = t := by
  rw [runPair_def, runTopOf_runBottomOf, (runTopOf_eq_self_iff π t).mpr ht]

/-- `(descRunOf π) t = [t]` if and only if `t` is both a run top and a run bottom. -/
theorem descRunOf_eq_singleton_iff (π : Perm (Fin n)) (t : Fin n) :
    descRunOf π t = [t] ↔ t ∈ runTopSet π ∩ runBottomSet π := by
  rw [Finset.mem_inter, ← runTopOf_eq_self_iff, ← runBottomOf_eq_self_iff]
  refine ⟨fun h ↦ by simp [runTopOf_def, runBottomOf_def, h], fun ⟨htop, hbot⟩ ↦ ?_⟩
  have hrne := ne_nil_of_mem_descRuns (descRunOf_mem_descRuns π t)
  have hchain := isChain_gt_of_mem_descRuns (descRunOf_mem_descRuns π t)
  cases h : descRunOf π t with
  | nil => exact absurd h hrne
  | cons a l =>
    have ha : a = t := by simpa [runTopOf_def, h] using htop
    subst ha
    cases l with
    | nil => rfl
    | cons b xs =>
      have hch : (a :: b :: xs).IsChain (· > ·) := h ▸ hchain
      have hb_mem : (a :: b :: xs).getLast (List.cons_ne_nil _ _) ∈ b :: xs := by
        rw [List.getLast_cons_cons]; exact List.getLast_mem _
      have hle_b :=
        (isChain_gt_bounds (List.isChain_cons_cons.mp hch).2 (List.cons_ne_nil _ _) hb_mem).2
      have hlt_a := lt_of_le_of_lt hle_b (List.isChain_cons_cons.mp hch).1
      have heq_a : (a :: b :: xs).getLast (List.cons_ne_nil _ _) = a := by
        simpa [runBottomOf_def, h] using hbot
      exact absurd (heq_a ▸ hlt_a) (lt_irrefl _)

/-- `w` belongs to the descending run of `v` iff `w` and `v` have the same run bottom. -/
theorem mem_descRunOf_iff_runBottomOf_eq (π : Perm (Fin n)) (w v : Fin n) :
    w ∈ descRunOf π v ↔ runBottomOf π w = runBottomOf π v := by
  rw [mem_descRunOf_iff]
  refine ⟨fun h ↦ by simp [runBottomOf_def, h], fun h ↦ ?_⟩
  have h1 := ((mem_descRunOf_iff π _ w).mp (runBottomOf_mem_descRunOf π w)).symm
  have h2 := ((mem_descRunOf_iff π _ v).mp (runBottomOf_mem_descRunOf π v)).symm
  rw [h1, h2, h]

/-- `w` belongs to the descending run of `v` iff `w` and `v` have the same run top. -/
theorem mem_descRunOf_iff_runTopOf_eq (π : Perm (Fin n)) (w v : Fin n) :
    w ∈ descRunOf π v ↔ runTopOf π w = runTopOf π v := by
  rw [mem_descRunOf_iff]
  refine ⟨fun h ↦ by simp [runTopOf_def, h], fun h ↦ ?_⟩
  have h1 := ((mem_descRunOf_iff π _ w).mp (runTopOf_mem_descRunOf π w)).symm
  have h2 := ((mem_descRunOf_iff π _ v).mp (runTopOf_mem_descRunOf π v)).symm
  rw [h1, h2, h]

/-- Adjacent descents lie in the same descending run. -/
theorem descRunOf_succ_eq_of_lt {π : Perm (Fin n)} {i : Fin n}
    (hi : i.val + 1 < n) (hlt : π ⟨i.val + 1, hi⟩ < π i) :
    descRunOf π (π ⟨i.val + 1, hi⟩) = descRunOf π (π i) := by
  obtain ⟨r, hr, hinf⟩ := infix_pair_mem_descRuns_of_lt (descRuns_flatten_eq_take_drop π hi) hlt
  exact (eq_descRunOf_of_mem hr (hinf.subset (by simp))).symm.trans
    (eq_descRunOf_of_mem hr (hinf.subset List.mem_cons_self))
/-- Adjacent descents have the same run bottom. -/
theorem runBottomOf_succ_eq_of_lt {π : Perm (Fin n)} {i : Fin n}
    (hi : i.val + 1 < n) (hlt : π ⟨i.val + 1, hi⟩ < π i) :
    runBottomOf π (π ⟨i.val + 1, hi⟩) = runBottomOf π (π i) := by
  have heq := descRunOf_succ_eq_of_lt hi hlt; simp [runBottomOf_def, heq]
/-- Adjacent descents have the same run top. -/
theorem runTopOf_succ_eq_of_lt {π : Perm (Fin n)} {i : Fin n}
    (hi : i.val + 1 < n) (hlt : π ⟨i.val + 1, hi⟩ < π i) :
    runTopOf π (π ⟨i.val + 1, hi⟩) = runTopOf π (π i) := by
  have heq := descRunOf_succ_eq_of_lt hi hlt; simp [runTopOf_def, heq]

private lemma mem_infix_toWord_idx_iff {π : Perm (Fin n)} {l₁ r l₂ : List (Fin n)}
    (hflat : l₁ ++ r ++ l₂ = π.toWord) :
    (∀ (k : ℕ) (hk : k < r.length),
      ∃ hk' : l₁.length + k < n, π ⟨l₁.length + k, hk'⟩ = r[k]) ∧
      (∀ i : Fin n, π i ∈ r →
        ∃ hk : i.val - l₁.length < r.length,
          l₁.length ≤ i.val ∧ r[i.val - l₁.length] = π i) := by
  have hnd : (l₁ ++ r ++ l₂).Nodup := hflat ▸ π.nodup_toWord
  have hdisj₁ := (List.nodup_append.mp (List.nodup_append.mp hnd).1).2.2
  have hdisj₂ := (List.nodup_append.mp hnd).2.2
  have hlen : l₁.length + r.length + l₂.length = n := by
    have h := congrArg List.length hflat
    simp only [List.length_append, length_toWord] at h; exact h
  refine ⟨fun k hk ↦ ⟨by omega, ?_⟩, fun i hi ↦ ?_⟩
  · have hget : π.toWord[l₁.length + k]'(by simp; omega) =
        (l₁ ++ r ++ l₂)[l₁.length + k]'(by simp [List.length_append]; omega) := by simp [hflat]
    rw [getElem_toWord] at hget
    rw [hget, List.getElem_append_left (by simp; omega), List.getElem_append_right (by omega)]
    simp
  · have hlt_len : i.val < (l₁ ++ r ++ l₂).length := by rw [hflat, length_toWord]; exact i.isLt
    have hget : (l₁ ++ r ++ l₂)[i.val]'hlt_len = π i := by
      have h := getElem_toWord π i.val (by simp); simp only [← hflat] at h; exact h
    have hge : l₁.length ≤ i.val := by
      by_contra hlt; push Not at hlt
      have hm : (l₁ ++ r ++ l₂)[i.val]'hlt_len = l₁[i.val] := by
        rw [List.getElem_append_left (by simp; omega), List.getElem_append_left hlt]
      exact hdisj₁ (π i) (by rw [← hget, hm]; exact List.getElem_mem hlt) (π i) hi rfl
    have hlt' : i.val < l₁.length + r.length := by
      by_contra hge2; push Not at hge2
      have hm : (l₁ ++ r ++ l₂)[i.val]'hlt_len =
          l₂[i.val - (l₁.length + r.length)]'(by omega) := by
        rw [List.getElem_append_right (by simp; omega)]; simp
      exact hdisj₂ (π i) (List.mem_append_right _ hi) (π i)
        (by rw [← hget, hm]; exact List.getElem_mem _) rfl
    refine ⟨by omega, hge, ?_⟩
    have hm : (l₁ ++ r ++ l₂)[i.val]'hlt_len = r[i.val - l₁.length]'(by omega) := by
      rw [List.getElem_append_left (by simp; omega), List.getElem_append_right hge]
    exact hm.symm.trans hget

/-- For any descending run `r` of `π` and any `v ∉ r` strictly between `min(r)` and `max(r)`,
there is a unique adjacent descent pair `(i, i + 1)` inside `r` bracketing `v`. -/
theorem existsUnique_descent_between_of_mem_descRuns {π : Perm (Fin n)} {r : List (Fin n)}
    (hr : r ∈ descRuns π) {v : Fin n}
    (hmin : r.getLast (ne_nil_of_mem_descRuns hr) < v)
    (hmax : v < r.head (ne_nil_of_mem_descRuns hr)) (hv : v ∉ r) :
    ∃! i : Fin n, π i ∈ r ∧
      ∃ h : i.val + 1 < n, π ⟨i.val + 1, h⟩ ∈ r ∧ π ⟨i.val + 1, h⟩ < v ∧ v < π i := by
  obtain ⟨p, q, hpq⟩ := List.mem_iff_append.mp hr
  have hflat : p.flatten ++ r ++ q.flatten = π.toWord := by rw [← flatten_descRuns π, hpq]; simp
  obtain ⟨hget, hmem_idx⟩ := mem_infix_toWord_idx_iff hflat
  obtain ⟨k, ⟨hk, hlt1, hlt2⟩, hkuniq⟩ := existsUnique_idx_between_of_isChain_gt
    (isChain_gt_of_mem_descRuns hr) (ne_nil_of_mem_descRuns hr) hmin hmax hv
  obtain ⟨hi_lt, hi_eq⟩ := hget k (Nat.lt_of_succ_lt hk)
  obtain ⟨hsucc_lt, hsucc_eq⟩ := hget (k + 1) hk
  have hsucc_eq' : π ⟨(⟨p.flatten.length + k, hi_lt⟩ : Fin n).val + 1, hsucc_lt⟩ = r[k + 1] :=
    (congrArg π (Fin.ext (Nat.add_assoc _ _ _))).trans hsucc_eq
  refine ⟨⟨p.flatten.length + k, hi_lt⟩, ⟨hi_eq ▸ List.getElem_mem _, hsucc_lt,
    hsucc_eq' ▸ List.getElem_mem _, hsucc_eq' ▸ hlt1, hi_eq ▸ hlt2⟩, ?_⟩
  intro j ⟨hj_mem, hj_lt, hj_succ_mem, hj_hlt1, hj_hlt2⟩
  obtain ⟨_, hj_le, hj_eq⟩ := hmem_idx j hj_mem
  obtain ⟨hj_succ_k_lt, _, hj_succ_eq⟩ := hmem_idx ⟨j.val + 1, hj_lt⟩ hj_succ_mem
  have hsub : (⟨j.val + 1, hj_lt⟩ : Fin n).val - p.flatten.length =
      (j.val - p.flatten.length) + 1 := by dsimp; omega
  have hj_succ_lt' : (j.val - p.flatten.length) + 1 < r.length := hsub ▸ hj_succ_k_lt
  have hj_succ_eq' : r[(j.val - p.flatten.length) + 1]'hj_succ_lt' = π ⟨j.val + 1, hj_lt⟩ := by
    refine Eq.trans ?_ hj_succ_eq; congr 1; exact hsub.symm
  have hk' := hkuniq (j.val - p.flatten.length)
    ⟨hj_succ_lt', hj_succ_eq'.symm ▸ hj_hlt1, hj_eq.symm ▸ hj_hlt2⟩
  exact Fin.ext (by dsimp; omega)

end RunLookup

section RemainingRuns

variable {n : ℕ}

/-- Descending runs of `π : Perm (Fin n)` whose head (run top) is at least `t : ℕ`. -/
def remainingDescRuns (π : Perm (Fin n)) (t : ℕ) : List (List (Fin n)) :=
  (descRuns π).filter fun r ↦
    match r.head? with | some h => decide (t ≤ h.val) | none => false
/-- Definitional equality for `remainingDescRuns`. -/
theorem remainingDescRuns_def (π : Perm (Fin n)) (t : ℕ) :
    remainingDescRuns π t = (descRuns π).filter (fun r ↦
      match r.head? with | some h => decide (t ≤ h.val) | none => false) := rfl
/-- At `t = 0`, all descending runs remain. -/
@[simp, grind =] theorem remainingDescRuns_zero (π : Perm (Fin n)) :
    remainingDescRuns π 0 = descRuns π := by
  rw [remainingDescRuns_def, List.filter_eq_self]
  intro r hr; rw [List.head?_eq_some_head (ne_nil_of_mem_descRuns hr)]; simp
/-- For `n ≤ t`, no descending runs remain. -/
@[simp, grind =] theorem remainingDescRuns_of_le (π : Perm (Fin n)) {t : ℕ} (ht : n ≤ t) :
    remainingDescRuns π t = [] := by
  rw [remainingDescRuns_def, List.filter_eq_nil_iff]
  intro r hr; rw [List.head?_eq_some_head (ne_nil_of_mem_descRuns hr)]
  simp only [decide_eq_true_eq, not_le]; exact Nat.lt_of_lt_of_le (Fin.isLt _) ht
/-- Membership in `(remainingDescRuns π) t`. -/
theorem mem_remainingDescRuns_iff (π : Perm (Fin n)) (t : ℕ) (r : List (Fin n)) :
    r ∈ remainingDescRuns π t ↔ r ∈ descRuns π ∧ ∃ hr : r ≠ [], t ≤ (r.head hr).val := by
  rw [remainingDescRuns_def, List.mem_filter]
  refine ⟨fun ⟨hr, hp⟩ ↦ ?_, fun ⟨hr, hrne, hle⟩ ↦ ⟨hr, ?_⟩⟩
  · have hrne := ne_nil_of_mem_descRuns hr
    rw [List.head?_eq_some_head hrne, decide_eq_true_eq] at hp; exact ⟨hr, hrne, hp⟩
  · rw [List.head?_eq_some_head hrne, decide_eq_true_eq]; exact hle
/-- Every run in `(remainingDescRuns π) t` is nonempty. -/
theorem ne_nil_of_mem_remainingDescRuns {π : Perm (Fin n)} {t : ℕ} {r : List (Fin n)}
    (hr : r ∈ remainingDescRuns π t) : r ≠ [] :=
  ne_nil_of_mem_descRuns ((mem_remainingDescRuns_iff π t r).mp hr).1
/-- `(remainingDescRuns π) t` is duplicate-free. -/
theorem nodup_remainingDescRuns (π : Perm (Fin n)) (t : ℕ) :
    (remainingDescRuns π t).Nodup := (nodup_descRuns π).sublist List.filter_sublist

/-- Consecutive runs `r₁, r₂` in `(remainingDescRuns π) t` satisfy `r₁.getLast < r₂.head`. -/
theorem chain_last_lt_head_remainingDescRuns (π : Perm (Fin n)) (t : ℕ) :
    (remainingDescRuns π t).IsChain (fun r₁ r₂ ↦ ∀ h₁ h₂, r₁.getLast h₁ < r₂.head h₂) := by
  let p : List (Fin n) → Bool := fun r ↦
    match r.head? with | some h => decide (t ≤ h.val) | none => false
  have haux : ∀ L : List (List (Fin n)), (∀ r ∈ L, r ≠ []) →
      L.IsChain (fun r₁ r₂ ↦ ∀ h₁ h₂, r₁.getLast h₁ < r₂.head h₂) →
      (L.filter p).IsChain (fun r₁ r₂ ↦ ∀ h₁ h₂, r₁.getLast h₁ < r₂.head h₂) := by
    intro L hne hc
    induction L with
    | nil => exact .nil
    | cons r rs ih =>
      have ih' := ih (fun s hs ↦ hne s (List.mem_cons_of_mem _ hs)) hc.tail
      by_cases hpr : p r = true
      · rw [List.filter_cons_of_pos hpr, List.isChain_cons]
        refine ⟨fun r₂ hr₂ h₁ h₂ ↦ ?_, ih'⟩
        have hr₂_mem : r₂ ∈ rs.filter p := by
          cases hfilt : rs.filter p with
          | nil => rw [hfilt] at hr₂; simp at hr₂
          | cons a as =>
            rw [hfilt, List.head?_cons] at hr₂
            have ha := Option.some.inj (Option.mem_def.mp hr₂)
            subst ha; exact List.mem_cons_self
        obtain ⟨hr₂_rs, hpr₂⟩ := List.mem_filter.mp hr₂_mem
        cases rs with
        | nil => simp at hr₂_rs
        | cons s rs' =>
          have hsne := hne s (List.mem_cons_of_mem _ List.mem_cons_self)
          have hrs_lt := (List.isChain_cons_cons.mp hc).1 h₁ hsne
          by_cases hps : p s = true
          · rw [List.filter_cons_of_pos hps, List.head?_cons] at hr₂
            have hs_eq := Option.some.inj (Option.mem_def.mp hr₂)
            subst hs_eq; exact hrs_lt
          · have hps' : p s = false := Bool.eq_false_iff.mpr hps
            dsimp only [p] at hps' hpr₂
            rw [List.head?_eq_some_head hsne] at hps'; rw [List.head?_eq_some_head h₂] at hpr₂
            simp only [decide_eq_false_iff_not, not_le] at hps'
            simp only [decide_eq_true_eq] at hpr₂
            exact Fin.lt_def.mpr (lt_of_lt_of_le (lt_trans (Fin.lt_def.mp hrs_lt) hps') hpr₂)
      · rw [List.filter_cons_of_neg hpr]; exact ih'
  exact haux (descRuns π) (fun _ h ↦ ne_nil_of_mem_descRuns h) (isChain_descRuns π)

/-- `descRuns` is injective on `Perm (Fin n)`. -/
theorem descRuns_injective {π₁ π₂ : Perm (Fin n)} (h : descRuns π₁ = descRuns π₂) :
    π₁ = π₂ := by apply toWord_injective; rw [← flatten_descRuns π₁, ← flatten_descRuns π₂, h]

/-- Permutations with the same `descRunSet` have permutation-equivalent `descRuns`. -/
theorem descRuns_perm_of_descRunSet_eq {π₁ π₂ : Perm (Fin n)}
    (hset : descRunSet π₁ = descRunSet π₂) : (descRuns π₁).Perm (descRuns π₂) := by
  refine (List.perm_ext_iff_of_nodup (nodup_descRuns π₁) (nodup_descRuns π₂)).mpr fun r ↦ ?_
  have hdir : ∀ {a b : Perm (Fin n)}, descRunSet a = descRunSet b →
      r ∈ descRuns a → r ∈ descRuns b := fun {a b} hab hr ↦ by
    obtain ⟨r', hr', heq⟩ := (mem_descRunSet_iff b _).mp
      (hab ▸ (mem_descRunSet_iff a _).mpr ⟨r, hr, rfl⟩)
    have hrr' := eq_of_isChain_gt_of_mem_iff (isChain_gt_of_mem_descRuns hr)
      (isChain_gt_of_mem_descRuns hr') fun x ↦ by
        simpa only [List.mem_toFinset] using Finset.ext_iff.mp heq.symm x
    exact hrr' ▸ hr'
  exact ⟨hdir hset, hdir hset.symm⟩

/-- Permutations with the same `descRunSet` have the same `runTopSet`. -/
theorem runTopSet_eq_of_descRunSet_eq {π₁ π₂ : Perm (Fin n)}
    (hset : descRunSet π₁ = descRunSet π₂) : runTopSet π₁ = runTopSet π₂ := by
  ext v; have hperm := descRuns_perm_of_descRunSet_eq hset
  simp only [mem_runTopSet_iff_exists]
  exact ⟨fun ⟨r, hr, h⟩ ↦ ⟨r, hperm.mem_iff.mp hr, h⟩,
    fun ⟨r, hr, h⟩ ↦ ⟨r, hperm.mem_iff.mpr hr, h⟩⟩

/-- Permutations with the same `descRunSet` assign the same descending run to every value. -/
theorem descRunOf_eq_of_descRunSet_eq {π₁ π₂ : Perm (Fin n)}
    (hset : descRunSet π₁ = descRunSet π₂) (v : Fin n) : descRunOf π₁ v = descRunOf π₂ v :=
  eq_descRunOf_of_mem
    ((descRuns_perm_of_descRunSet_eq hset).mem_iff.mp (descRunOf_mem_descRuns π₁ v))
    (mem_descRunOf_self π₁ v)

/-- Permutations with the same `descRunSet` have permutation-equivalent `remainingDescRuns t`. -/
theorem remainingDescRuns_perm_of_descRunSet_eq {π₁ π₂ : Perm (Fin n)}
    (hset : descRunSet π₁ = descRunSet π₂) (t : ℕ) :
    (remainingDescRuns π₁ t).Perm (remainingDescRuns π₂ t) :=
  (descRuns_perm_of_descRunSet_eq hset).filter _

private lemma erase_filter_eq_filter_of_nodup {α : Type*} [BEq α] [LawfulBEq α]
    {L : List α} (hnd : L.Nodup) (p₁ p₂ : α → Bool) {r : α} (hr : r ∈ L)
    (hp₁ : p₁ r = true) (hp₂ : p₂ r = false) (hdiff : ∀ x ∈ L, x ≠ r → p₁ x = p₂ x) :
    (L.filter p₁).erase r = L.filter p₂ := by
  induction L with
  | nil => simp at hr
  | cons a as ih =>
    rw [List.nodup_cons] at hnd
    rcases List.mem_cons.mp hr with rfl | hr_as
    · have hfilt : as.filter p₁ = as.filter p₂ :=
        List.filter_congr fun x hx ↦ hdiff x (List.mem_cons_of_mem _ hx) fun h ↦ hnd.1 (h ▸ hx)
      rw [List.filter_cons_of_pos hp₁, List.filter_cons_of_neg (Bool.eq_false_iff.mp hp₂),
        List.erase_cons_head, hfilt]
    · have hne : a ≠ r := fun h ↦ hnd.1 (h ▸ hr_as)
      have ha_eq : p₁ a = p₂ a := hdiff a List.mem_cons_self hne
      have hih := ih hnd.2 hr_as fun x hx hxr ↦ hdiff x (List.mem_cons_of_mem _ hx) hxr
      cases hp : p₁ a with
      | true =>
        have hp' : p₂ a = true := ha_eq ▸ hp
        rw [List.filter_cons_of_pos hp, List.filter_cons_of_pos hp', List.erase_cons,
          ite_eq_right (by simp [hne]), hih]
      | false =>
        have hp' : p₂ a = false := ha_eq ▸ hp
        rw [List.filter_cons_of_neg (Bool.eq_false_iff.mp hp),
          List.filter_cons_of_neg (Bool.eq_false_iff.mp hp'), hih]

private lemma remainingDescRuns_eq_succ_of_not_mem (π : Perm (Fin n)) {t : ℕ} (ht : t < n)
    (hnot : (⟨t, ht⟩ : Fin n) ∉ runTopSet π) :
    remainingDescRuns π t = remainingDescRuns π (t + 1) := by
  rw [remainingDescRuns_def, remainingDescRuns_def]
  refine List.filter_congr fun r hr ↦ ?_
  have hrne := ne_nil_of_mem_descRuns hr; rw [List.head?_eq_some_head hrne]
  have hval_ne : (r.head hrne).val ≠ t :=
    fun h ↦ hnot ((mem_runTopSet_iff_exists π _).mpr ⟨r, hr, Fin.ext h⟩)
  simp only [decide_eq_decide]; omega

private lemma remainingDescRuns_erase_eq_succ (π : Perm (Fin n)) {t : ℕ} (ht : t < n)
    (hmem : (⟨t, ht⟩ : Fin n) ∈ runTopSet π) :
    (remainingDescRuns π t).erase (descRunOf π ⟨t, ht⟩) = remainingDescRuns π (t + 1) := by
  let v : Fin n := ⟨t, ht⟩
  let r := descRunOf π v
  have hr_head : r.head (ne_nil_of_mem_descRuns (descRunOf_mem_descRuns π v)) = v :=
    (runTopOf_eq_self_iff π v).mpr hmem
  refine erase_filter_eq_filter_of_nodup (nodup_descRuns π) _ _
    (descRunOf_mem_descRuns π v) ?_ ?_ ?_
  · rw [List.head?_eq_some_head (ne_nil_of_mem_descRuns (descRunOf_mem_descRuns π v)), hr_head]
    simp [v]
  · rw [List.head?_eq_some_head (ne_nil_of_mem_descRuns (descRunOf_mem_descRuns π v)), hr_head]
    simp [v]
  · intro x hx hxr
    have hxne := ne_nil_of_mem_descRuns hx; rw [List.head?_eq_some_head hxne]
    have hval_ne : (x.head hxne).val ≠ t := fun h ↦ hxr (eq_descRunOf_of_mem hx (by
      have hv_eq : x.head hxne = ⟨t, ht⟩ := Fin.ext h
      rw [← hv_eq]; exact List.head_mem hxne))
    simp only [decide_eq_decide]; omega

private lemma eq_of_erase_eq_of_idxOf_prev {α : Type*} [BEq α] [LawfulBEq α] {r : α}
    {L₁ L₂ : List α} (hnd₁ : L₁.Nodup) (hnd₂ : L₂.Nodup) (hr₁ : r ∈ L₁) (hr₂ : r ∈ L₂)
    (herase : L₁.erase r = L₂.erase r)
    (hcase : (L₁.idxOf r = 0 ∧ L₂.idxOf r = 0) ∨
      0 < L₁.idxOf r ∧ 0 < L₂.idxOf r ∧
        ∃ (hl₁ : L₁.idxOf r < L₁.length) (hl₂ : L₂.idxOf r < L₂.length),
          L₁[L₁.idxOf r - 1]'(Nat.lt_of_le_of_lt (Nat.sub_le _ _) hl₁) =
            L₂[L₂.idxOf r - 1]'(Nat.lt_of_le_of_lt (Nat.sub_le _ _) hl₂)) :
    L₁ = L₂ := by
  have hl₁ := List.idxOf_lt_length_iff.mpr hr₁; have hl₂ := List.idxOf_lt_length_iff.mpr hr₂
  have he₁ : L₁.erase r = L₁.eraseIdx (L₁.idxOf r) := by
    conv_lhs => enter [2]; rw [← List.getElem_idxOf hl₁]
    exact hnd₁.erase_getElem (L₁.idxOf r) hl₁
  have he₂ : L₂.erase r = L₂.eraseIdx (L₂.idxOf r) := by
    conv_lhs => enter [2]; rw [← List.getElem_idxOf hl₂]
    exact hnd₂.erase_getElem (L₂.idxOf r) hl₂
  have hidx_eq : L₁.idxOf r = L₂.idxOf r := by
    rcases hcase with ⟨h1, h2⟩ | ⟨h₁, h₂, _, _, hprev⟩
    · exact h1.trans h2.symm
    · have hm₁ : L₁.idxOf r - 1 < (L₁.erase r).length := by
        rw [List.length_erase_of_mem hr₁]; omega
      have hm₂ : L₂.idxOf r - 1 < (L₁.erase r).length := by
        rw [herase, List.length_erase_of_mem hr₂]; omega
      have hget₁ : (L₁.erase r)[L₁.idxOf r - 1]'hm₁ =
          L₁[L₁.idxOf r - 1]'(Nat.lt_of_le_of_lt (Nat.sub_le _ _) hl₁) := by
        simp_rw [he₁]; exact List.getElem_eraseIdx_of_lt _ (by omega)
      have hget₂ : (L₁.erase r)[L₂.idxOf r - 1]'hm₂ =
          L₂[L₂.idxOf r - 1]'(Nat.lt_of_le_of_lt (Nat.sub_le _ _) hl₂) := by
        simp_rw [herase, he₂]; exact List.getElem_eraseIdx_of_lt _ (by omega)
      have := (hnd₁.erase r).getElem_inj_iff.mp (hget₁.trans (hprev.trans hget₂.symm)); omega
  have hi₁ : (L₁.erase r).insertIdx (L₁.idxOf r) r = L₁ := by
    rw [he₁]; conv_lhs => arg 3; rw [← List.getElem_idxOf hl₁]
    exact List.insertIdx_eraseIdx_getElem hl₁
  have hi₂ : (L₂.erase r).insertIdx (L₂.idxOf r) r = L₂ := by
    rw [he₂]; conv_lhs => arg 3; rw [← List.getElem_idxOf hl₂]
    exact List.insertIdx_eraseIdx_getElem hl₂
  rw [← hi₁, ← hi₂, herase, hidx_eq]

/-- Reconstruction of a permutation from its set of descending runs and the left-neighbor
run bottom of each run top `t` in `remainingDescRuns t.val`. -/
theorem descRuns_eq_of_same_left_neighbor {π₁ π₂ : Perm (Fin n)}
    (hset : descRunSet π₁ = descRunSet π₂)
    (hleft : ∀ t ∈ runTopSet π₁,
      let L₁ := remainingDescRuns π₁ t.val
      let L₂ := remainingDescRuns π₂ t.val
      let r := descRunOf π₁ t
      (L₁.idxOf r = 0 ∧ L₂.idxOf r = 0) ∨
        0 < L₁.idxOf r ∧ 0 < L₂.idxOf r ∧
          ∃ (hl₁ : L₁.idxOf r < L₁.length) (hl₂ : L₂.idxOf r < L₂.length),
            (L₁[L₁.idxOf r - 1]'(Nat.lt_of_le_of_lt (Nat.sub_le _ _) hl₁)).getLast
              (ne_nil_of_mem_remainingDescRuns (List.getElem_mem _)) =
            (L₂[L₂.idxOf r - 1]'(Nat.lt_of_le_of_lt (Nat.sub_le _ _) hl₂)).getLast
              (ne_nil_of_mem_remainingDescRuns (List.getElem_mem _))) :
    π₁ = π₂ := by
  have hdown : ∀ d : ℕ, d ≤ n → remainingDescRuns π₁ (n - d) = remainingDescRuns π₂ (n - d) := by
    intro d hd
    induction d with
    | zero => simp [remainingDescRuns_of_le]
    | succ d ih =>
      have ht_lt : n - (d + 1) < n := by omega
      have hsucc : n - (d + 1) + 1 = n - d := by omega
      have hnext := ih (by omega)
      let t : Fin n := ⟨n - (d + 1), ht_lt⟩
      have ht_val : t.val = n - (d + 1) := rfl
      by_cases ht : t ∈ runTopSet π₁
      · have ht₂ : t ∈ runTopSet π₂ := runTopSet_eq_of_descRunSet_eq hset ▸ ht
        have hr_eq := descRunOf_eq_of_descRunSet_eq hset t
        have her_eq : (remainingDescRuns π₁ t.val).erase (descRunOf π₁ t) =
            (remainingDescRuns π₂ t.val).erase (descRunOf π₁ t) := by
          rw [ht_val, remainingDescRuns_erase_eq_succ π₁ ht_lt ht, hr_eq,
            remainingDescRuns_erase_eq_succ π₂ ht_lt ht₂, hsucc, hnext]
        have hr_mem₁ : descRunOf π₁ t ∈ remainingDescRuns π₁ t.val := by
          refine (mem_remainingDescRuns_iff π₁ t.val _).mpr ⟨(descRunOf_mem_descRuns π₁) t,
            ne_nil_of_mem_descRuns (descRunOf_mem_descRuns π₁ t), ?_⟩
          have htop : runTopOf π₁ t = t := (runTopOf_eq_self_iff π₁ t).mpr ht
          change t.val ≤ (runTopOf π₁ t).val; rw [htop]
        have hr_mem₂ : descRunOf π₁ t ∈ remainingDescRuns π₂ t.val :=
          (remainingDescRuns_perm_of_descRunSet_eq hset t.val).mem_iff.mp hr_mem₁
        refine ht_val ▸ eq_of_erase_eq_of_idxOf_prev (nodup_remainingDescRuns π₁ t.val)
          (nodup_remainingDescRuns π₂ t.val) hr_mem₁ hr_mem₂ her_eq ?_
        rcases hleft t ht with h0 | ⟨h₁, h₂, hl₁, hl₂, hbot⟩
        · exact Or.inl h0
        · refine Or.inr ⟨h₁, h₂, hl₁, hl₂, ?_⟩
          have hm₁ : (remainingDescRuns π₁ t.val)[(remainingDescRuns π₁ t.val).idxOf
              (descRunOf π₁ t) - 1]'(Nat.lt_of_le_of_lt (Nat.sub_le _ _) hl₁) ∈
              remainingDescRuns π₁ t.val := List.getElem_mem _
          have hm₂ : (remainingDescRuns π₂ t.val)[(remainingDescRuns π₂ t.val).idxOf
              (descRunOf π₁ t) - 1]'(Nat.lt_of_le_of_lt (Nat.sub_le _ _) hl₂) ∈
              remainingDescRuns π₂ t.val := List.getElem_mem _
          have hp₁ := ((mem_remainingDescRuns_iff π₁ t.val _).mp hm₁).1
          have hp₂ := (descRuns_perm_of_descRunSet_eq hset).mem_iff.mpr
            ((mem_remainingDescRuns_iff π₂ t.val _).mp hm₂).1
          exact eq_of_mem_descRuns π₁ hp₁ hp₂ (List.getLast_mem _) (hbot.symm ▸ List.getLast_mem _)
      · have ht₂ : t ∉ runTopSet π₂ := runTopSet_eq_of_descRunSet_eq hset ▸ ht
        rw [remainingDescRuns_eq_succ_of_not_mem π₁ ht_lt ht,
          remainingDescRuns_eq_succ_of_not_mem π₂ ht_lt ht₂, hsucc, hnext]
  have h0 := hdown n le_rfl
  rw [Nat.sub_self, remainingDescRuns_zero, remainingDescRuns_zero] at h0
  exact descRuns_injective h0

end RemainingRuns


section Witnesses

/-- Concrete `Fin 4` witness verifying `descRuns`, `ascRuns`, `runsort`, `runTopSet`,
`runBottomSet`, `runPair`, and `descRunOf_eq_singleton_iff`. -/
theorem runs_witness_fin4 :
    let w : List (Fin 4) := [2, 0, 3, 1]
    have hw : w.Perm (List.finRange 4) := by decide
    let π := Equiv.Perm.ofWord w hw
    descRuns π = [[2, 0], [3, 1]] ∧ ascRuns π = [[2], [0, 3], [1]] ∧
      (runsort π).toWord = [0, 3, 1, 2] ∧ runTopSet π = {2, 3} ∧ runBottomSet π = {0, 1} ∧
      runPair π 0 = 2 ∧ runPair π 1 = 3 ∧
      descRunOf (Equiv.Perm.ofWord ([1, 0, 2, 3] : List (Fin 4)) (by decide)) 2 = [2] := by
  decide

/-- Concrete `Fin 9` witness matching the Coopman–Rubey running example
`52 96 8731 4` (0-indexed `[4, 1, 8, 5, 7, 6, 2, 0, 3]`). -/
theorem runs_witness_fin9 :
    let w : List (Fin 9) := [4, 1, 8, 5, 7, 6, 2, 0, 3]
    have hw : w.Perm (List.finRange 9) := by decide
    let π := Equiv.Perm.ofWord w hw
    descRuns π = [[4, 1], [8, 5], [7, 6, 2, 0], [3]] ∧ runTopSet π = {4, 8, 7, 3} ∧
      runBottomSet π = {1, 5, 0, 3} ∧ runBottomOf π 6 = 0 ∧ runTopOf π 6 = 7 ∧
      runPair π 0 = 7 ∧ runPair π 1 = 4 ∧ runPair π 3 = 3 ∧ runPair π 5 = 8 ∧
      remainingDescRuns π 7 = [[8, 5], [7, 6, 2, 0]] := by
  decide

end Witnesses

end Papers.arxiv_2111_02973
