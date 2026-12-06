module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sofia Simola, David Manlove, "Profile-based
   optimal stable matchings in the Roommates problem", arXiv:2110.02555,
   https://arxiv.org/abs/2110.02555. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_02555.Defs
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Sublists

/-!
# Irving's Algorithm for SRI: Subtables and Phase 1

Subtable definitions, preference-table invariants, and Phase 1 of Irving's algorithm
([Irving1985]; [GusfieldIrving1989], Section 4.2) for the Stable Roommates problem with Incomplete
lists (SRI).

## Main definitions

* `IsSubTable`, `ContainedIn`, `HoldsBlocked`, `IsStableTable`: preference-table invariants.
* `deletePair`, `phase1Step`, `irvingPhase1`: symmetric pair deletion and Irving Phase 1.

## Main results

* `irvingPhase1_spec`: Phase 1 produces a stable table containing every stable matching of `I`.
* `IsStableTable.head_of_last`: in a stable table, first and last choices are inverse bijections.
* `IsStableTable.matched_of_nonempty`: every stable matching contained in a stable table matches
  every agent whose list in the table is nonempty.
* `IsStableTable.matching_of_length_le_one`: a stable table with all list lengths `≤ 1` yields a
  stable matching of `I`.
-/

public section

namespace Papers.arxiv_2110_02555

open SRIInstance

/-! ### List, sublist, and encoding-size helpers -/

/-- A duplicate-free sublist preserves strict `idxOf` ordering. -/
theorem idxOf_lt_of_sublist {α : Type*} [DecidableEq α] {l₁ l₂ : List α}
    (hsub : l₁.Sublist l₂) (hnodup : l₂.Nodup) {a b : α}
    (ha : a ∈ l₁) (hb : b ∈ l₁) (hlt : l₁.idxOf a < l₁.idxOf b) :
    l₂.idxOf a < l₂.idxOf b := by
  induction hsub with
  | slnil => cases ha
  | cons x h ih =>
    have hnodup' := (List.nodup_cons.mp hnodup).2
    have hxa : x ≠ a := fun hEq => (List.nodup_cons.mp hnodup).1 (hEq ▸ h.subset ha)
    have hxb : x ≠ b := fun hEq => (List.nodup_cons.mp hnodup).1 (hEq ▸ h.subset hb)
    simp only [List.idxOf_cons_ne _ hxa, List.idxOf_cons_ne _ hxb]
    exact Nat.succ_lt_succ (ih hnodup' ha hb hlt)
  | cons_cons x h ih =>
    have hnodup' := (List.nodup_cons.mp hnodup).2
    by_cases hxa : x = a
    · subst hxa
      have hxb : x ≠ b := by
        intro hEq; subst hEq; exact Nat.lt_irrefl _ hlt
      simp only [List.idxOf_cons_self, List.idxOf_cons_ne _ hxb]
      exact Nat.zero_lt_succ _
    · have hxb : x ≠ b := by
        intro hEq; subst hEq
        simp only [List.idxOf_cons_self] at hlt
        exact Nat.not_lt_zero _ hlt
      simp only [List.idxOf_cons_ne _ hxa, List.idxOf_cons_ne _ hxb] at hlt ⊢
      have ha' := (List.mem_cons.mp ha).resolve_left (Ne.symm hxa)
      have hb' := (List.mem_cons.mp hb).resolve_left (Ne.symm hxb)
      exact Nat.succ_lt_succ (ih hnodup' ha' hb' (Nat.lt_of_succ_lt_succ hlt))

/-- Two list members with equal `idxOf` are equal. -/
theorem eq_of_idxOf_eq {α : Type*} [DecidableEq α] {l : List α} {a b : α}
    (ha : a ∈ l) (hb : b ∈ l) (heq : l.idxOf a = l.idxOf b) : a = b := by
  have h1 := List.getElem_idxOf (List.idxOf_lt_length_of_mem ha)
  have h2 := List.getElem_idxOf (List.idxOf_lt_length_of_mem hb)
  rw [← h1, ← h2]
  simp only [heq]

/-- Sublist preserves `idxOf` ordering in both directions on a duplicate-free list. -/
theorem idxOf_lt_of_sublist_iff {α : Type*} [DecidableEq α] {l₁ l₂ : List α}
    (hsub : l₁.Sublist l₂) (hnodup : l₂.Nodup) {a b : α}
    (ha : a ∈ l₁) (hb : b ∈ l₁) :
    l₁.idxOf a < l₁.idxOf b ↔ l₂.idxOf a < l₂.idxOf b := by
  constructor
  · exact idxOf_lt_of_sublist hsub hnodup ha hb
  · intro hlt
    by_contra hnot
    have hle : l₁.idxOf b ≤ l₁.idxOf a := Nat.le_of_not_lt hnot
    rcases Nat.lt_or_eq_of_le hle with hba | heq
    · exact Nat.lt_asymm hlt (idxOf_lt_of_sublist hsub hnodup hb ha hba)
    · have hab := eq_of_idxOf_eq hb ha heq
      subst hab
      exact Nat.lt_irrefl _ hlt

/-- The head element of a list has membership and index `0`. -/
theorem head?_eq_some_idxOf_zero {α : Type*} [DecidableEq α] {l : List α} {x : α}
    (h : l.head? = some x) : x ∈ l ∧ l.idxOf x = 0 := by
  cases l with
  | nil => simp at h
  | cons y ys =>
    simp only [List.head?_cons, Option.some.injEq] at h
    subst h
    exact ⟨by simp, by simp⟩

/-- Any element distinct from the head has strictly positive `idxOf`. -/
theorem head?_eq_some_idxOf_pos {α : Type*} [DecidableEq α] {l : List α} {x y : α}
    (hh : l.head? = some x) (hy : y ∈ l) (hne : y ≠ x) : 0 < l.idxOf y := by
  cases l with
  | nil => simp at hh
  | cons z zs =>
    simp only [List.head?_cons, Option.some.injEq] at hh
    subst hh
    rw [List.idxOf_cons_ne _ hne.symm]
    exact Nat.zero_lt_succ _

/-- Any element distinct from the last element of a duplicate-free list has smaller `idxOf`. -/
theorem getLast?_eq_some_idxOf_lt {α : Type*} [DecidableEq α] {l : List α}
    (hnodup : l.Nodup) {x y : α} (hlast : l.getLast? = some x) (hy : y ∈ l) (hne : y ≠ x) :
    l.idxOf y < l.idxOf x := by
  induction l with
  | nil => simp at hlast
  | cons z zs ih =>
    cases zs with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hlast
      subst hlast
      simp only [List.mem_singleton] at hy
      exact absurd hy hne
    | cons w ws =>
      have hlast' : (w :: ws).getLast? = some x := by simpa using hlast
      have hnodup' := (List.nodup_cons.mp hnodup).2
      have hzx : z ≠ x := fun hEq =>
        (List.nodup_cons.mp hnodup).1 (hEq ▸ List.mem_of_getLast? hlast')
      by_cases hzy : z = y
      · subst hzy
        simp only [List.idxOf_cons_self, List.idxOf_cons_ne _ hzx]
        exact Nat.zero_lt_succ _
      · have hy' : y ∈ w :: ws := by
          rcases List.mem_cons.mp hy with rfl | hm
          · exact absurd rfl hzy
          · exact hm
        simp only [List.idxOf_cons_ne _ hzy, List.idxOf_cons_ne _ hzx]
        exact Nat.succ_lt_succ (ih hnodup' hlast' hy')

/-- Filtering preserves the last element when it satisfies the predicate. -/
theorem getLast?_filter_of_mem {α : Type*} {l : List α} {p : α → Bool} {x : α}
    (hlast : l.getLast? = some x) (hp : p x = true) :
    (l.filter p).getLast? = some x := by
  induction l with
  | nil => simp at hlast
  | cons a as ih =>
    cases as with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hlast
      subst hlast
      simp [hp]
    | cons b bs =>
      have hlast' : (b :: bs).getLast? = some x := by simpa using hlast
      have hih := ih hlast'
      have hne : (b :: bs).filter p ≠ [] := by
        intro hnil; rw [hnil] at hih; simp at hih
      rw [List.filter_cons]
      split_ifs
      · rw [List.getLast?_cons_of_ne_nil hne]; exact hih
      · exact hih

/-- Relation between `List.getLastD` and `List.getLast?`. -/
theorem getLastD_eq_getLast?_getD {α : Type*} (l : List α) (d : α) :
    l.getLastD d = l.getLast?.getD d := by
  induction l generalizing d with
  | nil => rfl
  | cons a as ih =>
    cases as with
    | nil => rfl
    | cons b bs =>
      change (b :: bs).getLastD a = (b :: bs).getLast?.getD d
      rw [ih a]
      cases h : (b :: bs).getLast? with
      | none => exact absurd (List.getLast?_eq_none_iff.mp h) (List.cons_ne_nil _ _)
      | some x => rfl

/-- On a nonempty list of naturals, `getLast?` returns `some (getLastD 0)`. -/
theorem getLast?_eq_getLastD {l : List ℕ} (hne : l ≠ []) :
    l.getLast? = some (l.getLastD 0) := by
  cases h : l.getLast? with
  | none => exact absurd (List.getLast?_eq_none_iff.mp h) hne
  | some x =>
    have : l.getLastD 0 = x := by rw [getLastD_eq_getLast?_getD, h]; rfl
    rw [this]

/-! ### Table operations and invariants -/

/-- Total length of all preference lists in a table (strictly decreases on every active step). -/
def totalLen (T : SRIInstance) : ℕ :=
  (T.prefs.map List.length).sum

/-- Every preference list's length is at most `totalLen T`. -/
theorem length_prefList_le_totalLen {T : SRIInstance} {i : ℕ} (hi : i < T.numAgents) :
    (T.prefList i).length ≤ totalLen T := by
  unfold totalLen
  rw [prefList_eq_getElem hi]
  exact List.le_sum_of_mem (List.mem_map.mpr ⟨_, List.getElem_mem hi, rfl⟩)

/-- For any well-formed SRI instance, the sum of preference list lengths is at most `n^2`. -/
theorem totalLen_le_sq {I : SRIInstance} (hwf : I.IsWellFormed) :
    totalLen I ≤ I.numAgents * I.numAgents := by
  have hrow : ∀ l ∈ I.prefs, l.length ≤ I.numAgents := by
    intro l hl
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hl
    have hnodup : I.prefs[i].Nodup := by
      simpa [prefList_eq_getElem hi] using hwf.1 i hi
    have hsub : I.prefs[i].toFinset ⊆ Finset.range I.numAgents := by
      intro j hj
      rw [List.mem_toFinset] at hj
      rw [Finset.mem_range]
      exact (hwf.2.1 i hi j (by simpa [prefList_eq_getElem hi] using hj)).1
    have hcard := Finset.card_le_card hsub
    rw [List.toFinset_card_of_nodup hnodup, Finset.card_range] at hcard
    exact hcard
  have hsum : (I.prefs.map List.length).sum ≤ I.prefs.length * I.numAgents := by
    have := List.sum_le_length_nsmul (I.prefs.map List.length) I.numAgents (by
      intro x hx
      obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hx
      exact hrow l hl)
    simpa [smul_eq_mul] using this
  exact hsum

/-- A pointwise sublist table with at least one strictly shorter row has smaller `totalLen`. -/
theorem totalLen_lt_of_sublist_of_lt {T₁ T₂ : SRIInstance}
    (hlen : T₁.numAgents = T₂.numAgents)
    (hsub : ∀ i < T₁.numAgents, (T₁.prefList i).Sublist (T₂.prefList i))
    {i₀ : ℕ} (hi₀ : i₀ < T₁.numAgents)
    (hlt : (T₁.prefList i₀).length < (T₂.prefList i₀).length) :
    totalLen T₁ < totalLen T₂ := by
  unfold totalLen
  have hsum_le : ∀ (u v : List (List ℕ)), u.length = v.length →
      (∀ i (h1 : i < u.length) (h2 : i < v.length), u[i].length ≤ v[i].length) →
      (u.map List.length).sum ≤ (v.map List.length).sum := by
    intro u
    induction u with
    | nil => intro v hv _; cases v <;> simp_all
    | cons x xs ihu =>
      intro v hv hle_uv
      cases v with
      | nil => simp at hv
      | cons y ys =>
        have htail := ihu ys (by simpa using hv)
          (fun i h1 h2 => hle_uv (i + 1) (Nat.succ_lt_succ h1) (Nat.succ_lt_succ h2))
        have h0 := hle_uv 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
        simp only [List.getElem_cons_zero] at h0
        simp only [List.map_cons, List.sum_cons]
        omega
  have haux : ∀ (l₁ l₂ : List (List ℕ)), l₁.length = l₂.length →
      (∀ i (h1 : i < l₁.length) (h2 : i < l₂.length), l₁[i].length ≤ l₂[i].length) →
      (∃ i, ∃ (h1 : i < l₁.length) (h2 : i < l₂.length), l₁[i].length < l₂[i].length) →
      (l₁.map List.length).sum < (l₂.map List.length).sum := by
    intro l₁
    induction l₁ with
    | nil => intro l₂ _ _ ⟨_, h1, _, _⟩; cases h1
    | cons a as ih =>
      intro l₂ hl hle hex
      cases l₂ with
      | nil => simp at hl
      | cons b bs =>
        have hl' : as.length = bs.length := by simpa using hl
        have hle0 := hle 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
        simp only [List.getElem_cons_zero] at hle0
        have hle' : ∀ i (h1 : i < as.length) (h2 : i < bs.length), as[i].length ≤ bs[i].length :=
          fun i h1 h2 => hle (i + 1) (Nat.succ_lt_succ h1) (Nat.succ_lt_succ h2)
        obtain ⟨i, h1, h2, hlt_i⟩ := hex
        simp only [List.map_cons, List.sum_cons]
        cases i with
        | zero =>
          have := hsum_le as bs hl' hle'
          simp only [List.getElem_cons_zero] at hlt_i
          omega
        | succ i' =>
          have := ih bs hl' hle' ⟨i', Nat.lt_of_succ_lt_succ h1, Nat.lt_of_succ_lt_succ h2, hlt_i⟩
          omega
  have hi₀2 : i₀ < T₂.prefs.length := by
    change i₀ < T₂.numAgents
    rw [← hlen]
    exact hi₀
  refine haux T₁.prefs T₂.prefs hlen (fun i h1 h2 => ?_) ⟨i₀, hi₀, hi₀2, ?_⟩
  · have := (hsub i h1).length_le
    rwa [prefList_eq_getElem h1, prefList_eq_getElem h2] at this
  · rwa [prefList_eq_getElem hi₀, prefList_eq_getElem hi₀2] at hlt

/-- `T` is a symmetric sublist sub-table of `I`. -/
@[expose] def IsSubTable (I T : SRIInstance) : Prop :=
  T.numAgents = I.numAgents ∧
  (∀ i < I.numAgents, (T.prefList i).Sublist (I.prefList i)) ∧
  (∀ i < I.numAgents, ∀ j < I.numAgents, j ∈ T.prefList i ↔ i ∈ T.prefList j)

/-- Matching `M` uses only pairs present in table `T`. -/
@[expose] def ContainedIn (T : SRIInstance) (M : SRIMatching) : Prop :=
  ∀ a < T.numAgents, ∀ b, M.ofPartner a = some b → b ∈ T.prefList a

/-- Every pair `{a, b}` deleted from `I` to `T` is dominated by the last surviving entry of `a`
or of `b`. -/
@[expose] def HoldsBlocked (I T : SRIInstance) : Prop :=
  ∀ a < I.numAgents, ∀ b < I.numAgents, b ∈ I.prefList a → b ∉ T.prefList a →
    (∃ la, (T.prefList a).getLast? = some la ∧ I.Prefers a la b) ∨
    (∃ lb, (T.prefList b).getLast? = some lb ∧ I.Prefers b lb a)

/-- Phase-1 stronger deletion invariant: every pair deleted from `I` to `T` is dominated by a
current Phase-1 proposal held by `a` or by `b`. -/
private def Phase1Deleted (I T : SRIInstance) : Prop :=
  ∀ a < I.numAgents, ∀ b < I.numAgents, b ∈ I.prefList a → b ∉ T.prefList a →
    (∃ p < I.numAgents, (T.prefList p).head? = some a ∧ I.Prefers a p b) ∨
    (∃ p < I.numAgents, (T.prefList p).head? = some b ∧ I.Prefers b p a)

/-- A table `T` is a stable table of `I` ([GusfieldIrving1989], Section 4.2). -/
@[expose] def IsStableTable (I T : SRIInstance) : Prop :=
  IsSubTable I T ∧
  HoldsBlocked I T ∧
  (∀ i < I.numAgents, ∀ j, (T.prefList i).head? = some j → (T.prefList j).getLast? = some i)

/-- Every symmetric sublist sub-table of a well-formed SRI instance is well-formed. -/
theorem IsSubTable.isWellFormed {I T : SRIInstance}
    (hwf : I.IsWellFormed) (hsub : IsSubTable I T) : T.IsWellFormed := by
  refine ⟨fun i hi => ?_, fun i hi j hj => ?_, fun i hi j hj => ?_⟩
  · have hi' : i < I.numAgents := hsub.1 ▸ hi
    exact (hwf.1 i hi').sublist (hsub.2.1 i hi')
  · have hi' : i < I.numAgents := hsub.1 ▸ hi
    have hmem : j ∈ I.prefList i := (hsub.2.1 i hi').subset hj
    have hb := hwf.2.1 i hi' j hmem
    exact ⟨hsub.1.symm ▸ hb.1, hb.2⟩
  · exact hsub.2.2 i (hsub.1 ▸ hi) j (hsub.1 ▸ hj)

/-- Preference in a sub-table agrees with preference in the original instance on surviving pairs. -/
theorem IsSubTable.prefers_iff {I T : SRIInstance}
    (hwf : I.IsWellFormed) (hsub : IsSubTable I T) {a b c : ℕ} (ha : a < I.numAgents) :
    T.Prefers a b c ↔ b ∈ T.prefList a ∧ c ∈ T.prefList a ∧ I.Prefers a b c := by
  unfold Prefers
  constructor
  · rintro ⟨hb, hc, hlt⟩
    have hsub_a := hsub.2.1 a ha
    exact ⟨hb, hc, hsub_a.subset hb, hsub_a.subset hc,
      idxOf_lt_of_sublist hsub_a (hwf.1 a ha) hb hc hlt⟩
  · rintro ⟨hb, hc, _, _, hlt⟩
    exact ⟨hb, hc, (idxOf_lt_of_sublist_iff (hsub.2.1 a ha) (hwf.1 a ha) hb hc).mpr hlt⟩

/-- Symmetrically delete the unordered pair `{u, v}` from table `T`. -/
@[expose] def deletePair (T : SRIInstance) (u v : ℕ) : SRIInstance :=
  ⟨(List.range T.numAgents).map fun i =>
    if i = u then (T.prefList i).filter (fun x => decide (x ≠ v))
    else if i = v then (T.prefList i).filter (fun x => decide (x ≠ u))
    else T.prefList i⟩

theorem deletePair_numAgents (T : SRIInstance) (u v : ℕ) :
    (deletePair T u v).numAgents = T.numAgents := by
  simp [deletePair, numAgents]

theorem deletePair_prefList {T : SRIInstance} {u v i : ℕ} (hi : i < T.numAgents) :
    (deletePair T u v).prefList i =
      if i = u then (T.prefList i).filter (fun x => decide (x ≠ v))
      else if i = v then (T.prefList i).filter (fun x => decide (x ≠ u))
      else T.prefList i := by
  rw [prefList_eq_getElem (by rw [deletePair_numAgents]; exact hi)]
  simp [deletePair]

theorem deletePair_sublist {T : SRIInstance} {u v i : ℕ} (hi : i < T.numAgents) :
    ((deletePair T u v).prefList i).Sublist (T.prefList i) := by
  rw [deletePair_prefList hi]
  split_ifs
  · exact List.filter_sublist
  · exact List.filter_sublist
  · exact List.Sublist.refl _

theorem mem_deletePair_iff {T : SRIInstance} {u v i j : ℕ}
    (hi : i < T.numAgents) (huv : u ≠ v) :
    j ∈ (deletePair T u v).prefList i ↔
      j ∈ T.prefList i ∧ ¬ (i = u ∧ j = v) ∧ ¬ (i = v ∧ j = u) := by
  rw [deletePair_prefList hi]
  by_cases hiu : i = u
  · subst hiu; simp [huv]
  · by_cases hiv : i = v
    · subst hiv; simp [hiu]
    · simp [hiu, hiv]

/-! ### Phase 1: proposal and deletion loop -/

/-- One step of Irving Phase 1: if some agent `i` has first choice `j` whose last choice `k`
differs from `i`, delete the pair `{j, k}`; otherwise keep `T` unchanged. -/
@[expose] def phase1Step (T : SRIInstance) : SRIInstance :=
  match (List.range T.numAgents).find? fun i =>
      match (T.prefList i).head? with
      | none => false
      | some j => decide ((T.prefList j).getLast? ≠ some i) with
  | none => T
  | some i =>
    match (T.prefList i).head? with
    | none => T
    | some j => deletePair T j ((T.prefList j).getLastD 0)

/-- Phase 1 of Irving's algorithm: iterate `phase1Step` for `n^2` steps. -/
@[expose] def irvingPhase1 (I : SRIInstance) : SRIInstance :=
  phase1Step^[I.numAgents * I.numAgents] I

/-- `phase1Step` preserves the agent count and produces a pointwise sublist table. -/
theorem phase1Step_sublist (T : SRIInstance) :
    (phase1Step T).numAgents = T.numAgents ∧
    ∀ i < T.numAgents, ((phase1Step T).prefList i).Sublist (T.prefList i) := by
  unfold phase1Step
  split
  · exact ⟨rfl, fun _ _ => List.Sublist.refl _⟩
  · split
    · exact ⟨rfl, fun _ _ => List.Sublist.refl _⟩
    · exact ⟨deletePair_numAgents _ _ _, fun x hx => deletePair_sublist hx⟩

private theorem phase1Step_inv {I T : SRIInstance} (hwf : I.IsWellFormed)
    (hsub : IsSubTable I T) (hdel : Phase1Deleted I T)
    (hcont : ∀ M, I.IsStable M → ContainedIn T M) :
    let T' := phase1Step T
    IsSubTable I T' ∧ Phase1Deleted I T' ∧ (∀ M, I.IsStable M → ContainedIn T' M) ∧
      (totalLen T' < totalLen T ∨
        ∀ i < I.numAgents, ∀ j, (T.prefList i).head? = some j →
          (T.prefList j).getLast? = some i) := by
  dsimp only
  unfold phase1Step
  cases hfind : (List.range T.numAgents).find? (fun i =>
      match (T.prefList i).head? with
      | none => false
      | some j => decide ((T.prefList j).getLast? ≠ some i)) with
  | none =>
    refine ⟨hsub, hdel, hcont, Or.inr ?_⟩
    intro i hi j hj
    have hnone := List.find?_eq_none.mp hfind i (List.mem_range.mpr (hsub.1 ▸ hi))
    rw [hj] at hnone
    simpa using hnone
  | some i =>
    have hspec := List.find?_some hfind
    have hi_mem : i ∈ List.range T.numAgents := List.mem_of_find?_eq_some hfind
    have hi_lt : i < I.numAgents := hsub.1 ▸ List.mem_range.mp hi_mem
    cases hhead : (T.prefList i).head? with
    | none => rw [hhead] at hspec; simp at hspec
    | some j =>
      dsimp only
      rw [hhead] at hspec ⊢
      dsimp only
      have hne_last : (T.prefList j).getLast? ≠ some i := by simpa using hspec
      have hj_mem : j ∈ T.prefList i := (head?_eq_some_idxOf_zero hhead).1
      have hTwf : T.IsWellFormed := hsub.isWellFormed hwf
      have hj_lt : j < I.numAgents := hsub.1 ▸ (hTwf.2.1 i (hsub.1 ▸ hi_lt) j hj_mem).1
      have hi_in_j : i ∈ T.prefList j := (hsub.2.2 i hi_lt j hj_lt).mp hj_mem
      have hj_ne : T.prefList j ≠ [] := fun hnil => by rw [hnil] at hi_in_j; simp at hi_in_j
      set k := (T.prefList j).getLastD 0
      have hk_last : (T.prefList j).getLast? = some k := getLast?_eq_getLastD hj_ne
      have hk_mem_j : k ∈ T.prefList j := List.mem_of_getLast? hk_last
      have hk_lt : k < I.numAgents := hsub.1 ▸ (hTwf.2.1 j (hsub.1 ▸ hj_lt) k hk_mem_j).1
      have hjk_ne : j ≠ k := ((hTwf.2.1 j (hsub.1 ▸ hj_lt) k hk_mem_j).2).symm
      have hik_ne : i ≠ k := fun hEq => hne_last (hEq ▸ hk_last)
      have hij_ne : i ≠ j := ((hTwf.2.1 i (hsub.1 ▸ hi_lt) j hj_mem).2).symm
      have hpref_j_ik : I.Prefers j i k := by
        have hTpref : T.Prefers j i k :=
          ⟨hi_in_j, hk_mem_j, getLast?_eq_some_idxOf_lt (hTwf.1 j (hsub.1 ▸ hj_lt)) hk_last
            hi_in_j hik_ne⟩
        exact ((hsub.prefers_iff hwf hj_lt).mp hTpref).2.2
      have hsub' : IsSubTable I (deletePair T j k) := by
        refine ⟨by rw [deletePair_numAgents, hsub.1], fun a ha => ?_, fun a ha b hb => ?_⟩
        · exact (deletePair_sublist (hsub.1 ▸ ha)).trans (hsub.2.1 a ha)
        · rw [mem_deletePair_iff (hsub.1 ▸ ha) hjk_ne, mem_deletePair_iff (hsub.1 ▸ hb) hjk_ne,
            hsub.2.2 a ha b hb]
          tauto
      have hi_head' : ((deletePair T j k).prefList i).head? = some j := by
        rw [deletePair_prefList (hsub.1 ▸ hi_lt)]
        simp only [hij_ne, ↓reduceIte, hik_ne]
        exact hhead
      have hdel' : Phase1Deleted I (deletePair T j k) := by
        intro a ha b hb hab_I hab_not
        by_cases hab_T : b ∈ T.prefList a
        · rw [mem_deletePair_iff (hsub.1 ▸ ha) hjk_ne] at hab_not
          have hpair : (a = j ∧ b = k) ∨ (a = k ∧ b = j) := by tauto
          rcases hpair with ⟨haj, hbk⟩ | ⟨hak, hbj⟩
          · rw [haj, hbk]; exact Or.inl ⟨i, hi_lt, hi_head', hpref_j_ik⟩
          · rw [hak, hbj]; exact Or.inr ⟨i, hi_lt, hi_head', hpref_j_ik⟩
        · have hlift : ∀ {u v : ℕ}, u < I.numAgents → v < I.numAgents →
              (∃ p < I.numAgents, (T.prefList p).head? = some u ∧ I.Prefers u p v) →
              ∃ p < I.numAgents,
                ((deletePair T j k).prefList p).head? = some u ∧ I.Prefers u p v := by
            intro u v hu hv ⟨p, hp_lt, hp_head, hp_pref⟩
            by_cases hpj : p = j
            · rw [hpj] at hp_head hp_pref
              by_cases huk : u = k
              · rw [huk] at hp_head
                have hi_lt_idx := getLast?_eq_some_idxOf_lt (hTwf.1 j (hsub.1 ▸ hj_lt))
                  hk_last hi_in_j hik_ne
                rw [(head?_eq_some_idxOf_zero hp_head).2] at hi_lt_idx
                exact absurd hi_lt_idx (Nat.not_lt_zero _)
              · refine ⟨j, hj_lt, ?_, hp_pref⟩
                rw [deletePair_prefList (hsub.1 ▸ hj_lt)]
                simp only [↓reduceIte]
                cases hl : T.prefList j with
                | nil => rw [hl] at hp_head; simp at hp_head
                | cons x xs =>
                  rw [hl] at hp_head
                  have hxu : x = u := by simpa using hp_head
                  subst hxu
                  simp [huk]
            · by_cases hpk : p = k
              · rw [hpk] at hp_head hp_pref
                by_cases huj : u = j
                · rw [huj] at hp_pref ⊢
                  exact ⟨i, hi_lt, hi_head', hpref_j_ik.trans hp_pref⟩
                · refine ⟨k, hk_lt, ?_, hp_pref⟩
                  rw [deletePair_prefList (hsub.1 ▸ hk_lt)]
                  simp only [hjk_ne.symm, ↓reduceIte]
                  cases hl : T.prefList k with
                  | nil => rw [hl] at hp_head; simp at hp_head
                  | cons x xs =>
                    rw [hl] at hp_head
                    have hxu : x = u := by simpa using hp_head
                    subst hxu
                    simp [huj]
              · refine ⟨p, hp_lt, ?_, hp_pref⟩
                rw [deletePair_prefList (hsub.1 ▸ hp_lt)]
                simp [hpj, hpk, hp_head]
          rcases hdel a ha b hb hab_I hab_T with hleft | hright
          · exact Or.inl (hlift ha hb hleft)
          · exact Or.inr (hlift hb ha hright)
      have hcont' : ∀ M, I.IsStable M → ContainedIn (deletePair T j k) M := by
        intro M hM a ha b hab
        have haT : a < T.numAgents := by rw [← deletePair_numAgents T j k]; exact ha
        have hb_T : b ∈ T.prefList a := hcont M hM a haT b hab
        rw [mem_deletePair_iff haT hjk_ne]
        have hno_jk : M.ofPartner j ≠ some k := by
          intro hMjk
          have hacc_ij : I.Acceptable i j :=
            (hwf.acceptable_iff hi_lt).mpr ((hsub.2.1 i hi_lt).subset hj_mem)
          have hpi : I.PrefersOpt i j (M.ofPartner i) := by
            cases hMi : M.ofPartner i with
            | none => exact ⟨hacc_ij.mem_left, trivial⟩
            | some w =>
              have hw_ne_j : w ≠ j := by
                intro hEq; subst hEq
                have := hM.1.symm hMi; rw [hMjk] at this
                exact hik_ne (Option.some.inj this).symm
              have hw_T : w ∈ T.prefList i := hcont M hM i (hsub.1.symm ▸ hi_lt) w hMi
              have hidx0 := (head?_eq_some_idxOf_zero hhead).2
              have hpos := head?_eq_some_idxOf_pos hhead hw_T hw_ne_j
              have hTpref : T.Prefers i j w := ⟨hj_mem, hw_T, by omega⟩
              exact ⟨hacc_ij.mem_left, ((hsub.prefers_iff hwf hi_lt).mp hTpref).2.2⟩
          have hpj : I.PrefersOpt j i (M.ofPartner j) := by
            rw [hMjk]; exact ⟨hacc_ij.mem_right, hpref_j_ik⟩
          exact hM.not_blockingPair ⟨hij_ne, hacc_ij, hpi, hpj⟩
        refine ⟨hb_T, ?_, ?_⟩
        · rintro ⟨haj, hbk⟩; rw [haj, hbk] at hab; exact hno_jk hab
        · rintro ⟨hak, hbj⟩; rw [hak, hbj] at hab; exact hno_jk (hM.1.symm hab)
      have hlt_len : ((deletePair T j k).prefList j).length < (T.prefList j).length := by
        rw [deletePair_prefList (hsub.1 ▸ hj_lt)]
        simp only [↓reduceIte]
        exact List.length_filter_lt_length_iff_exists.mpr ⟨k, hk_mem_j, by simp⟩
      have htot := totalLen_lt_of_sublist_of_lt (deletePair_numAgents T j k)
        (fun x hx => deletePair_sublist (deletePair_numAgents T j k ▸ hx))
        (by rw [deletePair_numAgents, hsub.1]; exact hj_lt) hlt_len
      exact ⟨hsub', hdel', hcont', Or.inl htot⟩

/-- Irving Phase 1 always outputs a stable table containing every stable matching of `I`. -/
theorem irvingPhase1_spec {I : SRIInstance} (hwf : I.IsWellFormed) :
    IsStableTable I (irvingPhase1 I) ∧
      ∀ M, I.IsStable M → ContainedIn (irvingPhase1 I) M := by
  have hiter : ∀ t : ℕ,
      let T := phase1Step^[t] I
      IsSubTable I T ∧ Phase1Deleted I T ∧ (∀ M, I.IsStable M → ContainedIn T M) ∧
        (totalLen T + t ≤ totalLen I ∨
          ∀ i < I.numAgents, ∀ j, (T.prefList i).head? = some j →
            (T.prefList j).getLast? = some i) := by
    intro t
    induction t with
    | zero =>
      refine ⟨⟨rfl, fun _ _ => List.Sublist.refl _, fun i hi j hj => hwf.2.2 i hi j hj⟩,
        fun _ _ _ _ h1 h2 => absurd h1 h2, fun M hM a ha b hab => (hM.1.acceptable hab).mem_left,
        Or.inl (by simp)⟩
    | succ t ih =>
      rw [Function.iterate_succ_apply']
      obtain ⟨hsub, hdel, hcont, hdec⟩ := ih
      obtain ⟨hsub', hdel', hcont', hstep⟩ := phase1Step_inv hwf hsub hdel hcont
      refine ⟨hsub', hdel', hcont', ?_⟩
      have hfix_of : (∀ i < I.numAgents, ∀ j,
          ((phase1Step^[t] I).prefList i).head? = some j →
          ((phase1Step^[t] I).prefList j).getLast? = some i) →
          phase1Step (phase1Step^[t] I) = phase1Step^[t] I := by
        intro hdone_t
        have hstep_eq : ∀ T : SRIInstance,
            (List.range T.numAgents).find? (fun i =>
              match (T.prefList i).head? with
              | none => false
              | some j => decide ((T.prefList j).getLast? ≠ some i)) = none →
            phase1Step T = T := fun T hn => by unfold phase1Step; rw [hn]
        refine hstep_eq (phase1Step^[t] I) ?_
        rw [List.find?_eq_none]
        intro i hi
        have hi' : i < I.numAgents := hsub.1 ▸ List.mem_range.mp hi
        cases hh : ((phase1Step^[t] I).prefList i).head? with
        | none => simp
        | some j => simp [hdone_t i hi' j hh]
      rcases hstep with hlt | hdone
      · rcases hdec with hle | hdone0
        · exact Or.inl (by omega)
        · exfalso
          rw [hfix_of hdone0] at hlt
          exact Nat.lt_irrefl _ hlt
      · rw [hfix_of hdone]
        exact Or.inr hdone
  unfold irvingPhase1
  obtain ⟨hsub, hdel, hcont, hdec⟩ := hiter (I.numAgents * I.numAgents)
  have hdone : ∀ i < I.numAgents, ∀ j,
      ((phase1Step^[I.numAgents * I.numAgents] I).prefList i).head? = some j →
      ((phase1Step^[I.numAgents * I.numAgents] I).prefList j).getLast? = some i := by
    rcases hdec with hle | hd
    · have hsq := totalLen_le_sq hwf
      have hzero : totalLen (phase1Step^[I.numAgents * I.numAgents] I) = 0 := by omega
      intro i hi j hj
      exfalso
      have hpos : 0 < ((phase1Step^[I.numAgents * I.numAgents] I).prefList i).length := by
        cases hl : (phase1Step^[I.numAgents * I.numAgents] I).prefList i with
        | nil => rw [hl] at hj; simp at hj
        | cons _ _ => simp
      have hmem : ((phase1Step^[I.numAgents * I.numAgents] I).prefList i).length ∈
          (phase1Step^[I.numAgents * I.numAgents] I).prefs.map List.length := by
        rw [prefList_eq_getElem (hsub.1.symm ▸ hi)]
        exact List.mem_map.mpr ⟨_, List.getElem_mem _, rfl⟩
      have hle_sum : ((phase1Step^[I.numAgents * I.numAgents] I).prefList i).length ≤
          totalLen (phase1Step^[I.numAgents * I.numAgents] I) := List.le_sum_of_mem hmem
      omega
    · exact hd
  have hblk : HoldsBlocked I (phase1Step^[I.numAgents * I.numAgents] I) := by
    intro a ha b hb hab_I hab_not
    rcases hdel a ha b hb hab_I hab_not with ⟨p, hp, hph, hpref⟩ | ⟨p, hp, hph, hpref⟩
    · exact Or.inl ⟨p, hdone p hp a hph, hpref⟩
    · exact Or.inr ⟨p, hdone p hp b hph, hpref⟩
  exact ⟨⟨hsub, hblk, hdone⟩, hcont⟩

/-! ### Stable-table structural properties -/

/-- In a stable table, `last` and `first` are mutually inverse on active agents. -/
theorem IsStableTable.head_of_last {I T : SRIInstance}
    (hwf : I.IsWellFormed) (hst : IsStableTable I T) {j i : ℕ}
    (hj : j < I.numAgents) (hlast : (T.prefList j).getLast? = some i) :
    (T.prefList i).head? = some j := by
  have hTwf := hst.1.isWellFormed hwf
  let Active := { x : Fin I.numAgents // T.prefList x.val ≠ [] }
  let firstMap : Active → Active := fun ⟨x, hx⟩ =>
    let y := (T.prefList x.val).headD 0
    have hhead : (T.prefList x.val).head? = some y := by
      cases hl : T.prefList x.val with
      | nil => exact absurd hl hx
      | cons a as => simp [y, hl]
    have hy_mem : y ∈ T.prefList x.val := (head?_eq_some_idxOf_zero hhead).1
    have hx_T : x.val < T.numAgents := by rw [hst.1.1]; exact x.isLt
    have hy_lt : y < I.numAgents := by
      rw [← hst.1.1]; exact (hTwf.2.1 x.val hx_T y hy_mem).1
    have hy_ne : T.prefList y ≠ [] := by
      have hxy : x.val ∈ T.prefList y := (hst.1.2.2 x.val x.isLt y hy_lt).mp hy_mem
      intro hnil; rw [hnil] at hxy; simp at hxy
    ⟨⟨y, hy_lt⟩, hy_ne⟩
  have hinj : Function.Injective firstMap := by
    intro ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ hEq
    have hval : (firstMap ⟨x₁, hx₁⟩).1.val = (firstMap ⟨x₂, hx₂⟩).1.val :=
      congrArg (fun z => z.1.val) hEq
    have hh1 : (T.prefList x₁.val).head? = some (firstMap ⟨x₁, hx₁⟩).1.val := by
      cases hl : T.prefList x₁.val with
      | nil => exact absurd hl hx₁
      | cons a as => simp [firstMap, hl]
    have hh2 : (T.prefList x₂.val).head? = some (firstMap ⟨x₂, hx₂⟩).1.val := by
      cases hl : T.prefList x₂.val with
      | nil => exact absurd hl hx₂
      | cons a as => simp [firstMap, hl]
    have hl1 := hst.2.2 x₁.val x₁.isLt _ hh1
    have hl2 := hst.2.2 x₂.val x₂.isLt _ hh2
    rw [hval] at hl1
    rw [hl1] at hl2
    exact Subtype.ext (Fin.ext (Option.some.inj hl2))
  have hsurj : Function.Surjective firstMap := Finite.injective_iff_surjective.mp hinj
  have hj_ne : T.prefList j ≠ [] := fun hnil => by rw [hnil] at hlast; simp at hlast
  obtain ⟨⟨⟨x, hx_lt⟩, hx_ne⟩, hfx⟩ := hsurj ⟨⟨j, hj⟩, hj_ne⟩
  have hhead_x : (T.prefList x).head? = some j := by
    have hval : (firstMap ⟨⟨x, hx_lt⟩, hx_ne⟩).1.val = j := congrArg (fun z => z.1.val) hfx
    cases hl : T.prefList x with
    | nil => exact absurd hl hx_ne
    | cons a as =>
      simp only [firstMap, hl, List.headD_cons] at hval
      simp [hval]
  have hlast_x := hst.2.2 x hx_lt j hhead_x
  rw [hlast] at hlast_x
  have hix : i = x := Option.some.inj hlast_x
  rw [hix]
  exact hhead_x

/-- Any stable matching contained in a stable table `T` must match every agent whose list in `T`
is nonempty. -/
theorem IsStableTable.matched_of_nonempty {I T : SRIInstance}
    (hwf : I.IsWellFormed) (hst : IsStableTable I T) {M : SRIMatching}
    (hM : I.IsStable M) (hcont : ContainedIn T M) {a : ℕ}
    (ha : a < I.numAgents) (hne : T.prefList a ≠ []) :
    (M.ofPartner a).isSome := by
  by_contra hnone
  have hMa : M.ofPartner a = none := by
    cases h : M.ofPartner a with
    | none => rfl
    | some _ => simp [h] at hnone
  have hTwf := hst.1.isWellFormed hwf
  set b := (T.prefList a).getLastD 0
  have hlast : (T.prefList a).getLast? = some b := getLast?_eq_getLastD hne
  have hb_mem : b ∈ T.prefList a := List.mem_of_getLast? hlast
  have hb_lt : b < I.numAgents := hst.1.1 ▸ (hTwf.2.1 a (hst.1.1 ▸ ha) b hb_mem).1
  have hab_ne : a ≠ b := ((hTwf.2.1 a (hst.1.1 ▸ ha) b hb_mem).2).symm
  have hb_head : (T.prefList b).head? = some a := hst.head_of_last hwf ha hlast
  have ha_mem_b : a ∈ T.prefList b := (head?_eq_some_idxOf_zero hb_head).1
  have hacc : I.Acceptable a b :=
    (hwf.acceptable_iff ha).mpr ((hst.1.2.1 a ha).subset hb_mem)
  have hpb : I.PrefersOpt b a (M.ofPartner b) := by
    cases hMb : M.ofPartner b with
    | none => exact ⟨hacc.mem_right, trivial⟩
    | some c =>
      have hc_ne_a : c ≠ a := by
        intro hEq; subst hEq
        have := hM.1.symm hMb; rw [hMa] at this; cases this
      have hc_T : c ∈ T.prefList b := hcont b (hst.1.1.symm ▸ hb_lt) c hMb
      have hpos := head?_eq_some_idxOf_pos hb_head hc_T hc_ne_a
      have hidx0 := (head?_eq_some_idxOf_zero hb_head).2
      have hTpref : T.Prefers b a c := ⟨ha_mem_b, hc_T, by omega⟩
      exact ⟨hacc.mem_right, ((hst.1.prefers_iff hwf hb_lt).mp hTpref).2.2⟩
  exact hM.not_blockingPair ⟨hab_ne, hacc, ⟨hacc.mem_left, by rw [hMa]; trivial⟩, hpb⟩

/-- A stable table in which every agent has list length `≤ 1` directly yields a stable matching. -/
theorem IsStableTable.matching_of_length_le_one {I T : SRIInstance}
    (hwf : I.IsWellFormed) (hst : IsStableTable I T)
    (hle : ∀ i < I.numAgents, (T.prefList i).length ≤ 1) :
    I.IsStable ⟨T.prefs.map List.head?⟩ := by
  let M : SRIMatching := ⟨T.prefs.map List.head?⟩
  have hTwf := hst.1.isWellFormed hwf
  have hof : ∀ a < I.numAgents, M.ofPartner a = (T.prefList a).head? := by
    intro a ha
    have haT : a < T.prefs.length := by change a < T.numAgents; rw [hst.1.1]; exact ha
    rw [SRIMatching.ofPartner_mk, List.getD_eq_getElem _ _ (by simp [haT])]
    simp [prefList_eq_getElem haT]
  have hmatch : I.IsMatching M := by
    refine ⟨by simp only [M, List.length_map]; exact hst.1.1, fun a ha b hab => ?_⟩
    rw [hof a ha] at hab
    have hb_mem : b ∈ T.prefList a := (head?_eq_some_idxOf_zero hab).1
    have hb_lt : b < I.numAgents := hst.1.1 ▸ (hTwf.2.1 a (hst.1.1 ▸ ha) b hb_mem).1
    have hab_ne : a ≠ b := ((hTwf.2.1 a (hst.1.1 ▸ ha) b hb_mem).2).symm
    have hacc : I.Acceptable a b :=
      (hwf.acceptable_iff ha).mpr ((hst.1.2.1 a ha).subset hb_mem)
    have hlast_b : (T.prefList b).getLast? = some a := hst.2.2 a ha b hab
    have hlen_b : (T.prefList b).length ≤ 1 := hle b hb_lt
    have hhead_b : (T.prefList b).head? = some a := by
      cases hl : T.prefList b with
      | nil => rw [hl] at hlast_b; simp at hlast_b
      | cons x xs =>
        cases xs with
        | nil => rw [hl] at hlast_b; simpa using hlast_b
        | cons _ _ => rw [hl] at hlen_b; simp at hlen_b
    refine ⟨hab_ne, hacc, ?_⟩
    rw [hof b hb_lt]
    exact hhead_b
  refine ⟨hmatch, fun a ha b hb hbp => ?_⟩
  by_cases hab_T : b ∈ T.prefList a
  · have hlen_a : (T.prefList a).length ≤ 1 := hle a ha
    have hhead_a : (T.prefList a).head? = some b := by
      cases hl : T.prefList a with
      | nil => rw [hl] at hab_T; simp at hab_T
      | cons x xs =>
        cases xs with
        | nil =>
          rw [hl] at hab_T
          simp only [List.mem_singleton] at hab_T
          subst hab_T; simp
        | cons _ _ => rw [hl] at hlen_a; simp at hlen_a
    have hMa : M.ofPartner a = some b := (hof a ha).trans hhead_a
    have hpa := hbp.2.2.1
    rw [hMa] at hpa
    exact hpa.2.ne rfl
  · have hhelper : ∀ {u v : ℕ}, u < I.numAgents →
        (∃ lu, (T.prefList u).getLast? = some lu ∧ I.Prefers u lu v) →
        ¬ I.PrefersOpt u v (M.ofPartner u) := by
      intro u v hu ⟨lu, hlu_last, hpref⟩ hpo
      have hlen_u := hle u hu
      have hhead_u : (T.prefList u).head? = some lu := by
        cases hl : T.prefList u with
        | nil => rw [hl] at hlu_last; simp at hlu_last
        | cons x xs =>
          cases xs with
          | nil => rw [hl] at hlu_last; simpa using hlu_last
          | cons _ _ => rw [hl] at hlen_u; simp at hlen_u
      rw [hof u hu, hhead_u] at hpo
      exact hpref.asymm hpo.2
    rcases hst.2.1 a ha b hb hbp.2.1.mem_left hab_T with hL | hR
    · exact hhelper ha hL hbp.2.2.1
    · exact hhelper hb hR hbp.2.2.2

/-- Irving's Phase 1 table equals `n²` iterations of `phase1Step`. -/
theorem irvingPhase1_eq_iterate (I : SRIInstance) :
    irvingPhase1 I = phase1Step^[I.numAgents * I.numAgents] I := rfl

end Papers.arxiv_2110_02555
