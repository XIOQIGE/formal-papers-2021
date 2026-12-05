module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hiromi Ishii, "Functional Pearl: Witness Me
   -- Constructive Arguments Must Be Guided with Concrete Witness", arXiv:2103.11751,
   https://arxiv.org/abs/2103.11751. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.List.Nodup
public import Papers.arxiv_2103_11751.TypeEquality

/-!
# Extensible Records, Membership Witnesses, Disjunctive Constraints, and Record Unions

Formalizes Section 3 and the record-indexing machinery of Section 4.2 of Hiromi Ishii,
*"Functional Pearl: Witness Me -- Constructive Arguments Must Be Guided with Concrete Witness"*
(`arXiv:2103.11751`, `main.tex:468-729, 927-940, 988-1001, 1104-1113`).

## Main definitions

- `HasFactor`: field-accessor typeclass (`main.tex:501-503`).
- `Record`: heterogeneous extensible record `Record h ks` (`main.tex:521-524`).
- `Index`, `SIndex`, `walkIndex`: constructive list-membership witness, its singleton, and record
  lookup (`main.tex:527-537`).
- `findIndex`, `findIndexAux`, `sFindIndex`: static and singletonized leftmost index search
  (`main.tex:544-553, 988-1001, 1106-1113`).
- `Member`, `getRecField`, `HasFindIndex`, `instDeferrableMember`: implicit-configuration
  membership constraints, field access, default static resolution, and runtime deferral
  (`main.tex:646-660, 933-939`).
- `RecUnion`, `unionedIndex`, `IndexUnion`, `HasUnionedIndex`, `instHasFactorRecUnion`:
  emulation of disjunctive `HasFactor` constraints on record unions (`main.tex:586-682`).

## Main results

- `Index.nonempty_iff_mem`, `Index.subsingleton_of_nodup`, and `index_not_unique_dup`:
  characterization of membership witnesses, uniqueness under `Nodup`, and non-uniqueness on
  duplicate-key lists (`main.tex:632`).
- `findIndex_isSome_iff` and `findIndex_is_leftmost`: `findIndex` finds a witness iff `k ∈ ks`,
  and always returns the leftmost index (`main.tex:633`).
- `demote_sFindIndex` and `deferEither_member_isOk_iff`: soundness and completeness of
  `sFindIndex` and `Deferrable (Member k ks)`.
- `give_overrides_default`: explicit `give` overrides default `HasFindIndex` lookup
  (`main.tex:684-686`).
- `nonempty_indexUnion_iff`, `recUnion_default_left_bias`, and `recUnion_default_right_fallback`:
  soundness, completeness, and left-bias of disjunctive union accessors.
- `repl_empty_record_no_bool`, `repl_list_record_bool`, `repl_unioned_42`, `repl_unioned_94`,
  `repl_unioned_5_left`, `repl_unioned_5_swapped`, and `repl_unioned_999_absent`: exact
  verification of all REPL examples in Section 3 (`main.tex:567-572, 692-717`).
-/

public section

namespace Papers.arxiv_2103_11751

universe u v

/-! ### `HasFactor`, Extensible `Record`, and `Index` Witnesses (`main.tex:501-537`) -/

/-- Typeclass asserting that values of type `β` contain at least one field of type `α`
(`HasFactor` in `main.tex:501-503`). -/
class HasFactor (α : Type u) (β : Type v) where
  /-- Project the field of type `α` out of `β`. -/
  getFactor : β → α

/-- Heterogeneous extensible record indexed by a list of labels `ks : List κ`, storing a value
of type `h k` for each label `k` (`Record` in `main.tex:521-524`). -/
inductive Record {κ : Type u} (h : κ → Type v) : List κ → Type (max u v) where
  /-- Empty extensible record (`EmptyRecord`). -/
  | empty : Record h []
  /-- Prepend a field `h k` to a record `Record h ks` (`:<`). -/
  | cons {k : κ} {ks : List κ} : h k → Record h ks → Record h (k :: ks)

/-- Prepend a field `h k` to an extensible record `Record h ks` (`Record.cons`). -/
scoped infixr:67 " :< " => Record.cons

/-- Constructive witness of membership of label `k` in list `ks` (`Index` in `main.tex:527-529`). -/
inductive Index {κ : Type u} : κ → List κ → Type u where
  /-- Witness that `k` is at the head of `k :: ks`. -/
  | here {k : κ} {ks : List κ} : Index k (k :: ks)
  /-- Witness that `k` appears in the tail `ks` of `k' :: ks`. -/
  | there {k k' : κ} {ks : List κ} : Index k ks → Index k (k' :: ks)
  deriving DecidableEq, Repr

/-- Retrieve the field `h k` from `Record h ks` along a membership witness `Index k ks`
(`walkIndex` in `main.tex:533-536`). -/
@[expose] def walkIndex {κ : Type u} {h : κ → Type v} {k : κ} {ks : List κ} :
    Index k ks → Record h ks → h k
  | .here, .cons v _ => v
  | .there trail, .cons _ rest => walkIndex trail rest

/-- `walkIndex` on `.here` returns the head field. -/
@[simp]
theorem walkIndex_here {κ : Type u} {h : κ → Type v} {k : κ} {ks : List κ}
    (v : h k) (rest : Record h ks) :
    walkIndex Index.here (v :< rest) = v :=
  rfl

/-- `walkIndex` on `.there trail` skips the head and recurs on `rest`. -/
@[simp]
theorem walkIndex_there {κ : Type u} {h : κ → Type v} {k k' : κ} {ks : List κ}
    (trail : Index k ks) (v : h k') (rest : Record h ks) :
    walkIndex (.there trail) (v :< rest) = walkIndex trail rest :=
  rfl

/-- Zero-based numeric position corresponding to a membership witness (cf. `main.tex:539`). -/
@[expose] def Index.toNat {κ : Type u} {k : κ} {ks : List κ} : Index k ks → ℕ
  | .here => 0
  | .there idx => idx.toNat + 1

/-- Every `Index k ks` has position strictly below `ks.length`. -/
theorem Index.toNat_lt_length {κ : Type u} {k : κ} {ks : List κ} (idx : Index k ks) :
    idx.toNat < ks.length := by
  induction idx with
  | here => exact Nat.succ_pos _
  | there _ ih => exact Nat.succ_lt_succ ih

/-- The list entry at position `idx.toNat` equals `k`. -/
theorem Index.getElem_toNat {κ : Type u} {k : κ} {ks : List κ} (idx : Index k ks) :
    ks[idx.toNat]'(idx.toNat_lt_length) = k := by
  induction idx with
  | here => rfl
  | there _ ih => exact ih

/-- Every `Index k ks` witnesses list membership `k ∈ ks`. -/
theorem Index.toMem {κ : Type u} {k : κ} {ks : List κ} (idx : Index k ks) : k ∈ ks := by
  induction idx with
  | here => exact List.mem_cons_self
  | there _ ih => exact List.mem_cons_of_mem _ ih

/-- Constructive membership `Nonempty (Index k ks)` is equivalent to `k ∈ ks`. -/
theorem Index.nonempty_iff_mem {κ : Type u} {k : κ} {ks : List κ} :
    Nonempty (Index k ks) ↔ k ∈ ks := by
  constructor
  · rintro ⟨idx⟩
    exact idx.toMem
  · intro hmem
    induction ks with
    | nil => cases hmem
    | cons k' ks ih =>
      rcases List.mem_cons.1 hmem with rfl | htail
      · exact ⟨.here⟩
      · rcases ih htail with ⟨idx⟩
        exact ⟨.there idx⟩

/-- No index witnesses membership in the empty list (`main.tex:567-568`). -/
theorem Index.isEmpty_nil {κ : Type u} (k : κ) : IsEmpty (Index k []) :=
  ⟨fun idx ↦ by cases idx⟩

/-- When a key list has no duplicates (`ks.Nodup`), `Index k ks` is a subsingleton. -/
theorem Index.subsingleton_of_nodup {κ : Type u} {k : κ} {ks : List κ} (hnd : ks.Nodup) :
    Subsingleton (Index k ks) := by
  constructor
  intro i₁ i₂
  induction i₁ with
  | here =>
    cases i₂ with
    | here => rfl
    | there idx =>
      have hnotin := (List.nodup_cons.1 hnd).1
      exact False.elim (hnotin idx.toMem)
  | there idx₁ ih =>
    cases i₂ with
    | here =>
      have hnotin := (List.nodup_cons.1 hnd).1
      exact False.elim (hnotin idx₁.toMem)
    | there idx₂ =>
      exact congrArg Index.there (ih (List.nodup_cons.1 hnd).2 idx₂)

/-- Non-uniqueness of `Index` on duplicate keys (`main.tex:632`): `Index 3 [3, 5, 4, 3]` admits
two distinct witnesses. -/
theorem index_not_unique_dup :
    ∃ i₁ i₂ : Index (3 : ℕ) [3, 5, 4, 3], i₁ ≠ i₂ :=
  ⟨.here, .there (.there (.there .here)), fun h ↦ by cases h⟩

/-! ### Singleton `SIndex` (`main.tex:531`) -/

/-- Singleton type family for `Index k ks`. -/
inductive SIndex {κ : Type u} : ∀ {k : κ} {ks : List κ}, Index k ks → Type u where
  /-- Singleton for `Index.here`. -/
  | sHere {k : κ} {ks : List κ} : SIndex (Index.here (k := k) (ks := ks))
  /-- Singleton for `Index.there`. -/
  | sThere {k k' : κ} {ks : List κ} {idx : Index k ks} :
      SIndex idx → SIndex (Index.there (k' := k') idx)

/-- Demote `SIndex idx` back to `Index k ks`. -/
@[expose] def SIndex.demote {κ : Type u} {k : κ} {ks : List κ} :
    ∀ {idx : Index k ks}, SIndex idx → Index k ks
  | _, .sHere => .here
  | _, .sThere s => .there s.demote

/-- Promote `idx : Index k ks` to `SIndex idx`. -/
@[expose] def SIndex.ofIndex {κ : Type u} {k : κ} {ks : List κ} :
    (idx : Index k ks) → SIndex idx
  | .here => .sHere
  | .there idx => .sThere (SIndex.ofIndex idx)

/-- Demoting `SIndex idx` recovers `idx`. -/
@[simp]
theorem SIndex.demote_eq {κ : Type u} {k : κ} {ks : List κ} {idx : Index k ks}
    (s : SIndex idx) : s.demote = idx := by
  induction s with
  | sHere => rfl
  | sThere _ ih => simp [SIndex.demote, ih]

/-- `SIndex idx` is a subsingleton. -/
theorem SIndex.subsingleton {κ : Type u} {k : κ} {ks : List κ} (idx : Index k ks) :
    Subsingleton (SIndex idx) := by
  constructor
  intro x y
  induction x with
  | sHere => cases y; rfl
  | sThere sx ih =>
    cases y with
    | sThere sy => exact congrArg SIndex.sThere (ih sy)

instance instHasSingIndex {κ : Type u} (k : κ) (ks : List κ) : HasSing (Index k ks) where
  Sing := SIndex
  demote := SIndex.demote
  demote_eq := SIndex.demote_eq
  subsingleton_sing := SIndex.subsingleton
  promote idx := ⟨idx, SIndex.ofIndex idx⟩
  promote_val _ := rfl

instance instKnownIndex {κ : Type u} {k : κ} {ks : List κ} (idx : Index k ks) : Known idx where
  sing := SIndex.ofIndex idx

/-! ### Static `findIndex`, Witness-Guided `findIndexAux`, and Demoted `sFindIndex` -/

/-- Witness-guided step helper matching `FindIndexAux` (`main.tex:994-1000`): branches explicitly
on a boolean equality witness `eql`. -/
@[expose] def findIndexAux {κ : Type u} {k k' : κ} {ks : List κ}
    (eql : Bool) (heql : eql = true → k = k') (rest : Option (Index k ks)) :
    Option (Index k (k' :: ks)) :=
  match eql, heql with
  | true, h => some (h rfl ▸ Index.here)
  | false, _ => rest.map Index.there

/-- Compute the canonical leftmost `Index k ks` if `k` occurs in `ks`
(`FindIndex` in `main.tex:544-548, 988-992`). -/
@[expose] def findIndex {κ : Type u} [DecidableEq κ] (k : κ) :
    (ks : List κ) → Option (Index k ks)
  | [] => none
  | k' :: ks =>
    if h : k = k' then
      some (h ▸ Index.here)
    else
      (findIndex k ks).map Index.there

/-- Helper equation for `findIndexAux` when `eql = true`. -/
theorem findIndexAux_of_eq_true {κ : Type u} {k k' : κ} {ks : List κ}
    {eql : Bool} (he : eql = true) (heql : eql = true → k = k') (rest : Option (Index k ks)) :
    findIndexAux eql heql rest = some (heql he ▸ Index.here) := by
  subst he
  rfl

/-- Helper equation for `findIndexAux` when `eql = false`. -/
theorem findIndexAux_of_eq_false {κ : Type u} {k k' : κ} {ks : List κ}
    {eql : Bool} (he : eql = false) (heql : eql = true → k = k') (rest : Option (Index k ks)) :
    findIndexAux eql heql rest = rest.map Index.there := by
  subst he
  rfl

/-- `findIndex` on a cons list equals the witness-guided `findIndexAux` step
(`main.tex:991-1000`). -/
theorem findIndex_cons_eq_aux {κ : Type u} [DecidableEq κ] (k k' : κ) (ks : List κ) :
    findIndex k (k' :: ks) =
      findIndexAux (eqRefl k k') (eqRefl_eq_true k k').1 (findIndex k ks) := by
  by_cases h : k = k'
  · subst h
    rw [findIndexAux_of_eq_true (eqRefl_self k)]
    simp [findIndex]
  · have hf : eqRefl k k' = false := (eqRefl_eq_false k k').2 h
    rw [findIndexAux_of_eq_false hf]
    simp [findIndex, h]

/-- `findIndex k ks` succeeds if and only if `k ∈ ks`. -/
theorem findIndex_isSome_iff {κ : Type u} [DecidableEq κ] (k : κ) (ks : List κ) :
    (findIndex k ks).isSome = true ↔ k ∈ ks := by
  induction ks with
  | nil => simp [findIndex]
  | cons k' ks ih =>
    by_cases h : k = k'
    · subst h
      simp [findIndex]
    · simp only [findIndex, h, ↓reduceDIte, Option.isSome_map, List.mem_cons, false_or]
      exact ih

/-- `findIndex k ks = none` if and only if `k ∉ ks`. -/
theorem findIndex_eq_none_iff {κ : Type u} [DecidableEq κ] (k : κ) (ks : List κ) :
    findIndex k ks = none ↔ k ∉ ks := by
  have h := findIndex_isSome_iff k ks
  cases hfi : findIndex k ks with
  | none =>
    simp only [hfi, Option.isSome_none, Bool.false_eq_true, false_iff] at h
    exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩
  | some idx =>
    simp only [hfi, Option.isSome_some, true_iff] at h
    exact ⟨fun hc ↦ (by cases hc), fun hn ↦ False.elim (hn h)⟩

/-- Optimality of `findIndex` (`main.tex:633`): whenever `findIndex k ks = some idx`, `idx` is
the leftmost witness of `k` in `ks`. -/
theorem findIndex_is_leftmost {κ : Type u} [DecidableEq κ] {k : κ} {ks : List κ}
    {idx : Index k ks} (h : findIndex k ks = some idx) (idx' : Index k ks) :
    idx.toNat ≤ idx'.toNat := by
  induction ks with
  | nil => cases idx
  | cons k' ks ih =>
    by_cases heq : k = k'
    · subst heq
      simp only [findIndex, ↓reduceDIte, Option.some.injEq] at h
      subst h
      exact Nat.zero_le _
    · simp only [findIndex, heq, ↓reduceDIte] at h
      cases hfi : findIndex k ks with
      | none => simp [hfi] at h
      | some idx₀ =>
        simp only [hfi, Option.map_some, Option.some.injEq] at h
        subst h
        cases idx' with
        | here => exact False.elim (heq rfl)
        | there idx₀' => exact Nat.succ_le_succ (ih hfi idx₀')

/-- Demoted singletonized index search using the unified `SEqual` witness
(`sFindIndex` in `main.tex:1106-1113`). -/
def sFindIndex {κ : Type u} [HasSing κ] [DecidableEq κ] [SEqual κ]
    {k : κ} {ks : List κ} (sk : HasSing.Sing k) (sks : SList HasSing.Sing ks) :
    SMaybe SIndex (findIndex k ks) :=
  match sks with
  | .sNil => .sNothing
  | .sCons sk' sks' =>
    match SEqual.sEq sk sk' with
    | .equal heq _ _ _ _ => by
      subst heq
      simp only [findIndex, ↓reduceDIte]
      exact .sJust .sHere
    | .nonEqual hrab _ _ _ => by
      have hne : _ ≠ _ := fun h ↦ by
        have ht := (SEqual.eqRefl_iff (k := κ) _ _).2 h
        rw [hrab] at ht
        cases ht
      simp only [findIndex, hne, ↓reduceDIte]
      exact SMaybe.sMap SIndex.sThere (sFindIndex sk sks')

/-- `findIndex` returns `none` on the empty list. -/
@[simp]
theorem findIndex_nil {κ : Type u} [DecidableEq κ] (k : κ) : findIndex k [] = none :=
  rfl

/-- `findIndex` returns `some Index.here` when the head key matches. -/
@[simp]
theorem findIndex_cons_self {κ : Type u} [DecidableEq κ] (k : κ) (ks : List κ) :
    findIndex k (k :: ks) = some Index.here := by
  simp [findIndex]

/-- `findIndex` shifts the tail result by `Index.there` when the head key differs. -/
theorem findIndex_cons_ne {κ : Type u} [DecidableEq κ] {k k' : κ} (hne : k ≠ k') (ks : List κ) :
    findIndex k (k' :: ks) = (findIndex k ks).map Index.there := by
  simp [findIndex, hne]

/-- Demoting `sFindIndex sk sks` recovers `findIndex k ks`. -/
theorem demote_sFindIndex {κ : Type u} [HasSing κ] [DecidableEq κ] [SEqual κ]
    {k : κ} {ks : List κ} (sk : HasSing.Sing k) (sks : SList HasSing.Sing ks) :
    (sFindIndex sk sks).demote = findIndex k ks :=
  SMaybe.demote_eq _

/-! ### `Member`, `getRecField`, and `Deferrable` (`main.tex:646-660, 933-939`) -/

/-- Membership constraint via implicit configuration (`type Member k ks = Given (Index k ks)` in
`main.tex:646`). -/
abbrev Member {κ : Type u} (k : κ) (ks : List κ) : Type u :=
  Given (Index k ks)

/-- Retrieve a record field using the implicitly provided `Member k ks` witness
(`getRecField` in `main.tex:648-650`). -/
@[expose] def getRecField {κ : Type u} {h : κ → Type v} {k : κ} {ks : List κ}
    [Member k ks] (r : Record h ks) : h k :=
  walkIndex Given.given r

/-- Supplying an explicit index witness via `give` evaluates `getRecField` to `walkIndex`. -/
@[simp]
theorem getRecField_give {κ : Type u} {h : κ → Type v} {k : κ} {ks : List κ}
    (idx : Index k ks) (r : Record h ks) :
    give idx (fun [Member k ks] ↦ getRecField (k := k) r) = walkIndex idx r :=
  rfl

/-- Static typeclass asserting that `findIndex k ks` succeeds, modeling the canonical default
`Known (FindIndex' k ks)` superclass (`main.tex:654-656`). -/
class HasFindIndex {κ : Type u} [DecidableEq κ] (k : κ) (ks : List κ) : Prop where
  /-- Static proof that `findIndex k ks` is `some`. -/
  isSome : (findIndex k ks).isSome = true

/-- `HasFindIndex k ks` holds if and only if `k ∈ ks`. -/
theorem hasFindIndex_iff_mem {κ : Type u} [DecidableEq κ] (k : κ) (ks : List κ) :
    HasFindIndex k ks ↔ k ∈ ks :=
  ⟨fun h ↦ (findIndex_isSome_iff k ks).1 h.isSome,
    fun hm ↦ ⟨(findIndex_isSome_iff k ks).2 hm⟩⟩

instance (priority := low) instHasFindIndexTail {κ : Type u} [DecidableEq κ] (k k' : κ)
    (ks : List κ) [h : HasFindIndex k ks] : HasFindIndex k (k' :: ks) where
  isSome := (findIndex_isSome_iff k (k' :: ks)).2
    (List.mem_cons_of_mem k' ((findIndex_isSome_iff k ks).1 h.isSome))

instance instHasFindIndexHead {κ : Type u} [DecidableEq κ] (k : κ) (ks : List κ) :
    HasFindIndex k (k :: ks) where
  isSome := by simp [findIndex_cons_self]

/-- Default `Given (Index k ks)` instance resolving the canonical leftmost index via `findIndex`
(`main.tex:654-656`). -/
instance instGivenIndexOfHasFindIndex {κ : Type u} [DecidableEq κ] {k : κ} {ks : List κ}
    [h : HasFindIndex k ks] : Given (Index k ks) where
  given := fromJust (findIndex k ks) h.isSome

/-- `HasFactor` instance for extensible records (`main.tex:658-660`). -/
instance instHasFactorRecord {κ : Type u} {h : κ → Type v} {k : κ} {ks : List κ}
    [Member k ks] : HasFactor (h k) (Record h ks) where
  getFactor := getRecField

/-- Explicit `give` cleanly overrides the default `HasFindIndex` instance (`main.tex:684-686`):
on `[3, 5, 4, 3]`, the default instance accesses the first `3`, while `give` selects the
second `3`. -/
theorem give_overrides_default :
    let r : Record (fun (_ : ℕ) ↦ String) [3, 5, 4, 3] :=
      "first" :< "five" :< "four" :< "second" :< .empty
    getRecField (k := 3) r = "first" ∧
      give (Index.there (.there (.there .here)) : Index (3 : ℕ) [3, 5, 4, 3])
        (fun [Member 3 [3, 5, 4, 3]] ↦ getRecField (k := 3) r) = "second" :=
  ⟨rfl, rfl⟩

/-- Helper converting a singleton `SMaybe SIndex m` witness into an `Except String r` outcome
for `Deferrable (Member k ks)`. -/
@[expose] def deferMemberFromSMaybe {κ : Type u} {k : κ} {ks : List κ} {r : Type u}
    (act : Member k ks → r) :
    {m : Option (Index k ks)} → SMaybe SIndex m → Except String r
  | _, .sJust n => Except.ok (act ⟨n.demote⟩)
  | _, .sNothing => Except.error "Not found"

/-- Whenever `deferMemberFromSMaybe act sm = Except.ok v`, `v` equals `act ⟨idx⟩` for some
membership witness `idx : Index k ks`. -/
theorem deferMemberFromSMaybe_ok_eq {κ : Type u} {k : κ} {ks : List κ} {r : Type u}
    (act : Member k ks → r) {m : Option (Index k ks)} (sm : SMaybe SIndex m) {v : r}
    (h : deferMemberFromSMaybe act sm = Except.ok v) :
    ∃ idx : Index k ks, v = act ⟨idx⟩ := by
  cases sm with
  | sNothing => cases h
  | sJust n =>
    simp only [deferMemberFromSMaybe, Except.ok.injEq] at h
    exact ⟨n.demote, h.symm⟩

/-- `Deferrable` instance resolving `Member k ks` dynamically at runtime via `sFindIndex`
(`main.tex:933-938`). -/
instance instDeferrableMember {κ : Type u} [HasSing κ] [DecidableEq κ] [SEqual κ]
    {k : κ} {ks : List κ} [Known k] [Known ks] : Deferrable (Member k ks) where
  deferEither act :=
    deferMemberFromSMaybe act (sFindIndex (Known.sing (a := k)) (Known.sing (a := ks)))

private theorem deferMemberFromSMaybe_isOk {κ : Type u} {k : κ} {ks : List κ} {r : Type u}
    (act : Member k ks → r) {m : Option (Index k ks)} (sm : SMaybe SIndex m) :
    (deferMemberFromSMaybe act sm).isOk = m.isSome := by
  cases sm <;> rfl

/-- Dynamic deferral of `Member k ks` succeeds if and only if `k ∈ ks`. -/
theorem deferEither_member_isOk_iff {κ : Type u} [HasSing κ] [DecidableEq κ] [SEqual κ]
    {k : κ} {ks : List κ} [Known k] [Known ks] {r : Type u} (act : Member k ks → r) :
    (Deferrable.deferEither (P := Member k ks) act).isOk = true ↔ k ∈ ks := by
  change (deferMemberFromSMaybe act
    (sFindIndex (Known.sing (a := k)) (Known.sing (a := ks)))).isOk = true ↔ k ∈ ks
  rw [deferMemberFromSMaybe_isOk, findIndex_isSome_iff]

/-! ### Record Unions and Disjunctive Constraints (`main.tex:582-718`) -/

/-- Pairing of two extensible records (`RecUnion` in `main.tex:586-588`). -/
@[ext]
structure RecUnion {κ : Type u} (h : κ → Type v) (ls rs : List κ) : Type (max u v) where
  /-- Left component record. -/
  recL : Record h ls
  /-- Right component record. -/
  recR : Record h rs

/-- Static left-biased disjunctive index search (`UnionedIndex` in `main.tex:602-604`). -/
@[expose] def unionedIndex {κ : Type u} [DecidableEq κ] (k : κ) (ls rs : List κ) :
    Option (Index k ls ⊕ Index k rs) :=
  (findIndex k ls).map Sum.inl <|> (findIndex k rs).map Sum.inr

/-- `unionedIndex k ls rs` succeeds if and only if `k ∈ ls ∨ k ∈ rs`. -/
theorem unionedIndex_isSome_iff {κ : Type u} [DecidableEq κ] (k : κ) (ls rs : List κ) :
    (unionedIndex k ls rs).isSome = true ↔ k ∈ ls ∨ k ∈ rs := by
  unfold unionedIndex
  cases hl : findIndex k ls with
  | some idx =>
    have hmem : k ∈ ls := (findIndex_isSome_iff k ls).1 (by simp [hl])
    simp [hmem]
  | none =>
    have hnot : k ∉ ls := (findIndex_eq_none_iff k ls).1 hl
    have hopt : (none <|> (findIndex k rs).map Sum.inr : Option (Index k ls ⊕ Index k rs)) =
        (findIndex k rs).map Sum.inr := rfl
    simp only [Option.map_none, hopt, Option.isSome_map, hnot, false_or]
    exact findIndex_isSome_iff k rs

/-- Wrapper avoiding orphan `Given` instances for disjunctive union indices
(`IndexUnion` in `main.tex:667-668`). -/
@[ext]
structure IndexUnion {κ : Type u} (k : κ) (ls rs : List κ) : Type u where
  /-- Disjoint-sum witness selecting either `ls` or `rs`. -/
  unUnionIdx : Index k ls ⊕ Index k rs

/-- Constructive disjunction theorem: `IndexUnion k ls rs` is inhabited iff `k ∈ ls ∨ k ∈ rs`. -/
theorem nonempty_indexUnion_iff {κ : Type u} (k : κ) (ls rs : List κ) :
    Nonempty (IndexUnion k ls rs) ↔ k ∈ ls ∨ k ∈ rs := by
  constructor
  · rintro ⟨⟨idx⟩⟩
    cases idx with
    | inl il => exact Or.inl il.toMem
    | inr ir => exact Or.inr ir.toMem
  · intro h
    rcases h with hl | hr
    · rcases (Index.nonempty_iff_mem).2 hl with ⟨il⟩
      exact ⟨⟨.inl il⟩⟩
    · rcases (Index.nonempty_iff_mem).2 hr with ⟨ir⟩
      exact ⟨⟨.inr ir⟩⟩

/-- Static typeclass asserting that `unionedIndex k ls rs` succeeds (`main.tex:670-673`). -/
class HasUnionedIndex {κ : Type u} [DecidableEq κ] (k : κ) (ls rs : List κ) : Prop where
  /-- Static proof that `unionedIndex k ls rs` is `some`. -/
  isSome : (unionedIndex k ls rs).isSome = true

/-- `HasUnionedIndex k ls rs` holds if and only if `k ∈ ls ∨ k ∈ rs`. -/
theorem hasUnionedIndex_iff_mem {κ : Type u} [DecidableEq κ] (k : κ) (ls rs : List κ) :
    HasUnionedIndex k ls rs ↔ k ∈ ls ∨ k ∈ rs :=
  ⟨fun h ↦ (unionedIndex_isSome_iff k ls rs).1 h.isSome,
    fun hm ↦ ⟨(unionedIndex_isSome_iff k ls rs).2 hm⟩⟩

instance (priority := low) instHasUnionedIndexRight {κ : Type u} [DecidableEq κ]
    (k : κ) (ls rs : List κ) [h : HasFindIndex k rs] : HasUnionedIndex k ls rs where
  isSome := (unionedIndex_isSome_iff k ls rs).2
    (Or.inr ((findIndex_isSome_iff k rs).1 h.isSome))

instance instHasUnionedIndexLeft {κ : Type u} [DecidableEq κ]
    (k : κ) (ls rs : List κ) [h : HasFindIndex k ls] : HasUnionedIndex k ls rs where
  isSome := (unionedIndex_isSome_iff k ls rs).2
    (Or.inl ((findIndex_isSome_iff k ls).1 h.isSome))

/-- Default `Given (IndexUnion k ls rs)` instance using `unionedIndex` (`main.tex:670-673`). -/
instance instGivenIndexUnionOfHasUnionedIndex {κ : Type u} [DecidableEq κ]
    {k : κ} {ls rs : List κ} [h : HasUnionedIndex k ls rs] : Given (IndexUnion k ls rs) where
  given := ⟨fromJust (unionedIndex k ls rs) h.isSome⟩

/-- Disjunctive `HasFactor` instance for `RecUnion` (`main.tex:675-681`): branches on the
witness `IndexUnion k ls rs` and supplies it via `give`. -/
instance instHasFactorRecUnion {κ : Type u} {h : κ → Type v} {k : κ} {ls rs : List κ}
    [Given (IndexUnion k ls rs)] : HasFactor (h k) (RecUnion h ls rs) where
  getFactor u :=
    match (Given.given (α := IndexUnion k ls rs)).unUnionIdx with
    | .inl pth => give pth (HasFactor.getFactor u.recL)
    | .inr pth => give pth (HasFactor.getFactor u.recR)

/-- Left-branch witness extracts from `u.recL`. -/
theorem recUnion_getFactor_left {κ : Type u} {h : κ → Type v} {k : κ} {ls rs : List κ}
    (idx : Index k ls) (u : RecUnion h ls rs) :
    give (IndexUnion.mk (.inl idx) : IndexUnion k ls rs)
      (fun [Given (IndexUnion k ls rs)] ↦ HasFactor.getFactor (α := h k) u) =
      walkIndex idx u.recL :=
  rfl

/-- Right-branch witness extracts from `u.recR`. -/
theorem recUnion_getFactor_right {κ : Type u} {h : κ → Type v} {k : κ} {ls rs : List κ}
    (idx : Index k rs) (u : RecUnion h ls rs) :
    give (IndexUnion.mk (.inr idx) : IndexUnion k ls rs)
      (fun [Given (IndexUnion k ls rs)] ↦ HasFactor.getFactor (α := h k) u) =
      walkIndex idx u.recR :=
  rfl

private theorem fromJust_of_eq_some {α : Type u} {m : Option α} {a : α}
    (hm : m = some a) (h : m.isSome = true) : fromJust m h = a := by
  subst hm
  rfl

/-- Left-bias theorem: whenever `findIndex k ls = some idx`, the default `HasUnionedIndex`
instance resolves `getFactor u` to `walkIndex idx u.recL`. -/
theorem recUnion_default_left_bias {κ : Type u} [DecidableEq κ] {h : κ → Type v}
    {k : κ} {ls rs : List κ} {idx : Index k ls} (hl : findIndex k ls = some idx)
    (u : RecUnion h ls rs) :
    let _ : HasUnionedIndex k ls rs := ⟨by simp [unionedIndex, hl]⟩
    HasFactor.getFactor (α := h k) u = walkIndex idx u.recL := by
  change (match fromJust (unionedIndex k ls rs) _ with
    | .inl pth => walkIndex pth u.recL
    | .inr pth => walkIndex pth u.recR) = walkIndex idx u.recL
  have hu : unionedIndex k ls rs = some (.inl idx) := by
    simp [unionedIndex, hl]
  rw [fromJust_of_eq_some hu]

/-- Right-fallback theorem: whenever `k ∉ ls` and `findIndex k rs = some idx`, the default
`HasUnionedIndex` instance resolves `getFactor u` to `walkIndex idx u.recR`. -/
theorem recUnion_default_right_fallback {κ : Type u} [DecidableEq κ] {h : κ → Type v}
    {k : κ} {ls rs : List κ} (hnotl : k ∉ ls) {idx : Index k rs}
    (hr : findIndex k rs = some idx) (u : RecUnion h ls rs) :
    let _ : HasUnionedIndex k ls rs :=
      ⟨(unionedIndex_isSome_iff k ls rs).2 (Or.inr idx.toMem)⟩
    HasFactor.getFactor (α := h k) u = walkIndex idx u.recR := by
  change (match fromJust (unionedIndex k ls rs) _ with
    | .inl pth => walkIndex pth u.recL
    | .inr pth => walkIndex pth u.recR) = walkIndex idx u.recR
  have hl : findIndex k ls = none := (findIndex_eq_none_iff k ls).2 hnotl
  have hu : unionedIndex k ls rs = some (.inr idx) := by
    change ((findIndex k ls).map Sum.inl <|> (findIndex k rs).map Sum.inr) = some (.inr idx)
    rw [hl, hr]
    rfl
  rw [fromJust_of_eq_some hu]

/-! ### Section 3 REPL Examples (`main.tex:567-572, 692-717`) -/

/-- REPL example (`main.tex:567-568`): `Bool` is absent in the empty record `[]`. -/
theorem repl_empty_record_no_bool : IsEmpty (Index Bool ([] : List Type)) :=
  Index.isEmpty_nil Bool

/-- REPL example (`main.tex:570-572`): looking up `Bool` in `['a'] :< [true, false] :< []`
returns `[true, false]`. -/
theorem repl_list_record_bool :
    let r : Record (κ := Type) List [Char, Bool, Unit] :=
      ['a'] :< [true, false] :< ([] : List Unit) :< .empty
    give (Index.there Index.here : Index Bool [Char, Bool, Unit])
      (fun [Member Bool [Char, Bool, Unit]] ↦ getRecField (k := Bool) r) = [true, false] :=
  rfl

/-- Constant field wrapper matching `Data.Functor.Const String k` in `main.tex:692-716`. -/
@[ext]
structure ConstVal (α : Type u) {κ : Type v} (_k : κ) : Type u where
  /-- Stored constant payload. -/
  getConst : α

/-- First sample record `theRec` from `main.tex:692-694`. -/
@[expose] def theRec : Record (ConstVal String) ([5, 42] : List ℕ) :=
  ⟨"Hehe"⟩ :< ⟨"Foo"⟩ :< .empty

/-- Second sample record `anotherRec` from `main.tex:695-697`. -/
@[expose] def anotherRec : Record (ConstVal String) ([94, 5] : List ℕ) :=
  ⟨"Phew"⟩ :< ⟨"Wow"⟩ :< .empty

/-- Union record `unioned = UnionRec theRec anotherRec` from `main.tex:698`. -/
@[expose] def unionedRec : RecUnion (ConstVal String) ([5, 42] : List ℕ) ([94, 5] : List ℕ) :=
  ⟨theRec, anotherRec⟩

/-- REPL example (`main.tex:699-700`): `getFactor @(Const String 42) unioned = Const "Foo"`. -/
theorem repl_unioned_42 :
    HasFactor.getFactor (α := ConstVal String (42 : ℕ)) unionedRec = ⟨"Foo"⟩ :=
  rfl

/-- REPL example (`main.tex:702-703`): `getFactor @(Const String 94) unioned = Const "Phew"`. -/
theorem repl_unioned_94 :
    HasFactor.getFactor (α := ConstVal String (94 : ℕ)) unionedRec = ⟨"Phew"⟩ :=
  rfl

/-- REPL example (`main.tex:705-706`): `getFactor @(Const String 5) unioned = Const "Hehe"`. -/
theorem repl_unioned_5_left :
    HasFactor.getFactor (α := ConstVal String (5 : ℕ)) unionedRec = ⟨"Hehe"⟩ :=
  rfl

/-- REPL example (`main.tex:709-711`): swapping union order selects `Const "Wow"` for key `5`. -/
theorem repl_unioned_5_swapped :
    HasFactor.getFactor (α := ConstVal String (5 : ℕ)) (RecUnion.mk anotherRec theRec) =
      ⟨"Wow"⟩ :=
  rfl

/-- REPL example (`main.tex:713-716`): key `999` is absent from both `[5, 42]` and `[94, 5]`. -/
theorem repl_unioned_999_absent :
    unionedIndex (999 : ℕ) [5, 42] [94, 5] = none ∧
      IsEmpty (IndexUnion (999 : ℕ) [5, 42] [94, 5]) := by
  refine ⟨rfl, ⟨fun u ↦ ?_⟩⟩
  have hmem := (nonempty_indexUnion_iff 999 [5, 42] [94, 5]).1 ⟨u⟩
  simp at hmem

end Papers.arxiv_2103_11751
