module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Bläsius, Tobias Friedrich, Martin
   Schirneck, "The Complexity of Dependency Detection and Discovery in Relational Databases",
   arXiv:2103.13331v1, https://arxiv.org/abs/2103.13331v1, DOI:
   https://doi.org/10.1016/j.tcs.2021.11.020. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2103_13331.INDMembership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Lists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD

/-!
# `W[3]`-Completeness of Inclusion Dependency Detection (§4.3, Lemmas 12–13, Theorem 2)

This module formalizes Section 4.3 (**Lemmas 12 and 13**) and **Theorem 2** (`thm:ind_W[3]`) of
Bläsius, Friedrich, and Schirneck (`arXiv:2103.13331`):

- **Lemma 12 (`lem_ind_hardness_conjunction`)**: conjunction of indicator functions `f^{(1)} ∧
  f^{(2)}` via value-disjoint database union (`conjSameSchemaDBPair`), together with the empty-`s`
  boundary analysis at `X = ∅` (`not_exists_size_additive_conjunction_of_empty_right`) and both the
  unconditional `X.Nonempty` identity and the full identity when `s^{(1)} ≠ ∅ ∧ s^{(2)} ≠ ∅`.
- **Lemma 13 (`lem_ind_hardness_DNF`)**: exact representation `f_φ = f_{(r, s)}` for every
  antimonotone DNF formula `φ`.
- **Theorem 2 (`thm_ind_W3`)**: both `IND` and `INDIdentity` are `W[3]`-complete.
-/

public section

open PaperLib PaperLib.Complexity PaperLib.ParameterizedComplexity
open Cslib.Complexity Turing.MultiTapeTM

namespace Papers.arxiv_2103_13331

private theorem mem_zipIdx_iff {α : Type*} {l : List α} {a : α} {i : ℕ} :
    (a, i) ∈ l.zipIdx ↔ ∃ h : i < l.length, l[i] = a := by
  rw [List.mem_iff_getElem]
  simp only [List.length_zipIdx, List.getElem_zipIdx, zero_add, Prod.mk.injEq]
  exact ⟨fun ⟨j, hj, h1, h2⟩ => ⟨h2 ▸ hj, h2 ▸ h1⟩, fun ⟨hi, h1⟩ => ⟨i, hi, h1, rfl⟩⟩

private theorem le_list_sum {l : List ℕ} {a : ℕ} (ha : a ∈ l) : a ≤ l.sum := by
  induction l with
  | nil => cases ha
  | cons b t ih =>
    rcases List.mem_cons.1 ha with rfl | ht
    · simp
    · have := ih ht; simp; omega

/-! ### Lemma 12: Conjunction of IND Indicators and Empty-`s` Boundary Analysis -/

/-- **Empty-`s` boundary theorem for Lemma 12 (`lem:ind-hardness_conjunction`).** When
`P₁.leftDB` is non-empty, `P₁.rightDB` is empty, and `P₂.rightDB` is non-empty, we have
`(P₁.indicator ∅ && P₂.indicator ∅) = false`, whereas *every* database pair `P` over the same
schema satisfying `|P.rightDB| = |P₁.rightDB| + |P₂.rightDB|` has `P.rightDB` non-empty and hence
`P.indicator ∅ = true ≠ false`. -/
theorem not_exists_size_additive_conjunction_of_empty_right
    {P₁ P₂ : SameSchemaDBPair}
    (hr₁ : P₁.leftDB.rowSet.Nonempty)
    (hs₁ : P₁.rightDB.rowSet = ∅)
    (hs₂ : P₂.rightDB.rowSet.Nonempty)
    (P : SameSchemaDBPair)
    (hcard_s : P.rightDB.rowSet.card = P₁.rightDB.rowSet.card + P₂.rightDB.rowSet.card) :
    P.indicator ∅ ≠ (P₁.indicator ∅ && P₂.indicator ∅) := by
  have hP₁_false : P₁.indicator ∅ = false := by
    rw [Bool.eq_false_iff, ne_eq, SameSchemaDBPair.indicator_eq_true_iff]
    rintro ⟨_, hrows⟩
    obtain ⟨r, hr⟩ := hr₁
    obtain ⟨s, hs, -⟩ := hrows r hr
    rw [hs₁] at hs
    exact Finset.notMem_empty s hs
  have hP_true : P.indicator ∅ = true := by
    rw [SameSchemaDBPair.indicator_eq_true_iff]
    have hpos : 0 < P.rightDB.rowSet.card := by
      have := Finset.card_pos.2 hs₂; omega
    obtain ⟨s₀, hs₀⟩ := Finset.card_pos.1 hpos
    exact ⟨Finset.empty_subset _, fun _ _ => ⟨s₀, hs₀, by simp⟩⟩
  rw [hP_true, hP₁_false]
  simp

/-- Non-vacuity witness for `not_exists_size_additive_conjunction_of_empty_right` on a 2-attribute
schema. -/
theorem lemma12_empty_right_boundary_witness :
    ∃ P₁ P₂ : SameSchemaDBPair,
      P₁.schema = P₂.schema ∧ P₁.schema.card = 2 ∧
      P₁.leftDB.rowSet.Nonempty ∧ P₁.rightDB.rowSet = ∅ ∧ P₂.rightDB.rowSet.Nonempty := by
  let P₁ : SameSchemaDBPair := ⟨0, [1], [[1, 2]], []⟩
  let P₂ : SameSchemaDBPair := ⟨0, [1], [[3, 4]], [[3, 4]]⟩
  refine ⟨P₁, P₂, rfl, by decide, ⟨[1, 2], by decide⟩, by decide, ⟨[3, 4], by decide⟩⟩

/-- Value-disjoint database union `(r^{(1)} ∪ r^{(2)}, s^{(1)} ∪ s^{(2)})` of Lemma 12, shifting
all values of `P₂` by `(rows(r^{(1)}) ++ rows(s^{(1)})).sum + 1`. -/
def conjSameSchemaDBPair (P₁ P₂ : SameSchemaDBPair) : SameSchemaDBPair :=
  let attrs := P₁.distinctAttrs
  let shift := (P₁.leftDB.rows.flatten ++ P₁.rightDB.rows.flatten).sum + 1
  let shiftRows : RelDatabase → List (List ℕ) := fun db =>
    db.rows.map fun t => attrs.map fun a => db.eval t a + shift
  { headAttr := P₁.headAttr
    tailAttrs := P₁.tailAttrs
    rawRowsLeft := P₁.leftDB.rows ++ shiftRows P₂.leftDB
    rawRowsRight := P₁.rightDB.rows ++ shiftRows P₂.rightDB }

/-- `conjSameSchemaDBPair` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_conjSameSchemaDBPair :
    ComputableInPolyTime (fun p : SameSchemaDBPair × SameSchemaDBPair =>
      conjSameSchemaDBPair p.1 p.2)
      (encPair encSameSchemaDBPair encSameSchemaDBPair) encSameSchemaDBPair := by
  open scoped SameSchemaDBPair in
  let encP := encPair encSameSchemaDBPair encSameSchemaDBPair
  have h1 : ComputableInPolyTime Prod.fst encP encSameSchemaDBPair :=
    ComputableInPolyTime.fst encSameSchemaDBPair encSameSchemaDBPair
  have h2 : ComputableInPolyTime Prod.snd encP encSameSchemaDBPair :=
    ComputableInPolyTime.snd encSameSchemaDBPair encSameSchemaDBPair
  have hL₁ := SameSchemaDBPair.computableInPolyTime_leftDB.comp h1
  have hR₁ := SameSchemaDBPair.computableInPolyTime_rightDB.comp h1
  have hL₂ := SameSchemaDBPair.computableInPolyTime_leftDB.comp h2
  have hR₂ := SameSchemaDBPair.computableInPolyTime_rightDB.comp h2
  have hrowsL₁ := RelDatabase.computableInPolyTime_rows.comp hL₁
  have hrowsR₁ := RelDatabase.computableInPolyTime_rows.comp hR₁
  have hrowsL₂ := RelDatabase.computableInPolyTime_rows.comp hL₂
  have hrowsR₂ := RelDatabase.computableInPolyTime_rows.comp hR₂
  have hattrs : ComputableInPolyTime (fun p : SameSchemaDBPair × SameSchemaDBPair =>
      p.1.distinctAttrs) encP (encList encNat) :=
    RelDatabase.computableInPolyTime_distinctAttrs.comp hL₁
  have hshift : ComputableInPolyTime
      (fun p : SameSchemaDBPair × SameSchemaDBPair =>
        (p.1.leftDB.rows.flatten ++ p.1.rightDB.rows.flatten).sum + 1)
      encP encNat := by polytime
  have hshiftRows : ∀ {dbf : SameSchemaDBPair × SameSchemaDBPair → RelDatabase},
      ComputableInPolyTime dbf encP encRelDatabase →
      ComputableInPolyTime (fun p => (dbf p).rows) encP (encList (encList encNat)) →
      ComputableInPolyTime
        (fun p : SameSchemaDBPair × SameSchemaDBPair =>
          (dbf p).rows.map fun t => p.1.distinctAttrs.map fun a =>
            (dbf p).eval t a + ((p.1.leftDB.rows.flatten ++ p.1.rightDB.rows.flatten).sum + 1))
        encP (encList (encList encNat)) := fun hdb hrows => by
    refine hrows.mapWithInput ?_
    refine (hattrs.comp (ComputableInPolyTime.fst encP (encList encNat))).mapWithInput ?_
    let encZ := encPair (encPair encP (encList encNat)) encNat
    have hz_p : ComputableInPolyTime
        (fun z : ((SameSchemaDBPair × SameSchemaDBPair) × List ℕ) × ℕ => z.1.1) encZ encP :=
      (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
    have hz_t : ComputableInPolyTime
        (fun z : ((SameSchemaDBPair × SameSchemaDBPair) × List ℕ) × ℕ => z.1.2)
        encZ (encList encNat) :=
      (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
    have hz_a : ComputableInPolyTime
        (fun z : ((SameSchemaDBPair × SameSchemaDBPair) × List ℕ) × ℕ => z.2) encZ encNat :=
      ComputableInPolyTime.snd _ _
    have hev := RelDatabase.computableInPolyTime_eval (hdb.comp hz_p) hz_t hz_a
    have hsh := hshift.comp hz_p
    polytime
  unfold conjSameSchemaDBPair
  exact encSameSchemaDBPair_mk_polyTime (by fun_prop) (by fun_prop)
    (hrowsL₁.listAppend' (hshiftRows hL₂ hrowsL₂))
    (hrowsR₁.listAppend' (hshiftRows hR₂ hrowsR₂))

/-- **Lemma 12 (`lem:ind-hardness_conjunction`)**: Let `P₁` and `P₂` be two database pairs over the
same schema (`P₁.schema = P₂.schema`), and let `P = conjSameSchemaDBPair P₁ P₂`.
1. `P.schema = P₁.schema`, `|P.leftDB| = |P₁.leftDB| + |P₂.leftDB|`, and
   `|P.rightDB| = |P₁.rightDB| + |P₂.rightDB|`.
2. Unconditionally for every non-empty `X` (`X.Nonempty`),
   `P.indicator X = (P₁.indicator X && P₂.indicator X)`.
3. Whenever `P₁.rightDB.rowSet.Nonempty ∧ P₂.rightDB.rowSet.Nonempty`, for *every* `X : Finset ℕ`
   (including `X = ∅`), `P.indicator X = (P₁.indicator X && P₂.indicator X)`. -/
theorem lem_ind_hardness_conjunction {P₁ P₂ : SameSchemaDBPair} (hsch : P₁.schema = P₂.schema) :
    let P := conjSameSchemaDBPair P₁ P₂
    P.schema = P₁.schema ∧
    P.leftDB.rowSet.card = P₁.leftDB.rowSet.card + P₂.leftDB.rowSet.card ∧
    P.rightDB.rowSet.card = P₁.rightDB.rowSet.card + P₂.rightDB.rowSet.card ∧
    (∀ X : Finset ℕ, X.Nonempty → P.indicator X = (P₁.indicator X && P₂.indicator X)) ∧
    (P₁.rightDB.rowSet.Nonempty → P₂.rightDB.rowSet.Nonempty →
      ∀ X : Finset ℕ, P.indicator X = (P₁.indicator X && P₂.indicator X)) := by
  classical
  set P := conjSameSchemaDBPair P₁ P₂
  set attrs := P₁.distinctAttrs
  set shift := (P₁.leftDB.rows.flatten ++ P₁.rightDB.rows.flatten).sum + 1
  let shiftFn : RelDatabase → List ℕ → List ℕ := fun db t =>
    attrs.map fun a => db.eval t a + shift
  have hP_sch : P.schema = P₁.schema := rfl
  have hevalL : ∀ r a, P.leftDB.eval r a = P₁.leftDB.eval r a := fun _ _ => rfl
  have hevalR : ∀ s a, P.rightDB.eval s a = P₁.leftDB.eval s a := fun _ _ => rfl
  have hvalL₁_lt : ∀ r ∈ P₁.leftDB.rowSet, ∀ a ∈ P₁.schema, P₁.leftDB.eval r a < shift := by
    intro r hr a ha
    have hrin := RelDatabase.mem_rowSet.1 hr
    have hain : a ∈ P₁.leftDB.distinctAttrs := RelDatabase.mem_schema.1 ha
    have hidx : P₁.leftDB.distinctAttrs.idxOf a < P₁.leftDB.distinctAttrs.length :=
      List.idxOf_lt_length_iff.2 hain
    have hrl := P₁.leftDB.length_of_mem_rows hrin
    rw [P₁.leftDB.eval_of_mem_schema r ha, List.getD_eq_getElem _ _ (hrl ▸ hidx)]
    have hmem : r[P₁.leftDB.distinctAttrs.idxOf a]'(hrl ▸ hidx) ∈
        P₁.leftDB.rows.flatten ++ P₁.rightDB.rows.flatten :=
      List.mem_append_left _ (List.mem_flatten.2 ⟨r, hrin, List.getElem_mem _⟩)
    have := le_list_sum hmem; omega
  have hvalR₁_lt : ∀ s ∈ P₁.rightDB.rowSet, ∀ a ∈ P₁.schema, P₁.rightDB.eval s a < shift := by
    intro s hs a ha
    have hsin := RelDatabase.mem_rowSet.1 hs
    have haR : a ∈ P₁.rightDB.schema := P₁.rightDB_schema.symm ▸ ha
    have hain : a ∈ P₁.rightDB.distinctAttrs := RelDatabase.mem_schema.1 haR
    have hidx : P₁.rightDB.distinctAttrs.idxOf a < P₁.rightDB.distinctAttrs.length :=
      List.idxOf_lt_length_iff.2 hain
    have hsl := P₁.rightDB.length_of_mem_rows hsin
    rw [P₁.rightDB.eval_of_mem_schema s haR, List.getD_eq_getElem _ _ (hsl ▸ hidx)]
    have hmem : s[P₁.rightDB.distinctAttrs.idxOf a]'(hsl ▸ hidx) ∈
        P₁.leftDB.rows.flatten ++ P₁.rightDB.rows.flatten :=
      List.mem_append_right _ (List.mem_flatten.2 ⟨s, hsin, List.getElem_mem _⟩)
    have := le_list_sum hmem; omega
  have hrowSet_union : ∀ (db₁ db₂ dbU : RelDatabase),
      db₁.distinctAttrs = attrs → dbU.distinctAttrs = attrs →
      db₂.schema = P₁.schema →
      (∀ r ∈ db₁.rowSet, ∀ a ∈ P₁.schema, db₁.eval r a < shift) →
      dbU.rawRows = db₁.rows ++ db₂.rows.map (shiftFn db₂) →
      dbU.rowSet = db₁.rowSet ∪ db₂.rowSet.image (shiftFn db₂) ∧
      Disjoint db₁.rowSet (db₂.rowSet.image (shiftFn db₂)) ∧
      dbU.rowSet.card = db₁.rowSet.card + db₂.rowSet.card := by
    intro db₁ db₂ dbU hd₁ hdU hsch₂ hlt₁ hraw
    have hset : dbU.rowSet = db₁.rowSet ∪ db₂.rowSet.image (shiftFn db₂) := by
      ext r
      rw [RelDatabase.mem_rowSet, RelDatabase.mem_rows_iff, hraw]
      simp only [List.mem_append, List.mem_map, Finset.mem_union, Finset.mem_image,
        RelDatabase.mem_rowSet]
      constructor
      · rintro ⟨raw, hold | ⟨t, ht, rfl⟩, rfl⟩
        · left
          rw [hdU, ← hd₁, normalizeRow_eq_self (db₁.length_of_mem_rows hold)]
          exact hold
        · right
          refine ⟨t, ht, ?_⟩
          rw [hdU, normalizeRow_eq_self (by simp [shiftFn])]
      · rintro (hr₁ | ⟨t, ht, rfl⟩)
        · refine ⟨r, Or.inl hr₁, ?_⟩
          rw [hdU, ← hd₁, normalizeRow_eq_self (db₁.length_of_mem_rows hr₁)]
        · refine ⟨shiftFn db₂ t, Or.inr ⟨t, ht, rfl⟩, ?_⟩
          rw [hdU, normalizeRow_eq_self (by simp [shiftFn])]
    have hdisj : Disjoint db₁.rowSet (db₂.rowSet.image (shiftFn db₂)) := by
      rw [Finset.disjoint_left]
      intro r hr₁ hr₂
      obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 hr₂
      have ha₀ : P₁.headAttr ∈ P₁.schema := P₁.leftDB.headAttr_mem_schema
      have h1 := hlt₁ (shiftFn db₂ t) hr₁ P₁.headAttr ha₀
      have h2 : db₁.eval (shiftFn db₂ t) P₁.headAttr = db₂.eval t P₁.headAttr + shift := by
        have ha₀_1 : P₁.headAttr ∈ db₁.schema := by
          rw [RelDatabase.mem_schema, hd₁]; exact RelDatabase.mem_schema.1 ha₀
        have := db₁.eval_map_distinctAttrs (fun a => db₂.eval t a + shift) ha₀_1
        simpa [shiftFn, hd₁] using this
      rw [h2] at h1; omega
    have hinj : Set.InjOn (shiftFn db₂) (db₂.rowSet : Set (List ℕ)) := by
      have hlattrs : attrs = P₁.leftDB.distinctAttrs := rfl
      intro t₁ ht₁ t₂ ht₂ heq
      rw [db₂.row_eq_iff_forall_eval ht₁ ht₂]
      intro a ha
      have ha₁ : a ∈ P₁.schema := hsch₂ ▸ ha
      have h1 := P₁.leftDB.eval_map_distinctAttrs (fun c => db₂.eval t₁ c + shift) ha₁
      have h2 := P₁.leftDB.eval_map_distinctAttrs (fun c => db₂.eval t₂ c + shift) ha₁
      have hcongr : P₁.leftDB.eval (shiftFn db₂ t₁) a = P₁.leftDB.eval (shiftFn db₂ t₂) a :=
        congrArg (fun r => P₁.leftDB.eval r a) heq
      dsimp only [shiftFn] at hcongr
      rw [hlattrs, h1, h2] at hcongr
      omega
    have hcard : dbU.rowSet.card = db₁.rowSet.card + db₂.rowSet.card := by
      rw [hset, Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injOn hinj]
    exact ⟨hset, hdisj, hcard⟩
  obtain ⟨hL_set, _, hL_card⟩ := hrowSet_union P₁.leftDB P₂.leftDB P.leftDB rfl rfl hsch.symm
    hvalL₁_lt rfl
  obtain ⟨hR_set, _, hR_card⟩ := hrowSet_union P₁.rightDB P₂.rightDB P.rightDB rfl rfl hsch.symm
    hvalR₁_lt rfl
  have hind_core : ∀ X : Finset ℕ,
      (X.Nonempty ∨ (P₁.rightDB.rowSet.Nonempty ∧ P₂.rightDB.rowSet.Nonempty)) →
      P.indicator X = (P₁.indicator X && P₂.indicator X) := by
    intro X hcond
    rw [Bool.eq_iff_iff, Bool.and_eq_true, SameSchemaDBPair.indicator_eq_true_iff,
      SameSchemaDBPair.indicator_eq_true_iff, SameSchemaDBPair.indicator_eq_true_iff]
    have hlattrs : attrs = P₁.leftDB.distinctAttrs := rfl
    have heval_shift : ∀ (db : RelDatabase) (t : List ℕ) {a : ℕ} (ha : a ∈ P₁.schema),
        P₁.leftDB.eval (shiftFn db t) a = db.eval t a + shift := fun db t a ha => by
      dsimp only [shiftFn]
      rw [hlattrs]
      exact P₁.leftDB.eval_map_distinctAttrs (fun c => db.eval t c + shift) ha
    constructor
    · rintro ⟨hXsub, hrows⟩
      rw [hP_sch] at hXsub
      refine ⟨⟨hXsub, fun r₁ hr₁ => ?_⟩, ⟨hsch ▸ hXsub, fun r₂ hr₂ => ?_⟩⟩
      · obtain ⟨s, hs, hall⟩ := hrows r₁ (hL_set ▸ Finset.mem_union_left _ hr₁)
        rw [hR_set, Finset.mem_union, Finset.mem_image] at hs
        rcases hs with hs₁ | ⟨t₂, _, rfl⟩
        · exact ⟨s, hs₁, hall⟩
        · rcases hcond with ⟨a, haX⟩ | ⟨⟨s₀, hs₀⟩, _⟩
          · exfalso
            have heq := hall a haX
            rw [hevalL, hevalR, heval_shift P₂.rightDB t₂ (hXsub haX)] at heq
            have hlt := hvalL₁_lt r₁ hr₁ a (hXsub haX)
            omega
          · by_cases hXne : X.Nonempty
            · obtain ⟨a, haX⟩ := hXne
              exfalso
              have heq := hall a haX
              rw [hevalL, hevalR, heval_shift P₂.rightDB t₂ (hXsub haX)] at heq
              have hlt := hvalL₁_lt r₁ hr₁ a (hXsub haX)
              omega
            · rw [Finset.not_nonempty_iff_eq_empty] at hXne
              subst hXne
              exact ⟨s₀, hs₀, by simp⟩
      · obtain ⟨s, hs, hall⟩ := hrows (shiftFn P₂.leftDB r₂)
          (hL_set ▸ Finset.mem_union_right _ (Finset.mem_image_of_mem _ hr₂))
        rw [hR_set, Finset.mem_union, Finset.mem_image] at hs
        rcases hs with hs₁ | ⟨t₂, ht₂, rfl⟩
        · rcases hcond with ⟨a, haX⟩ | ⟨_, ⟨s₀, hs₀⟩⟩
          · exfalso
            have heq := hall a haX
            rw [hevalL, hevalR, heval_shift P₂.leftDB r₂ (hXsub haX)] at heq
            have hlt : P₁.leftDB.eval s a < shift := hvalR₁_lt s hs₁ a (hXsub haX)
            omega
          · by_cases hXne : X.Nonempty
            · obtain ⟨a, haX⟩ := hXne
              exfalso
              have heq := hall a haX
              rw [hevalL, hevalR, heval_shift P₂.leftDB r₂ (hXsub haX)] at heq
              have hlt : P₁.leftDB.eval s a < shift := hvalR₁_lt s hs₁ a (hXsub haX)
              omega
            · rw [Finset.not_nonempty_iff_eq_empty] at hXne
              subst hXne
              exact ⟨s₀, hs₀, by simp⟩
        · refine ⟨t₂, ht₂, fun a haX => ?_⟩
          have heq := hall a haX
          rw [hevalL, hevalR, heval_shift P₂.leftDB r₂ (hXsub haX),
            heval_shift P₂.rightDB t₂ (hXsub haX)] at heq
          omega
    · rintro ⟨⟨hXsub, hrows₁⟩, ⟨_, hrows₂⟩⟩
      refine ⟨hXsub, fun r hr => ?_⟩
      rw [hL_set, Finset.mem_union, Finset.mem_image] at hr
      rcases hr with hr₁ | ⟨r₂, hr₂, rfl⟩
      · obtain ⟨s₁, hs₁, hall₁⟩ := hrows₁ r hr₁
        exact ⟨s₁, hR_set ▸ Finset.mem_union_left _ hs₁, hall₁⟩
      · obtain ⟨s₂, hs₂, hall₂⟩ := hrows₂ r₂ hr₂
        refine ⟨shiftFn P₂.rightDB s₂,
          hR_set ▸ Finset.mem_union_right _ (Finset.mem_image_of_mem _ hs₂), fun a haX => ?_⟩
        rw [hevalL, hevalR, heval_shift P₂.leftDB r₂ (hXsub haX),
          heval_shift P₂.rightDB s₂ (hXsub haX), hall₂ a haX]
  exact ⟨hP_sch, hL_card, hR_card,
    fun X hne => hind_core X (Or.inl hne),
    fun hs₁ hs₂ X => hind_core X (Or.inr ⟨hs₁, hs₂⟩)⟩

/-! ### Lemma 13: Antimonotone DNF Representation (`lem:ind-hardness_DNF`) -/

/-- Antimonotone formula in disjunctive normal form (`⋁_{j=1}^m ⋀_{v ∈ M_j} ¬x_v`) over a
non-empty variable set. -/
@[ext]
structure AntimonotoneDNFFormula where
  /-- Base variable identifier ensuring `varSet` is non-empty. -/
  headVar : ℕ
  /-- Additional declared variable identifiers. -/
  tailVars : List ℕ
  /-- List of conjunctive clauses of negative literals (`¬x_v`). -/
  clauses : List (List ℕ)
  deriving DecidableEq

/-- Canonical binary encoding of `AntimonotoneDNFFormula`. -/
enc_structure encAntimonotoneDNFFormula : AntimonotoneDNFFormula where
  headVar : encNat, tailVars : (encList encNat), clauses : (encList (encList encNat))

namespace AntimonotoneDNFFormula

/-- Deduplicated non-empty list of declared variables of `D`. -/
def distinctVars (D : AntimonotoneDNFFormula) : List ℕ :=
  selectDistinct (D.headVar :: D.tailVars) (List.replicate (D.tailVars.length + 1) true)

/-- Finite variable set `var(D)`. -/
def varSet (D : AntimonotoneDNFFormula) : Finset ℕ :=
  D.distinctVars.toFinset

/-- Conjunctive clauses restricted to declared variables in `D.distinctVars`. -/
def cleanClauses (D : AntimonotoneDNFFormula) : List (List ℕ) :=
  D.clauses.map fun M => M.filter (· ∈ D.distinctVars)

/-- Assignment `A : Finset ℕ` satisfies `D` when `A ⊆ var(D)` and some conjunctive clause in
`D.cleanClauses` is disjoint from `A`. -/
def Satisfies (D : AntimonotoneDNFFormula) (A : Finset ℕ) : Prop :=
  A ⊆ D.varSet ∧ ∃ M ∈ D.cleanClauses, ∀ v ∈ M, v ∉ A

/-- Boolean indicator `f_D(A)`. -/
def indicator (D : AntimonotoneDNFFormula) (A : Finset ℕ) : Bool :=
  decide (A ⊆ D.varSet) && D.cleanClauses.any fun M => M.all fun v => decide (v ∉ A)

theorem indicator_eq_true_iff (D : AntimonotoneDNFFormula) (A : Finset ℕ) :
    D.indicator A = true ↔ D.Satisfies A := by
  simp [indicator, Satisfies, List.any_eq_true, List.all_eq_true]

@[fun_prop]
theorem computableInPolyTime_distinctVars :
    ComputableInPolyTime distinctVars encAntimonotoneDNFFormula (encList encNat) := by
  open scoped AntimonotoneDNFFormula in
  unfold distinctVars
  fun_prop

@[fun_prop]
theorem computableInPolyTime_cleanClauses :
    ComputableInPolyTime cleanClauses encAntimonotoneDNFFormula (encList (encList encNat)) := by
  open scoped AntimonotoneDNFFormula in
  unfold cleanClauses
  fun_prop

end AntimonotoneDNFFormula

/-- Database pair `(r, s)` over `var(D)` constructed in Lemma 13 (`lem:ind-hardness_DNF`). -/
def dnfToSameSchemaDBPair (D : AntimonotoneDNFFormula) : SameSchemaDBPair :=
  let attrs := D.distinctVars
  let clean := D.cleanClauses
  if decide (clean = []) then
    { headAttr := D.headVar
      tailAttrs := D.tailVars
      rawRowsLeft := [attrs.map fun _ => 0]
      rawRowsRight := [] }
  else
    let cross := clean.length + 1
    let rRows := clean.zipIdx.map fun p =>
      attrs.map fun a => if decide (a ∈ p.1) then p.2 + 1 else 0
    let sRows := clean.zipIdx.flatMap fun q =>
      clean.zipIdx.map fun p =>
        attrs.map fun a =>
          if decide (a ∈ q.1) then cross else if decide (a ∈ p.1) then p.2 + 1 else 0
    { headAttr := D.headVar
      tailAttrs := D.tailVars
      rawRowsLeft := rRows
      rawRowsRight := sRows }

/-- **Lemma 13 (`lem:ind-hardness_DNF`)**: `dnfToSameSchemaDBPair` is computable in polynomial time,
preserves the schema (`schema = D.varSet`), and satisfies `f_{(r, s)}(X) = f_D(X)` for *every*
`X : Finset ℕ`. -/
theorem lem_ind_hardness_DNF :
    ComputableInPolyTime dnfToSameSchemaDBPair encAntimonotoneDNFFormula encSameSchemaDBPair ∧
    ∀ D : AntimonotoneDNFFormula,
      (dnfToSameSchemaDBPair D).schema = D.varSet ∧
      ∀ X : Finset ℕ, (dnfToSameSchemaDBPair D).indicator X = D.indicator X := by
  refine ⟨?_, fun D => ?_⟩
  · open scoped AntimonotoneDNFFormula SameSchemaDBPair in
    have hV := AntimonotoneDNFFormula.computableInPolyTime_distinctVars
    have hC := AntimonotoneDNFFormula.computableInPolyTime_cleanClauses
    have hzip : ComputableInPolyTime
        (fun D : AntimonotoneDNFFormula => D.cleanClauses.zipIdx)
        encAntimonotoneDNFFormula (encList (encPair (encList encNat) encUnary)) := by
      fun_prop
    have hcross : ComputableInPolyTime
        (fun D : AntimonotoneDNFFormula => D.cleanClauses.length + 1)
        encAntimonotoneDNFFormula encNat :=
      ComputableInPolyTime.unary_to_binary.comp (by fun_prop)
    have hrRows : ComputableInPolyTime
        (fun D : AntimonotoneDNFFormula =>
          D.cleanClauses.zipIdx.map fun p =>
            D.distinctVars.map fun a => if decide (a ∈ p.1) then p.2 + 1 else 0)
        encAntimonotoneDNFFormula (encList (encList encNat)) := by
      refine hzip.mapWithInput ?_
      refine (hV.comp (by fun_prop)).mapWithInput ?_
      exact ComputableInPolyTime.ite' (encC := encBool) (by polytime)
        (ComputableInPolyTime.unary_to_binary.comp (by fun_prop))
        (ComputableInPolyTime.const 0)
    have hsRows : ComputableInPolyTime
        (fun D : AntimonotoneDNFFormula =>
          D.cleanClauses.zipIdx.flatMap fun q =>
            D.cleanClauses.zipIdx.map fun p =>
              D.distinctVars.map fun a =>
                if decide (a ∈ q.1) then D.cleanClauses.length + 1
                else if decide (a ∈ p.1) then p.2 + 1 else 0)
        encAntimonotoneDNFFormula (encList (encList encNat)) := by
      refine hzip.flatMapWithInput ?_
      let encP := encPair encAntimonotoneDNFFormula (encPair (encList encNat) encUnary)
      refine (hzip.comp (ComputableInPolyTime.fst _ _)).mapWithInput ?_
      let encQ := encPair encP (encPair (encList encNat) encUnary)
      have hq_D : ComputableInPolyTime
          (fun t : (AntimonotoneDNFFormula × (List ℕ × ℕ)) × (List ℕ × ℕ) => t.1.1)
          encQ encAntimonotoneDNFFormula :=
        (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
      refine (hV.comp hq_D).mapWithInput ?_
      let encW := encPair encQ encNat
      have hw_D : ComputableInPolyTime
          (fun w : ((AntimonotoneDNFFormula × (List ℕ × ℕ)) × (List ℕ × ℕ)) × ℕ => w.1.1.1)
          encW encAntimonotoneDNFFormula :=
        hq_D.comp (ComputableInPolyTime.fst _ _)
      have hw_q1 : ComputableInPolyTime
          (fun w : ((AntimonotoneDNFFormula × (List ℕ × ℕ)) × (List ℕ × ℕ)) × ℕ => w.1.1.2.1)
          encW (encList encNat) :=
        (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp
          ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)))
      have hw_p1 : ComputableInPolyTime
          (fun w : ((AntimonotoneDNFFormula × (List ℕ × ℕ)) × (List ℕ × ℕ)) × ℕ => w.1.2.1)
          encW (encList encNat) :=
        (ComputableInPolyTime.fst _ _).comp
          ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
      have hw_p2 : ComputableInPolyTime
          (fun w : ((AntimonotoneDNFFormula × (List ℕ × ℕ)) × (List ℕ × ℕ)) × ℕ => w.1.2.2)
          encW encUnary :=
        (ComputableInPolyTime.snd _ _).comp
          ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
      have hw_a : ComputableInPolyTime
          (fun w : ((AntimonotoneDNFFormula × (List ℕ × ℕ)) × (List ℕ × ℕ)) × ℕ => w.2)
          encW encNat :=
        ComputableInPolyTime.snd _ _
      refine ComputableInPolyTime.ite' (encC := encBool) (by polytime) (hcross.comp hw_D) ?_
      exact ComputableInPolyTime.ite' (encC := encBool) (by polytime)
        (ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.unary_succ.comp hw_p2))
        (ComputableInPolyTime.const 0)
    have hr0_list : ComputableInPolyTime
        (fun D : AntimonotoneDNFFormula => [D.distinctVars.map fun _ => 0])
        encAntimonotoneDNFFormula (encList (encList encNat)) :=
      .cons' (hV.mapWithInput (.const 0)) (.const [])
    unfold dnfToSameSchemaDBPair
    exact ComputableInPolyTime.ite' (encC := encBool) (by polytime)
      (encSameSchemaDBPair_mk_polyTime (by fun_prop) (by fun_prop) hr0_list (.const []))
      (encSameSchemaDBPair_mk_polyTime (by fun_prop) (by fun_prop) hrRows hsRows)
  · set P := dnfToSameSchemaDBPair D
    set attrs := D.distinctVars
    set clean := D.cleanClauses
    have hsch : P.schema = D.varSet := by
      unfold P dnfToSameSchemaDBPair; dsimp only
      split_ifs <;> rfl
    refine ⟨hsch, fun X => ?_⟩
    rw [Bool.eq_iff_iff, SameSchemaDBPair.indicator_eq_true_iff,
      AntimonotoneDNFFormula.indicator_eq_true_iff, SameSchemaDBPair.isINDIdentity_iff,
      AntimonotoneDNFFormula.Satisfies, hsch]
    refine and_congr_right fun hXsub => ?_
    unfold P dnfToSameSchemaDBPair; dsimp only
    rcases hclean : clean with _ | ⟨M₀, Mrest⟩
    · simp only [clean, hclean, decide_true, ↓reduceIte, List.not_mem_nil, false_and,
        exists_false, iff_false, not_forall, SameSchemaDBPair.leftDB_mk,
        SameSchemaDBPair.rightDB_mk, RelDatabase.rowSet_mk_nil]
      let r0 := attrs.map fun _ => 0
      have hdist_r0 : (⟨D.headVar, D.tailVars, [r0]⟩ : RelDatabase).distinctAttrs = attrs := rfl
      have hr0 : r0 ∈ (⟨D.headVar, D.tailVars, [r0]⟩ : RelDatabase).rowSet := by
        rw [RelDatabase.mem_rowSet, RelDatabase.mem_rows_iff]
        exact ⟨r0, List.mem_singleton_self _, normalizeRow_eq_self (by rw [hdist_r0]; simp [r0])⟩
      refine ⟨r0, hr0, ?_⟩
      rintro ⟨s, hs, -⟩
      exact Finset.notMem_empty s hs
    · have hne_nil : ¬(M₀ :: Mrest) = [] := List.cons_ne_nil _ _
      simp only [clean, hclean, hne_nil, decide_false, Bool.false_eq_true, ↓reduceIte,
        SameSchemaDBPair.leftDB_mk, SameSchemaDBPair.rightDB_mk]
      set Ms := M₀ :: Mrest
      set cross := Ms.length + 1
      set dbL : RelDatabase :=
        { headAttr := D.headVar
          tailAttrs := D.tailVars
          rawRows := Ms.zipIdx.map fun p =>
            attrs.map fun a => if decide (a ∈ p.1) then p.2 + 1 else 0 }
      set dbR : RelDatabase :=
        { headAttr := D.headVar
          tailAttrs := D.tailVars
          rawRows := Ms.zipIdx.flatMap fun q =>
            Ms.zipIdx.map fun p =>
              attrs.map fun a =>
                if decide (a ∈ q.1) then cross else if decide (a ∈ p.1) then p.2 + 1 else 0 }
      change (∀ r ∈ dbL.rowSet, ∃ s ∈ dbR.rowSet, ∀ a ∈ X, dbL.eval r a = dbR.eval s a) ↔ _
      have hdistL : dbL.distinctAttrs = attrs := rfl
      have hdistR : dbR.distinctAttrs = attrs := rfl
      have hschL : dbL.schema = D.varSet := rfl
      have hschR : dbR.schema = D.varSet := rfl
      let rRow : ℕ → List ℕ := fun i =>
        attrs.map fun a => if decide (a ∈ Ms.getD i []) then i + 1 else 0
      let sRow : ℕ → ℕ → List ℕ := fun j i =>
        attrs.map fun a =>
          if decide (a ∈ Ms.getD j []) then cross
          else if decide (a ∈ Ms.getD i []) then i + 1 else 0
      have hrRow_len : ∀ i, (rRow i).length = dbL.distinctAttrs.length := fun i => by
        simp [rRow, hdistL]
      have hsRow_len : ∀ j i, (sRow j i).length = dbR.distinctAttrs.length := fun j i => by
        simp [sRow, hdistR]
      have hrRow_mem : ∀ i < Ms.length, rRow i ∈ dbL.rowSet := by
        intro i hi
        rw [RelDatabase.mem_rowSet, RelDatabase.mem_rows_iff]
        refine ⟨rRow i, List.mem_map.2 ⟨(Ms[i], i), mem_zipIdx_iff.2 ⟨hi, rfl⟩, ?_⟩,
          normalizeRow_eq_self (hrRow_len i)⟩
        dsimp only [rRow]
        rw [List.getD_eq_getElem _ _ hi]
      have hsRow_mem : ∀ j < Ms.length, ∀ i < Ms.length, sRow j i ∈ dbR.rowSet := by
        intro j hj i hi
        rw [RelDatabase.mem_rowSet, RelDatabase.mem_rows_iff]
        refine ⟨sRow j i, List.mem_flatMap.2 ⟨(Ms[j], j), mem_zipIdx_iff.2 ⟨hj, rfl⟩,
          List.mem_map.2 ⟨(Ms[i], i), mem_zipIdx_iff.2 ⟨hi, rfl⟩, ?_⟩⟩,
          normalizeRow_eq_self (hsRow_len j i)⟩
        dsimp only [sRow]
        rw [List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ hi]
      have hmem_L : ∀ r ∈ dbL.rowSet, ∃ i < Ms.length, r = rRow i := by
        intro r hr
        rw [RelDatabase.mem_rowSet, RelDatabase.mem_rows_iff] at hr
        obtain ⟨raw, hraw, rfl⟩ := hr
        obtain ⟨⟨M, i⟩, hMi, rfl⟩ := List.mem_map.1 hraw
        obtain ⟨hi, rfl⟩ := mem_zipIdx_iff.1 hMi
        refine ⟨i, hi, ?_⟩
        have heq_r : (attrs.map fun a => if decide (a ∈ Ms[i]) then i + 1 else 0) = rRow i := by
          dsimp only [rRow]; rw [List.getD_eq_getElem _ _ hi]
        rw [heq_r, normalizeRow_eq_self (hrRow_len i)]
      have hmem_R : ∀ s ∈ dbR.rowSet, ∃ j < Ms.length, ∃ i < Ms.length, s = sRow j i := by
        intro s hs
        rw [RelDatabase.mem_rowSet, RelDatabase.mem_rows_iff] at hs
        obtain ⟨raw, hraw, rfl⟩ := hs
        obtain ⟨⟨Mj, j⟩, hMj, hmap⟩ := List.mem_flatMap.1 hraw
        obtain ⟨⟨Mi, i⟩, hMi, rfl⟩ := List.mem_map.1 hmap
        obtain ⟨hj, rfl⟩ := mem_zipIdx_iff.1 hMj
        obtain ⟨hi, rfl⟩ := mem_zipIdx_iff.1 hMi
        refine ⟨j, hj, i, hi, ?_⟩
        have heq_s : (attrs.map fun a =>
            if decide (a ∈ Ms[j]) then cross
            else if decide (a ∈ Ms[i]) then i + 1 else 0) = sRow j i := by
          dsimp only [sRow]; rw [List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ hi]
        rw [heq_s, normalizeRow_eq_self (hsRow_len j i)]
      have heval_r : ∀ i {a : ℕ} (ha : a ∈ D.varSet),
          dbL.eval (rRow i) a = if decide (a ∈ Ms.getD i []) then i + 1 else 0 := fun i a ha => by
        dsimp only [rRow]; rw [← hdistL]; exact dbL.eval_map_distinctAttrs _ (hschL ▸ ha)
      have heval_s : ∀ j i {a : ℕ} (ha : a ∈ D.varSet),
          dbR.eval (sRow j i) a =
            if decide (a ∈ Ms.getD j []) then cross
            else if decide (a ∈ Ms.getD i []) then i + 1 else 0 := fun j i a ha => by
        dsimp only [sRow]; rw [← hdistR]; exact dbR.eval_map_distinctAttrs _ (hschR ▸ ha)
      constructor
      · intro hrows
        obtain ⟨s, hs, hall⟩ := hrows (rRow 0) (hrRow_mem 0 (by simp [Ms]))
        obtain ⟨j, hj, i, hi, rfl⟩ := hmem_R s hs
        refine ⟨Ms[j], List.getElem_mem hj, fun v hv hvX => ?_⟩
        have hvS : v ∈ D.varSet := hXsub hvX
        have heq := hall v hvX
        have h1 : dbL.eval (rRow 0) v = if decide (v ∈ Ms.getD 0 []) then 1 else 0 :=
          heval_r 0 hvS
        have h2 : dbR.eval (sRow j i) v = cross := by
          rw [heval_s j i hvS, List.getD_eq_getElem _ _ hj]
          simp [hv]
        rw [h1, h2] at heq
        have hcross_ge : 2 ≤ cross := by simp [cross, Ms]
        split_ifs at heq; omega
      · rintro ⟨M, hM, hdisj⟩ r hr
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hM
        obtain ⟨i, hi, rfl⟩ := hmem_L r hr
        refine ⟨sRow j i, hsRow_mem j hj i hi, fun a haX => ?_⟩
        have haS : a ∈ D.varSet := hXsub haX
        have ha_not_Mj : a ∉ Ms[j] := fun haM => hdisj a haM haX
        have h1 : dbL.eval (rRow i) a = if decide (a ∈ Ms.getD i []) then i + 1 else 0 :=
          heval_r i haS
        have h2 : dbR.eval (sRow j i) a = if decide (a ∈ Ms.getD i []) then i + 1 else 0 := by
          rw [heval_s j i haS, List.getD_eq_getElem _ _ hj]
          simp [ha_not_Mj]
        exact h1.trans h2.symm

/-! ### `WA3NS ≤_FPT INDIdentity` and Theorem 2 (`thm:ind_W[3]`) -/

/-- Block-shifted polynomial-time combination of Lemma 12 and Lemma 13 mapping any
`F : WA3NSFormula` to a `SameSchemaDBPair` over `var(F)` whose indicator function equals
`F.indicator`. DNF `r` is assigned the disjoint value interval `[r * B, (r + 1) * B)` where
`B = (F.cleanDNFs.map List.length).sum + 3`, avoiding exponential value growth across conjunctions.
-/
def wa3nsToSameSchemaDBPair (F : WA3NSFormula) : SameSchemaDBPair :=
  let attrs := F.distinctVars
  let Ds := F.cleanDNFs
  if decide (Ds = []) then
    { headAttr := F.headVar
      tailAttrs := F.tailVars
      rawRowsLeft := []
      rawRowsRight := [attrs.map fun _ => 0] }
  else if Ds.any (fun D => decide (D = [])) then
    { headAttr := F.headVar
      tailAttrs := F.tailVars
      rawRowsLeft := [attrs.map fun _ => 0]
      rawRowsRight := [] }
  else
    let B := (Ds.map List.length).sum + 3
    let rRows := Ds.zipIdx.flatMap fun dPair =>
      let offset := dPair.2 * B
      dPair.1.zipIdx.map fun p =>
        attrs.map fun a => offset + (if decide (a ∈ p.1) then p.2 + 1 else 0)
    let sRows := Ds.zipIdx.flatMap fun dPair =>
      let offset := dPair.2 * B
      let cross := dPair.1.length + 1
      dPair.1.zipIdx.flatMap fun q =>
        dPair.1.zipIdx.map fun p =>
          attrs.map fun a =>
            offset + (if decide (a ∈ q.1) then cross
              else if decide (a ∈ p.1) then p.2 + 1 else 0)
    { headAttr := F.headVar
      tailAttrs := F.tailVars
      rawRowsLeft := rRows
      rawRowsRight := sRows }

/-- `wa3nsToSameSchemaDBPair` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_wa3nsToSameSchemaDBPair :
    ComputableInPolyTime wa3nsToSameSchemaDBPair encWA3NSFormula encSameSchemaDBPair := by
  open scoped WA3NSFormula SameSchemaDBPair in
  have hV := WA3NSFormula.computableInPolyTime_distinctVars
  have hD := WA3NSFormula.computableInPolyTime_cleanDNFs
  have hB : ComputableInPolyTime
      (fun F : WA3NSFormula => (F.cleanDNFs.map List.length).sum + 3)
      encWA3NSFormula encNat := by
    have hlens : ComputableInPolyTime (fun F : WA3NSFormula => F.cleanDNFs.map List.length)
        encWA3NSFormula (encList encNat) :=
      hD.mapWithInput (ComputableInPolyTime.unary_to_binary.comp (by fun_prop))
    polytime
  have hzipD : ComputableInPolyTime (fun F : WA3NSFormula => F.cleanDNFs.zipIdx)
      encWA3NSFormula (encList (encPair (encList (encList encNat)) encUnary)) := by
    fun_prop
  have hrRows : ComputableInPolyTime
      (fun F : WA3NSFormula =>
        let B := (F.cleanDNFs.map List.length).sum + 3
        F.cleanDNFs.zipIdx.flatMap fun dPair =>
          let offset := dPair.2 * B
          dPair.1.zipIdx.map fun p =>
            F.distinctVars.map fun a => offset + (if decide (a ∈ p.1) then p.2 + 1 else 0))
      encWA3NSFormula (encList (encList encNat)) := by
    refine hzipD.flatMapWithInput ?_
    let encZ := encPair encWA3NSFormula (encPair (encList (encList encNat)) encUnary)
    have hzipM : ComputableInPolyTime
        (fun z : WA3NSFormula × (List (List ℕ) × ℕ) => z.2.1.zipIdx)
        encZ (encList (encPair (encList encNat) encUnary)) := by fun_prop
    refine hzipM.mapWithInput ?_
    have hu_F : ComputableInPolyTime
        (fun u : (WA3NSFormula × (List (List ℕ) × ℕ)) × (List ℕ × ℕ) => u.1.1)
        (encPair encZ (encPair (encList encNat) encUnary)) encWA3NSFormula :=
      (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
    refine (hV.comp hu_F).mapWithInput ?_
    let encW := encPair (encPair encZ (encPair (encList encNat) encUnary)) encNat
    have hw_F : ComputableInPolyTime
        (fun w : ((WA3NSFormula × (List (List ℕ) × ℕ)) × (List ℕ × ℕ)) × ℕ => w.1.1.1)
        encW encWA3NSFormula :=
      hu_F.comp (ComputableInPolyTime.fst _ _)
    have hw_k : ComputableInPolyTime
        (fun w : ((WA3NSFormula × (List (List ℕ) × ℕ)) × (List ℕ × ℕ)) × ℕ => w.1.1.2.2)
        encW encUnary :=
      (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp
        ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)))
    have hw_e : ComputableInPolyTime
        (fun w : ((WA3NSFormula × (List (List ℕ) × ℕ)) × (List ℕ × ℕ)) × ℕ => w.1.2.1)
        encW (encList encNat) :=
      (ComputableInPolyTime.fst _ _).comp
        ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
    have hw_i : ComputableInPolyTime
        (fun w : ((WA3NSFormula × (List (List ℕ) × ℕ)) × (List ℕ × ℕ)) × ℕ => w.1.2.2)
        encW encUnary :=
      (ComputableInPolyTime.snd _ _).comp
        ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
    have hw_a : ComputableInPolyTime
        (fun w : ((WA3NSFormula × (List (List ℕ) × ℕ)) × (List ℕ × ℕ)) × ℕ => w.2)
        encW encNat :=
      ComputableInPolyTime.snd _ _
    have hB_w := hB.comp hw_F
    have hr_bin := ComputableInPolyTime.unary_to_binary.comp hw_k
    have hp_bin := ComputableInPolyTime.unary_to_binary.comp
      (ComputableInPolyTime.unary_succ.comp hw_i)
    polytime
  have hsRows : ComputableInPolyTime
      (fun F : WA3NSFormula =>
        let B := (F.cleanDNFs.map List.length).sum + 3
        F.cleanDNFs.zipIdx.flatMap fun dPair =>
          let offset := dPair.2 * B
          let cross := dPair.1.length + 1
          dPair.1.zipIdx.flatMap fun q =>
            dPair.1.zipIdx.map fun p =>
              F.distinctVars.map fun a =>
                offset + (if decide (a ∈ q.1) then cross
                  else if decide (a ∈ p.1) then p.2 + 1 else 0))
      encWA3NSFormula (encList (encList encNat)) := by
    refine hzipD.flatMapWithInput ?_
    let encZ := encPair encWA3NSFormula (encPair (encList (encList encNat)) encUnary)
    have hzipM : ComputableInPolyTime
        (fun z : WA3NSFormula × (List (List ℕ) × ℕ) => z.2.1.zipIdx)
        encZ (encList (encPair (encList encNat) encUnary)) := by fun_prop
    refine hzipM.flatMapWithInput ?_
    let encU := encPair encZ (encPair (encList encNat) encUnary)
    refine (hzipM.comp (ComputableInPolyTime.fst _ _)).mapWithInput ?_
    let encT := encPair encU (encPair (encList encNat) encUnary)
    have ht_z : ComputableInPolyTime
        (fun t : ((WA3NSFormula × (List (List ℕ) × ℕ)) × (List ℕ × ℕ)) × (List ℕ × ℕ) => t.1.1)
        encT encZ :=
      (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
    refine ((hV.comp (ComputableInPolyTime.fst _ _)).comp ht_z).mapWithInput ?_
    let encW := encPair encT encNat
    have hw_z : ComputableInPolyTime
        (fun w : (((WA3NSFormula × (List (List ℕ) × ℕ)) × (List ℕ × ℕ)) × (List ℕ × ℕ)) × ℕ =>
          w.1.1.1) encW encZ :=
      ht_z.comp (ComputableInPolyTime.fst _ _)
    have hw_F : ComputableInPolyTime
        (fun w : (((WA3NSFormula × (List (List ℕ) × ℕ)) × (List ℕ × ℕ)) × (List ℕ × ℕ)) × ℕ =>
          w.1.1.1.1) encW encWA3NSFormula :=
      (ComputableInPolyTime.fst _ _).comp hw_z
    have hw_D : ComputableInPolyTime
        (fun w : (((WA3NSFormula × (List (List ℕ) × ℕ)) × (List ℕ × ℕ)) × (List ℕ × ℕ)) × ℕ =>
          w.1.1.1.2.1) encW (encList (encList encNat)) :=
      (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp hw_z)
    have hw_k : ComputableInPolyTime
        (fun w : (((WA3NSFormula × (List (List ℕ) × ℕ)) × (List ℕ × ℕ)) × (List ℕ × ℕ)) × ℕ =>
          w.1.1.1.2.2) encW encUnary :=
      (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp hw_z)
    have hw_qe : ComputableInPolyTime
        (fun w : (((WA3NSFormula × (List (List ℕ) × ℕ)) × (List ℕ × ℕ)) × (List ℕ × ℕ)) × ℕ =>
          w.1.1.2.1) encW (encList encNat) :=
      (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp
        ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)))
    have hw_pe : ComputableInPolyTime
        (fun w : (((WA3NSFormula × (List (List ℕ) × ℕ)) × (List ℕ × ℕ)) × (List ℕ × ℕ)) × ℕ =>
          w.1.2.1) encW (encList encNat) :=
      (ComputableInPolyTime.fst _ _).comp
        ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
    have hw_pi : ComputableInPolyTime
        (fun w : (((WA3NSFormula × (List (List ℕ) × ℕ)) × (List ℕ × ℕ)) × (List ℕ × ℕ)) × ℕ =>
          w.1.2.2) encW encUnary :=
      (ComputableInPolyTime.snd _ _).comp
        ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
    have hw_a : ComputableInPolyTime
        (fun w : (((WA3NSFormula × (List (List ℕ) × ℕ)) × (List ℕ × ℕ)) × (List ℕ × ℕ)) × ℕ =>
          w.2) encW encNat :=
      ComputableInPolyTime.snd _ _
    have hB_w := hB.comp hw_F
    have hr_bin := ComputableInPolyTime.unary_to_binary.comp hw_k
    have hcross_bin := ComputableInPolyTime.unary_to_binary.comp
      (ComputableInPolyTime.unary_succ.comp
        ((ComputableInPolyTime.length_list (encList encNat)).comp hw_D))
    have hp_bin := ComputableInPolyTime.unary_to_binary.comp
      (ComputableInPolyTime.unary_succ.comp hw_pi)
    have hite2 : ComputableInPolyTime
        (fun w : (((WA3NSFormula × (List (List ℕ) × ℕ)) × (List ℕ × ℕ)) × (List ℕ × ℕ)) × ℕ =>
          if decide (w.2 ∈ w.1.2.1) then w.1.2.2 + 1 else 0) encW encNat :=
      ComputableInPolyTime.ite' (encC := encBool) (by polytime) hp_bin (.const 0)
    have hite1 : ComputableInPolyTime
        (fun w : (((WA3NSFormula × (List (List ℕ) × ℕ)) × (List ℕ × ℕ)) × (List ℕ × ℕ)) × ℕ =>
          if decide (w.2 ∈ w.1.1.2.1) then w.1.1.1.2.1.length + 1
          else if decide (w.2 ∈ w.1.2.1) then w.1.2.2 + 1 else 0) encW encNat :=
      ComputableInPolyTime.ite' (encC := encBool) (by polytime) hcross_bin hite2
    have hoff : ComputableInPolyTime
        (fun w : (((WA3NSFormula × (List (List ℕ) × ℕ)) × (List ℕ × ℕ)) × (List ℕ × ℕ)) × ℕ =>
          w.1.1.1.2.2 * ((w.1.1.1.1.cleanDNFs.map List.length).sum + 3)) encW encNat := by
      polytime
    exact ComputableInPolyTime.binary_add' hoff hite1
  have hr0_list : ComputableInPolyTime
      (fun F : WA3NSFormula => [F.distinctVars.map fun _ => 0])
      encWA3NSFormula (encList (encList encNat)) :=
    .cons' (hV.mapWithInput (.const 0)) (.const [])
  unfold wa3nsToSameSchemaDBPair
  exact ComputableInPolyTime.ite' (encC := encBool) (by polytime)
    (encSameSchemaDBPair_mk_polyTime (by fun_prop) (by fun_prop) (.const []) hr0_list)
    (ComputableInPolyTime.ite' (encC := encBool) (by polytime)
      (encSameSchemaDBPair_mk_polyTime (by fun_prop) (by fun_prop) hr0_list (.const []))
      (encSameSchemaDBPair_mk_polyTime (by fun_prop) (by fun_prop) hrRows hsRows))

/-- Exact indicator equality `f_{(r, s)}(X) = f_F(X)` for `wa3nsToSameSchemaDBPair F` across all
`F : WA3NSFormula` and all `X : Finset ℕ`. -/
theorem indicator_wa3nsToSameSchemaDBPair (F : WA3NSFormula) :
    (wa3nsToSameSchemaDBPair F).schema = F.varSet ∧
    ∀ X : Finset ℕ, (wa3nsToSameSchemaDBPair F).indicator X = F.indicator X := by
  set P := wa3nsToSameSchemaDBPair F
  set attrs := F.distinctVars
  set Ds := F.cleanDNFs
  have hsch : P.schema = F.varSet := by
    unfold P wa3nsToSameSchemaDBPair; dsimp only
    split_ifs <;> rfl
  refine ⟨hsch, fun X => ?_⟩
  rw [Bool.eq_iff_iff, SameSchemaDBPair.indicator_eq_true_iff, WA3NSFormula.indicator_eq_true_iff,
    SameSchemaDBPair.isINDIdentity_iff, WA3NSFormula.satisfies_iff, hsch]
  refine and_congr_right fun hXsub => ?_
  unfold P wa3nsToSameSchemaDBPair; dsimp only
  split_ifs with hDs_emp hD_emp
  · rw [decide_eq_true_eq] at hDs_emp
    simp [hDs_emp, SameSchemaDBPair.leftDB_mk, RelDatabase.rowSet_mk_nil]
  · obtain ⟨D, hD_mem, hD_nil⟩ := List.any_eq_true.1 hD_emp
    rw [decide_eq_true_eq] at hD_nil
    simp only [SameSchemaDBPair.leftDB_mk, SameSchemaDBPair.rightDB_mk, RelDatabase.rowSet_mk_nil]
    refine iff_of_false ?_ ?_
    · intro hrows
      let r0 := attrs.map fun _ => 0
      have hdist_r0 : (⟨F.headVar, F.tailVars, [r0]⟩ : RelDatabase).distinctAttrs = attrs := rfl
      have hr0 : r0 ∈ (⟨F.headVar, F.tailVars, [r0]⟩ : RelDatabase).rowSet := by
        rw [RelDatabase.mem_rowSet, RelDatabase.mem_rows_iff]
        exact ⟨r0, List.mem_singleton_self _, normalizeRow_eq_self (by rw [hdist_r0]; simp [r0])⟩
      obtain ⟨s, hs, -⟩ := hrows r0 hr0
      exact Finset.notMem_empty s hs
    · intro hall
      obtain ⟨M, hM, -⟩ := hall D hD_mem
      rw [hD_nil] at hM; cases hM
  · have hDs_ne : Ds ≠ [] := by simpa using hDs_emp
    have hD_nonempty : ∀ (k : ℕ) (hk : k < Ds.length), 0 < Ds[k].length := by
      intro k hk
      by_contra h0
      have hnil : Ds[k] = [] := List.eq_nil_of_length_eq_zero (by omega)
      exact hD_emp (List.any_eq_true.2 ⟨Ds[k], List.getElem_mem hk, decide_eq_true hnil⟩)
    set B := (Ds.map List.length).sum + 3
    have hlen_lt_B : ∀ (k : ℕ) (hk : k < Ds.length), Ds[k].length + 1 < B := by
      intro k hk
      have hmem : Ds[k].length ∈ Ds.map List.length :=
        List.mem_map.2 ⟨Ds[k], List.getElem_mem hk, rfl⟩
      have := le_list_sum hmem; omega
    set dbL : RelDatabase :=
      { headAttr := F.headVar
        tailAttrs := F.tailVars
        rawRows := Ds.zipIdx.flatMap fun dPair =>
          let offset := dPair.2 * B
          dPair.1.zipIdx.map fun p =>
            attrs.map fun a => offset + (if decide (a ∈ p.1) then p.2 + 1 else 0) }
    set dbR : RelDatabase :=
      { headAttr := F.headVar
        tailAttrs := F.tailVars
        rawRows := Ds.zipIdx.flatMap fun dPair =>
          let offset := dPair.2 * B
          let cross := dPair.1.length + 1
          dPair.1.zipIdx.flatMap fun q =>
            dPair.1.zipIdx.map fun p =>
              attrs.map fun a =>
                offset + (if decide (a ∈ q.1) then cross
                  else if decide (a ∈ p.1) then p.2 + 1 else 0) }
    change (∀ r ∈ dbL.rowSet, ∃ s ∈ dbR.rowSet, ∀ a ∈ X, dbL.eval r a = dbR.eval s a) ↔ _
    have hdistL : dbL.distinctAttrs = attrs := rfl
    have hdistR : dbR.distinctAttrs = attrs := rfl
    have hschL : dbL.schema = F.varSet := rfl
    have hschR : dbR.schema = F.varSet := rfl
    let rRow : ℕ → ℕ → List ℕ := fun k i =>
      attrs.map fun a => k * B + (if decide (a ∈ (Ds.getD k []).getD i []) then i + 1 else 0)
    let sRow : ℕ → ℕ → ℕ → List ℕ := fun k j i =>
      attrs.map fun a =>
        k * B + (if decide (a ∈ (Ds.getD k []).getD j []) then (Ds.getD k []).length + 1
          else if decide (a ∈ (Ds.getD k []).getD i []) then i + 1 else 0)
    have hrRow_len : ∀ k i, (rRow k i).length = dbL.distinctAttrs.length := fun k i => by
      simp [rRow, hdistL]
    have hsRow_len : ∀ k j i, (sRow k j i).length = dbR.distinctAttrs.length := fun k j i => by
      simp [sRow, hdistR]
    have hrRow_mem : ∀ (k : ℕ) (hk : k < Ds.length) (i : ℕ),
        i < Ds[k].length → rRow k i ∈ dbL.rowSet := by
      intro k hk i hi
      rw [RelDatabase.mem_rowSet, RelDatabase.mem_rows_iff]
      refine ⟨rRow k i, List.mem_flatMap.2 ⟨(Ds[k], k), mem_zipIdx_iff.2 ⟨hk, rfl⟩,
        List.mem_map.2 ⟨(Ds[k][i], i), mem_zipIdx_iff.2 ⟨hi, rfl⟩, ?_⟩⟩,
        normalizeRow_eq_self (hrRow_len k i)⟩
      dsimp only [rRow]
      rw [List.getD_eq_getElem _ _ hk, List.getD_eq_getElem _ _ hi]
    have hsRow_mem : ∀ (k : ℕ) (hk : k < Ds.length) (j : ℕ), j < Ds[k].length →
        ∀ (i : ℕ), i < Ds[k].length → sRow k j i ∈ dbR.rowSet := by
      intro k hk j hj i hi
      rw [RelDatabase.mem_rowSet, RelDatabase.mem_rows_iff]
      refine ⟨sRow k j i, List.mem_flatMap.2 ⟨(Ds[k], k), mem_zipIdx_iff.2 ⟨hk, rfl⟩,
        List.mem_flatMap.2 ⟨(Ds[k][j], j), mem_zipIdx_iff.2 ⟨hj, rfl⟩,
          List.mem_map.2 ⟨(Ds[k][i], i), mem_zipIdx_iff.2 ⟨hi, rfl⟩, ?_⟩⟩⟩,
        normalizeRow_eq_self (hsRow_len k j i)⟩
      dsimp only [sRow]
      rw [List.getD_eq_getElem _ _ hk, List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ hi]
    have hmem_L : ∀ r ∈ dbL.rowSet,
        ∃ (k : ℕ) (hk : k < Ds.length), ∃ i < Ds[k].length, r = rRow k i := by
      intro r hr
      rw [RelDatabase.mem_rowSet, RelDatabase.mem_rows_iff] at hr
      obtain ⟨raw, hraw, rfl⟩ := hr
      obtain ⟨⟨D, k⟩, hDk, hmap⟩ := List.mem_flatMap.1 hraw
      obtain ⟨hk, rfl⟩ := mem_zipIdx_iff.1 hDk
      obtain ⟨⟨M, i⟩, hMi, rfl⟩ := List.mem_map.1 hmap
      obtain ⟨hi, rfl⟩ := mem_zipIdx_iff.1 hMi
      refine ⟨k, hk, i, hi, ?_⟩
      have heq_r : (attrs.map fun a =>
          k * B + (if decide (a ∈ Ds[k][i]) then i + 1 else 0)) = rRow k i := by
        dsimp only [rRow]; rw [List.getD_eq_getElem _ _ hk, List.getD_eq_getElem _ _ hi]
      rw [heq_r, normalizeRow_eq_self (hrRow_len k i)]
    have hmem_R : ∀ s ∈ dbR.rowSet,
        ∃ (k : ℕ) (hk : k < Ds.length), ∃ j < Ds[k].length, ∃ i < Ds[k].length,
          s = sRow k j i := by
      intro s hs
      rw [RelDatabase.mem_rowSet, RelDatabase.mem_rows_iff] at hs
      obtain ⟨raw, hraw, rfl⟩ := hs
      obtain ⟨⟨D, k⟩, hDk, hflat⟩ := List.mem_flatMap.1 hraw
      obtain ⟨hk, rfl⟩ := mem_zipIdx_iff.1 hDk
      obtain ⟨⟨Mj, j⟩, hMj, hmap⟩ := List.mem_flatMap.1 hflat
      obtain ⟨hj, rfl⟩ := mem_zipIdx_iff.1 hMj
      obtain ⟨⟨Mi, i⟩, hMi, rfl⟩ := List.mem_map.1 hmap
      obtain ⟨hi, rfl⟩ := mem_zipIdx_iff.1 hMi
      refine ⟨k, hk, j, hj, i, hi, ?_⟩
      have heq_s : (attrs.map fun a =>
          k * B + (if decide (a ∈ Ds[k][j]) then Ds[k].length + 1
            else if decide (a ∈ Ds[k][i]) then i + 1 else 0)) = sRow k j i := by
        dsimp only [sRow]
        rw [List.getD_eq_getElem _ _ hk, List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ hi]
      rw [heq_s, normalizeRow_eq_self (hsRow_len k j i)]
    have heval_r : ∀ (k : ℕ) (hk : k < Ds.length) (i : ℕ) (hi : i < Ds[k].length)
        {a : ℕ} (ha : a ∈ F.varSet),
        dbL.eval (rRow k i) a = k * B + (if decide (a ∈ Ds[k][i]) then i + 1 else 0) :=
      fun k hk i hi a ha => by
        dsimp only [rRow]
        rw [List.getD_eq_getElem _ _ hk, List.getD_eq_getElem _ _ hi, ← hdistL]
        exact dbL.eval_map_distinctAttrs _ (hschL ▸ ha)
    have heval_s : ∀ (k : ℕ) (hk : k < Ds.length) (j : ℕ) (hj : j < Ds[k].length)
        (i : ℕ) (hi : i < Ds[k].length) {a : ℕ} (ha : a ∈ F.varSet),
        dbR.eval (sRow k j i) a =
          k * B + (if decide (a ∈ Ds[k][j]) then Ds[k].length + 1
            else if decide (a ∈ Ds[k][i]) then i + 1 else 0) :=
      fun k hk j hj i hi a ha => by
        dsimp only [sRow]
        rw [List.getD_eq_getElem _ _ hk, List.getD_eq_getElem _ _ hj,
          List.getD_eq_getElem _ _ hi, ← hdistR]
        exact dbR.eval_map_distinctAttrs _ (hschR ▸ ha)
    constructor
    · intro hrows D hD
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hD
      have h0k := hD_nonempty k hk
      by_cases hXne : X.Nonempty
      · obtain ⟨a₀, ha₀X⟩ := hXne
        have ha₀S : a₀ ∈ F.varSet := hXsub ha₀X
        obtain ⟨s, hs, hall⟩ := hrows (rRow k 0) (hrRow_mem k hk 0 h0k)
        obtain ⟨k', hk', j, hj, i, hi, rfl⟩ := hmem_R s hs
        have heq_a₀ := hall a₀ ha₀X
        have h1_a₀ := heval_r k hk 0 h0k ha₀S
        have h2_a₀ := heval_s k' hk' j hj i hi ha₀S
        have hrem1 : (if decide (a₀ ∈ Ds[k][0]) then 1 else 0) < B := by
          split_ifs <;> (have := hlen_lt_B k hk; omega)
        have hrem2 : (if decide (a₀ ∈ Ds[k'][j]) then Ds[k'].length + 1
            else if decide (a₀ ∈ Ds[k'][i]) then i + 1 else 0) < B := by
          have := hlen_lt_B k' hk'
          split_ifs <;> omega
        have hkk' : k = k' := by
          rw [h1_a₀, h2_a₀] at heq_a₀
          have hB_pos : 0 < B := by omega
          have hd1 := congrArg (· / B) heq_a₀
          rw [Nat.add_comm (k * B), Nat.add_mul_div_right _ _ hB_pos, Nat.div_eq_of_lt hrem1,
            Nat.add_comm (k' * B), Nat.add_mul_div_right _ _ hB_pos, Nat.div_eq_of_lt hrem2] at hd1
          omega
        subst hkk'
        refine ⟨Ds[k][j], List.getElem_mem hj, fun v hv hvX => ?_⟩
        have hvS : v ∈ F.varSet := hXsub hvX
        have heq_v := hall v hvX
        have h1_v := heval_r k hk 0 h0k hvS
        have h2_v : dbR.eval (sRow k j i) v = k * B + (Ds[k].length + 1) := by
          rw [heval_s k hk j hj i hi hvS]; simp [hv]
        rw [h1_v, h2_v] at heq_v
        split_ifs at heq_v <;> omega
      · rw [Finset.not_nonempty_iff_eq_empty] at hXne
        subst hXne
        exact ⟨Ds[k][0], List.getElem_mem h0k, fun _ _ h => Finset.notMem_empty _ h⟩
    · intro hall r hr
      obtain ⟨k, hk, i, hi, rfl⟩ := hmem_L r hr
      obtain ⟨M, hM, hdisj⟩ := hall Ds[k] (List.getElem_mem hk)
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hM
      refine ⟨sRow k j i, hsRow_mem k hk j hj i hi, fun a haX => ?_⟩
      have haS : a ∈ F.varSet := hXsub haX
      have ha_not_Mj : a ∉ Ds[k][j] := fun haM => hdisj a haM haX
      have h1 := heval_r k hk i hi haS
      have h2 : dbR.eval (sRow k j i) a =
          k * B + (if decide (a ∈ Ds[k][i]) then i + 1 else 0) := by
        rw [heval_s k hk j hj i hi haS]; simp [ha_not_Mj]
      exact h1.trans h2.symm

/-- **`WA3NS` FPT-reduces to `INDIdentity`**. -/
theorem fptReducible_WA3NS_INDIdentity :
    FPTReducible encWA3NSInstance encINDIdentityInstance (·.k) (·.k) WA3NS INDIdentity := by
  have hpoly : ComputableInPolyTime
      (fun x : WA3NSInstance =>
        (⟨wa3nsToSameSchemaDBPair x.formula, x.k⟩ : INDIdentityInstance))
      encWA3NSInstance encINDIdentityInstance := by
    open scoped WA3NSInstance INDIdentityInstance in
    have h := computableInPolyTime_wa3nsToSameSchemaDBPair
    fun_prop
  refine FPTReducible.of_computableInPolyTime hpoly (h := id) (fun _ => le_rfl) fun x => ?_
  simp only [mem_WA3NS, mem_INDIdentity, ← WA3NSFormula.indicator_eq_true_iff,
    ← SameSchemaDBPair.indicator_eq_true_iff, (indicator_wa3nsToSameSchemaDBPair x.formula).2]

/-- **`INDIdentity` belongs to `W[3]`**. -/
theorem INDIdentity_mem_W3 : INDIdentity ∈ W 3 encINDIdentityInstance (·.k) :=
  (lem_ind_with_or_without_mapping.trans lem_ind_to_wans_without_mapping).mem_W WA3NS_mem_W

/-- **`INDIdentity` is `W[3]`-hard**. -/
theorem INDIdentity_wHard3 : WHard 3 encINDIdentityInstance (·.k) INDIdentity :=
  WA3NS_wHard.trans fptReducible_WA3NS_INDIdentity

/-- **`IND` belongs to `W[3]`**. -/
theorem IND_mem_W3 : IND ∈ W 3 encINDInstance (·.k) :=
  lem_ind_to_wans_without_mapping.mem_W WA3NS_mem_W

/-- **`IND` is `W[3]`-hard**. -/
theorem IND_wHard3 : WHard 3 encINDInstance (·.k) IND :=
  INDIdentity_wHard3.trans lem_ind_with_or_without_mapping

/-- **Theorem 2 (`thm:ind_W[3]`)**: Detecting an inclusion dependency of size `k` in a pair of
relational databases is `W[3]`-complete when parameterized by `k`, both in the general setting
(`IND`) and when both databases share the same schema with the identity column mapping
(`INDIdentity`). -/
theorem thm_ind_W3 :
    (IND ∈ W 3 encINDInstance (·.k) ∧ WHard 3 encINDInstance (·.k) IND) ∧
    (INDIdentity ∈ W 3 encINDIdentityInstance (·.k) ∧
      WHard 3 encINDIdentityInstance (·.k) INDIdentity) :=
  ⟨⟨IND_mem_W3, IND_wHard3⟩, ⟨INDIdentity_mem_W3, INDIdentity_wHard3⟩⟩

/-! ### Non-degenerate intended-domain witness (Figure 4 of `arXiv:2103.13331`) -/

/-- Non-degenerate 6-attribute witness modeled on Figure 4 (`fig:ind-hardness`) of
`arXiv:2103.13331`, verifying `dnfToSameSchemaDBPair` on a 3-clause antimonotone DNF with maximum
IND size `3` (`{4, 5, 6}`, `{1, 3, 6}`, `{3, 5}`) and no IND of size `4`. -/
theorem figure4_ind_witness :
    ∃ (D : AntimonotoneDNFFormula) (P : SameSchemaDBPair),
      P = dnfToSameSchemaDBPair D ∧
      P.schema.card = 6 ∧
      P.IsINDIdentity {4, 5, 6} ∧
      P.IsINDIdentity {1, 3, 6} ∧
      (⟨P, 3⟩ : INDIdentityInstance) ∈ INDIdentity ∧
      (⟨P, 4⟩ : INDIdentityInstance) ∉ INDIdentity := by
  let D : AntimonotoneDNFFormula := ⟨1, [2, 3, 4, 5, 6], [[1, 2, 3], [2, 4, 5], [1, 2, 4, 6]]⟩
  let P := dnfToSameSchemaDBPair D
  have hind_eq := (lem_ind_hardness_DNF.2 D).2
  refine ⟨D, P, rfl, by decide, ?_, ?_, ?_, ?_⟩
  · rw [← SameSchemaDBPair.indicator_eq_true_iff, hind_eq]; decide
  · rw [← SameSchemaDBPair.indicator_eq_true_iff, hind_eq]; decide
  · refine ⟨{4, 5, 6}, ?_, by decide⟩
    rw [← SameSchemaDBPair.indicator_eq_true_iff, hind_eq]; decide
  · rintro ⟨X, hX, hcard⟩
    have hnone : ∀ S ∈ D.varSet.powersetCard 4, D.indicator S = false := by decide
    have hmem : X ∈ D.varSet.powersetCard 4 :=
      Finset.mem_powersetCard.2 ⟨(lem_ind_hardness_DNF.2 D).1 ▸ hX.1, hcard⟩
    have htrue : D.indicator X = true := by
      rw [← hind_eq, SameSchemaDBPair.indicator_eq_true_iff]; exact hX
    rw [hnone X hmem] at htrue
    exact Bool.false_ne_true htrue

end Papers.arxiv_2103_13331
