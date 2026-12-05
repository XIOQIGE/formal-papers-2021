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

public import PaperLib.Combinatorics.Hypergraph.Minimization
public import PaperLib.Computability.Complexity.ParsimoniousEnumeration
public import PaperLib.Computability.ParameterizedComplexity.HittingSet
public import PaperLib.Computability.ParameterizedComplexity.AntimonotoneThreeSAT
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.List.GetD

/-!
# Relational Databases, Dependencies, Observation 5, and Computational Problems

This module formalizes Section 2, Section 3.1, and Section 4.1 of Bläsius, Friedrich, and Schirneck,
*The Complexity of Dependency Detection and Discovery in Relational Databases* (`arXiv:2103.13331`):

- Hypergraph transversal bridges (`isHittingSet_iff_isTransversal`) and enumeration problems
  (`TransHyp`, `TransHypUnion`).
- Finite relational schemas, records, projections, difference sets, difference hypergraphs, and
  concrete Turing-machine encodings (`RelDatabase`, `FDFixedInput`, `SameSchemaDBPair`,
  `GeneralDBPair`).
- Unique column combinations (UCCs), inclusion-minimal UCCs, and **Observation 5**
  (`obs_UCCs_and_transversals`) relating UCCs and minimal UCCs to hitting sets and minimal
  transversals of the difference hypergraph.
- Functional dependencies (`HoldsFD`), non-trivial and inclusion-minimal FDs, and punctured
  difference hypergraphs (`puncturedDiffHypergraph`).
- Inclusion dependencies (`IsINDIdentity`, `IsINDMap`, `IsINDGraph`), the partial order `≼`
  (`INDMapLe`), downward closure, maximal INDs, and Boolean indicator functions `f_{(r, s)}`.
- All computational decision and enumeration problems studied in the paper.
-/

public section

open PaperLib PaperLib.Hypergraph PaperLib.Complexity PaperLib.ParameterizedComplexity
open Cslib.Complexity Turing.MultiTapeTM

namespace Papers.arxiv_2103_13331

/-! ### Hypergraph transversal bridges and enumeration problems (`TransHyp`, `TransHypUnion`) -/

/-- Decidable instance for `FinHypergraph.IsHittingSet`. -/
instance instDecidableIsHittingSet (H : FinHypergraph) (T : Finset ℕ) :
    Decidable (H.IsHittingSet T) :=
  inferInstanceAs (Decidable (T ⊆ H.vertexSet ∧ ∀ E ∈ H.edgeFinsets, (T ∩ E).Nonempty))

/-- Bridge between `FinHypergraph.IsHittingSet` and `Finset.IsTransversal`. -/
theorem isHittingSet_iff_isTransversal (H : FinHypergraph) (T : Finset ℕ) :
    H.IsHittingSet T ↔ T ⊆ H.vertexSet ∧ H.edgeFinsets.IsTransversal T := by
  rw [FinHypergraph.isHittingSet_iff, Finset.isTransversal_iff]

/-- Every inclusion-minimal transversal of `H.edgeFinsets` is contained in `H.vertexSet`. -/
theorem subset_vertexSet_of_isMinimalTransversal {H : FinHypergraph} {T : Finset ℕ}
    (hT : H.edgeFinsets.IsMinimalTransversal T) : T ⊆ H.vertexSet := by
  rw [Finset.isMinimalTransversal_iff] at hT
  intro v hv
  by_contra hvV
  have htr : H.edgeFinsets.IsTransversal (T.erase v) := Finset.isTransversal_iff.2 fun E hE => by
    obtain ⟨u, hu⟩ := (Finset.isTransversal_iff.1 hT.1) E hE
    obtain ⟨huT, huE⟩ := Finset.mem_inter.1 hu
    have huv : u ≠ v := fun h => hvV (h ▸ H.subset_vertexSet_of_mem_edgeFinsets hE huE)
    exact ⟨u, Finset.mem_inter.2 ⟨Finset.mem_erase.2 ⟨huv, huT⟩, huE⟩⟩
  exact hT.2 (T.erase v) (Finset.erase_ssubset hv) htr

/-- An inclusion-minimal hitting set of `H : FinHypergraph` is equivalent to an inclusion-minimal
transversal of `H.edgeFinsets`. -/
theorem isMinimalHittingSet_iff_isMinimalTransversal (H : FinHypergraph) (T : Finset ℕ) :
    H.IsMinimalHittingSet T ↔ H.edgeFinsets.IsMinimalTransversal T := by
  constructor
  · intro hmin
    refine Finset.isMinimalTransversal_iff.2 ⟨(isHittingSet_iff_isTransversal H T).1 hmin.prop |>.2,
      fun S hST hStr => ?_⟩
    exact hST.not_subset (hmin.2 ⟨hST.subset.trans hmin.prop.1, hStr⟩ hST.subset)
  · intro hmin
    have hTV : T ⊆ H.vertexSet := subset_vertexSet_of_isMinimalTransversal hmin
    rw [Finset.isMinimalTransversal_iff] at hmin
    refine ⟨⟨hTV, hmin.1⟩, fun S hS hST => ?_⟩
    by_contra hnot
    exact hmin.2 S (Finset.ssubset_iff_subset_ne.2 ⟨hST, fun h => hnot (h ▸ Finset.Subset.rfl)⟩)
      ((isHittingSet_iff_isTransversal H S).1 hS).2

/-- **`Transversal Hypergraph` (`TransHyp`)**: enumerate all inclusion-minimal hitting sets of a
hypergraph `H`. -/
@[expose] def TransHyp : EnumerationProblem FinHypergraph (Finset ℕ) :=
  fun H => H.vertexSet.powerset.filter fun T =>
    H.IsHittingSet T ∧ ∀ T' ∈ T.powerset, H.IsHittingSet T' → T' = T

/-- Exact membership characterization for `TransHyp H`. -/
theorem mem_TransHyp_iff (H : FinHypergraph) (T : Finset ℕ) :
    T ∈ TransHyp H ↔ H.IsMinimalHittingSet T := by
  simp only [TransHyp, Finset.mem_filter, Finset.mem_powerset]
  constructor
  · rintro ⟨_, hT, hmin⟩
    exact ⟨hT, fun S hS hST => (hmin S hST hS) ▸ Finset.Subset.rfl⟩
  · intro hmin
    exact ⟨hmin.prop.1, hmin.prop, fun S hST hS => Finset.Subset.antisymm hST (hmin.2 hS hST)⟩

/-- **`Transversal Hypergraph Union` (`TransHypUnion`)**: enumerate the disjoint union
`⨆_{i < d} Tr(H_i)` of the minimal hitting sets of a tuple of hypergraphs `(H_0, …, H_{d-1})`,
tagged with their component index `i` so component membership is decidable in `O(1)` time. -/
@[expose] def TransHypUnion : EnumerationProblem (List FinHypergraph) (ℕ × Finset ℕ) :=
  fun Hs => (Finset.range Hs.length).biUnion fun i =>
    if h : i < Hs.length then (TransHyp Hs[i]).image (i, ·) else ∅

/-- Exact membership characterization for `TransHypUnion Hs`. -/
theorem mem_TransHypUnion_iff (Hs : List FinHypergraph) (p : ℕ × Finset ℕ) :
    p ∈ TransHypUnion Hs ↔ ∃ h : p.1 < Hs.length, p.2 ∈ TransHyp Hs[p.1] := by
  obtain ⟨i, T⟩ := p
  simp only [TransHypUnion, Finset.mem_biUnion, Finset.mem_range]
  constructor
  · rintro ⟨j, hj, hmem⟩
    simp only [hj, ↓reduceDIte, Finset.mem_image] at hmem
    obtain ⟨T', hT', hpair⟩ := hmem
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
    exact ⟨hj, hT'⟩
  · rintro ⟨hi, hT⟩
    refine ⟨i, hi, ?_⟩
    simp only [hi, ↓reduceDIte, Finset.mem_image]
    exact ⟨T, hT, rfl⟩

/-! ### Relational databases, records, and projections (§2.2) -/

/-- Normalize a raw row `row : List ℕ` to exact length `n`, padding missing entries with `0`. -/
@[expose] def normalizeRow (n : ℕ) (row : List ℕ) : List ℕ :=
  (List.range n).map fun i => row.getD i 0

/-- `normalizeRow n row` always has length `n`. -/
@[simp]
theorem length_normalizeRow (n : ℕ) (row : List ℕ) : (normalizeRow n row).length = n := by
  simp [normalizeRow]

/-- Reading index `i < n` of `normalizeRow n row`. -/
theorem getD_normalizeRow {n : ℕ} (row : List ℕ) {i : ℕ} (hi : i < n) :
    (normalizeRow n row).getD i 0 = row.getD i 0 := by
  simp [normalizeRow, List.getD_eq_getElem?_getD, hi]

/-- `normalizeRow` is the identity on rows of length `n`. -/
theorem normalizeRow_eq_self {n : ℕ} {row : List ℕ} (h : row.length = n) :
    normalizeRow n row = row := by
  subst h
  refine List.ext_getElem (by simp) fun i h₁ h₂ => ?_
  simp [normalizeRow, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h₂]

/-- Concrete finite relational database `r` over a non-empty finite schema `R ⊆ ℕ` without
duplicate records. -/
@[ext]
structure RelDatabase where
  /-- Guaranteed base attribute so `schema` is always non-empty. -/
  headAttr : ℕ
  /-- Additional attributes of the schema. -/
  tailAttrs : List ℕ
  /-- Raw record list; normalized to `distinctAttrs.length` and deduplicated in `rows`. -/
  rawRows : List (List ℕ)
  deriving DecidableEq

/-- Canonical binary encoding of `RelDatabase`. -/
enc_structure encRelDatabase : RelDatabase where
  headAttr : encNat, tailAttrs : (encList encNat), rawRows : (encList (encList encNat))

namespace RelDatabase

/-- Deduplicated non-empty attribute list of `db`. -/
@[expose] def distinctAttrs (db : RelDatabase) : List ℕ :=
  selectDistinct (db.headAttr :: db.tailAttrs) (List.replicate (db.tailAttrs.length + 1) true)

/-- The non-empty finite relational schema `R` of `db`. -/
@[expose] def schema (db : RelDatabase) : Finset ℕ :=
  db.distinctAttrs.toFinset

/-- `distinctAttrs` has no duplicates. -/
theorem nodup_distinctAttrs (db : RelDatabase) : db.distinctAttrs.Nodup :=
  nodup_selectDistinct _ _

/-- Membership in `distinctAttrs`. -/
theorem mem_distinctAttrs {db : RelDatabase} {a : ℕ} :
    a ∈ db.distinctAttrs ↔ a = db.headAttr ∨ a ∈ db.tailAttrs := by
  unfold distinctAttrs
  have hlen : (db.headAttr :: db.tailAttrs).length = db.tailAttrs.length + 1 := rfl
  rw [← hlen, mem_selectDistinct_replicate, List.mem_cons]

/-- `distinctAttrs` on an explicit constructor `⟨h, t, r⟩`. -/
theorem distinctAttrs_mk (h : ℕ) (t : List ℕ) (r : List (List ℕ)) :
    (⟨h, t, r⟩ : RelDatabase).distinctAttrs =
      selectDistinct (h :: t) (List.replicate (t.length + 1) true) :=
  rfl

/-- Membership in `schema`. -/
theorem mem_schema {db : RelDatabase} {a : ℕ} :
    a ∈ db.schema ↔ a ∈ db.distinctAttrs :=
  List.mem_toFinset

/-- `db.headAttr` always belongs to `db.schema`. -/
theorem headAttr_mem_schema (db : RelDatabase) : db.headAttr ∈ db.schema :=
  mem_schema.2 (mem_distinctAttrs.2 (Or.inl rfl))

/-- Every `RelDatabase` has a non-empty schema `R`. -/
theorem schema_nonempty (db : RelDatabase) : db.schema.Nonempty :=
  ⟨db.headAttr, db.headAttr_mem_schema⟩

/-- Deduplicated normalized records of `db`. -/
@[expose] def rows (db : RelDatabase) : List (List ℕ) :=
  let norm := db.rawRows.map (normalizeRow db.distinctAttrs.length)
  selectDistinct norm (List.replicate norm.length true)

/-- Finite set of records of `db` (no duplicate rows). -/
@[expose] def rowSet (db : RelDatabase) : Finset (List ℕ) :=
  db.rows.toFinset

/-- `db.rows` has no duplicate records. -/
theorem nodup_rows (db : RelDatabase) : db.rows.Nodup :=
  nodup_selectDistinct _ _

/-- Membership in `rowSet`. -/
theorem mem_rowSet {db : RelDatabase} {r : List ℕ} :
    r ∈ db.rowSet ↔ r ∈ db.rows :=
  List.mem_toFinset

/-- When `db.rows = []`, `db.rowSet = ∅`. -/
theorem rowSet_eq_empty_of_rows_nil {db : RelDatabase} (h : db.rows = []) :
    db.rowSet = ∅ := by
  simp [rowSet, h]

/-- A database with no raw rows has `rowSet = ∅`. -/
theorem rowSet_mk_nil (h : ℕ) (t : List ℕ) :
    (⟨h, t, []⟩ : RelDatabase).rowSet = ∅ := by
  simp [rowSet, rows, selectDistinct]

/-- Membership characterization for `db.rows`. -/
theorem mem_rows_iff {db : RelDatabase} {r : List ℕ} :
    r ∈ db.rows ↔ ∃ raw ∈ db.rawRows, normalizeRow db.distinctAttrs.length raw = r := by
  simp only [rows]
  rw [mem_selectDistinct_replicate, List.mem_map]

/-- Every record `r ∈ db.rows` has length `db.distinctAttrs.length`. -/
theorem length_of_mem_rows {db : RelDatabase} {r : List ℕ} (hr : r ∈ db.rows) :
    r.length = db.distinctAttrs.length := by
  obtain ⟨raw, -, rfl⟩ := mem_rows_iff.1 hr
  exact length_normalizeRow _ _

/-- Evaluate record `r` on attribute `a` (`r[a]`). -/
@[expose] def eval (db : RelDatabase) (r : List ℕ) (a : ℕ) : ℕ :=
  if a ∈ db.distinctAttrs then r.getD (db.distinctAttrs.idxOf a) 0 else 0

/-- Evaluating record `r` on an attribute `a ∈ db.schema` looks up `db.distinctAttrs.idxOf a`. -/
theorem eval_of_mem_schema {db : RelDatabase} (r : List ℕ) {a : ℕ} (ha : a ∈ db.schema) :
    db.eval r a = r.getD (db.distinctAttrs.idxOf a) 0 := by
  simp [eval, mem_schema.1 ha]

/-- Evaluating a row `db.distinctAttrs.map f` on any attribute `a ∈ db.schema` returns `f a`. -/
theorem eval_map_distinctAttrs (db : RelDatabase) (f : ℕ → ℕ) {a : ℕ} (ha : a ∈ db.schema) :
    db.eval (db.distinctAttrs.map f) a = f a := by
  have hain : a ∈ db.distinctAttrs := mem_schema.1 ha
  have hidx : db.distinctAttrs.idxOf a < db.distinctAttrs.length := List.idxOf_lt_length_iff.2 hain
  simp only [eval, hain, ↓reduceIte]
  rw [List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hidx), List.getElem_map,
    List.getElem_idxOf]

/-- Two records in `db.rowSet` are equal if and only if they agree on every attribute in
`db.schema`. -/
theorem row_eq_iff_forall_eval {db : RelDatabase} {r s : List ℕ}
    (hr : r ∈ db.rowSet) (hs : s ∈ db.rowSet) :
    r = s ↔ ∀ a ∈ db.schema, db.eval r a = db.eval s a := by
  refine ⟨fun h _ _ => h ▸ rfl, fun hall => ?_⟩
  have hrl := length_of_mem_rows (mem_rowSet.1 hr)
  have hsl := length_of_mem_rows (mem_rowSet.1 hs)
  refine List.ext_getElem (hrl.trans hsl.symm) fun i hi₁ hi₂ => ?_
  have hi : i < db.distinctAttrs.length := hrl ▸ hi₁
  let a := db.distinctAttrs[i]
  have ha : a ∈ db.distinctAttrs := List.getElem_mem hi
  have hidx : db.distinctAttrs.idxOf a = i := db.nodup_distinctAttrs.idxOf_getElem i hi
  have heq := hall a (mem_schema.2 ha)
  simp only [eval, ha, ↓reduceIte, hidx, List.getD_eq_getElem _ _ hi₁,
    List.getD_eq_getElem _ _ hi₂] at heq
  exact heq

/-- Polynomial-time computability of `distinctAttrs`. -/
@[fun_prop]
theorem computableInPolyTime_distinctAttrs :
    ComputableInPolyTime distinctAttrs encRelDatabase (encList encNat) := by
  open scoped RelDatabase in
  unfold distinctAttrs
  fun_prop

/-- Polynomial-time computability of `rows`. -/
@[fun_prop]
theorem computableInPolyTime_rows :
    ComputableInPolyTime rows encRelDatabase (encList (encList encNat)) := by
  open scoped RelDatabase in
  have hV := computableInPolyTime_distinctAttrs
  have hn : ComputableInPolyTime (fun db : RelDatabase => db.distinctAttrs.length)
      encRelDatabase encUnary := by fun_prop
  have hnorm : ComputableInPolyTime
      (fun db : RelDatabase => db.rawRows.map (normalizeRow db.distinctAttrs.length))
      encRelDatabase (encList (encList encNat)) := by
    unfold normalizeRow
    polytime
  unfold rows
  fun_prop

/-- Polynomial-time computability of `db.eval r a`. -/
@[fun_prop]
theorem computableInPolyTime_eval {γ : Type} {encIn : γ ↪ List Bool}
    {dbf : γ → RelDatabase} {rf : γ → List ℕ} {af : γ → ℕ}
    (hdb : ComputableInPolyTime dbf encIn encRelDatabase)
    (hr : ComputableInPolyTime rf encIn (encList encNat))
    (ha : ComputableInPolyTime af encIn encNat) :
    ComputableInPolyTime (fun x => (dbf x).eval (rf x) (af x)) encIn encNat := by
  have hV := computableInPolyTime_distinctAttrs.comp hdb
  unfold eval
  polytime

/-! ### Difference sets, UCCs, and Observation 5 (§2.2) -/

/-- Difference set `D(r, s) = {a ∈ R | r[a] ≠ s[a]}` of two records. -/
@[expose] def diffSet (db : RelDatabase) (r s : List ℕ) : Finset ℕ :=
  db.schema.filter fun a => db.eval r a ≠ db.eval s a

/-- Membership in `db.diffSet r s`. -/
theorem mem_diffSet {db : RelDatabase} {r s : List ℕ} {a : ℕ} :
    a ∈ db.diffSet r s ↔ a ∈ db.schema ∧ db.eval r a ≠ db.eval s a :=
  Finset.mem_filter

/-- Two records in `db.rowSet` have a non-empty difference set if and only if they are distinct. -/
theorem diffSet_nonempty_iff {db : RelDatabase} {r s : List ℕ}
    (hr : r ∈ db.rowSet) (hs : s ∈ db.rowSet) :
    (db.diffSet r s).Nonempty ↔ r ≠ s := by
  rw [Finset.nonempty_iff_ne_empty, ne_eq, Finset.eq_empty_iff_forall_notMem]
  simp only [mem_diffSet, not_and, Classical.not_not]
  exact (row_eq_iff_forall_eval hr hs).not.symm

/-- Difference hypergraph `(R, {D(r, s) | r, s ∈ db, r ≠ s})` of `db`. -/
@[expose] def diffHypergraph (db : RelDatabase) : FinHypergraph where
  headVertex := db.headAttr
  tailVertices := db.tailAttrs
  rawEdges := db.rows.flatMap fun r => db.rows.flatMap fun s =>
    if decide (r = s) then []
    else [db.distinctAttrs.filter fun a => !decide (db.eval r a = db.eval s a)]

/-- Minimized (Sperner) difference hypergraph `(R, min({D(r, s) | r ≠ s}))` of `db`, matching the
inclusion-minimal difference hypergraph `𝒟` defined in §2.2 of the paper. -/
@[expose] def minDiffHypergraph (db : RelDatabase) : FinHypergraph :=
  let H := db.diffHypergraph
  { headVertex := H.headVertex
    tailVertices := H.tailVertices
    rawEdges := H.edgeList.filter fun e =>
      H.edgeList.all fun e' => !(e'.all (· ∈ e) && e.any fun v => !decide (v ∈ e')) }

/-- The vertex set of `db.diffHypergraph` equals `db.schema`. -/
@[simp]
theorem diffHypergraph_vertexSet (db : RelDatabase) :
    db.diffHypergraph.vertexSet = db.schema := by rfl

/-- The vertex set of `db.minDiffHypergraph` equals `db.schema`. -/
@[simp]
theorem minDiffHypergraph_vertexSet (db : RelDatabase) :
    db.minDiffHypergraph.vertexSet = db.schema := by rfl

/-- Exact hyperedge characterization of `db.diffHypergraph`. -/
theorem mem_diffHypergraph_edgeFinsets_iff (db : RelDatabase) (E : Finset ℕ) :
    E ∈ db.diffHypergraph.edgeFinsets ↔
      ∃ r ∈ db.rowSet, ∃ s ∈ db.rowSet, r ≠ s ∧ db.diffSet r s = E := by
  have hd : db.diffHypergraph.distinctVertices = db.distinctAttrs := rfl
  rw [FinHypergraph.mem_edgeFinsets_iff_raw, hd]
  simp only [diffHypergraph, List.mem_flatMap]
  constructor
  · rintro ⟨_, ⟨r, hr, s, hs, hite⟩, rfl⟩
    split_ifs at hite with hrs
    · cases hite
    simp only [List.mem_singleton] at hite
    subst hite
    simp only [decide_eq_true_eq] at hrs
    refine ⟨r, mem_rowSet.2 hr, s, mem_rowSet.2 hs, hrs, ?_⟩
    ext a
    simp [mem_diffSet, mem_schema]
  · rintro ⟨r, hr, s, hs, hrs, rfl⟩
    let l := db.distinctAttrs.filter fun a => !decide (db.eval r a = db.eval s a)
    refine ⟨l, ⟨r, mem_rowSet.1 hr, s, mem_rowSet.1 hs, ?_⟩, ?_⟩
    · simp [hrs, l]
    · ext a
      simp [l, mem_diffSet, mem_schema]

/-- Every hyperedge of `db.diffHypergraph` is non-empty (`∅ ∉ E(diffHypergraph db)`). -/
theorem empty_notMem_diffHypergraph_edgeFinsets (db : RelDatabase) :
    ∅ ∉ db.diffHypergraph.edgeFinsets := by
  rw [mem_diffHypergraph_edgeFinsets_iff]
  rintro ⟨r, hr, s, hs, hrs, heq⟩
  exact ((diffSet_nonempty_iff hr hs).2 hrs).ne_empty heq

/-- The hyperedges of `db.minDiffHypergraph` equal `finsetMinimization` of
`db.diffHypergraph.edgeFinsets`. -/
theorem minDiffHypergraph_edgeFinsets_eq (db : RelDatabase) :
    db.minDiffHypergraph.edgeFinsets = finsetMinimization db.diffHypergraph.edgeFinsets := by
  have hd : db.minDiffHypergraph.distinctVertices = db.diffHypergraph.distinctVertices := rfl
  have hraw : db.minDiffHypergraph.rawEdges = (db.diffHypergraph.edgeList.filter fun e =>
      db.diffHypergraph.edgeList.all fun e' =>
        !(e'.all (· ∈ e) && e.any fun v => !decide (v ∈ e'))) := rfl
  have hsub_in : ∀ e ∈ db.diffHypergraph.edgeList, ∀ v ∈ e,
      v ∈ db.diffHypergraph.distinctVertices := by
    intro e he v hv
    obtain ⟨raw, -, rfl⟩ := FinHypergraph.mem_edgeList_iff.1 he
    exact of_decide_eq_true (List.mem_filter.1 hv).2
  ext E
  rw [FinHypergraph.mem_edgeFinsets_iff_raw, hd, hraw, mem_finsetMinimization_iff]
  simp only [FinHypergraph.mem_edgeFinsets_iff, List.mem_filter, List.all_eq_true,
    List.any_eq_false, Bool.not_eq_true', Bool.and_eq_false_iff, List.all_eq_false]
  constructor
  · rintro ⟨e, ⟨he, hmin⟩, rfl⟩
    rw [List.filter_eq_self.2 fun v hv => decide_eq_true (hsub_in e he v hv)]
    refine ⟨⟨e, he, rfl⟩, ?_⟩
    rintro _ ⟨e', he', rfl⟩ hsub
    rcases hmin e' he' with ⟨u, hu, hunot⟩ | hnone
    · exfalso
      have huE : u ∈ e := List.mem_toFinset.1 (hsub (List.mem_toFinset.2 hu))
      simp [huE] at hunot
    · refine Finset.Subset.antisymm (fun v hv => ?_) hsub
      rw [List.mem_toFinset] at hv ⊢
      by_contra hvnot
      have := hnone v hv
      simp [hvnot] at this
  · rintro ⟨⟨e, he, rfl⟩, hmin⟩
    refine ⟨e, ⟨he, fun e' he' => ?_⟩, ?_⟩
    · by_cases hsub : e'.toFinset ⊆ e.toFinset
      · right
        have heq := hmin e'.toFinset ⟨e', he', rfl⟩ hsub
        intro v hv
        have hve' : v ∈ e' := List.mem_toFinset.1 (heq ▸ List.mem_toFinset.2 hv)
        simp [hve']
      · left
        rw [Finset.not_subset] at hsub
        obtain ⟨u, hu, hunot⟩ := hsub
        exact ⟨u, List.mem_toFinset.1 hu, by simp [List.mem_toFinset.not.1 hunot]⟩
    · rw [List.filter_eq_self.2 fun v hv => decide_eq_true (hsub_in e he v hv)]

/-- `db.diffHypergraph` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_diffHypergraph :
    ComputableInPolyTime diffHypergraph encRelDatabase encFinHypergraph := by
  open scoped RelDatabase FinHypergraph in
  have hV := computableInPolyTime_distinctAttrs
  have hR := computableInPolyTime_rows
  unfold diffHypergraph
  polytime

/-- `U ⊆ R` is a *unique column combination* (UCC) of `db` if distinct records in `db` never agree
on all attributes in `U`. -/
@[expose] def IsUCC (db : RelDatabase) (U : Finset ℕ) : Prop :=
  U ⊆ db.schema ∧
    ∀ r ∈ db.rowSet, ∀ s ∈ db.rowSet, (∀ a ∈ U, db.eval r a = db.eval s a) → r = s

instance instDecidableIsUCC (db : RelDatabase) (U : Finset ℕ) : Decidable (db.IsUCC U) :=
  inferInstanceAs (Decidable (U ⊆ db.schema ∧
    ∀ r ∈ db.rowSet, ∀ s ∈ db.rowSet, (∀ a ∈ U, db.eval r a = db.eval s a) → r = s))

/-- `db.schema` is always a UCC of `db` because `db.rowSet` has no duplicate records. -/
theorem isUCC_schema (db : RelDatabase) : db.IsUCC db.schema :=
  ⟨Finset.Subset.rfl, fun _ hr _ hs hall => (row_eq_iff_forall_eval hr hs).2 hall⟩

/-- `U` is an inclusion-minimal UCC of `db`. -/
@[expose] def IsMinimalUCC (db : RelDatabase) (U : Finset ℕ) : Prop :=
  Minimal db.IsUCC U

/-- Characterization of `db.IsMinimalUCC U`. -/
theorem isMinimalUCC_iff {db : RelDatabase} {U : Finset ℕ} :
    db.IsMinimalUCC U ↔ Minimal db.IsUCC U :=
  Iff.rfl

/-- **Observation 5 (`obs:UCCs_and_transversals`, §2.2)**: For every database `db` over schema `R`,
a subset `U ⊆ R` is a unique column combination of `db` if and only if `U` is a hitting set of the
difference hypergraph `db.minDiffHypergraph` (equivalently `db.diffHypergraph`), and `U` is a
minimal UCC of `db` if and only if `U` is a minimal hitting set (`U ∈ Tr(𝒟)`). -/
theorem obs_UCCs_and_transversals (db : RelDatabase) (U : Finset ℕ) :
    (db.IsUCC U ↔ db.diffHypergraph.IsHittingSet U) ∧
    (db.IsUCC U ↔ db.minDiffHypergraph.IsHittingSet U) ∧
    (db.IsMinimalUCC U ↔ db.diffHypergraph.IsMinimalHittingSet U) ∧
    (db.IsMinimalUCC U ↔ db.minDiffHypergraph.IsMinimalHittingSet U) := by
  have h1 : ∀ V, db.IsUCC V ↔ db.diffHypergraph.IsHittingSet V := fun V => by
    simp only [IsUCC, FinHypergraph.isHittingSet_iff, diffHypergraph_vertexSet]
    refine and_congr_right fun hV => ?_
    constructor
    · intro hucc E hE
      obtain ⟨r, hr, s, hs, hrs, rfl⟩ := (mem_diffHypergraph_edgeFinsets_iff db E).1 hE
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      refine hrs (hucc r hr s hs fun a ha => ?_)
      by_contra hne
      have : a ∈ V ∩ db.diffSet r s :=
        Finset.mem_inter.2 ⟨ha, mem_diffSet.2 ⟨hV ha, hne⟩⟩
      rw [hemp] at this
      exact Finset.notMem_empty a this
    · intro hhit r hr s hs hall
      by_contra hrs
      obtain ⟨a, ha⟩ := hhit (db.diffSet r s)
        ((mem_diffHypergraph_edgeFinsets_iff db _).2 ⟨r, hr, s, hs, hrs, rfl⟩)
      rw [Finset.mem_inter, mem_diffSet] at ha
      exact ha.2.2 (hall a ha.1)
  have hmin_eq : ∀ V, db.minDiffHypergraph.IsHittingSet V ↔ db.diffHypergraph.IsHittingSet V :=
    fun V => by
      rw [isHittingSet_iff_isTransversal, isHittingSet_iff_isTransversal,
        minDiffHypergraph_vertexSet, diffHypergraph_vertexSet, minDiffHypergraph_edgeFinsets_eq,
        isTransversal_finsetMinimization_iff]
  have h2 : ∀ V, db.IsUCC V ↔ db.minDiffHypergraph.IsHittingSet V :=
    fun V => (h1 V).trans (hmin_eq V).symm
  have h3 : db.IsMinimalUCC U ↔ db.diffHypergraph.IsMinimalHittingSet U := by
    simp only [IsMinimalUCC, FinHypergraph.isMinimalHittingSet_iff, Minimal, h1]
  have h4 : db.IsMinimalUCC U ↔ db.minDiffHypergraph.IsMinimalHittingSet U := by
    simp only [IsMinimalUCC, FinHypergraph.isMinimalHittingSet_iff, Minimal, h2]
  exact ⟨h1 U, h2 U, h3, h4⟩

/-! ### Functional dependencies and punctured difference hypergraphs (§2.2, §3.3) -/

/-- Functional dependency `X → a` holds in `db` when `X ⊆ R`, `a ∈ R`, and any two records agreeing
on `X` also agree on `a`. -/
@[expose] def HoldsFD (db : RelDatabase) (X : Finset ℕ) (a : ℕ) : Prop :=
  X ⊆ db.schema ∧ a ∈ db.schema ∧
    ∀ r ∈ db.rowSet, ∀ s ∈ db.rowSet, (∀ b ∈ X, db.eval r b = db.eval s b) →
      db.eval r a = db.eval s a

/-- Characterization of `db.HoldsFD X a`. -/
theorem holdsFD_iff {db : RelDatabase} {X : Finset ℕ} {a : ℕ} :
    db.HoldsFD X a ↔
      X ⊆ db.schema ∧ a ∈ db.schema ∧
        ∀ r ∈ db.rowSet, ∀ s ∈ db.rowSet, (∀ b ∈ X, db.eval r b = db.eval s b) →
          db.eval r a = db.eval s a :=
  Iff.rfl

instance instDecidableHoldsFD (db : RelDatabase) (X : Finset ℕ) (a : ℕ) :
    Decidable (db.HoldsFD X a) :=
  inferInstanceAs (Decidable (X ⊆ db.schema ∧ a ∈ db.schema ∧
    ∀ r ∈ db.rowSet, ∀ s ∈ db.rowSet, (∀ b ∈ X, db.eval r b = db.eval s b) →
      db.eval r a = db.eval s a))

/-- FDs are upward-closed in the left-hand side inside `db.schema`. -/
theorem HoldsFD.mono {db : RelDatabase} {X X' : Finset ℕ} {a : ℕ}
    (h : db.HoldsFD X a) (hsub : X ⊆ X') (hX' : X' ⊆ db.schema) :
    db.HoldsFD X' a :=
  ⟨hX', h.2.1, fun r hr s hs hall => h.2.2 r hr s hs fun b hb => hall b (hsub hb)⟩

/-- `X → a` is an inclusion-minimal valid FD of `db`. -/
@[expose] def IsMinimalFD (db : RelDatabase) (X : Finset ℕ) (a : ℕ) : Prop :=
  Minimal (fun X' => db.HoldsFD X' a) X

/-- Punctured difference hypergraph `𝒟_a = {D(r, s) \ {a} | r, s ∈ db, r[a] ≠ s[a]}` on vertex set
`db.schema`. -/
@[expose] def puncturedDiffHypergraph (db : RelDatabase) (a : ℕ) : FinHypergraph where
  headVertex := db.headAttr
  tailVertices := db.tailAttrs
  rawEdges := db.rows.flatMap fun r => db.rows.flatMap fun s =>
    if decide (db.eval r a = db.eval s a) then []
    else [db.distinctAttrs.filter fun b => !decide (b = a) && !decide (db.eval r b = db.eval s b)]

/-- Vertex set of `db.puncturedDiffHypergraph a`. -/
@[simp]
theorem puncturedDiffHypergraph_vertexSet (db : RelDatabase) (a : ℕ) :
    (db.puncturedDiffHypergraph a).vertexSet = db.schema := by rfl

/-- Exact hyperedge characterization of `db.puncturedDiffHypergraph a`. -/
theorem mem_puncturedDiffHypergraph_edgeFinsets_iff (db : RelDatabase) (a : ℕ) (E : Finset ℕ) :
    E ∈ (db.puncturedDiffHypergraph a).edgeFinsets ↔
      ∃ r ∈ db.rowSet, ∃ s ∈ db.rowSet, db.eval r a ≠ db.eval s a ∧
        (db.diffSet r s).erase a = E := by
  have hd : (db.puncturedDiffHypergraph a).distinctVertices = db.distinctAttrs := rfl
  rw [FinHypergraph.mem_edgeFinsets_iff_raw, hd]
  simp only [puncturedDiffHypergraph, List.mem_flatMap]
  constructor
  · rintro ⟨_, ⟨r, hr, s, hs, hite⟩, rfl⟩
    split_ifs at hite with heq
    · cases hite
    simp only [List.mem_singleton] at hite
    subst hite
    simp only [decide_eq_true_eq] at heq
    refine ⟨r, mem_rowSet.2 hr, s, mem_rowSet.2 hs, heq, ?_⟩
    ext b
    simp only [List.mem_toFinset, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not, decide_eq_true_eq, Finset.mem_erase, mem_diffSet, mem_schema]
    tauto
  · rintro ⟨r, hr, s, hs, hne, rfl⟩
    let l := db.distinctAttrs.filter fun b =>
      !decide (b = a) && !decide (db.eval r b = db.eval s b)
    refine ⟨l, ⟨r, mem_rowSet.1 hr, s, mem_rowSet.1 hs, ?_⟩, ?_⟩
    · simp [hne, l]
    · ext b
      simp only [l, List.mem_toFinset, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true',
        decide_eq_false_iff_not, decide_eq_true_eq, Finset.mem_erase, mem_diffSet, mem_schema]
      tauto

/-- For `a ∈ db.schema` and `a ∉ X`, `X → a` holds in `db` iff `X` is a hitting set of
`db.puncturedDiffHypergraph a`. -/
theorem holdsFD_iff_isHittingSet_punctured {db : RelDatabase} {a : ℕ} (ha : a ∈ db.schema)
    {X : Finset ℕ} (haX : a ∉ X) :
    db.HoldsFD X a ↔ (db.puncturedDiffHypergraph a).IsHittingSet X := by
  simp only [HoldsFD, ha, true_and, FinHypergraph.isHittingSet_iff,
    puncturedDiffHypergraph_vertexSet]
  refine and_congr_right fun hX => ?_
  constructor
  · intro hfd E hE
    obtain ⟨r, hr, s, hs, hne, rfl⟩ := (mem_puncturedDiffHypergraph_edgeFinsets_iff db a E).1 hE
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    refine hne (hfd r hr s hs fun b hb => ?_)
    by_contra hb_ne
    have hba : b ≠ a := fun h => haX (h ▸ hb)
    have : b ∈ X ∩ (db.diffSet r s).erase a := Finset.mem_inter.2
      ⟨hb, Finset.mem_erase.2 ⟨hba, mem_diffSet.2 ⟨hX hb, hb_ne⟩⟩⟩
    rw [hemp] at this
    exact Finset.notMem_empty b this
  · intro hhit r hr s hs hall
    by_contra hne
    obtain ⟨b, hb⟩ := hhit ((db.diffSet r s).erase a)
      ((mem_puncturedDiffHypergraph_edgeFinsets_iff db a _).2 ⟨r, hr, s, hs, hne, rfl⟩)
    rw [Finset.mem_inter, Finset.mem_erase, mem_diffSet] at hb
    exact hb.2.2.2 (hall b hb.1)

/-- No inclusion-minimal hitting set of `db.puncturedDiffHypergraph a` contains `a`. -/
theorem notMem_of_isMinimalHittingSet_punctured {db : RelDatabase} {a : ℕ} {X : Finset ℕ}
    (hmin : (db.puncturedDiffHypergraph a).IsMinimalHittingSet X) : a ∉ X := by
  intro haX
  have hhit : (db.puncturedDiffHypergraph a).IsHittingSet (X.erase a) :=
    ⟨(Finset.erase_subset a X).trans hmin.prop.1, fun E hE => by
      obtain ⟨b, hb⟩ := hmin.prop.2 E hE
      obtain ⟨hbX, hbE⟩ := Finset.mem_inter.1 hb
      obtain ⟨r, -, s, -, -, rfl⟩ := (mem_puncturedDiffHypergraph_edgeFinsets_iff db a E).1 hE
      exact ⟨b, Finset.mem_inter.2 ⟨Finset.mem_erase.2 ⟨(Finset.mem_erase.1 hbE).1, hbX⟩, hbE⟩⟩⟩
  exact (Finset.notMem_erase a X) (hmin.2 hhit (Finset.erase_subset a X) haX)

/-- **Punctured-difference characterization of minimal non-trivial FDs (Lemma 9, first part).**
For `a ∈ db.schema`, `X → a` is a minimal non-trivial valid FD of `db` iff `X` is a minimal hitting
set of `db.puncturedDiffHypergraph a`. -/
theorem isMinimalFD_and_notMem_iff_punctured {db : RelDatabase} {a : ℕ} (ha : a ∈ db.schema)
    (X : Finset ℕ) :
    (db.IsMinimalFD X a ∧ a ∉ X) ↔ (db.puncturedDiffHypergraph a).IsMinimalHittingSet X := by
  constructor
  · rintro ⟨hmin, haX⟩
    refine ⟨(holdsFD_iff_isHittingSet_punctured ha haX).1 hmin.prop, fun Y hY hYX => ?_⟩
    have haY : a ∉ Y := fun h => haX (hYX h)
    exact hmin.2 ((holdsFD_iff_isHittingSet_punctured ha haY).2 hY) hYX
  · intro hmin
    have haX := notMem_of_isMinimalHittingSet_punctured hmin
    refine ⟨⟨(holdsFD_iff_isHittingSet_punctured ha haX).2 hmin.prop, fun Y hY hYX => ?_⟩, haX⟩
    have haY : a ∉ Y := fun h => haX (hYX h)
    exact hmin.2 ((holdsFD_iff_isHittingSet_punctured ha haY).1 hY) hYX

/-- `db.puncturedDiffHypergraph a` is polynomial-time computable in `(db, a)`. -/
@[fun_prop]
theorem computableInPolyTime_puncturedDiffHypergraph {γ : Type} {encIn : γ ↪ List Bool}
    {dbf : γ → RelDatabase} {af : γ → ℕ}
    (hdb : ComputableInPolyTime dbf encIn encRelDatabase)
    (ha : ComputableInPolyTime af encIn encNat) :
    ComputableInPolyTime (fun x => (dbf x).puncturedDiffHypergraph (af x))
      encIn encFinHypergraph := by
  open scoped RelDatabase FinHypergraph in
  have hV := computableInPolyTime_distinctAttrs.comp hdb
  have hR := computableInPolyTime_rows.comp hdb
  unfold puncturedDiffHypergraph
  polytime

end RelDatabase

/-! ### Input structures and problems for UCCs and FDs (§3.1) -/

/-- Parameterized `Unique` instance `(db, k)`. -/
@[ext]
structure UniqueInstance where
  /-- Input relational database. -/
  db : RelDatabase
  /-- Target UCC cardinality (and parameter). -/
  k : ℕ
  deriving DecidableEq

/-- Canonical binary encoding of `UniqueInstance`. -/
enc_structure encUniqueInstance : UniqueInstance where
  db : encRelDatabase, k : encNat

/-- **`Unique Column Combination` (`Unique`)**: databases `(db, k)` admitting a UCC `U ⊆ R` of
cardinality `|U| = k`. -/
@[expose] def Unique : Set UniqueInstance :=
  {x | ∃ U : Finset ℕ, x.db.IsUCC U ∧ U.card = x.k}

/-- Membership in `Unique`. -/
theorem mem_Unique {x : UniqueInstance} :
    x ∈ Unique ↔ ∃ U : Finset ℕ, x.db.IsUCC U ∧ U.card = x.k :=
  Iff.rfl

/-- Input `(db, a)` with a fixed right-hand side attribute `a ∈ db.schema`. -/
@[ext]
structure FDFixedInput where
  /-- Input relational database. -/
  db : RelDatabase
  /-- Raw attribute identifier; resolved to `db.headAttr` if outside `db.schema`. -/
  rawRhs : ℕ
  deriving DecidableEq

/-- Canonical binary encoding of `FDFixedInput`. -/
enc_structure encFDFixedInput : FDFixedInput where
  db : encRelDatabase, rawRhs : encNat

namespace FDFixedInput

/-- Effective right-hand side attribute `a ∈ db.schema`. -/
@[expose] def rhs (x : FDFixedInput) : ℕ :=
  if x.rawRhs ∈ x.db.distinctAttrs then x.rawRhs else x.db.headAttr

/-- `x.rhs` always belongs to `x.db.schema`. -/
theorem rhs_mem_schema (x : FDFixedInput) : x.rhs ∈ x.db.schema := by
  unfold rhs
  split_ifs with h
  · exact RelDatabase.mem_schema.2 h
  · exact x.db.headAttr_mem_schema

/-- When `rawRhs ∈ db.schema`, `x.rhs = x.rawRhs`. -/
theorem rhs_eq_of_mem {db : RelDatabase} {a : ℕ} (ha : a ∈ db.schema) :
    (⟨db, a⟩ : FDFixedInput).rhs = a := by
  simp [rhs, RelDatabase.mem_schema.1 ha]

/-- `x.rhs` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_rhs :
    ComputableInPolyTime rhs encFDFixedInput encNat := by
  open scoped FDFixedInput in
  have hV := RelDatabase.computableInPolyTime_distinctAttrs
  unfold rhs
  polytime

end FDFixedInput

/-- Parameterized `FDFixed` instance `((db, a), k)`. -/
@[ext]
structure FDFixedInstance where
  /-- Database and fixed right-hand side attribute `a ∈ R`. -/
  input : FDFixedInput
  /-- Target LHS cardinality (and parameter). -/
  k : ℕ
  deriving DecidableEq

/-- Canonical binary encoding of `FDFixedInstance`. -/
enc_structure encFDFixedInstance : FDFixedInstance where
  input : encFDFixedInput, k : encNat

/-- **`Functional Dependency_Fixed` (`FDFixed`)**: instances `((db, a), k)` admitting a valid
non-trivial FD `X → a` (`a ∉ X`) with `|X| = k`. -/
@[expose] def FDFixed : Set FDFixedInstance :=
  {x | ∃ X : Finset ℕ, x.input.db.HoldsFD X x.input.rhs ∧ x.input.rhs ∉ X ∧ X.card = x.k}

/-- Membership in `FDFixed`. -/
theorem mem_FDFixed {x : FDFixedInstance} :
    x ∈ FDFixed ↔
      ∃ X : Finset ℕ, x.input.db.HoldsFD X x.input.rhs ∧ x.input.rhs ∉ X ∧ X.card = x.k :=
  Iff.rfl

/-- Parameterized `FD` instance `(db, k)`. -/
@[ext]
structure FDInstance where
  /-- Input relational database. -/
  db : RelDatabase
  /-- Target LHS cardinality (and parameter). -/
  k : ℕ
  deriving DecidableEq

/-- Canonical binary encoding of `FDInstance`. -/
enc_structure encFDInstance : FDInstance where
  db : encRelDatabase, k : encNat

/-- **`Functional Dependency` (`FD`)**: instances `(db, k)` admitting a valid non-trivial FD
`X → a` (`a ∈ R \ X`) with `|X| = k`. -/
@[expose] def FD : Set FDInstance :=
  {x | ∃ (X : Finset ℕ) (a : ℕ), x.db.HoldsFD X a ∧ a ∉ X ∧ X.card = x.k}

/-- Membership in `FD`. -/
theorem mem_FD {x : FDInstance} :
    x ∈ FD ↔ ∃ (X : Finset ℕ) (a : ℕ), x.db.HoldsFD X a ∧ a ∉ X ∧ X.card = x.k :=
  Iff.rfl

/-- Variant of `FD` with left-hand side size *at most* `k` (matching Theorem 1's prose formulation
for `k < |R|`). -/
@[expose] def FDAtMost : Set FDInstance :=
  {x | ∃ (X : Finset ℕ) (a : ℕ), x.db.HoldsFD X a ∧ a ∉ X ∧ X.card ≤ x.k}

/-- Membership in `FDAtMost`. -/
theorem mem_FDAtMost {x : FDInstance} :
    x ∈ FDAtMost ↔ ∃ (X : Finset ℕ) (a : ℕ), x.db.HoldsFD X a ∧ a ∉ X ∧ X.card ≤ x.k :=
  Iff.rfl

/-- Variant of `FDFixed` with left-hand side size *at most* `k`. -/
@[expose] def FDFixedAtMost : Set FDFixedInstance :=
  {x | ∃ X : Finset ℕ, x.input.db.HoldsFD X x.input.rhs ∧ x.input.rhs ∉ X ∧ X.card ≤ x.k}

/-- Membership in `FDFixedAtMost`. -/
theorem mem_FDFixedAtMost {x : FDFixedInstance} :
    x ∈ FDFixedAtMost ↔
      ∃ X : Finset ℕ, x.input.db.HoldsFD X x.input.rhs ∧ x.input.rhs ∉ X ∧ X.card ≤ x.k :=
  Iff.rfl

/-- **`Enumerate Minimal UCCs` (`EnumUnique`)**: list all minimal UCCs of `db`. -/
@[expose] def EnumUnique : EnumerationProblem RelDatabase (Finset ℕ) :=
  fun db => db.schema.powerset.filter fun U =>
    db.IsUCC U ∧ ∀ U' ∈ U.powerset, db.IsUCC U' → U' = U

/-- Membership in `EnumUnique db`. -/
theorem mem_EnumUnique_iff (db : RelDatabase) (U : Finset ℕ) :
    U ∈ EnumUnique db ↔ db.IsMinimalUCC U := by
  simp only [EnumUnique, Finset.mem_filter, Finset.mem_powerset]
  exact ⟨fun ⟨_, hU, hmin⟩ => ⟨hU, fun S hS hSU => (hmin S hSU hS) ▸ Finset.Subset.rfl⟩,
    fun hmin => ⟨hmin.prop.1, hmin.prop,
      fun S hSU hS => Finset.Subset.antisymm hSU (hmin.2 hS hSU)⟩⟩

/-- Every database `db` has at least one minimal UCC (`(EnumUnique db).Nonempty`). -/
theorem enumUnique_nonempty (db : RelDatabase) : (EnumUnique db).Nonempty := by
  let S := db.schema.powerset.filter db.IsUCC
  have hSne : S.Nonempty :=
    ⟨db.schema, Finset.mem_filter.2 ⟨Finset.mem_powerset.2 Finset.Subset.rfl, db.isUCC_schema⟩⟩
  obtain ⟨U, hUS, hmin⟩ := S.exists_min_image Finset.card hSne
  rw [Finset.mem_filter, Finset.mem_powerset] at hUS
  refine ⟨U, (mem_EnumUnique_iff db U).2 ⟨hUS.2, fun V hV hVU => ?_⟩⟩
  have hVS : V ∈ S := Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hV.1, hV⟩
  exact (Finset.eq_of_subset_of_card_le hVU (hmin V hVS)).ge

/-- **`Enumerate Minimal FDs_fixed RHS` (`EnumFDfixed`)**: list all minimal valid non-trivial FDs
`X → a` of `db` with fixed right-hand side `a`. -/
@[expose] def EnumFDfixed : EnumerationProblem FDFixedInput (Finset ℕ) :=
  fun x => x.db.schema.powerset.filter fun X =>
    x.db.HoldsFD X x.rhs ∧ x.rhs ∉ X ∧ ∀ X' ∈ X.powerset, x.db.HoldsFD X' x.rhs → X' = X

/-- Membership in `EnumFDfixed x`. -/
theorem mem_EnumFDfixed_iff (x : FDFixedInput) (X : Finset ℕ) :
    X ∈ EnumFDfixed x ↔ x.db.IsMinimalFD X x.rhs ∧ x.rhs ∉ X := by
  simp only [EnumFDfixed, Finset.mem_filter, Finset.mem_powerset]
  constructor
  · rintro ⟨_, hfd, hnot, hmin⟩
    exact ⟨⟨hfd, fun Y hY hYX => (hmin Y hYX hY) ▸ Finset.Subset.rfl⟩, hnot⟩
  · rintro ⟨hmin, hnot⟩
    exact ⟨hmin.prop.1, hmin.prop, hnot, fun Y hYX hY => Finset.Subset.antisymm hYX (hmin.2 hY hYX)⟩

/-- **`Enumerate Minimal FDs` (`EnumFD`)**: list all minimal valid non-trivial FDs `(X, a)`
(`X → a`) of `db`. -/
@[expose] def EnumFD : EnumerationProblem RelDatabase (Finset ℕ × ℕ) :=
  fun db => (db.schema.powerset ×ˢ db.schema).filter fun p =>
    db.HoldsFD p.1 p.2 ∧ p.2 ∉ p.1 ∧ ∀ X' ∈ p.1.powerset, db.HoldsFD X' p.2 → X' = p.1

/-- Membership in `EnumFD db`. -/
theorem mem_EnumFD_iff (db : RelDatabase) (p : Finset ℕ × ℕ) :
    p ∈ EnumFD db ↔ db.IsMinimalFD p.1 p.2 ∧ p.2 ∉ p.1 := by
  obtain ⟨X, a⟩ := p
  simp only [EnumFD, Finset.mem_filter, Finset.mem_product, Finset.mem_powerset]
  constructor
  · rintro ⟨_, hfd, hnot, hmin⟩
    exact ⟨⟨hfd, fun Y hY hYX => (hmin Y hYX hY) ▸ Finset.Subset.rfl⟩, hnot⟩
  · rintro ⟨hmin, hnot⟩
    exact ⟨⟨hmin.prop.1, hmin.prop.2.1⟩, hmin.prop, hnot,
      fun Y hYX hY => Finset.Subset.antisymm hYX (hmin.2 hY hYX)⟩

/-! ### Inclusion dependencies, partial order `≼`, indicator functions, and problems (§2.2, §4.1) -/

/-- Pair of relational databases `(r, s)` over the *same* non-empty schema `R`. -/
@[ext]
structure SameSchemaDBPair where
  /-- Guaranteed base attribute of the shared schema `R`. -/
  headAttr : ℕ
  /-- Additional attributes of the shared schema `R`. -/
  tailAttrs : List ℕ
  /-- Raw rows of the left database `r`. -/
  rawRowsLeft : List (List ℕ)
  /-- Raw rows of the right database `s`. -/
  rawRowsRight : List (List ℕ)
  deriving DecidableEq

/-- Canonical binary encoding of `SameSchemaDBPair`. -/
enc_structure encSameSchemaDBPair : SameSchemaDBPair where
  headAttr : encNat, tailAttrs : (encList encNat),
  rawRowsLeft : (encList (encList encNat)), rawRowsRight : (encList (encList encNat))

namespace SameSchemaDBPair

/-- Left database `r` over `R`. -/
@[expose] def leftDB (P : SameSchemaDBPair) : RelDatabase :=
  ⟨P.headAttr, P.tailAttrs, P.rawRowsLeft⟩

/-- Right database `s` over `R`. -/
@[expose] def rightDB (P : SameSchemaDBPair) : RelDatabase :=
  ⟨P.headAttr, P.tailAttrs, P.rawRowsRight⟩

/-- Shared deduplicated attribute list of `P`. -/
@[expose] def distinctAttrs (P : SameSchemaDBPair) : List ℕ :=
  P.leftDB.distinctAttrs

/-- Shared schema `R` of `P.leftDB` and `P.rightDB`. -/
@[expose] def schema (P : SameSchemaDBPair) : Finset ℕ :=
  P.leftDB.schema

@[simp] theorem rightDB_distinctAttrs (P : SameSchemaDBPair) :
    P.rightDB.distinctAttrs = P.distinctAttrs := by rfl

@[simp] theorem rightDB_schema (P : SameSchemaDBPair) :
    P.rightDB.schema = P.schema := by rfl

/-- `leftDB` on an explicit `SameSchemaDBPair` constructor. -/
theorem leftDB_mk (h : ℕ) (t : List ℕ) (rL rR : List (List ℕ)) :
    (⟨h, t, rL, rR⟩ : SameSchemaDBPair).leftDB = ⟨h, t, rL⟩ :=
  rfl

/-- `rightDB` on an explicit `SameSchemaDBPair` constructor. -/
theorem rightDB_mk (h : ℕ) (t : List ℕ) (rL rR : List (List ℕ)) :
    (⟨h, t, rL, rR⟩ : SameSchemaDBPair).rightDB = ⟨h, t, rR⟩ :=
  rfl

/-- `X ⊆ R` is an inclusion dependency with identity column mapping (`r[X] ⊆ s[X]`). -/
@[expose] def IsINDIdentity (P : SameSchemaDBPair) (X : Finset ℕ) : Prop :=
  X ⊆ P.schema ∧
    ∀ r ∈ P.leftDB.rowSet, ∃ s ∈ P.rightDB.rowSet, ∀ a ∈ X, P.leftDB.eval r a = P.rightDB.eval s a

/-- Characterization of `P.IsINDIdentity X`. -/
theorem isINDIdentity_iff {P : SameSchemaDBPair} {X : Finset ℕ} :
    P.IsINDIdentity X ↔
      X ⊆ P.schema ∧
        ∀ r ∈ P.leftDB.rowSet, ∃ s ∈ P.rightDB.rowSet,
          ∀ a ∈ X, P.leftDB.eval r a = P.rightDB.eval s a :=
  Iff.rfl

instance instDecidableIsINDIdentity (P : SameSchemaDBPair) (X : Finset ℕ) :
    Decidable (P.IsINDIdentity X) :=
  inferInstanceAs (Decidable (X ⊆ P.schema ∧
    ∀ r ∈ P.leftDB.rowSet, ∃ s ∈ P.rightDB.rowSet,
      ∀ a ∈ X, P.leftDB.eval r a = P.rightDB.eval s a))

/-- Computable Boolean indicator function `f_{(r, s)}(X)` of `P` (§4.3). -/
@[expose] def indicator (P : SameSchemaDBPair) (X : Finset ℕ) : Bool :=
  decide (P.IsINDIdentity X)

/-- `P.indicator X = true` iff `P.IsINDIdentity X`. -/
theorem indicator_eq_true_iff (P : SameSchemaDBPair) (X : Finset ℕ) :
    P.indicator X = true ↔ P.IsINDIdentity X := by
  simp [indicator]

/-- Identity INDs are downward-closed under `⊆`. -/
theorem IsINDIdentity.anti_mono {P : SameSchemaDBPair} {X X' : Finset ℕ}
    (hX : P.IsINDIdentity X) (hsub : X' ⊆ X) : P.IsINDIdentity X' :=
  ⟨hsub.trans hX.1, fun r hr =>
    let ⟨s, hs, heq⟩ := hX.2 r hr
    ⟨s, hs, fun a ha => heq a (hsub ha)⟩⟩

/-- `X` is an inclusion-maximal identity IND of `P`. -/
@[expose] def IsMaximalINDIdentity (P : SameSchemaDBPair) (X : Finset ℕ) : Prop :=
  Maximal P.IsINDIdentity X

/-- Characterization of `P.IsMaximalINDIdentity X`. -/
theorem isMaximalINDIdentity_iff {P : SameSchemaDBPair} {X : Finset ℕ} :
    P.IsMaximalINDIdentity X ↔ Maximal P.IsINDIdentity X :=
  Iff.rfl

@[fun_prop]
theorem computableInPolyTime_leftDB :
    ComputableInPolyTime leftDB encSameSchemaDBPair encRelDatabase := by
  open scoped SameSchemaDBPair RelDatabase in
  unfold leftDB
  fun_prop

@[fun_prop]
theorem computableInPolyTime_rightDB :
    ComputableInPolyTime rightDB encSameSchemaDBPair encRelDatabase := by
  open scoped SameSchemaDBPair RelDatabase in
  unfold rightDB
  fun_prop

/-- `distinctAttrs` of `SameSchemaDBPair` is polynomial-time computable. -/
@[fun_prop]
theorem computableInPolyTime_distinctAttrs :
    ComputableInPolyTime distinctAttrs encSameSchemaDBPair (encList encNat) :=
  RelDatabase.computableInPolyTime_distinctAttrs.comp computableInPolyTime_leftDB

end SameSchemaDBPair

/-- Pair of relational databases `(r, s)` over arbitrary schemas `R` and `S`. -/
@[ext]
structure GeneralDBPair where
  /-- Left database `r` over schema `R`. -/
  leftDB : RelDatabase
  /-- Right database `s` over schema `S`. -/
  rightDB : RelDatabase
  deriving DecidableEq

/-- Canonical binary encoding of `GeneralDBPair`. -/
enc_structure encGeneralDBPair : GeneralDBPair where
  leftDB : encRelDatabase, rightDB : encRelDatabase

/-- Map-based formulation of a general inclusion dependency `(X, σ)` (§2.2): `X ⊆ R`, `σ` maps `X`
injectively into `S`, and `r[X] ⊆ s[σ(X)]`. -/
@[expose] def IsINDMap (rDB sDB : RelDatabase) (X : Finset ℕ) (σ : ℕ → ℕ) : Prop :=
  X ⊆ rDB.schema ∧ Set.MapsTo σ (X : Set ℕ) (sDB.schema : Set ℕ) ∧ Set.InjOn σ (X : Set ℕ) ∧
    ∀ r ∈ rDB.rowSet, ∃ s ∈ sDB.rowSet, ∀ a ∈ X, rDB.eval r a = sDB.eval s (σ a)

/-- Partial order `(X₁, σ₁) ≼ (X₂, σ₂)` on map-based INDs (§2.2): `X₁ ⊆ X₂` and `σ₁` agrees with
the restriction of `σ₂` to `X₁`. -/
@[expose] def INDMapLe (X₁ : Finset ℕ) (σ₁ : ℕ → ℕ) (X₂ : Finset ℕ) (σ₂ : ℕ → ℕ) : Prop :=
  X₁ ⊆ X₂ ∧ ∀ a ∈ X₁, σ₁ a = σ₂ a

/-- Map-based INDs are downward-closed under `≼`. -/
theorem IsINDMap.anti_mono {rDB sDB : RelDatabase} {X₁ X₂ : Finset ℕ} {σ₁ σ₂ : ℕ → ℕ}
    (h₂ : IsINDMap rDB sDB X₂ σ₂) (hle : INDMapLe X₁ σ₁ X₂ σ₂) :
    IsINDMap rDB sDB X₁ σ₁ := by
  refine ⟨hle.1.trans h₂.1, fun a ha => ?_, fun a ha b hb heq => ?_, fun r hr => ?_⟩
  · rw [hle.2 a ha]; exact h₂.2.1 (hle.1 ha)
  · rw [hle.2 a ha, hle.2 b hb] at heq
    exact h₂.2.2.1 (hle.1 ha) (hle.1 hb) heq
  · obtain ⟨s, hs, hall⟩ := h₂.2.2.2 r hr
    exact ⟨s, hs, fun a ha => (hall a (hle.1 ha)).trans (congrArg (sDB.eval s) (hle.2 a ha).symm)⟩

/-- `G ⊆ R × S` is the graph of an injective partial map from `R` to `S`. -/
@[expose] def IsPartialInjection (R S : Finset ℕ) (G : Finset (ℕ × ℕ)) : Prop :=
  G ⊆ R ×ˢ S ∧
    (∀ p ∈ G, ∀ q ∈ G, p.1 = q.1 → p.2 = q.2) ∧
    (∀ p ∈ G, ∀ q ∈ G, p.2 = q.2 → p.1 = q.1)

instance instDecidableIsPartialInjection (R S : Finset ℕ) (G : Finset (ℕ × ℕ)) :
    Decidable (IsPartialInjection R S G) :=
  inferInstanceAs (Decidable (G ⊆ R ×ˢ S ∧
    (∀ p ∈ G, ∀ q ∈ G, p.1 = q.1 → p.2 = q.2) ∧
    (∀ p ∈ G, ∀ q ∈ G, p.2 = q.2 → p.1 = q.1)))

namespace GeneralDBPair

/-- Extensional graph-based formulation of a general inclusion dependency `G ⊆ R × S`: `G` is the
graph of an injective partial map `σ : X → S` (`X = G.image fst`, `|X| = |G|`) satisfying
`r[X] ⊆ s[σ(X)]`. -/
@[expose] def IsINDGraph (P : GeneralDBPair) (G : Finset (ℕ × ℕ)) : Prop :=
  IsPartialInjection P.leftDB.schema P.rightDB.schema G ∧
    ∀ r ∈ P.leftDB.rowSet, ∃ s ∈ P.rightDB.rowSet,
      ∀ p ∈ G, P.leftDB.eval r p.1 = P.rightDB.eval s p.2

instance instDecidableIsINDGraph (P : GeneralDBPair) (G : Finset (ℕ × ℕ)) :
    Decidable (P.IsINDGraph G) :=
  inferInstanceAs (Decidable (IsPartialInjection P.leftDB.schema P.rightDB.schema G ∧
    ∀ r ∈ P.leftDB.rowSet, ∃ s ∈ P.rightDB.rowSet,
      ∀ p ∈ G, P.leftDB.eval r p.1 = P.rightDB.eval s p.2))

/-- Graph-based INDs are downward-closed under `⊆` (the canonical graph form of `≼`). -/
theorem IsINDGraph.anti_mono {P : GeneralDBPair} {G G' : Finset (ℕ × ℕ)}
    (hG : P.IsINDGraph G) (hsub : G' ⊆ G) : P.IsINDGraph G' :=
  ⟨⟨hsub.trans hG.1.1,
    fun p hp q hq => hG.1.2.1 p (hsub hp) q (hsub hq),
    fun p hp q hq => hG.1.2.2 p (hsub hp) q (hsub hq)⟩,
    fun r hr => let ⟨s, hs, hall⟩ := hG.2 r hr; ⟨s, hs, fun p hp => hall p (hsub hp)⟩⟩

/-- `G` is a `≼`-maximal inclusion dependency of `P`. -/
@[expose] def IsMaximalINDGraph (P : GeneralDBPair) (G : Finset (ℕ × ℕ)) : Prop :=
  Maximal P.IsINDGraph G

/-- Characterization of `P.IsMaximalINDGraph G`. -/
theorem isMaximalINDGraph_iff {P : GeneralDBPair} {G : Finset (ℕ × ℕ)} :
    P.IsMaximalINDGraph G ↔ Maximal P.IsINDGraph G :=
  Iff.rfl

/-- Exact correspondence between map-based INDs `(X, σ)` and graph-based INDs
`G = X.image (fun a => (a, σ a))`. -/
theorem isINDMap_iff_isINDGraph (P : GeneralDBPair) (X : Finset ℕ) (σ : ℕ → ℕ) :
    IsINDMap P.leftDB P.rightDB X σ ↔
      X ⊆ P.leftDB.schema ∧ P.IsINDGraph (X.image fun a => (a, σ a)) ∧
        (X.image fun a => (a, σ a)).card = X.card := by
  have hcard : (X.image fun a => (a, σ a)).card = X.card :=
    Finset.card_image_of_injective X fun _ _ h => (Prod.mk.inj h).1
  simp only [hcard, and_true]
  constructor
  · rintro ⟨hX, hmaps, hinj, hrows⟩
    refine ⟨hX, ⟨⟨?_, ?_, ?_⟩, ?_⟩⟩
    · intro p hp
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hp
      exact Finset.mem_product.2 ⟨hX ha, hmaps ha⟩
    · intro p hp q hq heq
      obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hp
      obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 hq
      exact congrArg σ heq
    · intro p hp q hq heq
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hp
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hq
      exact hinj ha hb heq
    · intro r hr
      obtain ⟨s, hs, hall⟩ := hrows r hr
      refine ⟨s, hs, fun p hp => ?_⟩
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hp
      exact hall a ha
  · rintro ⟨hX, ⟨⟨hprod, _, hinj⟩, hrows⟩⟩
    refine ⟨hX, fun a ha => ?_, fun a ha b hb heq => ?_, fun r hr => ?_⟩
    · exact (Finset.mem_product.1 (hprod (Finset.mem_image_of_mem _ ha))).2
    · exact hinj (a, σ a) (Finset.mem_image_of_mem _ ha) (b, σ b)
        (Finset.mem_image_of_mem _ hb) heq
    · obtain ⟨s, hs, hall⟩ := hrows r hr
      exact ⟨s, hs, fun a ha => hall (a, σ a) (Finset.mem_image_of_mem _ ha)⟩

/-- Conversely, every `IsINDGraph P G` arises from an explicit `(X, σ)` with `|X| = |G|`. -/
theorem exists_isINDMap_of_isINDGraph {P : GeneralDBPair} {G : Finset (ℕ × ℕ)}
    (hG : P.IsINDGraph G) :
    ∃ (X : Finset ℕ) (σ : ℕ → ℕ),
      IsINDMap P.leftDB P.rightDB X σ ∧ G = X.image (fun a => (a, σ a)) ∧ X.card = G.card := by
  classical
  let X := G.image Prod.fst
  have hmemX : ∀ a ∈ X, ∃ b, (a, b) ∈ G := fun a ha => by
    obtain ⟨⟨a', b⟩, hp, rfl⟩ := Finset.mem_image.1 ha
    exact ⟨b, hp⟩
  let σ : ℕ → ℕ := fun a => if h : a ∈ X then (hmemX a h).choose else 0
  have hσ_mem : ∀ a (ha : a ∈ X), (a, σ a) ∈ G := fun a ha => by
    simp only [σ, ha, ↓reduceDIte]
    exact (hmemX a ha).choose_spec
  have hG_eq : G = X.image (fun a => (a, σ a)) := by
    ext ⟨a, b⟩
    simp only [Finset.mem_image, Prod.mk.injEq]
    constructor
    · intro hp
      have ha : a ∈ X := Finset.mem_image.2 ⟨(a, b), hp, rfl⟩
      exact ⟨a, ha, rfl, hG.1.2.1 (a, σ a) (hσ_mem a ha) (a, b) hp rfl⟩
    · rintro ⟨a', ha', rfl, rfl⟩
      exact hσ_mem a' ha'
  have hXsub : X ⊆ P.leftDB.schema := fun a ha => by
    obtain ⟨b, hp⟩ := hmemX a ha
    exact (Finset.mem_product.1 (hG.1.1 hp)).1
  have hcard : X.card = G.card := by
    rw [hG_eq, Finset.card_image_of_injective X fun _ _ h => (Prod.mk.inj h).1]
  refine ⟨X, σ, ?_, hG_eq, hcard⟩
  rw [isINDMap_iff_isINDGraph]
  exact ⟨hXsub, hG_eq ▸ hG, Finset.card_image_of_injective X fun _ _ h => (Prod.mk.inj h).1⟩

/-- On graphs `Gᵢ = Xᵢ.image (a, σᵢ a)`, `INDMapLe X₁ σ₁ X₂ σ₂` is equivalent to `G₁ ⊆ G₂`. -/
theorem indMapLe_iff_image_subset (X₁ : Finset ℕ) (σ₁ : ℕ → ℕ) (X₂ : Finset ℕ) (σ₂ : ℕ → ℕ) :
    INDMapLe X₁ σ₁ X₂ σ₂ ↔
      (X₁.image fun a => (a, σ₁ a)) ⊆ (X₂.image fun a => (a, σ₂ a)) := by
  constructor
  · rintro ⟨hsub, heq⟩ p hp
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hp
    rw [heq a ha]
    exact Finset.mem_image_of_mem _ (hsub ha)
  · intro hsub
    refine ⟨fun a ha => ?_, fun a ha => ?_⟩
    · obtain ⟨b, hb, heq⟩ := Finset.mem_image.1 (hsub (Finset.mem_image_of_mem _ ha))
      exact (Prod.mk.inj heq).1 ▸ hb
    · obtain ⟨b, _, heq⟩ := Finset.mem_image.1 (hsub (Finset.mem_image_of_mem _ ha))
      obtain ⟨rfl, h2⟩ := Prod.mk.inj heq
      exact h2.symm

end GeneralDBPair

/-- Parameterized `INDIdentity` instance `(pair, k)`. -/
@[ext]
structure INDIdentityInstance where
  /-- Pair of databases over the same schema. -/
  pair : SameSchemaDBPair
  /-- Target IND cardinality (and parameter). -/
  k : ℕ
  deriving DecidableEq

/-- Canonical binary encoding of `INDIdentityInstance`. -/
enc_structure encINDIdentityInstance : INDIdentityInstance where
  pair : encSameSchemaDBPair, k : encNat

/-- **`Inclusion Dependency_Identity` (`INDIdentity`)**: same-schema database pairs `(P, k)`
admitting an identity IND `X ⊆ R` with `|X| = k`. -/
@[expose] def INDIdentity : Set INDIdentityInstance :=
  {x | ∃ X : Finset ℕ, x.pair.IsINDIdentity X ∧ X.card = x.k}

/-- Membership in `INDIdentity`. -/
theorem mem_INDIdentity {x : INDIdentityInstance} :
    x ∈ INDIdentity ↔ ∃ X : Finset ℕ, x.pair.IsINDIdentity X ∧ X.card = x.k :=
  Iff.rfl

/-- Parameterized `IND` instance `(pair, k)`. -/
@[ext]
structure INDInstance where
  /-- Pair of databases over arbitrary schemas `R` and `S`. -/
  pair : GeneralDBPair
  /-- Target IND cardinality (and parameter). -/
  k : ℕ
  deriving DecidableEq

/-- Canonical binary encoding of `INDInstance`. -/
enc_structure encINDInstance : INDInstance where
  pair : encGeneralDBPair, k : encNat

/-- **`Inclusion Dependency` (`IND`)**: database pairs `((r, s), k)` admitting an inclusion
dependency `(X, σ)` (`X ⊆ R`, injective `σ : X → S`, `r[X] ⊆ s[σ(X)]`) with `|X| = k`. -/
@[expose] def IND : Set INDInstance :=
  {x | ∃ (X : Finset ℕ) (σ : ℕ → ℕ), IsINDMap x.pair.leftDB x.pair.rightDB X σ ∧ X.card = x.k}

/-- Graph characterization of `x ∈ IND`. -/
theorem mem_IND_iff_graph {x : INDInstance} :
    x ∈ IND ↔ ∃ G : Finset (ℕ × ℕ), x.pair.IsINDGraph G ∧ G.card = x.k := by
  simp only [IND, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨X, σ, hmap, hcard⟩
    obtain ⟨_, hG, hGcard⟩ := (GeneralDBPair.isINDMap_iff_isINDGraph x.pair X σ).1 hmap
    exact ⟨X.image fun a => (a, σ a), hG, hGcard.trans hcard⟩
  · rintro ⟨G, hG, hcard⟩
    obtain ⟨X, σ, hmap, _, hXcard⟩ := GeneralDBPair.exists_isINDMap_of_isINDGraph hG
    exact ⟨X, σ, hmap, hXcard.trans hcard⟩

/-- **`Enumerate Maximal WANS` (`EnumWANS`)**: list all inclusion-maximal satisfying assignments of
an antimonotone `3`-normalized Boolean formula `F`. -/
@[expose] def EnumWANS : EnumerationProblem WA3NSFormula (Finset ℕ) :=
  fun F => F.varSet.powerset.filter fun A =>
    F.indicator A = true ∧ ∀ A' ∈ F.varSet.powerset, F.indicator A' = true → A ⊆ A' → A' = A

/-- Membership in `EnumWANS F`. -/
theorem mem_EnumWANS_iff (F : WA3NSFormula) (A : Finset ℕ) :
    A ∈ EnumWANS F ↔ F.IsMaximalSatisfying A := by
  simp only [EnumWANS, Finset.mem_filter, Finset.mem_powerset, WA3NSFormula.indicator_eq_true_iff,
    WA3NSFormula.isMaximalSatisfying_iff]
  exact ⟨fun ⟨_, hA, hmax⟩ => ⟨hA, fun B hB hAB => (hmax B hB.1 hB hAB) ▸ Finset.Subset.rfl⟩,
    fun ⟨hA, hmax⟩ => ⟨hA.1, hA, fun B _ hB hAB => Finset.Subset.antisymm (hmax hB hAB) hAB⟩⟩

/-- **`Enumerate Maximal Antimonotone CNF` (`EnumAntimonotoneCNF`)**: list all inclusion-maximal
satisfying assignments of an antimonotone CNF formula `F` (used in Lemma 14). -/
@[expose] def EnumAntimonotoneCNF : EnumerationProblem AntimonotoneCNFFormula (Finset ℕ) :=
  fun F => F.varSet.powerset.filter fun A =>
    (A ⊆ F.varSet ∧ ∀ C ∈ F.cleanClauses, ∃ v ∈ C, v ∉ A) ∧
      ∀ A' ∈ F.varSet.powerset,
        (A' ⊆ F.varSet ∧ ∀ C ∈ F.cleanClauses, ∃ v ∈ C, v ∉ A') → A ⊆ A' → A' = A

/-- Membership in `EnumAntimonotoneCNF F`. -/
theorem mem_EnumAntimonotoneCNF_iff (F : AntimonotoneCNFFormula) (A : Finset ℕ) :
    A ∈ EnumAntimonotoneCNF F ↔ F.IsMaximalSatisfying A := by
  simp only [EnumAntimonotoneCNF, Finset.mem_filter, Finset.mem_powerset,
    AntimonotoneCNFFormula.isMaximalSatisfying_iff, Maximal, AntimonotoneCNFFormula.satisfies_iff]
  exact ⟨fun ⟨_, hA, hmax⟩ => ⟨hA, fun B hB hAB => (hmax B hB.1 hB hAB) ▸ Finset.Subset.rfl⟩,
    fun ⟨hA, hmax⟩ => ⟨hA.1, hA, fun B _ hB hAB => Finset.Subset.antisymm (hmax hB hAB) hAB⟩⟩

/-- **`Enumerate Maximal INDs_Identity` (`EnumINDIdentity`)**: list all inclusion-maximal identity
INDs between two same-schema databases. -/
@[expose] def EnumINDIdentity : EnumerationProblem SameSchemaDBPair (Finset ℕ) :=
  fun P => P.schema.powerset.filter fun X =>
    P.IsINDIdentity X ∧ ∀ X' ∈ P.schema.powerset, P.IsINDIdentity X' → X ⊆ X' → X' = X

/-- Membership in `EnumINDIdentity P`. -/
theorem mem_EnumINDIdentity_iff (P : SameSchemaDBPair) (X : Finset ℕ) :
    X ∈ EnumINDIdentity P ↔ P.IsMaximalINDIdentity X := by
  simp only [EnumINDIdentity, Finset.mem_filter, Finset.mem_powerset,
    SameSchemaDBPair.IsMaximalINDIdentity]
  exact ⟨fun ⟨_, hX, hmax⟩ => ⟨hX, fun Y hY hXY => (hmax Y hY.1 hY hXY) ▸ Finset.Subset.rfl⟩,
    fun ⟨hX, hmax⟩ => ⟨hX.1, hX, fun Y _ hY hXY => Finset.Subset.antisymm (hmax hY hXY) hXY⟩⟩

/-- **`Enumerate Maximal INDs` (`EnumIND`)**: list all `≼`-maximal general INDs between two
databases `(r, s)` (represented extensionally as partial-injection graphs `G ⊆ R × S`). -/
@[expose] def EnumIND : EnumerationProblem GeneralDBPair (Finset (ℕ × ℕ)) :=
  fun P => (P.leftDB.schema ×ˢ P.rightDB.schema).powerset.filter fun G =>
    P.IsINDGraph G ∧
      ∀ G' ∈ (P.leftDB.schema ×ˢ P.rightDB.schema).powerset,
        P.IsINDGraph G' → G ⊆ G' → G' = G

/-- Membership in `EnumIND P`. -/
theorem mem_EnumIND_iff (P : GeneralDBPair) (G : Finset (ℕ × ℕ)) :
    G ∈ EnumIND P ↔ P.IsMaximalINDGraph G := by
  simp only [EnumIND, Finset.mem_filter, Finset.mem_powerset,
    GeneralDBPair.IsMaximalINDGraph]
  exact ⟨fun ⟨_, hG, hmax⟩ => ⟨hG, fun H hH hGH => (hmax H hH.1.1 hH hGH) ▸ Finset.Subset.rfl⟩,
    fun ⟨hG, hmax⟩ => ⟨hG.1.1, hG, fun H _ hH hGH => Finset.Subset.antisymm (hmax hH hGH) hGH⟩⟩

end Papers.arxiv_2103_13331
