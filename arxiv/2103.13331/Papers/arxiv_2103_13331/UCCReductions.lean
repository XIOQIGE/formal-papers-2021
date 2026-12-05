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

public import Papers.arxiv_2103_13331.Defs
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
# FPT Reductions for UCC and Fixed-RHS FD Detection (§3.2, Lemmas 6 and 7)

This module formalizes **Lemma 6** (`lem:hs_to_unique`) and **Lemma 7** (`lem:unique_to_fd`) of
Bläsius, Friedrich, and Schirneck (`arXiv:2103.13331`):

- **Lemma 6 (`lem_hs_to_unique`)**: `HittingSet ≤_FPT Unique` via Sperner minimization and the
  characteristic-value database `hsToUniqueDB`.
- **Lemma 7(i) (`lem_unique_to_fdfixed`)**: `Unique ≤_FPT FDFixed` by appending a row-identifying
  attribute `a ∉ R`.
- **Lemma 7(ii) (`lem_fdfixed_to_fd`)**: `FDFixed ≤_FPT FD` by masking every attribute `b ∈ R \ {a}`
  with a fresh-symbol witness row `r_b`.
-/

public section

open PaperLib PaperLib.Hypergraph PaperLib.Complexity PaperLib.ParameterizedComplexity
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

/-! ### Lemma 6: `HittingSet ≤_FPT Unique` -/

/-- Polynomial-time Sperner minimization of `H.edgeList`: retains hyperedges containing no strict
sub-hyperedge of `H`. -/
def minEdgeList (H : FinHypergraph) : List (List ℕ) :=
  H.edgeList.filter fun e =>
    H.edgeList.all fun e' => !(e'.all (· ∈ e) && e.any fun v => !decide (v ∈ e'))

/-- `(minEdgeList H)` represents `finsetMinimization H.edgeFinsets`. -/
theorem minEdgeList_toFinset_eq (H : FinHypergraph) :
    (minEdgeList H |>.map List.toFinset).toFinset = finsetMinimization H.edgeFinsets := by
  ext E
  simp only [minEdgeList, FinHypergraph.mem_edgeFinsets_iff, List.mem_toFinset, List.mem_map,
    List.mem_filter, List.all_eq_true, List.any_eq_false, Bool.not_eq_true', Bool.and_eq_false_iff,
    List.all_eq_false, mem_finsetMinimization_iff]
  constructor
  · rintro ⟨e, ⟨he, hmin⟩, rfl⟩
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
    refine ⟨e, ⟨he, fun e' he' => ?_⟩, rfl⟩
    by_cases hsub : e'.toFinset ⊆ e.toFinset
    · right
      have heq := hmin e'.toFinset ⟨e', he', rfl⟩ hsub
      intro v hv
      have hve' : v ∈ e' := List.mem_toFinset.1 (heq ▸ List.mem_toFinset.2 hv)
      simp [hve']
    · left
      rw [Finset.not_subset] at hsub
      obtain ⟨u, hu, hunot⟩ := hsub
      exact ⟨u, List.mem_toFinset.1 hu, by simp [List.mem_toFinset.not.1 hunot]⟩

/-- Characteristic database `hsToUniqueDB H` of Lemma 6: over schema `V(H)`, adds the all-zero row
`r_0` and one row `r_{j+1}` per minimal hyperedge `E_j ∈ minEdgeList H` with `r_{j+1}[a] = j + 1`
for `a ∈ E_j` and `0` otherwise. -/
def hsToUniqueDB (H : FinHypergraph) : RelDatabase :=
  let V := H.distinctVertices
  let EL := minEdgeList H
  let r0 := V.map fun _ => 0
  { headAttr := H.headVertex
    tailAttrs := H.tailVertices
    rawRows := r0 :: EL.zipIdx.map fun p =>
      V.map fun a => if decide (a ∈ p.1) then p.2 + 1 else 0 }

@[simp]
theorem hsToUniqueDB_distinctAttrs (H : FinHypergraph) :
    (hsToUniqueDB H).distinctAttrs = H.distinctVertices := by
  exact rfl.trans rfl

@[simp]
theorem hsToUniqueDB_schema (H : FinHypergraph) :
    (hsToUniqueDB H).schema = H.vertexSet := by
  exact rfl.trans rfl

/-- `hsToUniqueDB` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_hsToUniqueDB :
    ComputableInPolyTime hsToUniqueDB encFinHypergraph encRelDatabase := by
  open scoped FinHypergraph RelDatabase in
  have hV := FinHypergraph.computableInPolyTime_distinctVertices
  have hE := FinHypergraph.computableInPolyTime_edgeList
  have hmin : ComputableInPolyTime minEdgeList encFinHypergraph (encList (encList encNat)) := by
    unfold minEdgeList
    polytime
  have hzip : ComputableInPolyTime (fun H : FinHypergraph => (minEdgeList H).zipIdx)
      encFinHypergraph (encList (encPair (encList encNat) encUnary)) := by
    fun_prop
  have hrows : ComputableInPolyTime
      (fun H : FinHypergraph => (minEdgeList H).zipIdx.map fun p =>
        H.distinctVertices.map fun a => if decide (a ∈ p.1) then p.2 + 1 else 0)
      encFinHypergraph (encList (encList encNat)) := by
    refine hzip.mapWithInput ?_
    refine (hV.comp (by fun_prop)).mapWithInput ?_
    exact ComputableInPolyTime.ite' (by polytime)
      (ComputableInPolyTime.unary_to_binary.comp (by fun_prop))
      (ComputableInPolyTime.const 0)
  unfold hsToUniqueDB
  polytime

/-- When `∅ ∉ H.edgeFinsets`, the UCCs of `hsToUniqueDB H` coincide with the hitting sets of `H`. -/
theorem isUCC_hsToUniqueDB_iff {H : FinHypergraph} (hne : ∅ ∉ H.edgeFinsets) (U : Finset ℕ) :
    (hsToUniqueDB H).IsUCC U ↔ H.IsHittingSet U := by
  rw [(RelDatabase.obs_UCCs_and_transversals (hsToUniqueDB H) U).1]
  rw [isHittingSet_iff_isTransversal, isHittingSet_iff_isTransversal,
    RelDatabase.diffHypergraph_vertexSet, hsToUniqueDB_schema,
    ← isTransversal_finsetMinimization_iff (H := H.edgeFinsets)]
  refine and_congr_right fun hUV => ?_
  simp only [Finset.isTransversal_iff]
  set db := hsToUniqueDB H
  set V := H.distinctVertices
  set EL := minEdgeList H
  have hdb_attrs : db.distinctAttrs = V := rfl
  let r0 : List ℕ := V.map fun _ => 0
  let rowOf : ℕ → List ℕ := fun j =>
    V.map fun a => if decide (a ∈ EL.getD j []) then j + 1 else 0
  have hr0_len : r0.length = db.distinctAttrs.length := by simp [r0, hdb_attrs]
  have hrow_len : ∀ j, (rowOf j).length = db.distinctAttrs.length := fun j => by
    simp [rowOf, hdb_attrs]
  have hr0_mem : r0 ∈ db.rowSet := by
    rw [RelDatabase.mem_rowSet, RelDatabase.mem_rows_iff]
    exact ⟨r0, List.mem_cons_self, normalizeRow_eq_self hr0_len⟩
  have hrow_mem : ∀ j < EL.length, rowOf j ∈ db.rowSet := by
    intro j hj
    rw [RelDatabase.mem_rowSet, RelDatabase.mem_rows_iff]
    refine ⟨rowOf j, List.mem_cons_of_mem _ (List.mem_map.2 ⟨(EL[j], j),
      mem_zipIdx_iff.2 ⟨hj, rfl⟩, ?_⟩), normalizeRow_eq_self (hrow_len j)⟩
    dsimp only [rowOf]
    rw [List.getD_eq_getElem _ _ hj]
  have hmem_rowSet : ∀ r ∈ db.rowSet, r = r0 ∨ ∃ j < EL.length, r = rowOf j := by
    intro r hr
    rw [RelDatabase.mem_rowSet, RelDatabase.mem_rows_iff] at hr
    obtain ⟨raw, hraw, rfl⟩ := hr
    simp only [db, hsToUniqueDB, List.mem_cons, List.mem_map] at hraw
    rcases hraw with rfl | ⟨⟨e, j⟩, hej, rfl⟩
    · exact Or.inl (normalizeRow_eq_self hr0_len)
    · obtain ⟨hj, rfl⟩ := mem_zipIdx_iff.1 hej
      refine Or.inr ⟨j, hj, ?_⟩
      have hraw_eq : (H.distinctVertices.map fun a =>
          if decide (a ∈ (minEdgeList H)[j]) then j + 1 else 0) = rowOf j := by
        dsimp only [rowOf, V, EL]
        rw [List.getD_eq_getElem _ _ hj]
      rw [hraw_eq, normalizeRow_eq_self (hrow_len j)]
  have hEL_sub : ∀ (j : ℕ) (hj : j < EL.length), ∀ a ∈ EL[j], a ∈ V := by
    intro j hj a ha
    have hmem : EL[j] ∈ H.edgeList := (List.mem_filter.1 (List.getElem_mem hj)).1
    obtain ⟨raw, -, hraw⟩ := FinHypergraph.mem_edgeList_iff.1 hmem
    rw [← hraw] at ha
    exact of_decide_eq_true (List.mem_filter.1 ha).2
  have hEL_ne : ∀ (j : ℕ) (hj : j < EL.length), (EL[j]).toFinset.Nonempty := by
    intro j hj
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hfin : (EL[j]).toFinset ∈ finsetMinimization H.edgeFinsets := by
      rw [← minEdgeList_toFinset_eq]
      exact List.mem_toFinset.2 (List.mem_map.2 ⟨EL[j], List.getElem_mem hj, rfl⟩)
    exact hne (hemp ▸ finsetMinimization_subset H.edgeFinsets hfin)
  have heval_r0 : ∀ a ∈ db.schema, db.eval r0 a = 0 := fun a ha => by
    dsimp only [r0]; rw [← hdb_attrs]; exact db.eval_map_distinctAttrs _ ha
  have heval_row : ∀ (j : ℕ) (hj : j < EL.length), ∀ a ∈ db.schema,
      db.eval (rowOf j) a = if a ∈ EL[j] then j + 1 else 0 := fun j hj a ha => by
    dsimp only [rowOf]
    rw [List.getD_eq_getElem _ _ hj, ← hdb_attrs, db.eval_map_distinctAttrs _ ha]
    simp
  constructor
  · intro hhit E hE
    rw [← minEdgeList_toFinset_eq, List.mem_toFinset, List.mem_map] at hE
    obtain ⟨e, he, rfl⟩ := hE
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
    obtain ⟨a₀, ha₀⟩ := hEL_ne j hj
    have ha₀_mem : a₀ ∈ EL[j] := List.mem_toFinset.1 ha₀
    have ha₀_in : a₀ ∈ db.schema := RelDatabase.mem_schema.2 (hEL_sub j hj a₀ ha₀_mem)
    have hne_r : r0 ≠ rowOf j := by
      intro heq
      have h1 : db.eval r0 a₀ = 0 := heval_r0 a₀ ha₀_in
      have h2 : db.eval (rowOf j) a₀ = j + 1 := by
        rw [heval_row j hj a₀ ha₀_in]
        simp only [ha₀_mem, ↓reduceIte]
      rw [heq, h2] at h1; omega
    have hdiff_eq : db.diffSet r0 (rowOf j) = (EL[j]).toFinset := by
      ext a
      rw [RelDatabase.mem_diffSet, List.mem_toFinset]
      constructor
      · rintro ⟨ha, hval⟩
        rw [heval_r0 a ha, heval_row j hj a ha] at hval
        by_contra hnot
        simp [hnot] at hval
      · intro ha
        have haS : a ∈ db.schema := RelDatabase.mem_schema.2 (hEL_sub j hj a ha)
        refine ⟨haS, ?_⟩
        rw [heval_r0 a haS, heval_row j hj a haS]
        simp [ha]
    exact hdiff_eq ▸ hhit (db.diffSet r0 (rowOf j))
      ((RelDatabase.mem_diffHypergraph_edgeFinsets_iff db _).2
        ⟨r0, hr0_mem, rowOf j, hrow_mem j hj, hne_r, rfl⟩)
  · intro hhit E hE
    obtain ⟨r, hr, s, hs, hrs, rfl⟩ := (RelDatabase.mem_diffHypergraph_edgeFinsets_iff db E).1 hE
    suffices ∃ (j : ℕ) (hj : j < EL.length), (EL[j]).toFinset ⊆ db.diffSet r s by
      obtain ⟨j, hj, hsub⟩ := this
      have hEj : (EL[j]).toFinset ∈ finsetMinimization H.edgeFinsets := by
        rw [← minEdgeList_toFinset_eq]
        exact List.mem_toFinset.2 (List.mem_map.2 ⟨EL[j], List.getElem_mem hj, rfl⟩)
      exact (hhit _ hEj).mono (Finset.inter_subset_inter_left hsub)
    rcases hmem_rowSet r hr with rfl | ⟨i, hi, rfl⟩ <;>
      rcases hmem_rowSet s hs with rfl | ⟨j, hj, rfl⟩
    · exact absurd rfl hrs
    · refine ⟨j, hj, fun a ha => ?_⟩
      have ha_mem := List.mem_toFinset.1 ha
      have haS : a ∈ db.schema := RelDatabase.mem_schema.2 (hEL_sub j hj a ha_mem)
      rw [RelDatabase.mem_diffSet, heval_r0 a haS, heval_row j hj a haS]
      exact ⟨haS, by simp [ha_mem]⟩
    · refine ⟨i, hi, fun a ha => ?_⟩
      have ha_mem := List.mem_toFinset.1 ha
      have haS : a ∈ db.schema := RelDatabase.mem_schema.2 (hEL_sub i hi a ha_mem)
      rw [RelDatabase.mem_diffSet, heval_row i hi a haS, heval_r0 a haS]
      exact ⟨haS, by simp [ha_mem]⟩
    · have hij : i ≠ j := fun h => hrs (h ▸ rfl)
      refine ⟨i, hi, fun a ha => ?_⟩
      have ha_mem := List.mem_toFinset.1 ha
      have haS : a ∈ db.schema := RelDatabase.mem_schema.2 (hEL_sub i hi a ha_mem)
      rw [RelDatabase.mem_diffSet, heval_row i hi a haS, heval_row j hj a haS]
      refine ⟨haS, ?_⟩
      simp only [ha_mem, ↓reduceIte]
      split_ifs <;> omega

/-- Minimal UCCs of `hsToUniqueDB H` coincide with minimal hitting sets of `H` when
`∅ ∉ H.edgeFinsets`. -/
theorem isMinimalUCC_hsToUniqueDB_iff {H : FinHypergraph} (hne : ∅ ∉ H.edgeFinsets)
    (U : Finset ℕ) :
    (hsToUniqueDB H).IsMinimalUCC U ↔ H.IsMinimalHittingSet U := by
  simp only [RelDatabase.isMinimalUCC_iff, FinHypergraph.isMinimalHittingSet_iff, Minimal,
    isUCC_hsToUniqueDB_iff hne]

/-- `EnumUnique (hsToUniqueDB H) = TransHyp H` when `∅ ∉ H.edgeFinsets`. -/
theorem enumUnique_hsToUniqueDB {H : FinHypergraph} (hne : ∅ ∉ H.edgeFinsets) :
    EnumUnique (hsToUniqueDB H) = TransHyp H := by
  ext U
  rw [mem_EnumUnique_iff, mem_TransHyp_iff, isMinimalUCC_hsToUniqueDB_iff hne]

/-- Reduction map from `HittingSetInstance` to `UniqueInstance`: outputs a fixed no-instance when
`H` contains the empty hyperedge `∅`, and `(hsToUniqueDB H, k)` otherwise. -/
def hsToUnique (x : HittingSetInstance) : UniqueInstance :=
  if x.hypergraph.edgeList.any (fun e => decide (e = [])) then
    ⟨⟨0, [], []⟩, 2⟩
  else
    ⟨hsToUniqueDB x.hypergraph, x.k⟩

/-- Correctness of `hsToUnique`. -/
theorem hsToUnique_mem_Unique_iff (x : HittingSetInstance) :
    hsToUnique x ∈ Unique ↔ x ∈ HittingSet := by
  unfold hsToUnique
  have hany : x.hypergraph.edgeList.any (fun e => decide (e = [])) = true ↔
      ∅ ∈ x.hypergraph.edgeFinsets := by
    simp only [List.any_eq_true, decide_eq_true_eq, FinHypergraph.mem_edgeFinsets_iff]
    exact ⟨fun ⟨e, he, hnil⟩ => ⟨[], hnil ▸ he, rfl⟩,
      fun ⟨e, he, hemp⟩ => ⟨e, he, List.eq_nil_iff_forall_not_mem.2 fun v hv =>
        Finset.notMem_empty v (hemp ▸ List.mem_toFinset.2 hv)⟩⟩
  split_ifs with h
  · have hemp := hany.1 h
    refine ⟨fun ⟨U, hU, hcard⟩ => ?_, fun ⟨T, hT, _⟩ => ?_⟩
    · have hsch : (⟨0, [], []⟩ : RelDatabase).schema = {0} := by decide
      have := Finset.card_le_card hU.1
      rw [hsch, hcard] at this
      exact absurd this (by decide)
    · obtain ⟨v, hv⟩ := hT.2 ∅ hemp
      exact absurd (Finset.mem_of_mem_inter_right hv) (Finset.notMem_empty v)
  · have hne : ∅ ∉ x.hypergraph.edgeFinsets := fun hm => h (hany.2 hm)
    simp only [mem_Unique, mem_HittingSet, isUCC_hsToUniqueDB_iff hne]

/-- **Lemma 6 (`lem:hs_to_unique`)**: `HittingSet` FPT-reduces to `Unique`. -/
theorem lem_hs_to_unique :
    FPTReducible encHittingSetInstance encUniqueInstance (·.k) (·.k) HittingSet Unique := by
  have hpoly : ComputableInPolyTime hsToUnique encHittingSetInstance encUniqueInstance := by
    open scoped HittingSetInstance UniqueInstance in
    have hE := FinHypergraph.computableInPolyTime_edgeList
    have hdb := computableInPolyTime_hsToUniqueDB
    unfold hsToUnique
    polytime
  refine FPTReducible.of_computableInPolyTime hpoly (h := fun k => k + 2)
    (fun x => by unfold hsToUnique; split_ifs <;> simp)
    fun x => (hsToUnique_mem_Unique_iff x).symm

/-! ### Lemma 7(i): `Unique ≤_FPT FDFixed` -/

/-- Fresh attribute `db.distinctAttrs.sum + 1 ∉ db.schema` used in Lemma 7(i). -/
def freshAttrOf (db : RelDatabase) : ℕ :=
  db.distinctAttrs.sum + 1

/-- `freshAttrOf db` never belongs to `db.schema`. -/
theorem freshAttrOf_notMem_schema (db : RelDatabase) : freshAttrOf db ∉ db.schema := by
  rw [RelDatabase.mem_schema]
  intro hmem
  have := le_list_sum hmem
  unfold freshAttrOf at this
  omega

/-- Database `r'` over `R ∪ {a}` obtained in Lemma 7(i) by appending row-index column `a`. -/
def uniqueToFDFixedDB (db : RelDatabase) : RelDatabase :=
  let a := freshAttrOf db
  let attrs := selectDistinct (db.headAttr :: (db.tailAttrs ++ [a]))
    (List.replicate (db.tailAttrs.length + 2) true)
  { headAttr := db.headAttr
    tailAttrs := db.tailAttrs ++ [a]
    rawRows := db.rows.zipIdx.map fun p =>
      attrs.map fun c => if decide (c = a) then p.2 else db.eval p.1 c }

/-- `FDFixedInput` `(r', a)` constructed from `db` in Lemma 7(i). -/
def uniqueToFDFixedInput (db : RelDatabase) : FDFixedInput :=
  ⟨uniqueToFDFixedDB db, freshAttrOf db⟩

@[simp]
theorem uniqueToFDFixedInput_db (db : RelDatabase) :
    (uniqueToFDFixedInput db).db = uniqueToFDFixedDB db := by
  exact rfl.trans rfl

/-- Schema of `uniqueToFDFixedDB db` is `insert (freshAttrOf db) db.schema`. -/
theorem uniqueToFDFixedDB_schema (db : RelDatabase) :
    (uniqueToFDFixedDB db).schema = insert (freshAttrOf db) db.schema := by
  ext c
  simp only [RelDatabase.mem_schema, RelDatabase.mem_distinctAttrs, uniqueToFDFixedDB,
    List.mem_append, List.mem_singleton, Finset.mem_insert]
  tauto

/-- `(uniqueToFDFixedInput db).rhs = freshAttrOf db`. -/
@[simp]
theorem uniqueToFDFixedInput_rhs (db : RelDatabase) :
    (uniqueToFDFixedInput db).rhs = freshAttrOf db := by
  apply FDFixedInput.rhs_eq_of_mem
  rw [uniqueToFDFixedDB_schema]
  exact Finset.mem_insert_self _ _

/-- `uniqueToFDFixedInput` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_uniqueToFDFixedInput :
    ComputableInPolyTime uniqueToFDFixedInput encRelDatabase encFDFixedInput := by
  open scoped RelDatabase FDFixedInput in
  have hV := RelDatabase.computableInPolyTime_distinctAttrs
  have hR := RelDatabase.computableInPolyTime_rows
  have ha : ComputableInPolyTime freshAttrOf encRelDatabase encNat := by
    unfold freshAttrOf
    fun_prop
  have hattrs : ComputableInPolyTime
      (fun db : RelDatabase => selectDistinct (db.headAttr :: (db.tailAttrs ++ [freshAttrOf db]))
        (List.replicate (db.tailAttrs.length + 2) true))
      encRelDatabase (encList encNat) := by
    fun_prop
  have hzip : ComputableInPolyTime (fun db : RelDatabase => db.rows.zipIdx)
      encRelDatabase (encList (encPair (encList encNat) encUnary)) := by
    fun_prop
  have hraw : ComputableInPolyTime
      (fun db : RelDatabase => db.rows.zipIdx.map fun p =>
        (selectDistinct (db.headAttr :: (db.tailAttrs ++ [freshAttrOf db]))
          (List.replicate (db.tailAttrs.length + 2) true)).map fun c =>
            if decide (c = freshAttrOf db) then p.2 else db.eval p.1 c)
      encRelDatabase (encList (encList encNat)) := by
    refine hzip.mapWithInput ?_
    refine (hattrs.comp (by fun_prop)).mapWithInput ?_
    exact ComputableInPolyTime.ite' (by polytime)
      (ComputableInPolyTime.unary_to_binary.comp (by fun_prop))
      (by polytime)
  unfold uniqueToFDFixedInput uniqueToFDFixedDB
  exact encFDFixedInput_mk_polyTime
    (encRelDatabase_mk_polyTime (by fun_prop) (by fun_prop) hraw) ha

/-- Non-trivial valid FDs `X → freshAttrOf db` in `uniqueToFDFixedDB db` coincide with UCCs of
`db`. -/
theorem holdsFD_uniqueToFDFixedDB_iff (db : RelDatabase) (X : Finset ℕ) :
    ((uniqueToFDFixedDB db).HoldsFD X (freshAttrOf db) ∧ freshAttrOf db ∉ X) ↔ db.IsUCC X := by
  set db' := uniqueToFDFixedDB db
  set a := freshAttrOf db
  have ha_in : a ∈ db'.schema := by
    rw [uniqueToFDFixedDB_schema]; exact Finset.mem_insert_self _ _
  have hsub_iff : X ⊆ db'.schema ∧ a ∉ X ↔ X ⊆ db.schema := by
    rw [uniqueToFDFixedDB_schema]
    constructor
    · rintro ⟨hsub, haX⟩ c hc
      rcases Finset.mem_insert.1 (hsub hc) with rfl | hcd
      · exact absurd hc haX
      · exact hcd
    · intro hsub
      exact ⟨hsub.trans (Finset.subset_insert _ _),
        fun haX => freshAttrOf_notMem_schema db (hsub haX)⟩
  let row' : ℕ → List ℕ := fun i =>
    db'.distinctAttrs.map fun c => if decide (c = a) then i else db.eval (db.rows.getD i []) c
  have hdist_db' : selectDistinct (db.headAttr :: (db.tailAttrs ++ [a]))
      (List.replicate (db.tailAttrs.length + 2) true) = db'.distinctAttrs := by
    dsimp only [db', uniqueToFDFixedDB, a]
    rw [RelDatabase.distinctAttrs_mk]
    simp
  have hrow'_mem : ∀ i < db.rows.length, row' i ∈ db'.rowSet := by
    intro i hi
    rw [RelDatabase.mem_rowSet, RelDatabase.mem_rows_iff]
    refine ⟨row' i, ?_, normalizeRow_eq_self (by simp [row'])⟩
    dsimp only [db', uniqueToFDFixedDB, a]
    rw [hdist_db']
    refine List.mem_map.2 ⟨(db.rows[i], i), mem_zipIdx_iff.2 ⟨hi, rfl⟩, ?_⟩
    dsimp only [row', a]; rw [List.getD_eq_getElem _ _ hi]
  have hmem_db' : ∀ r' ∈ db'.rowSet, ∃ i < db.rows.length, r' = row' i := by
    intro r' hr'
    rw [RelDatabase.mem_rowSet, RelDatabase.mem_rows_iff] at hr'
    obtain ⟨raw, hraw, rfl⟩ := hr'
    dsimp only [db', uniqueToFDFixedDB] at hraw
    change raw ∈ db.rows.zipIdx.map fun p =>
      (selectDistinct (db.headAttr :: (db.tailAttrs ++ [a]))
        (List.replicate (db.tailAttrs.length + 2) true)).map fun c =>
          if decide (c = a) then p.2 else db.eval p.1 c at hraw
    rw [hdist_db'] at hraw
    obtain ⟨⟨r, i⟩, hri, rfl⟩ := List.mem_map.1 hraw
    obtain ⟨hi, rfl⟩ := mem_zipIdx_iff.1 hri
    refine ⟨i, hi, ?_⟩
    rw [normalizeRow_eq_self (by simp),
      show (db'.distinctAttrs.map fun c => if decide (c = a) then i else db.eval db.rows[i] c) =
        row' i from by dsimp only [row']; rw [List.getD_eq_getElem _ _ hi]]
  constructor
  · rintro ⟨⟨hXsub, -, hfd⟩, haX⟩
    have hXdb : X ⊆ db.schema := hsub_iff.1 ⟨hXsub, haX⟩
    refine ⟨hXdb, fun r hr s hs hall => ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (RelDatabase.mem_rowSet.1 hr)
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (RelDatabase.mem_rowSet.1 hs)
    have heq_a := hfd (row' i) (hrow'_mem i hi) (row' j) (hrow'_mem j hj) fun b hb => by
      have hb' : b ∈ db'.schema := by
        rw [uniqueToFDFixedDB_schema]; exact Finset.subset_insert a db.schema (hXdb hb)
      have hba : b ≠ a := fun h => haX (h ▸ hb)
      rw [db'.eval_map_distinctAttrs _ hb', db'.eval_map_distinctAttrs _ hb',
        List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj]
      simp [hba, hall b hb]
    rw [db'.eval_map_distinctAttrs _ ha_in, db'.eval_map_distinctAttrs _ ha_in] at heq_a
    simp only [↓reduceIte, decide_true] at heq_a
    subst heq_a; rfl
  · rintro ⟨hXdb, hucc⟩
    obtain ⟨hXsub, haX⟩ := hsub_iff.2 hXdb
    refine ⟨⟨hXsub, ha_in, fun r₁' hr₁' r₂' hr₂' hall => ?_⟩, haX⟩
    obtain ⟨i, hi, rfl⟩ := hmem_db' r₁' hr₁'
    obtain ⟨j, hj, rfl⟩ := hmem_db' r₂' hr₂'
    have hreq := hucc db.rows[i] (RelDatabase.mem_rowSet.2 (List.getElem_mem hi))
      db.rows[j] (RelDatabase.mem_rowSet.2 (List.getElem_mem hj)) fun b hb => by
      have hb' : b ∈ db'.schema := by
        rw [uniqueToFDFixedDB_schema]; exact Finset.subset_insert a db.schema (hXdb hb)
      have hba : b ≠ a := fun h => haX (h ▸ hb)
      have h := hall b hb
      rw [db'.eval_map_distinctAttrs _ hb', db'.eval_map_distinctAttrs _ hb',
        List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj] at h
      simpa [hba] using h
    have hij : i = j := (List.Nodup.getElem_inj_iff db.nodup_rows).1 hreq
    subst hij; rfl

/-- Minimal non-trivial FDs of `uniqueToFDFixedInput db` equal minimal UCCs of `db`. -/
theorem enumFDfixed_uniqueToFDFixedInput (db : RelDatabase) :
    EnumFDfixed (uniqueToFDFixedInput db) = EnumUnique db := by
  ext X
  rw [mem_EnumFDfixed_iff, mem_EnumUnique_iff, uniqueToFDFixedInput_rhs]
  constructor
  · rintro ⟨hmin, haX⟩
    refine ⟨(holdsFD_uniqueToFDFixedDB_iff db X).1 ⟨hmin.prop, haX⟩, fun Y hY hYX => ?_⟩
    exact hmin.2 ((holdsFD_uniqueToFDFixedDB_iff db Y).2 hY).1 hYX
  · intro hmin
    obtain ⟨hfd, haX⟩ := (holdsFD_uniqueToFDFixedDB_iff db X).2 hmin.prop
    refine ⟨⟨hfd, fun Y hY hYX => ?_⟩, haX⟩
    have haY : freshAttrOf db ∉ Y := fun h => haX (hYX h)
    exact hmin.2 ((holdsFD_uniqueToFDFixedDB_iff db Y).1 ⟨hY, haY⟩) hYX

/-- **Lemma 7(i) (`case:unique_to_fdfixed`)**: `Unique` FPT-reduces to `FDFixed`. -/
theorem lem_unique_to_fdfixed :
    FPTReducible encUniqueInstance encFDFixedInstance (·.k) (·.k) Unique FDFixed := by
  have hpoly : ComputableInPolyTime
      (fun x : UniqueInstance => (⟨uniqueToFDFixedInput x.db, x.k⟩ : FDFixedInstance))
      encUniqueInstance encFDFixedInstance := by
    open scoped UniqueInstance FDFixedInstance in
    have h := computableInPolyTime_uniqueToFDFixedInput
    fun_prop
  refine FPTReducible.of_computableInPolyTime hpoly (h := id) (fun _ => le_rfl) fun x => ?_
  simp only [mem_Unique, mem_FDFixed, uniqueToFDFixedInput_rhs, uniqueToFDFixedInput_db]
  exact exists_congr fun X => by rw [← and_assoc, holdsFD_uniqueToFDFixedDB_iff]

/-! ### Lemma 7(ii): `FDFixed ≤_FPT FD` -/

/-- Database `r'` constructed in Lemma 7(ii) to mask all right-hand sides `b ∈ R \ {a}`. -/
def fdfixedToFDDB (x : FDFixedInput) : RelDatabase :=
  let db := x.db
  let a := x.rhs
  match db.rows with
  | [] => db
  | rStar :: _ =>
    let freshVal := db.rows.flatten.sum + 1
    let extraRows := (db.distinctAttrs.filter fun b => !decide (b = a)).map fun b =>
      db.distinctAttrs.map fun c => if decide (c = b) then freshVal else db.eval rStar c
    { headAttr := db.headAttr
      tailAttrs := db.tailAttrs
      rawRows := db.rows ++ extraRows }

/-- Parameter-preserving reduction from `FDFixed` to `FD`. -/
def fdfixedToFD (x : FDFixedInstance) : FDInstance :=
  ⟨fdfixedToFDDB x.input, x.k⟩

@[simp]
theorem fdfixedToFD_k (x : FDFixedInstance) :
    (fdfixedToFD x).k = x.k := by
  exact rfl.trans rfl

@[simp]
theorem fdfixedToFD_db_schema (x : FDFixedInstance) :
    (fdfixedToFD x).db.schema = x.input.db.schema := by
  unfold fdfixedToFD fdfixedToFDDB; dsimp only
  rcases x.input.db.rows <;> rfl

/-- Correctness of `fdfixedToFD`. -/
theorem fdfixedToFD_mem_FD_iff (x : FDFixedInstance) :
    fdfixedToFD x ∈ FD ↔ x ∈ FDFixed := by
  set db := x.input.db
  set a := x.input.rhs
  have ha : a ∈ db.schema := x.input.rhs_mem_schema
  rw [mem_FD, mem_FDFixed]
  dsimp only [fdfixedToFD]
  unfold fdfixedToFDDB
  dsimp only
  rcases hrows : db.rows with _ | ⟨rStar, rest⟩
  · have hemp : db.rowSet = ∅ := db.rowSet_eq_empty_of_rows_nil hrows
    have hvac : ∀ X b, db.HoldsFD X b ↔ X ⊆ db.schema ∧ b ∈ db.schema := by
      intro X b; simp [RelDatabase.holdsFD_iff, hemp]
    constructor
    · rintro ⟨X, b, hfd, hbX, hXcard⟩
      obtain ⟨hX, hb⟩ := (hvac X b).1 hfd
      by_cases haX : a ∈ X
      · let X' := insert b (X.erase a)
        have hX'sub : X' ⊆ db.schema := Finset.insert_subset_iff.2
          ⟨hb, (Finset.erase_subset a X).trans hX⟩
        have haX' : a ∉ X' := by
          simp only [X', Finset.mem_insert, Finset.mem_erase, not_or, not_and]
          exact ⟨fun hab => hbX (hab ▸ haX), fun h => absurd rfl h⟩
        have hcard' : X'.card = X.card := by
          have hb_not : b ∉ X.erase a := fun h => hbX (Finset.mem_of_mem_erase h)
          rw [Finset.card_insert_of_notMem hb_not, Finset.card_erase_of_mem haX]
          have : 1 ≤ X.card := Finset.card_pos.2 ⟨a, haX⟩
          omega
        exact ⟨X', (hvac X' a).2 ⟨hX'sub, ha⟩, haX', hcard'.trans hXcard⟩
      · exact ⟨X, (hvac X a).2 ⟨hX, ha⟩, haX, hXcard⟩
    · rintro ⟨X, hfd, haX, hcard⟩
      exact ⟨X, a, hfd, haX, hcard⟩
  · simp only
    set freshVal := (rStar :: rest).flatten.sum + 1
    set db' : RelDatabase :=
      { headAttr := db.headAttr
        tailAttrs := db.tailAttrs
        rawRows := (rStar :: rest) ++
          (db.distinctAttrs.filter fun b => !decide (b = a)).map fun b =>
            db.distinctAttrs.map fun c => if decide (c = b) then freshVal else db.eval rStar c }
    have hsch : db'.schema = db.schema := rfl
    have hdist : db'.distinctAttrs = db.distinctAttrs := rfl
    have heval_eq : ∀ r c, db'.eval r c = db.eval r c := fun _ _ => rfl
    have hrStar_db : rStar ∈ db.rowSet := by
      rw [RelDatabase.mem_rowSet, hrows]; exact List.mem_cons_self
    have hval_lt : ∀ r ∈ db.rowSet, ∀ c ∈ db.schema, db.eval r c < freshVal := by
      intro r hr c hc
      rw [RelDatabase.mem_rowSet, hrows] at hr
      have hcin := RelDatabase.mem_schema.1 hc
      have hidx : db.distinctAttrs.idxOf c < db.distinctAttrs.length :=
        List.idxOf_lt_length_iff.2 hcin
      have hrl : r.length = db.distinctAttrs.length :=
        db.length_of_mem_rows (by rw [hrows]; exact hr)
      rw [db.eval_of_mem_schema r hc, List.getD_eq_getElem _ _ (hrl ▸ hidx)]
      have hmem_flat : r[db.distinctAttrs.idxOf c]'(hrl ▸ hidx) ∈ (rStar :: rest).flatten :=
        List.mem_flatten.2 ⟨r, hr, List.getElem_mem _⟩
      have := le_list_sum hmem_flat
      omega
    let maskRow : ℕ → List ℕ := fun b =>
      db.distinctAttrs.map fun c => if decide (c = b) then freshVal else db.eval rStar c
    have hsub_rows : db.rowSet ⊆ db'.rowSet := by
      intro r hr
      rw [RelDatabase.mem_rowSet] at hr ⊢
      have hrl := db.length_of_mem_rows hr
      rw [RelDatabase.mem_rows_iff]
      refine ⟨r, ?_, normalizeRow_eq_self (hdist ▸ hrl)⟩
      rw [hrows] at hr
      exact List.mem_append_left _ hr
    have hmask_mem : ∀ b ∈ db.schema, b ≠ a → maskRow b ∈ db'.rowSet := by
      intro b hb hba
      rw [RelDatabase.mem_rowSet, RelDatabase.mem_rows_iff]
      refine ⟨maskRow b, List.mem_append_right _ (List.mem_map.2 ⟨b,
        List.mem_filter.2 ⟨RelDatabase.mem_schema.1 hb, by simp [hba]⟩, rfl⟩),
        normalizeRow_eq_self (by simp [maskRow, hdist])⟩
    have hmem_db' : ∀ r' ∈ db'.rowSet,
        r' ∈ db.rowSet ∨ ∃ b ∈ db.schema, b ≠ a ∧ r' = maskRow b := by
      intro r' hr'
      rw [RelDatabase.mem_rowSet, RelDatabase.mem_rows_iff] at hr'
      obtain ⟨raw, hraw, rfl⟩ := hr'
      rcases List.mem_append.1 hraw with hraw_old | hraw_new
      · left
        have hmem_db : raw ∈ db.rows := by rw [hrows]; exact hraw_old
        rw [normalizeRow_eq_self (hdist ▸ db.length_of_mem_rows hmem_db)]
        exact RelDatabase.mem_rowSet.2 hmem_db
      · right
        obtain ⟨b, hb_filt, rfl⟩ := List.mem_map.1 hraw_new
        obtain ⟨hbin, hba⟩ := List.mem_filter.1 hb_filt
        simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hba
        refine ⟨b, RelDatabase.mem_schema.2 hbin, hba, ?_⟩
        exact normalizeRow_eq_self (by simp [hdist])
    have hfd_iff : ∀ (X : Finset ℕ) (b : ℕ), b ∉ X →
        (db'.HoldsFD X b ↔ b = a ∧ db.HoldsFD X a) := by
      intro X b hbX
      constructor
      · intro hfd'
        obtain ⟨hX, hb, hrows'⟩ := hfd'
        rw [hsch] at hX hb
        have hba : b = a := by
          by_contra hne
          have hm := hmask_mem b hb hne
          have hrS := hsub_rows hrStar_db
          have heq_b := hrows' rStar hrS (maskRow b) hm fun c hc => by
            have hcb : c ≠ b := fun h => hbX (h ▸ hc)
            rw [heval_eq, heval_eq, db.eval_map_distinctAttrs _ (hX hc)]
            simp [hcb]
          rw [heval_eq, heval_eq, db.eval_map_distinctAttrs _ hb] at heq_b
          simp only [↓reduceIte, decide_true] at heq_b
          have hlt := hval_lt rStar hrStar_db b hb
          omega
        subst hba
        exact ⟨rfl, hX, ha, fun r hr s hs hall =>
          hrows' r (hsub_rows hr) s (hsub_rows hs) hall⟩
      · rintro ⟨rfl, hX, -, hfd_a⟩
        refine ⟨hX, ha, fun u hu w hw hall => ?_⟩
        rcases hmem_db' u hu with hu_db | ⟨b₁, hb₁, hba₁, rfl⟩ <;>
          rcases hmem_db' w hw with hw_db | ⟨b₂, hb₂, hba₂, rfl⟩
        · exact hfd_a u hu_db w hw_db hall
        · by_cases hb₂X : b₂ ∈ X
          · exfalso
            have h1 := hall b₂ hb₂X
            rw [heval_eq, heval_eq, db.eval_map_distinctAttrs _ hb₂] at h1
            simp only [↓reduceIte, decide_true] at h1
            have hlt := hval_lt u hu_db b₂ hb₂
            omega
          · have hrS_eq : db.eval u a = db.eval rStar a :=
              hfd_a u hu_db rStar hrStar_db fun c hc => by
                have hcb : c ≠ b₂ := fun h => hb₂X (h ▸ hc)
                have h1 := hall c hc
                rw [heval_eq, heval_eq, db.eval_map_distinctAttrs _ (hX hc)] at h1
                simpa [hcb] using h1
            rw [heval_eq, heval_eq, db.eval_map_distinctAttrs _ ha]
            simp [hba₂.symm, hrS_eq]
        · by_cases hb₁X : b₁ ∈ X
          · exfalso
            have h1 := hall b₁ hb₁X
            rw [heval_eq, heval_eq, db.eval_map_distinctAttrs _ hb₁] at h1
            simp only [↓reduceIte, decide_true] at h1
            have hlt := hval_lt w hw_db b₁ hb₁
            omega
          · have hrS_eq : db.eval rStar a = db.eval w a :=
              hfd_a rStar hrStar_db w hw_db fun c hc => by
                have hcb : c ≠ b₁ := fun h => hb₁X (h ▸ hc)
                have h1 := hall c hc
                rw [heval_eq, heval_eq, db.eval_map_distinctAttrs _ (hX hc)] at h1
                simpa [hcb] using h1
            rw [heval_eq, heval_eq, db.eval_map_distinctAttrs _ ha]
            simp [hba₁.symm, hrS_eq]
        · rw [heval_eq, heval_eq, db.eval_map_distinctAttrs _ ha, db.eval_map_distinctAttrs _ ha]
          simp [hba₁.symm, hba₂.symm]
    constructor
    · rintro ⟨X, b, hfd', hbX, hcard⟩
      obtain ⟨rfl, hfd_a⟩ := (hfd_iff X b hbX).1 hfd'
      exact ⟨X, hfd_a, hbX, hcard⟩
    · rintro ⟨X, hfd_a, haX, hcard⟩
      exact ⟨X, a, (hfd_iff X a haX).2 ⟨rfl, hfd_a⟩, haX, hcard⟩

private theorem computableInPolyTime_fdfixedToFDDB :
    ComputableInPolyTime fdfixedToFDDB encFDFixedInput encRelDatabase := by
  open scoped FDFixedInput RelDatabase in
  have hdb : ComputableInPolyTime FDFixedInput.db encFDFixedInput encRelDatabase := by fun_prop
  have hV := RelDatabase.computableInPolyTime_distinctAttrs.comp hdb
  have hR := RelDatabase.computableInPolyTime_rows.comp hdb
  have hrhs := FDFixedInput.computableInPolyTime_rhs
  have hrStar : ComputableInPolyTime (fun x : FDFixedInput => x.db.rows.headD [])
      encFDFixedInput (encList encNat) :=
    (ComputableInPolyTime.headD
      (encA := encList encNat) (encL := encList (encList encNat)) []).comp hR
  have hfresh : ComputableInPolyTime (fun x : FDFixedInput => x.db.rows.flatten.sum + 1)
      encFDFixedInput encNat := by polytime
  have hextra : ComputableInPolyTime
      (fun x : FDFixedInput =>
        (x.db.distinctAttrs.filter fun b => !decide (b = x.rhs)).map fun b =>
          x.db.distinctAttrs.map fun c =>
            if decide (c = b) then x.db.rows.flatten.sum + 1
            else x.db.eval (x.db.rows.headD []) c)
      encFDFixedInput (encList (encList encNat)) := by
    have hfilt : ComputableInPolyTime
        (fun x : FDFixedInput => x.db.distinctAttrs.filter fun b => !decide (b = x.rhs))
        encFDFixedInput (encList encNat) := by polytime
    refine hfilt.mapWithInput ?_
    refine (hV.comp (ComputableInPolyTime.fst encFDFixedInput encNat)).mapWithInput ?_
    let encZ := encPair (encPair encFDFixedInput encNat) encNat
    have h1 : ComputableInPolyTime (fun z : (FDFixedInput × ℕ) × ℕ => z.1.1)
        encZ encFDFixedInput :=
      (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
    have hb_z : ComputableInPolyTime (fun z : (FDFixedInput × ℕ) × ℕ => z.1.2) encZ encNat :=
      (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
    have hc_z : ComputableInPolyTime (fun z : (FDFixedInput × ℕ) × ℕ => z.2) encZ encNat :=
      ComputableInPolyTime.snd _ _
    exact ComputableInPolyTime.ite' (ComputableInPolyTime.decide_eq' hc_z hb_z)
      (hfresh.comp h1)
      (RelDatabase.computableInPolyTime_eval (hdb.comp h1) (hrStar.comp h1) hc_z)
  have heq : fdfixedToFDDB = fun x : FDFixedInput =>
      if decide (x.db.rows = []) then x.db
      else
        { headAttr := x.db.headAttr
          tailAttrs := x.db.tailAttrs
          rawRows := x.db.rows ++
            (x.db.distinctAttrs.filter fun b => !decide (b = x.rhs)).map fun b =>
              x.db.distinctAttrs.map fun c =>
                if decide (c = b) then x.db.rows.flatten.sum + 1
                else x.db.eval (x.db.rows.headD []) c } := by
    funext x; unfold fdfixedToFDDB
    rcases hx : x.db.rows with _ | ⟨rStar, rest⟩ <;> simp [hx]
  rw [heq]
  exact ComputableInPolyTime.ite' (by polytime) hdb
    (encRelDatabase_mk_polyTime (by fun_prop) (by fun_prop) (hR.listAppend' hextra))

/-- `fdfixedToFD` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_fdfixedToFD :
    ComputableInPolyTime fdfixedToFD encFDFixedInstance encFDInstance := by
  open scoped FDFixedInstance FDInstance in
  unfold fdfixedToFD
  exact encFDInstance_mk_polyTime (computableInPolyTime_fdfixedToFDDB.comp (by fun_prop))
    (by fun_prop)

/-- **Lemma 7(ii) (`case:fdfixed_to_fd`)**: `FDFixed` FPT-reduces to `FD`. -/
theorem lem_fdfixed_to_fd :
    FPTReducible encFDFixedInstance encFDInstance (·.k) (·.k) FDFixed FD :=
  FPTReducible.of_computableInPolyTime computableInPolyTime_fdfixedToFD (h := id)
    (fun _ => le_rfl) fun x => (fdfixedToFD_mem_FD_iff x).symm

/-- Combined Lemma 7 (`Unique ≤_FPT FD`). -/
theorem lem_unique_to_fd :
    FPTReducible encUniqueInstance encFDInstance (·.k) (·.k) Unique FD :=
  lem_unique_to_fdfixed.trans lem_fdfixed_to_fd

end Papers.arxiv_2103_13331
