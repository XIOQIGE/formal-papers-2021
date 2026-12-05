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

public import Papers.arxiv_2103_13331.UCCAndFDDetection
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
# Discovery of Minimal UCCs and Functional Dependencies (§3.3, Lemma 9, Theorem 3)

This module formalizes Section 3.3, **Lemma 9** (`lem:parsimonious_transHyp_union`), and
**Theorem 3** (`thm:equiv_transHyp`) of Bläsius, Friedrich, and Schirneck (`arXiv:2103.13331`):

- Unconditional parsimonious reductions `EnumUnique ≤_pars TransHyp`,
  `EnumUnique ≤_pars EnumFDfixed`, and `EnumFDfixed ≡_pars TransHyp`.
- Boundary analysis for `TransHyp ≤_pars EnumUnique`: when `∅ ∈ E(H)`, `TransHyp H = ∅` whereas
  `(EnumUnique db).Nonempty` for every relational database `db`
  (`not_exists_bij_enumUnique_transHyp_of_empty_mem`), together with the full 3-way parsimonious
  equivalence on hypergraphs without empty edges and feasible fixed-RHS FD inputs
  (`NonemptyEdgeHypergraph`, `FeasibleFDFixedInput`, `enumUnique_equiv_transHypNonempty`,
  `enumUnique_equiv_enumFDfixedFeasible`, `enumFDfixedFeasible_equiv_transHypNonempty`).
- **Lemma 9 (`lem_parsimonious_transHyp_union`)**: `EnumFD ≡_pars TransHypUnion` and
  `EnumFDfixed ≤_pars TransHyp` (and `EnumFDfixed ≡_pars TransHyp`), unconditionally on all inputs.
- **Theorem 3 (`thm_equiv_transHyp`)**: full parsimonious equivalences and `TransHyp`-hardness of
  `EnumFD` and `TransHypUnion`.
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

private theorem computableInPolyTime_unaryList_to_natList {γ : Type} {encIn : γ ↪ List Bool}
    {f : γ → List ℕ} (hf : ComputableInPolyTime f encIn (encList encUnary)) :
    ComputableInPolyTime f encIn (encList encNat) :=
  ((ComputableInPolyTime.map ComputableInPolyTime.unary_to_binary).comp hf).of_enc_eq fun _ => by
    simp

/-! ### `EnumUnique ≤_pars TransHyp`, `EnumUnique ≤_pars EnumFDfixed`, and empty-edge analysis -/

/-- `EnumUnique db` equals `TransHyp db.diffHypergraph` on every database `db` (Observation 5). -/
theorem enumUnique_eq_transHyp_diffHypergraph (db : RelDatabase) :
    EnumUnique db = TransHyp db.diffHypergraph := by
  ext U
  rw [mem_EnumUnique_iff, mem_TransHyp_iff, (RelDatabase.obs_UCCs_and_transversals db U).2.2.1]

/-- **Unconditional parsimonious reduction `EnumUnique ≤_pars TransHyp`** via `db.diffHypergraph`
and the identity solution map. -/
theorem enumUnique_parsimonious_transHyp :
    EnumParsimoniousReducible encRelDatabase encFinsetNat encFinHypergraph encFinsetNat
      EnumUnique TransHyp := by
  refine ⟨RelDatabase.diffHypergraph, Prod.snd, RelDatabase.computableInPolyTime_diffHypergraph,
    ComputableInPolyTime.snd _ _, fun db => ?_⟩
  rw [← enumUnique_eq_transHyp_diffHypergraph db]
  exact Set.bijOn_id _

/-- **Unconditional parsimonious reduction `EnumUnique ≤_pars EnumFDfixed`** via Lemma 7(i). -/
theorem enumUnique_parsimonious_enumFDfixed :
    EnumParsimoniousReducible encRelDatabase encFinsetNat encFDFixedInput encFinsetNat
      EnumUnique EnumFDfixed := by
  refine ⟨uniqueToFDFixedInput, Prod.snd, computableInPolyTime_uniqueToFDFixedInput,
    ComputableInPolyTime.snd _ _, fun db => ?_⟩
  rw [enumFDfixed_uniqueToFDFixedInput db]
  exact Set.bijOn_id _

/-- When `∅ ∈ H.edgeFinsets`, `TransHyp H = ∅`. -/
theorem transHyp_eq_empty_of_empty_mem {H : FinHypergraph} (hemp : ∅ ∈ H.edgeFinsets) :
    TransHyp H = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro T hT
  have hmin := (mem_TransHyp_iff H T).1 hT
  obtain ⟨v, hv⟩ := hmin.prop.2 ∅ hemp
  exact Finset.notMem_empty v (Finset.mem_of_mem_inter_right hv)

/-- Conversely, when `∅ ∉ H.edgeFinsets`, `(TransHyp H).Nonempty` (`V(H)` is a hitting set). -/
theorem transHyp_nonempty_of_empty_notMem {H : FinHypergraph} (hne : ∅ ∉ H.edgeFinsets) :
    (TransHyp H).Nonempty := by
  rw [← enumUnique_hsToUniqueDB hne]
  exact enumUnique_nonempty _

/-- **Empty-hyperedge boundary theorem for Theorem 3(i) `↔` (iii).** Because `TransHyp H = ∅`
whenever `∅ ∈ E(H)` whereas every relational database `db` over a non-empty schema satisfies
`(EnumUnique db).Nonempty` (`R` itself is always a UCC of a set of records), no bijection can exist
between `EnumUnique db` and `TransHyp H` when `∅ ∈ E(H)`. -/
theorem not_exists_bij_enumUnique_transHyp_of_empty_mem
    {H : FinHypergraph} (hemp : ∅ ∈ H.edgeFinsets) (db : RelDatabase)
    (g : Finset ℕ → Finset ℕ) :
    ¬ Set.BijOn g (EnumUnique db : Set (Finset ℕ)) (TransHyp H : Set (Finset ℕ)) := by
  intro hbij
  obtain ⟨U, hU⟩ := enumUnique_nonempty db
  have hgU := hbij.mapsTo hU
  rw [transHyp_eq_empty_of_empty_mem hemp, Finset.coe_empty] at hgU
  exact Set.notMem_empty (g U) hgU

/-- Non-vacuity witness for `not_exists_bij_enumUnique_transHyp_of_empty_mem` on a 3-vertex
hypergraph containing `∅`. -/
theorem empty_edge_hypergraph_witness :
    ∃ H : FinHypergraph, H.vertexSet.card = 3 ∧ ∅ ∈ H.edgeFinsets ∧ TransHyp H = ∅ := by
  let H : FinHypergraph := ⟨0, [1, 2], [[], [0, 1], [1, 2]]⟩
  have hemp : ∅ ∈ H.edgeFinsets := by decide
  exact ⟨H, by decide, hemp, transHyp_eq_empty_of_empty_mem hemp⟩

/-- Finite hypergraphs without empty hyperedges (`∅ ∉ E(H)`), the standard domain of the
transversal hypergraph problem on which `TransHyp ≡_pars EnumUnique` holds in both directions. -/
@[ext]
structure NonemptyEdgeHypergraph where
  /-- Underlying finite hypergraph. -/
  toHypergraph : FinHypergraph
  /-- Absence of the empty hyperedge `∅`. -/
  empty_notMem : ∅ ∉ toHypergraph.edgeFinsets
  deriving DecidableEq

/-- Canonical binary encoding of `NonemptyEdgeHypergraph` via `encFinHypergraph`. -/
def encNonemptyEdgeHypergraph : NonemptyEdgeHypergraph ↪ List Bool :=
  (⟨NonemptyEdgeHypergraph.toHypergraph, fun _ _ h => NonemptyEdgeHypergraph.ext h⟩ :
    NonemptyEdgeHypergraph ↪ FinHypergraph).trans encFinHypergraph

/-- `TransHyp` restricted to `NonemptyEdgeHypergraph`. -/
def TransHypNonempty : EnumerationProblem NonemptyEdgeHypergraph (Finset ℕ) :=
  fun H => TransHyp H.toHypergraph

/-- **Parsimonious equivalence `EnumUnique ≡_pars TransHypNonempty` (Theorem 3(i) `↔` (iii)).** -/
theorem enumUnique_equiv_transHypNonempty :
    EnumParsimoniousEquiv encRelDatabase encFinsetNat
      encNonemptyEdgeHypergraph encFinsetNat EnumUnique TransHypNonempty := by
  constructor
  · refine ⟨fun db => ⟨db.diffHypergraph, db.empty_notMem_diffHypergraph_edgeFinsets⟩, Prod.snd,
      RelDatabase.computableInPolyTime_diffHypergraph.of_enc_eq (fun _ => rfl),
      ComputableInPolyTime.snd _ _, fun db => ?_⟩
    change Set.BijOn id (TransHyp db.diffHypergraph : Set (Finset ℕ)) (EnumUnique db : Set _)
    rw [← enumUnique_eq_transHyp_diffHypergraph db]
    exact Set.bijOn_id _
  · have hto : ComputableInPolyTime NonemptyEdgeHypergraph.toHypergraph
        encNonemptyEdgeHypergraph encFinHypergraph :=
      ComputableInPolyTime.id'.of_enc_eq fun _ => rfl
    refine ⟨fun H => hsToUniqueDB H.toHypergraph, Prod.snd,
      computableInPolyTime_hsToUniqueDB.comp hto,
      ComputableInPolyTime.snd _ _, fun H => ?_⟩
    change Set.BijOn id (EnumUnique (hsToUniqueDB H.toHypergraph) : Set (Finset ℕ))
      (TransHyp H.toHypergraph : Set (Finset ℕ))
    rw [enumUnique_hsToUniqueDB H.empty_notMem]
    exact Set.bijOn_id _

/-- Fixed-RHS FD inputs `(db, a)` admitting at least one valid non-trivial FD (equivalently
`∅ ∉ E(db.puncturedDiffHypergraph a)`). -/
@[ext]
structure FeasibleFDFixedInput where
  /-- Underlying fixed-RHS FD input. -/
  toInput : FDFixedInput
  /-- `∅ ∉ E(𝒟_a)`, i.e. `(R \ {a}) → a` holds in `db`. -/
  empty_notMem_punctured : ∅ ∉ (toInput.db.puncturedDiffHypergraph toInput.rhs).edgeFinsets
  deriving DecidableEq

/-- Canonical binary encoding of `FeasibleFDFixedInput` via `encFDFixedInput`. -/
def encFeasibleFDFixedInput : FeasibleFDFixedInput ↪ List Bool :=
  (⟨FeasibleFDFixedInput.toInput, fun _ _ h => FeasibleFDFixedInput.ext h⟩ :
    FeasibleFDFixedInput ↪ FDFixedInput).trans encFDFixedInput

/-- `EnumFDfixed` restricted to `FeasibleFDFixedInput`. -/
def EnumFDfixedFeasible : EnumerationProblem FeasibleFDFixedInput (Finset ℕ) :=
  fun x => EnumFDfixed x.toInput

/-! ### Unconditional `EnumFDfixed ≡_pars TransHyp` (Lemma 9 & Theorem 3(ii) `↔` (iii)) -/

/-- `EnumFDfixed x` equals `TransHyp (x.db.puncturedDiffHypergraph x.rhs)` for every `x`. -/
theorem enumFDfixed_eq_transHyp_punctured (x : FDFixedInput) :
    EnumFDfixed x = TransHyp (x.db.puncturedDiffHypergraph x.rhs) := by
  ext X
  rw [mem_EnumFDfixed_iff, mem_TransHyp_iff,
    RelDatabase.isMinimalFD_and_notMem_iff_punctured x.rhs_mem_schema]

/-- **Lemma 9 (second part): `EnumFDfixed ≤_pars TransHyp`** unconditionally on all inputs. -/
theorem enumFDfixed_parsimonious_transHyp :
    EnumParsimoniousReducible encFDFixedInput encFinsetNat encFinHypergraph encFinsetNat
      EnumFDfixed TransHyp := by
  have hf : ComputableInPolyTime (fun x : FDFixedInput => x.db.puncturedDiffHypergraph x.rhs)
      encFDFixedInput encFinHypergraph := by
    open scoped FDFixedInput in
    exact RelDatabase.computableInPolyTime_puncturedDiffHypergraph (by fun_prop)
      FDFixedInput.computableInPolyTime_rhs
  refine ⟨fun x => x.db.puncturedDiffHypergraph x.rhs, Prod.snd, hf,
    ComputableInPolyTime.snd _ _, fun x => ?_⟩
  rw [← enumFDfixed_eq_transHyp_punctured x]
  exact Set.bijOn_id _

/-- Single-hypergraph instance of Lemma 9's database construction mapping *any* hypergraph `H`
(even with `∅ ∈ H.edgeFinsets`) to an `FDFixedInput` whose minimal non-trivial FDs equal
`TransHyp H`. -/
def transHypToFDFixedInput (H : FinHypergraph) : FDFixedInput :=
  let V := H.distinctVertices
  let x1 := V.sum + 1
  let attrs := selectDistinct (H.headVertex :: (H.tailVertices ++ [x1]))
    (List.replicate (H.tailVertices.length + 2) true)
  let r0 := attrs.map fun _ => 0
  let edgeRows := H.edgeList.zipIdx.map fun p =>
    attrs.map fun a => if decide (a ∈ p.1) then p.2 + 1 else if decide (a = x1) then 1 else 0
  ⟨{ headAttr := H.headVertex
     tailAttrs := H.tailVertices ++ [x1]
     rawRows := r0 :: edgeRows }, x1⟩

/-- `(transHypToFDFixedInput H)` has punctured difference hyperedges equal to `H.edgeFinsets`. -/
theorem punctured_transHypToFDFixedInput_edgeFinsets (H : FinHypergraph) :
    ((transHypToFDFixedInput H).db.puncturedDiffHypergraph
      (transHypToFDFixedInput H).rhs).edgeFinsets = H.edgeFinsets := by
  set inp := transHypToFDFixedInput H
  set db := inp.db
  set V := H.distinctVertices
  set x1 := V.sum + 1
  have hx1_notV : x1 ∉ V := fun h => by have := le_list_sum h; omega
  have hsch : db.schema = insert x1 H.vertexSet := by
    ext c
    simp only [db, inp, transHypToFDFixedInput, RelDatabase.mem_schema,
      RelDatabase.mem_distinctAttrs, FinHypergraph.mem_vertexSet,
        FinHypergraph.mem_distinctVertices,
      List.mem_append, List.mem_singleton, Finset.mem_insert]
    tauto
  have hx1_in : x1 ∈ db.schema := hsch ▸ Finset.mem_insert_self x1 H.vertexSet
  have hrhs : inp.rhs = x1 := FDFixedInput.rhs_eq_of_mem hx1_in
  rw [hrhs]
  let r0 : List ℕ := db.distinctAttrs.map fun _ => 0
  let rowOf : ℕ → List ℕ := fun j =>
    db.distinctAttrs.map fun a =>
      if decide (a ∈ H.edgeList.getD j []) then j + 1
      else if decide (a = x1) then 1 else 0
  have hattrs_eq : selectDistinct (H.headVertex :: (H.tailVertices ++ [x1]))
      (List.replicate (H.tailVertices.length + 2) true) = db.distinctAttrs := by
    dsimp only [db, inp, transHypToFDFixedInput, V, x1]
    rw [RelDatabase.distinctAttrs_mk]
    simp
  have hr0_len : r0.length = db.distinctAttrs.length := by simp [r0]
  have hrow_len : ∀ j, (rowOf j).length = db.distinctAttrs.length := fun j => by simp [rowOf]
  have hr0_mem : r0 ∈ db.rowSet := by
    rw [RelDatabase.mem_rowSet, RelDatabase.mem_rows_iff]
    refine ⟨r0, ?_, normalizeRow_eq_self hr0_len⟩
    dsimp only [db, inp, transHypToFDFixedInput, V, x1]
    rw [hattrs_eq]
    exact List.mem_cons_self
  have hrow_mem : ∀ j < H.edgeList.length, rowOf j ∈ db.rowSet := by
    intro j hj
    rw [RelDatabase.mem_rowSet, RelDatabase.mem_rows_iff]
    refine ⟨rowOf j, ?_, normalizeRow_eq_self (hrow_len j)⟩
    dsimp only [db, inp, transHypToFDFixedInput, V, x1]
    rw [hattrs_eq]
    refine List.mem_cons_of_mem _ (List.mem_map.2 ⟨(H.edgeList[j], j),
      mem_zipIdx_iff.2 ⟨hj, rfl⟩, ?_⟩)
    dsimp only [rowOf, V, x1]
    rw [List.getD_eq_getElem _ _ hj]
  have hmem_rows : ∀ r ∈ db.rowSet, r = r0 ∨ ∃ j < H.edgeList.length, r = rowOf j := by
    intro r hr
    rw [RelDatabase.mem_rowSet, RelDatabase.mem_rows_iff] at hr
    obtain ⟨raw, hraw, rfl⟩ := hr
    dsimp only [db, inp, transHypToFDFixedInput] at hraw
    change raw ∈ (selectDistinct (H.headVertex :: (H.tailVertices ++ [x1]))
      (List.replicate (H.tailVertices.length + 2) true)).map (fun _ => 0) ::
      H.edgeList.zipIdx.map (fun p =>
        (selectDistinct (H.headVertex :: (H.tailVertices ++ [x1]))
          (List.replicate (H.tailVertices.length + 2) true)).map fun a =>
            if decide (a ∈ p.1) then p.2 + 1 else if decide (a = x1) then 1 else 0) at hraw
    rw [hattrs_eq] at hraw
    rcases List.mem_cons.1 hraw with rfl | hmap
    · exact Or.inl (normalizeRow_eq_self hr0_len)
    · obtain ⟨⟨e, j⟩, hej, rfl⟩ := List.mem_map.1 hmap
      obtain ⟨hj, rfl⟩ := mem_zipIdx_iff.1 hej
      refine Or.inr ⟨j, hj, ?_⟩
      have heq_row : (db.distinctAttrs.map fun a =>
          if decide (a ∈ H.edgeList[j]) then j + 1
          else if decide (a = x1) then 1 else 0) = rowOf j := by
        dsimp only [rowOf]; rw [List.getD_eq_getElem _ _ hj]
      rw [heq_row, normalizeRow_eq_self (hrow_len j)]
  have hE_sub : ∀ (j : ℕ) (hj : j < H.edgeList.length), ∀ a ∈ H.edgeList[j], a ∈ V ∧ a ≠ x1 := by
    intro j hj a ha
    have hmem : H.edgeList[j] ∈ H.rawEdges.map (fun e => e.filter (· ∈ H.distinctVertices)) :=
      List.getElem_mem hj
    obtain ⟨raw, -, hraw⟩ := List.mem_map.1 hmem
    rw [← hraw] at ha
    have haV : a ∈ V := of_decide_eq_true (List.mem_filter.1 ha).2
    exact ⟨haV, fun h => hx1_notV (h ▸ haV)⟩
  have hx1_r0 : db.eval r0 x1 = 0 := by
    dsimp only [r0]; exact db.eval_map_distinctAttrs _ hx1_in
  have hx1_row : ∀ j < H.edgeList.length, db.eval (rowOf j) x1 = 1 := by
    intro j hj
    dsimp only [rowOf]
    rw [db.eval_map_distinctAttrs _ hx1_in, List.getD_eq_getElem _ _ hj]
    have hx1_not_e : x1 ∉ H.edgeList[j] := fun h => (hE_sub j hj x1 h).2 rfl
    simp [hx1_not_e]
  have hpunct_pair : ∀ (j : ℕ) (hj : j < H.edgeList.length),
      (db.diffSet r0 (rowOf j)).erase x1 = (H.edgeList[j]).toFinset ∧
      (db.diffSet (rowOf j) r0).erase x1 = (H.edgeList[j]).toFinset := by
    intro j hj
    have h1 : (db.diffSet r0 (rowOf j)).erase x1 = (H.edgeList[j]).toFinset := by
      ext a
      rw [Finset.mem_erase, RelDatabase.mem_diffSet, List.mem_toFinset]
      constructor
      · rintro ⟨hax1, haS, hne⟩
        dsimp only [r0, rowOf] at hne
        rw [db.eval_map_distinctAttrs _ haS, db.eval_map_distinctAttrs _ haS,
          List.getD_eq_getElem _ _ hj] at hne
        by_contra hnot
        simp [hnot, hax1] at hne
      · intro ha
        obtain ⟨haV, hax1⟩ := hE_sub j hj a ha
        have haS : a ∈ db.schema := hsch ▸ Finset.mem_insert_of_mem
          (FinHypergraph.mem_vertexSet.2 haV)
        refine ⟨hax1, haS, ?_⟩
        dsimp only [r0, rowOf]
        rw [db.eval_map_distinctAttrs _ haS, db.eval_map_distinctAttrs _ haS,
          List.getD_eq_getElem _ _ hj]
        simp [ha]
    have hsymm : db.diffSet (rowOf j) r0 = db.diffSet r0 (rowOf j) := by
      ext a; simp [RelDatabase.mem_diffSet, ne_comm]
    exact ⟨h1, hsymm ▸ h1⟩
  ext E
  rw [RelDatabase.mem_puncturedDiffHypergraph_edgeFinsets_iff, FinHypergraph.mem_edgeFinsets_iff]
  constructor
  · rintro ⟨r, hr, s, hs, hne, rfl⟩
    rcases hmem_rows r hr with rfl | ⟨i, hi, rfl⟩ <;>
      rcases hmem_rows s hs with rfl | ⟨j, hj, rfl⟩
    · exact absurd rfl hne
    · exact ⟨H.edgeList[j], List.getElem_mem hj, (hpunct_pair j hj).1.symm⟩
    · exact ⟨H.edgeList[i], List.getElem_mem hi, (hpunct_pair i hi).2.symm⟩
    · rw [hx1_row i hi, hx1_row j hj] at hne
      exact absurd rfl hne
  · rintro ⟨e, he, rfl⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
    refine ⟨r0, hr0_mem, rowOf j, hrow_mem j hj, ?_, (hpunct_pair j hj).1⟩
    rw [hx1_r0, hx1_row j hj]; decide

/-- `EnumFDfixed (transHypToFDFixedInput H) = TransHyp H` unconditionally for *every* hypergraph
`H : FinHypergraph` (including `∅ ∈ H.edgeFinsets`). -/
theorem enumFDfixed_transHypToFDFixedInput (H : FinHypergraph) :
    EnumFDfixed (transHypToFDFixedInput H) = TransHyp H := by
  rw [enumFDfixed_eq_transHyp_punctured]
  ext T
  rw [mem_TransHyp_iff, mem_TransHyp_iff, isMinimalHittingSet_iff_isMinimalTransversal,
    isMinimalHittingSet_iff_isMinimalTransversal, punctured_transHypToFDFixedInput_edgeFinsets]

@[fun_prop]
theorem computableInPolyTime_transHypToFDFixedInput :
    ComputableInPolyTime transHypToFDFixedInput encFinHypergraph encFDFixedInput := by
  open scoped FinHypergraph RelDatabase FDFixedInput in
  have hV := FinHypergraph.computableInPolyTime_distinctVertices
  have hE := FinHypergraph.computableInPolyTime_edgeList
  have hx1 : ComputableInPolyTime (fun H : FinHypergraph => H.distinctVertices.sum + 1)
      encFinHypergraph encNat := by fun_prop
  have hattrs : ComputableInPolyTime
      (fun H : FinHypergraph =>
        selectDistinct (H.headVertex :: (H.tailVertices ++ [H.distinctVertices.sum + 1]))
          (List.replicate (H.tailVertices.length + 2) true))
      encFinHypergraph (encList encNat) := by fun_prop
  have hzip : ComputableInPolyTime (fun H : FinHypergraph => H.edgeList.zipIdx)
      encFinHypergraph (encList (encPair (encList encNat) encUnary)) := by fun_prop
  have hedgeRows : ComputableInPolyTime
      (fun H : FinHypergraph => H.edgeList.zipIdx.map fun p =>
        (selectDistinct (H.headVertex :: (H.tailVertices ++ [H.distinctVertices.sum + 1]))
          (List.replicate (H.tailVertices.length + 2) true)).map fun a =>
            if decide (a ∈ p.1) then p.2 + 1
            else if decide (a = H.distinctVertices.sum + 1) then 1 else 0)
      encFinHypergraph (encList (encList encNat)) := by
    refine hzip.mapWithInput ?_
    refine (hattrs.comp (ComputableInPolyTime.fst _ _)).mapWithInput ?_
    let encZ :=
      encPair (encPair encFinHypergraph (encPair (encList encNat) encUnary)) encNat
    have hz_H : ComputableInPolyTime
        (fun z : (FinHypergraph × (List ℕ × ℕ)) × ℕ => z.1.1) encZ encFinHypergraph :=
      (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
    have hz_e : ComputableInPolyTime
        (fun z : (FinHypergraph × (List ℕ × ℕ)) × ℕ => z.1.2.1) encZ (encList encNat) :=
      (ComputableInPolyTime.fst _ _).comp
        ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
    have hz_j : ComputableInPolyTime
        (fun z : (FinHypergraph × (List ℕ × ℕ)) × ℕ => z.1.2.2) encZ encUnary :=
      (ComputableInPolyTime.snd _ _).comp
        ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
    have hz_a : ComputableInPolyTime
        (fun z : (FinHypergraph × (List ℕ × ℕ)) × ℕ => z.2) encZ encNat :=
      ComputableInPolyTime.snd _ _
    have hx1_z := hx1.comp hz_H
    exact ComputableInPolyTime.ite' (encC := encBool) (by polytime)
      (ComputableInPolyTime.unary_to_binary.comp (by fun_prop))
      (ComputableInPolyTime.ite' (ComputableInPolyTime.decide_eq' hz_a hx1_z)
        (.const 1) (.const 0))
  have hr0 : ComputableInPolyTime
      (fun H : FinHypergraph =>
        (selectDistinct (H.headVertex :: (H.tailVertices ++ [H.distinctVertices.sum + 1]))
          (List.replicate (H.tailVertices.length + 2) true)).map fun _ => 0)
      encFinHypergraph (encList encNat) :=
    hattrs.mapWithInput (.const 0)
  unfold transHypToFDFixedInput
  exact encFDFixedInput_mk_polyTime
    (encRelDatabase_mk_polyTime (by fun_prop)
      ((by fun_prop : ComputableInPolyTime FinHypergraph.tailVertices _ _).listAppend'
        (.cons' hx1 (.const [])))
      (.cons' hr0 hedgeRows))
    hx1

/-- **Unconditional parsimonious reduction `TransHyp ≤_pars EnumFDfixed`.** -/
theorem transHyp_parsimonious_enumFDfixed :
    EnumParsimoniousReducible encFinHypergraph encFinsetNat encFDFixedInput encFinsetNat
      TransHyp EnumFDfixed := by
  refine ⟨transHypToFDFixedInput, Prod.snd, computableInPolyTime_transHypToFDFixedInput,
    ComputableInPolyTime.snd _ _, fun H => ?_⟩
  rw [enumFDfixed_transHypToFDFixedInput H]
  exact Set.bijOn_id _

/-- **Unconditional parsimonious equivalence `EnumFDfixed ≡_pars TransHyp` (Theorem 3(ii) `↔`
(iii)).** -/
theorem enumFDfixed_equiv_transHyp :
    EnumParsimoniousEquiv encFDFixedInput encFinsetNat encFinHypergraph encFinsetNat
      EnumFDfixed TransHyp :=
  ⟨enumFDfixed_parsimonious_transHyp, transHyp_parsimonious_enumFDfixed⟩

/-- Full 3-way parsimonious equivalence `EnumFDfixedFeasible ≡_pars TransHypNonempty` and
`EnumUnique ≡_pars EnumFDfixedFeasible` on feasible instances. -/
theorem enumFDfixedFeasible_equiv_transHypNonempty :
    EnumParsimoniousEquiv encFeasibleFDFixedInput encFinsetNat
      encNonemptyEdgeHypergraph encFinsetNat EnumFDfixedFeasible TransHypNonempty := by
  constructor
  · have hto : ComputableInPolyTime FeasibleFDFixedInput.toInput
        encFeasibleFDFixedInput encFDFixedInput :=
      ComputableInPolyTime.id'.of_enc_eq fun _ => rfl
    have hf_base : ComputableInPolyTime
        (fun x : FeasibleFDFixedInput => x.toInput.db.puncturedDiffHypergraph x.toInput.rhs)
        encFeasibleFDFixedInput encFinHypergraph := by
      open scoped FDFixedInput in
      exact RelDatabase.computableInPolyTime_puncturedDiffHypergraph (by fun_prop)
        (FDFixedInput.computableInPolyTime_rhs.comp hto)
    refine ⟨fun x => ⟨x.toInput.db.puncturedDiffHypergraph x.toInput.rhs,
      x.empty_notMem_punctured⟩, Prod.snd, hf_base.of_enc_eq (fun _ => rfl),
      ComputableInPolyTime.snd _ _, fun x => ?_⟩
    change Set.BijOn id
      (TransHyp (x.toInput.db.puncturedDiffHypergraph x.toInput.rhs) : Set (Finset ℕ))
      (EnumFDfixed x.toInput : Set (Finset ℕ))
    rw [← enumFDfixed_eq_transHyp_punctured x.toInput]
    exact Set.bijOn_id _
  · have hto : ComputableInPolyTime NonemptyEdgeHypergraph.toHypergraph
        encNonemptyEdgeHypergraph encFinHypergraph :=
      ComputableInPolyTime.id'.of_enc_eq fun _ => rfl
    refine ⟨fun H => ⟨transHypToFDFixedInput H.toHypergraph, by
      rw [punctured_transHypToFDFixedInput_edgeFinsets]; exact H.empty_notMem⟩,
      Prod.snd, (computableInPolyTime_transHypToFDFixedInput.comp hto).of_enc_eq (fun _ => rfl),
      ComputableInPolyTime.snd _ _, fun H => ?_⟩
    change Set.BijOn id (EnumFDfixed (transHypToFDFixedInput H.toHypergraph) : Set (Finset ℕ))
      (TransHyp H.toHypergraph : Set (Finset ℕ))
    rw [enumFDfixed_transHypToFDFixedInput H.toHypergraph]
    exact Set.bijOn_id _

/-- Full parsimonious equivalence `EnumUnique ≡_pars EnumFDfixedFeasible` (Theorem 3(i) `↔`
(ii)). -/
theorem enumUnique_equiv_enumFDfixedFeasible :
    EnumParsimoniousEquiv encRelDatabase encFinsetNat
      encFeasibleFDFixedInput encFinsetNat EnumUnique EnumFDfixedFeasible :=
  enumUnique_equiv_transHypNonempty.trans enumFDfixedFeasible_equiv_transHypNonempty.symm

/-! ### Lemma 9: `EnumFD ≡_pars TransHypUnion` -/

/-- **Lemma 9 (forward direction): `EnumFD ≤_pars TransHypUnion`** via the tuple of punctured
difference hypergraphs `(𝒟_{a_1}, …, 𝒟_{a_{|R|}})`. -/
theorem enumFD_parsimonious_transHypUnion :
    EnumParsimoniousReducible encRelDatabase (encPair encFinsetNat encNat)
      (encList encFinHypergraph) (encPair encNat encFinsetNat) EnumFD TransHypUnion := by
  let f : RelDatabase → List FinHypergraph := fun db =>
    db.distinctAttrs.map db.puncturedDiffHypergraph
  let g : RelDatabase × (ℕ × Finset ℕ) → Finset ℕ × ℕ := fun p =>
    (p.2.2, p.1.distinctAttrs.getD p.2.1 0)
  have hf : ComputableInPolyTime f encRelDatabase (encList encFinHypergraph) := by
    refine RelDatabase.computableInPolyTime_distinctAttrs.mapWithInput ?_
    exact RelDatabase.computableInPolyTime_puncturedDiffHypergraph (by fun_prop) (by fun_prop)
  have hg : ComputableInPolyTime g
      (encPair encRelDatabase (encPair encNat encFinsetNat)) (encPair encFinsetNat encNat) := by
    have hX : ComputableInPolyTime (fun p : RelDatabase × (ℕ × Finset ℕ) => p.2.2)
        (encPair encRelDatabase (encPair encNat encFinsetNat)) encFinsetNat :=
      (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)
    have ha : ComputableInPolyTime
        (fun p : RelDatabase × (ℕ × Finset ℕ) => p.1.distinctAttrs.getD p.2.1 0)
        (encPair encRelDatabase (encPair encNat encFinsetNat)) encNat :=
      ComputableInPolyTime.listGetD_binary (encA := encNat) (encL := encList encNat) 0
        (RelDatabase.computableInPolyTime_distinctAttrs.comp (ComputableInPolyTime.fst _ _))
        ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _))
    exact hX.prod ha
  refine ⟨f, g, hf, hg, fun db => ⟨?_, ?_, ?_⟩⟩
  · rintro ⟨i, X⟩ hmem
    rw [Finset.mem_coe, mem_TransHypUnion_iff] at hmem
    obtain ⟨hi, hX⟩ := hmem
    simp only [f, List.length_map, List.getElem_map] at hi hX
    rw [Finset.mem_coe, mem_EnumFD_iff]
    dsimp only [g]
    rw [List.getD_eq_getElem _ _ hi]
    have ha : db.distinctAttrs[i] ∈ db.schema := RelDatabase.mem_schema.2 (List.getElem_mem hi)
    exact (RelDatabase.isMinimalFD_and_notMem_iff_punctured ha X).2
      ((mem_TransHyp_iff _ X).1 hX)
  · rintro ⟨i₁, X₁⟩ h₁ ⟨i₂, X₂⟩ h₂ heq
    rw [Finset.mem_coe, mem_TransHypUnion_iff] at h₁ h₂
    obtain ⟨hi₁, _⟩ := h₁
    obtain ⟨hi₂, _⟩ := h₂
    dsimp only at hi₁ hi₂
    simp only [f, List.length_map] at hi₁ hi₂
    dsimp only [g] at heq
    obtain ⟨rfl, ha_eq⟩ := Prod.mk.inj heq
    rw [List.getD_eq_getElem _ _ hi₁, List.getD_eq_getElem _ _ hi₂] at ha_eq
    exact Prod.ext ((List.Nodup.getElem_inj_iff db.nodup_distinctAttrs).1 ha_eq) rfl
  · rintro ⟨X, a⟩ hmem
    rw [Finset.mem_coe, mem_EnumFD_iff] at hmem
    have ha : a ∈ db.distinctAttrs := RelDatabase.mem_schema.1 hmem.1.prop.2.1
    let i := db.distinctAttrs.idxOf a
    have hi : i < db.distinctAttrs.length := List.idxOf_lt_length_iff.2 ha
    refine ⟨(i, X), ?_, ?_⟩
    · rw [Finset.mem_coe, mem_TransHypUnion_iff]
      refine ⟨by simpa [f] using hi, ?_⟩
      dsimp only [i]
      simp only [f, List.getElem_map, List.getElem_idxOf]
      exact (mem_TransHyp_iff _ X).2
        ((RelDatabase.isMinimalFD_and_notMem_iff_punctured hmem.1.prop.2.1 X).1 hmem)
    · dsimp only [g]
      rw [List.getD_eq_getElem _ _ hi, List.getElem_idxOf]

/-- Union of all declared vertices across a list of hypergraphs `Hs`. -/
def unionVertices (Hs : List FinHypergraph) : List ℕ :=
  let raw := Hs.flatMap FinHypergraph.distinctVertices
  selectDistinct raw (List.replicate raw.length true)

/-- Base offset `(unionVertices Hs).sum + 1` for the right-hand side attributes `x_i = base + i` in
Lemma 9. -/
def baseOfUnion (Hs : List FinHypergraph) : ℕ :=
  (unionVertices Hs).sum + 1

/-- Multi-hypergraph database construction of Lemma 9 (`lem:parsimonious_transHyp_union`). -/
def transHypUnionToFDDB (Hs : List FinHypergraph) : RelDatabase :=
  if decide (Hs = []) then
    ⟨0, [1], [[0, 0], [0, 1], [1, 0]]⟩
  else
    let V := unionVertices Hs
    let base := baseOfUnion Hs
    let xAttrs := (List.range Hs.length).map (base + ·)
    let allAttrsRaw := V ++ xAttrs
    let headA := V.headD 0
    let attrs := selectDistinct (headA :: allAttrsRaw)
      (List.replicate (allAttrsRaw.length + 1) true)
    let allEdges : List (ℕ × List ℕ) :=
      Hs.zipIdx.flatMap fun p => p.1.edgeList.map (p.2, ·)
    let freshCross := allEdges.length + 2
    let r0 := attrs.map fun _ => 0
    let edgeRows := allEdges.zipIdx.map fun q =>
      attrs.map fun a =>
        if decide (a ∈ q.1.2) then q.2 + 1
        else if decide (a = base + q.1.1) then 1 else 0
    let maskRows := V.map fun v =>
      attrs.map fun a => if decide (a = v) then freshCross else 0
    { headAttr := headA
      tailAttrs := allAttrsRaw
      rawRows := (r0 :: edgeRows) ++ maskRows }

private theorem computableInPolyTime_dedupNat {γ : Type} {encIn : γ ↪ List Bool}
    {l : γ → List ℕ} (hl : ComputableInPolyTime l encIn (encList encNat)) :
    ComputableInPolyTime
      (fun x => selectDistinct (l x) (List.replicate (l x).length true))
      encIn (encList encNat) :=
  have hrep : ComputableInPolyTime (fun x => List.replicate (l x).length true) encIn encBits :=
    ((ComputableInPolyTime.length_list encNat).comp hl).of_enc_eq fun _ => rfl
  (computableInPolyTime_selectDistinct encNat).comp (hl.prod hrep)

/-- **Lemma 9 (reverse direction): `TransHypUnion ≤_pars EnumFD`**. -/
theorem transHypUnion_parsimonious_enumFD :
    EnumParsimoniousReducible (encList encFinHypergraph) (encPair encNat encFinsetNat)
      encRelDatabase (encPair encFinsetNat encNat) TransHypUnion EnumFD := by
  have hV_poly : ComputableInPolyTime unionVertices (encList encFinHypergraph) (encList encNat) :=
    by
    have hdv := FinHypergraph.computableInPolyTime_distinctVertices
    unfold unionVertices
    exact computableInPolyTime_dedupNat (by polytime)
  have hbase_poly : ComputableInPolyTime baseOfUnion (encList encFinHypergraph) encNat := by
    unfold baseOfUnion
    fun_prop
  have hf : ComputableInPolyTime transHypUnionToFDDB (encList encFinHypergraph) encRelDatabase := by
    open scoped FinHypergraph RelDatabase in
    have hE := FinHypergraph.computableInPolyTime_edgeList
    have hd : ComputableInPolyTime (fun Hs : List FinHypergraph => Hs.length)
        (encList encFinHypergraph) encUnary := by fun_prop
    have hxAttrs : ComputableInPolyTime
        (fun Hs : List FinHypergraph => (List.range Hs.length).map (baseOfUnion Hs + ·))
        (encList encFinHypergraph) (encList encNat) := by
      refine (ComputableInPolyTime.range.comp hd).mapWithInput ?_
      have hi := ComputableInPolyTime.unary_to_binary.comp
        (by fun_prop : ComputableInPolyTime (fun p : List FinHypergraph × ℕ => p.2)
          (encPair (encList encFinHypergraph) encUnary) encUnary)
      polytime
    have hheadA : ComputableInPolyTime (fun Hs : List FinHypergraph => (unionVertices Hs).headD 0)
        (encList encFinHypergraph) encNat :=
      (ComputableInPolyTime.headD (encA := encNat) (encL := encList encNat) 0).comp hV_poly
    have hattrs : ComputableInPolyTime
        (fun Hs : List FinHypergraph =>
          let allAttrsRaw := unionVertices Hs ++ (List.range Hs.length).map (baseOfUnion Hs + ·)
          selectDistinct ((unionVertices Hs).headD 0 :: allAttrsRaw)
            (List.replicate (allAttrsRaw.length + 1) true))
        (encList encFinHypergraph) (encList encNat) :=
      computableInPolyTime_dedupNat (.cons' hheadA (hV_poly.listAppend' hxAttrs))
    have hallEdges : ComputableInPolyTime
        (fun Hs : List FinHypergraph =>
          Hs.zipIdx.flatMap fun p => p.1.edgeList.map (p.2, ·))
        (encList encFinHypergraph) (encList (encPair encUnary (encList encNat))) := by
      polytime
    have hfresh : ComputableInPolyTime
        (fun Hs : List FinHypergraph =>
          (Hs.zipIdx.flatMap fun p => p.1.edgeList.map (p.2, ·)).length + 2)
        (encList encFinHypergraph) encNat :=
      ComputableInPolyTime.unary_to_binary.comp (by fun_prop)
    have hedgeRows : ComputableInPolyTime
        (fun Hs : List FinHypergraph =>
          let allAttrsRaw := unionVertices Hs ++ (List.range Hs.length).map (baseOfUnion Hs + ·)
          let attrs := selectDistinct ((unionVertices Hs).headD 0 :: allAttrsRaw)
            (List.replicate (allAttrsRaw.length + 1) true)
          let allEdges := Hs.zipIdx.flatMap fun p => p.1.edgeList.map (p.2, ·)
          allEdges.zipIdx.map fun q =>
            attrs.map fun a =>
              if decide (a ∈ q.1.2) then q.2 + 1
              else if decide (a = baseOfUnion Hs + q.1.1) then 1 else 0)
        (encList encFinHypergraph) (encList (encList encNat)) := by
      refine ((ComputableInPolyTime.zipIdx _).comp hallEdges).mapWithInput ?_
      refine (hattrs.comp (ComputableInPolyTime.fst _ _)).mapWithInput ?_
      let encZ :=
        encPair (encPair (encList encFinHypergraph)
          (encPair (encPair encUnary (encList encNat)) encUnary)) encNat
      have hz_Hs : ComputableInPolyTime
          (fun z : (List FinHypergraph × ((ℕ × List ℕ) × ℕ)) × ℕ => z.1.1)
          encZ (encList encFinHypergraph) :=
        (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
      have hz_i : ComputableInPolyTime
          (fun z : (List FinHypergraph × ((ℕ × List ℕ) × ℕ)) × ℕ => z.1.2.1.1)
          encZ encUnary :=
        (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp
          ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)))
      have hz_e : ComputableInPolyTime
          (fun z : (List FinHypergraph × ((ℕ × List ℕ) × ℕ)) × ℕ => z.1.2.1.2)
          encZ (encList encNat) :=
        (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp
          ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)))
      have hz_k : ComputableInPolyTime
          (fun z : (List FinHypergraph × ((ℕ × List ℕ) × ℕ)) × ℕ => z.1.2.2)
          encZ encUnary :=
        (ComputableInPolyTime.snd _ _).comp
          ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
      have hz_a : ComputableInPolyTime
          (fun z : (List FinHypergraph × ((ℕ × List ℕ) × ℕ)) × ℕ => z.2)
          encZ encNat :=
        ComputableInPolyTime.snd _ _
      have hbase_z := hbase_poly.comp hz_Hs
      have hi_bin := ComputableInPolyTime.unary_to_binary.comp hz_i
      refine ComputableInPolyTime.ite' (encC := encBool) (by polytime)
        (ComputableInPolyTime.unary_to_binary.comp (by fun_prop)) ?_
      have hsum : ComputableInPolyTime
          (fun z : (List FinHypergraph × ((ℕ × List ℕ) × ℕ)) × ℕ =>
            baseOfUnion z.1.1 + z.1.2.1.1) encZ encNat := by polytime
      exact ComputableInPolyTime.ite' (ComputableInPolyTime.decide_eq' hz_a hsum)
        (.const 1) (.const 0)
    have hr0 : ComputableInPolyTime
        (fun Hs : List FinHypergraph =>
          let allAttrsRaw := unionVertices Hs ++ (List.range Hs.length).map (baseOfUnion Hs + ·)
          (selectDistinct ((unionVertices Hs).headD 0 :: allAttrsRaw)
            (List.replicate (allAttrsRaw.length + 1) true)).map fun _ => 0)
        (encList encFinHypergraph) (encList encNat) := hattrs.mapWithInput (.const 0)
    have hmaskRows : ComputableInPolyTime
        (fun Hs : List FinHypergraph =>
          let allAttrsRaw := unionVertices Hs ++ (List.range Hs.length).map (baseOfUnion Hs + ·)
          let attrs := selectDistinct ((unionVertices Hs).headD 0 :: allAttrsRaw)
            (List.replicate (allAttrsRaw.length + 1) true)
          let freshCross := (Hs.zipIdx.flatMap fun p => p.1.edgeList.map (p.2, ·)).length + 2
          (unionVertices Hs).map fun v =>
            attrs.map fun a => if decide (a = v) then freshCross else 0)
        (encList encFinHypergraph) (encList (encList encNat)) := by
      refine hV_poly.mapWithInput ?_
      refine (hattrs.comp (ComputableInPolyTime.fst (encList encFinHypergraph) encNat)).mapWithInput
        ?_
      let encZ := encPair (encPair (encList encFinHypergraph) encNat) encNat
      have hHs_z : ComputableInPolyTime
          (fun z : (List FinHypergraph × ℕ) × ℕ => z.1.1) encZ (encList encFinHypergraph) :=
        (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
      have hv_z : ComputableInPolyTime
          (fun z : (List FinHypergraph × ℕ) × ℕ => z.1.2) encZ encNat :=
        (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
      have ha_z : ComputableInPolyTime
          (fun z : (List FinHypergraph × ℕ) × ℕ => z.2) encZ encNat :=
        ComputableInPolyTime.snd _ _
      exact ComputableInPolyTime.ite' (ComputableInPolyTime.decide_eq' ha_z hv_z)
        (hfresh.comp hHs_z) (.const 0)
    unfold transHypUnionToFDDB
    exact ComputableInPolyTime.ite' (encC := encBool) (by polytime)
      (.const (⟨0, [1], [[0, 0], [0, 1], [1, 0]]⟩ : RelDatabase))
      (encRelDatabase_mk_polyTime hheadA (hV_poly.listAppend' hxAttrs)
        ((ComputableInPolyTime.cons' hr0 hedgeRows).listAppend' hmaskRows))
  let g : List FinHypergraph × (Finset ℕ × ℕ) → ℕ × Finset ℕ := fun p =>
    (p.2.2 - baseOfUnion p.1, p.2.1)
  have hg : ComputableInPolyTime g
      (encPair (encList encFinHypergraph) (encPair encFinsetNat encNat))
      (encPair encNat encFinsetNat) := by
    polytime [g]
  refine ⟨transHypUnionToFDDB, g, hf, hg, fun Hs => ?_⟩
  rcases hHs : Hs with _ | ⟨H₀, Hrest⟩
  · -- Empty tuple `Hs = []`
    have hemp_R : TransHypUnion [] = ∅ := rfl
    have hemp_L : EnumFD (transHypUnionToFDDB []) = ∅ := by decide
    rw [hemp_R, hemp_L]
    simp [Set.BijOn, Set.MapsTo, Set.InjOn, Set.SurjOn]
  · -- Non-empty tuple `Hs = H₀ :: Hrest` (`d ≥ 1`)
    set Hs' := H₀ :: Hrest
    set db := transHypUnionToFDDB Hs'
    set V := unionVertices Hs'
    set base := baseOfUnion Hs'
    set d := Hs'.length
    set allEdges : List (ℕ × List ℕ) :=
      Hs'.zipIdx.flatMap fun p => p.1.edgeList.map (p.2, ·)
    set freshCross := allEdges.length + 2
    have hne_nil : ¬Hs' = [] := List.cons_ne_nil _ _
    have hV_mem : ∀ v, v ∈ V ↔ ∃ H ∈ Hs', v ∈ H.distinctVertices := by
      intro v
      simp only [V, unionVertices]
      rw [mem_selectDistinct_replicate, List.mem_flatMap]
    have hV_nonempty : V ≠ [] := by
      intro hnil
      have : H₀.headVertex ∈ V := (hV_mem _).2 ⟨H₀, List.mem_cons_self,
        FinHypergraph.mem_distinctVertices.2 (Or.inl rfl)⟩
      rw [hnil] at this; cases this
    have hheadA_V : V.headD 0 ∈ V := by
      rcases hv : V with _ | ⟨v₀, vt⟩
      · exact absurd hv hV_nonempty
      · exact List.mem_cons_self
    have hv_lt_base : ∀ v ∈ V, v < base := fun v hv => by
      have := le_list_sum hv; dsimp only [base, baseOfUnion, V] at this ⊢; omega
    have hsch : db.schema = V.toFinset ∪ (Finset.range d).image (base + ·) := by
      ext c
      simp only [db, transHypUnionToFDDB, hne_nil, decide_false, Bool.false_eq_true, ↓reduceIte,
        RelDatabase.mem_schema, RelDatabase.mem_distinctAttrs, List.mem_append, List.mem_map,
        List.mem_range, Finset.mem_union, List.mem_toFinset, Finset.mem_image, Finset.mem_range]
      constructor
      · rintro (rfl | hcV | ⟨i, hi, rfl⟩)
        · exact Or.inl hheadA_V
        · exact Or.inl hcV
        · exact Or.inr ⟨i, hi, rfl⟩
      · rintro (hcV | ⟨i, hi, rfl⟩)
        · exact Or.inr (Or.inl hcV)
        · exact Or.inr (Or.inr ⟨i, hi, rfl⟩)
    let r0 : List ℕ := db.distinctAttrs.map fun _ => 0
    let edgeRow : ℕ → List ℕ := fun k =>
      db.distinctAttrs.map fun a =>
        if decide (a ∈ (allEdges.getD k (0, [])).2) then k + 1
        else if decide (a = base + (allEdges.getD k (0, [])).1) then 1 else 0
    let maskRow : ℕ → List ℕ := fun v =>
      db.distinctAttrs.map fun a => if decide (a = v) then freshCross else 0
    have hdb_raw : db.rawRows =
        (r0 :: allEdges.zipIdx.map fun q =>
          db.distinctAttrs.map fun a =>
            if decide (a ∈ q.1.2) then q.2 + 1
            else if decide (a = base + q.1.1) then 1 else 0) ++
        V.map maskRow := by
      have hdist_eq : selectDistinct
          ((unionVertices Hs').headD 0 ::
            (unionVertices Hs' ++ (List.range Hs'.length).map (baseOfUnion Hs' + ·)))
          (List.replicate
            ((unionVertices Hs' ++ (List.range Hs'.length).map (baseOfUnion Hs' + ·)).length + 1)
            true) = db.distinctAttrs := by
        simp only [db, transHypUnionToFDDB, hne_nil, decide_false, Bool.false_eq_true, ↓reduceIte,
          RelDatabase.distinctAttrs_mk]
      conv_lhs => dsimp only [db, transHypUnionToFDDB]
      simp only [hne_nil, decide_false, Bool.false_eq_true, ↓reduceIte, hdist_eq]
      rfl
    have hr0_len : r0.length = db.distinctAttrs.length := by simp [r0]
    have hedge_len : ∀ k, (edgeRow k).length = db.distinctAttrs.length := fun k => by
      simp [edgeRow]
    have hmask_len : ∀ v, (maskRow v).length = db.distinctAttrs.length := fun v => by
      simp [maskRow]
    have hr0_mem : r0 ∈ db.rowSet := by
      rw [RelDatabase.mem_rowSet, RelDatabase.mem_rows_iff, hdb_raw]
      exact ⟨r0, List.mem_append_left _ List.mem_cons_self, normalizeRow_eq_self hr0_len⟩
    have hedgeRow_mem : ∀ k < allEdges.length, edgeRow k ∈ db.rowSet := by
      intro k hk
      rw [RelDatabase.mem_rowSet, RelDatabase.mem_rows_iff, hdb_raw]
      refine ⟨edgeRow k, List.mem_append_left _ (List.mem_cons_of_mem _
        (List.mem_map.2 ⟨(allEdges[k], k), mem_zipIdx_iff.2 ⟨hk, rfl⟩, ?_⟩)),
        normalizeRow_eq_self (hedge_len k)⟩
      dsimp only [edgeRow]
      rw [List.getD_eq_getElem _ _ hk]
    have hmaskRow_mem : ∀ v ∈ V, maskRow v ∈ db.rowSet := by
      intro v hv
      rw [RelDatabase.mem_rowSet, RelDatabase.mem_rows_iff, hdb_raw]
      exact ⟨maskRow v, List.mem_append_right _ (List.mem_map_of_mem hv),
        normalizeRow_eq_self (hmask_len v)⟩
    have hmem_rows : ∀ r ∈ db.rowSet,
        r = r0 ∨ (∃ k < allEdges.length, r = edgeRow k) ∨ (∃ v ∈ V, r = maskRow v) := by
      intro r hr
      rw [RelDatabase.mem_rowSet, RelDatabase.mem_rows_iff, hdb_raw] at hr
      obtain ⟨raw, hraw, rfl⟩ := hr
      rcases List.mem_append.1 hraw with hleft | hright
      · rcases List.mem_cons.1 hleft with rfl | hmap
        · exact Or.inl (normalizeRow_eq_self hr0_len)
        · obtain ⟨⟨p, k⟩, hpk, rfl⟩ := List.mem_map.1 hmap
          obtain ⟨hk, rfl⟩ := mem_zipIdx_iff.1 hpk
          refine Or.inr (Or.inl ⟨k, hk, ?_⟩)
          have heq_e : (db.distinctAttrs.map fun a =>
              if decide (a ∈ (allEdges[k]).2) then k + 1
              else if decide (a = base + (allEdges[k]).1) then 1 else 0) = edgeRow k := by
            dsimp only [edgeRow]; rw [List.getD_eq_getElem _ _ hk]
          rw [heq_e, normalizeRow_eq_self (hedge_len k)]
      · obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hright
        exact Or.inr (Or.inr ⟨v, hv, normalizeRow_eq_self (hmask_len v)⟩)
    have hallEdges_prop : ∀ (k : ℕ) (hk : k < allEdges.length),
        ∃ hi_lt : (allEdges[k]).1 < d,
          (allEdges[k]).2 ∈ (Hs'[(allEdges[k]).1]'hi_lt).edgeList ∧
          ∀ a ∈ (allEdges[k]).2, a ∈ V ∧ a < base := by
      intro k hk
      have hmem : allEdges[k] ∈ allEdges := List.getElem_mem hk
      simp only [allEdges, List.mem_flatMap, List.mem_map] at hmem
      obtain ⟨⟨H, i⟩, hHi, e, he, heq⟩ := hmem
      obtain ⟨hi_lt, rfl⟩ := mem_zipIdx_iff.1 hHi
      have hfst : (allEdges[k]).1 = i := by rw [← heq]
      have hsnd : (allEdges[k]).2 = e := by rw [← heq]
      refine ⟨hfst ▸ hi_lt, ?_, fun a ha => ?_⟩
      · simpa [hfst, hsnd] using he
      · rw [hsnd] at ha
        have he_fin : e.toFinset ∈ Hs'[i].edgeFinsets :=
          List.mem_toFinset.2 (List.mem_map.2 ⟨e, by simpa using he, rfl⟩)
        have haH : a ∈ Hs'[i].distinctVertices := FinHypergraph.mem_vertexSet.1
          (Hs'[i].subset_vertexSet_of_mem_edgeFinsets he_fin (List.mem_toFinset.2 ha))
        have haV : a ∈ V := (hV_mem a).2 ⟨Hs'[i], List.getElem_mem hi_lt, haH⟩
        exact ⟨haV, hv_lt_base a haV⟩
    -- 1. No `v ∈ V` can be the RHS of a valid non-trivial FD in `db`
    have hno_V_rhs : ∀ v ∈ V, ∀ X, ¬(db.HoldsFD X v ∧ v ∉ X) := by
      intro v hv X ⟨⟨hX, hvS, hfd⟩, hvX⟩
      have heq := hfd r0 hr0_mem (maskRow v) (hmaskRow_mem v hv) fun b hb => by
        have hbv : b ≠ v := fun h => hvX (h ▸ hb)
        dsimp only [r0, maskRow]
        rw [db.eval_map_distinctAttrs _ (hX hb), db.eval_map_distinctAttrs _ (hX hb)]
        simp [hbv]
      dsimp only [r0, maskRow] at heq
      rw [db.eval_map_distinctAttrs _ hvS, db.eval_map_distinctAttrs _ hvS] at heq
      simp only [↓reduceIte, decide_true] at heq
      omega
    -- 2. For each `i < d`, `TransHyp (db.puncturedDiffHypergraph (base + i)) = TransHyp Hs'[i]`
    have hpunct_eq : ∀ (i : ℕ) (hi : i < d),
        TransHyp (db.puncturedDiffHypergraph (base + i)) = TransHyp Hs'[i] := by
      intro i hi
      have hxi_in : base + i ∈ db.schema := by
        rw [hsch]
        exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_range.2 hi))
      have hr0_xi : db.eval r0 (base + i) = 0 := by
        dsimp only [r0]; exact db.eval_map_distinctAttrs _ hxi_in
      have hmask_xi : ∀ v ∈ V, db.eval (maskRow v) (base + i) = 0 := by
        intro v hv
        dsimp only [maskRow]
        rw [db.eval_map_distinctAttrs _ hxi_in]
        have : base + i ≠ v := by have := hv_lt_base v hv; omega
        simp [this]
      have hedge_xi : ∀ (k : ℕ) (hk : k < allEdges.length),
          db.eval (edgeRow k) (base + i) = if (allEdges[k]).1 = i then 1 else 0 := by
        intro k hk
        dsimp only [edgeRow]
        rw [db.eval_map_distinctAttrs _ hxi_in, List.getD_eq_getElem _ _ hk]
        have hnot_in_e : base + i ∉ (allEdges[k]).2 := fun h => by
          obtain ⟨_, _, hsub⟩ := hallEdges_prop k hk
          have := hsub (base + i) h; omega
        simp only [hnot_in_e, decide_false, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]
        split_ifs <;> omega
      have hsub1 : Hs'[i].edgeFinsets ⊆ (db.puncturedDiffHypergraph (base + i)).edgeFinsets := by
        intro E hE
        obtain ⟨e, he, rfl⟩ := FinHypergraph.mem_edgeFinsets_iff.1 hE
        have hpair_mem : (i, e) ∈ allEdges := by
          simp only [allEdges, List.mem_flatMap, List.mem_map]
          exact ⟨(Hs'[i], i), mem_zipIdx_iff.2 ⟨hi, rfl⟩, e, he, rfl⟩
        obtain ⟨k, hk, hkeq⟩ := List.getElem_of_mem hpair_mem
        rw [RelDatabase.mem_puncturedDiffHypergraph_edgeFinsets_iff]
        refine ⟨r0, hr0_mem, edgeRow k, hedgeRow_mem k hk, ?_, ?_⟩
        · rw [hr0_xi, hedge_xi k hk, hkeq]; simp
        · ext a
          rw [Finset.mem_erase, RelDatabase.mem_diffSet, List.mem_toFinset]
          constructor
          · rintro ⟨haxi, haS, hne⟩
            dsimp only [r0, edgeRow] at hne
            rw [db.eval_map_distinctAttrs _ haS, db.eval_map_distinctAttrs _ haS,
              List.getD_eq_getElem _ _ hk, hkeq] at hne
            by_contra hnot
            simp [hnot, haxi] at hne
          · intro ha
            obtain ⟨_, _, hsub⟩ := hallEdges_prop k hk
            have ha_prop := hsub a (by rw [hkeq]; exact ha)
            have haS : a ∈ db.schema := by
              rw [hsch]
              exact Finset.mem_union_left _ (List.mem_toFinset.2 ha_prop.1)
            refine ⟨by omega, haS, ?_⟩
            dsimp only [r0, edgeRow]
            rw [db.eval_map_distinctAttrs _ haS, db.eval_map_distinctAttrs _ haS,
              List.getD_eq_getElem _ _ hk, hkeq]
            simp [ha]
      have hsub2 : ∀ E' ∈ (db.puncturedDiffHypergraph (base + i)).edgeFinsets,
          ∃ E ∈ Hs'[i].edgeFinsets, E ⊆ E' := by
        intro E' hE'
        obtain ⟨r, hr, s, hs, hne, rfl⟩ :=
          (RelDatabase.mem_puncturedDiffHypergraph_edgeFinsets_iff db (base + i) E').1 hE'
        have hex_one : (∃ (k : ℕ) (hk : k < allEdges.length), (allEdges[k]).1 = i ∧
            r = edgeRow k ∧ db.eval s (base + i) = 0) ∨
          (∃ (k : ℕ) (hk : k < allEdges.length), (allEdges[k]).1 = i ∧
            s = edgeRow k ∧ db.eval r (base + i) = 0) := by
          rcases hmem_rows r hr with rfl | ⟨k₁, hk₁, rfl⟩ | ⟨v₁, hv₁, rfl⟩ <;>
            rcases hmem_rows s hs with rfl | ⟨k₂, hk₂, rfl⟩ | ⟨v₂, hv₂, rfl⟩
          · exact absurd rfl hne
          · rw [hr0_xi, hedge_xi k₂ hk₂] at hne
            by_cases h2 : (allEdges[k₂]).1 = i
            · exact Or.inr ⟨k₂, hk₂, h2, rfl, hr0_xi⟩
            · simp [h2] at hne
          · rw [hr0_xi, hmask_xi v₂ hv₂] at hne; exact absurd rfl hne
          · rw [hedge_xi k₁ hk₁, hr0_xi] at hne
            by_cases h1 : (allEdges[k₁]).1 = i
            · exact Or.inl ⟨k₁, hk₁, h1, rfl, hr0_xi⟩
            · simp [h1] at hne
          · rw [hedge_xi k₁ hk₁, hedge_xi k₂ hk₂] at hne
            by_cases h1 : (allEdges[k₁]).1 = i <;> by_cases h2 : (allEdges[k₂]).1 = i
            · simp [h1, h2] at hne
            · exact Or.inl ⟨k₁, hk₁, h1, rfl, by rw [hedge_xi k₂ hk₂]; simp [h2]⟩
            · exact Or.inr ⟨k₂, hk₂, h2, rfl, by rw [hedge_xi k₁ hk₁]; simp [h1]⟩
            · simp [h1, h2] at hne
          · rw [hedge_xi k₁ hk₁, hmask_xi v₂ hv₂] at hne
            by_cases h1 : (allEdges[k₁]).1 = i
            · exact Or.inl ⟨k₁, hk₁, h1, rfl, hmask_xi v₂ hv₂⟩
            · simp [h1] at hne
          · rw [hmask_xi v₁ hv₁, hr0_xi] at hne; exact absurd rfl hne
          · rw [hmask_xi v₁ hv₁, hedge_xi k₂ hk₂] at hne
            by_cases h2 : (allEdges[k₂]).1 = i
            · exact Or.inr ⟨k₂, hk₂, h2, rfl, hmask_xi v₁ hv₁⟩
            · simp [h2] at hne
          · rw [hmask_xi v₁ hv₁, hmask_xi v₂ hv₂] at hne; exact absurd rfl hne
        have hcore : ∀ (k : ℕ) (hk : k < allEdges.length), (allEdges[k]).1 = i →
            ∀ (u : List ℕ), u ∈ db.rowSet → db.eval u (base + i) = 0 →
            ((allEdges[k]).2).toFinset ⊆ (db.diffSet (edgeRow k) u).erase (base + i) := by
          intro k hk hki u hu hu0 a ha
          have ha_mem := List.mem_toFinset.1 ha
          obtain ⟨_, _, hsub⟩ := hallEdges_prop k hk
          have ha_prop := hsub a ha_mem
          have haS : a ∈ db.schema := by
            rw [hsch]
            exact Finset.mem_union_left _ (List.mem_toFinset.2 ha_prop.1)
          rw [Finset.mem_erase, RelDatabase.mem_diffSet]
          refine ⟨by omega, haS, ?_⟩
          have hval_k : db.eval (edgeRow k) a = k + 1 := by
            dsimp only [edgeRow]
            rw [db.eval_map_distinctAttrs _ haS, List.getD_eq_getElem _ _ hk]
            simp [ha_mem]
          rw [hval_k]
          rcases hmem_rows u hu with rfl | ⟨k', hk', rfl⟩ | ⟨v, hv, rfl⟩
          · dsimp only [r0]; rw [db.eval_map_distinctAttrs _ haS]; omega
          · have hkk' : k' ≠ k := fun h => by
              subst h; simp only [hedge_xi k' hk', hki, ↓reduceIte] at hu0
              exact absurd hu0 (by decide)
            have hnot_base : a ≠ base + (allEdges[k']).1 := by
              have : a < base := ha_prop.2; omega
            dsimp only [edgeRow]
            rw [db.eval_map_distinctAttrs _ haS, List.getD_eq_getElem _ _ hk']
            simp only [hnot_base, decide_false, Bool.false_eq_true, ↓reduceIte]
            split_ifs <;> omega
          · dsimp only [maskRow, freshCross]
            rw [db.eval_map_distinctAttrs _ haS]
            split_ifs <;> omega
        rcases hex_one with ⟨k, hk, hki, rfl, hs0⟩ | ⟨k, hk, hki, rfl, hr0'⟩
        · refine ⟨((allEdges[k]).2).toFinset, ?_, hcore k hk hki s hs hs0⟩
          rw [FinHypergraph.mem_edgeFinsets_iff]
          obtain ⟨_, he_mem, _⟩ := hallEdges_prop k hk
          exact ⟨(allEdges[k]).2, by simpa [hki] using he_mem, rfl⟩
        · have hsymm : db.diffSet r (edgeRow k) = db.diffSet (edgeRow k) r := by
            ext a; simp [RelDatabase.mem_diffSet, ne_comm]
          refine ⟨((allEdges[k]).2).toFinset, ?_, by rw [hsymm]; exact hcore k hk hki r hr hr0'⟩
          rw [FinHypergraph.mem_edgeFinsets_iff]
          obtain ⟨_, he_mem, _⟩ := hallEdges_prop k hk
          exact ⟨(allEdges[k]).2, by simpa [hki] using he_mem, rfl⟩
      have htr_iff : ∀ T : Finset ℕ,
          (db.puncturedDiffHypergraph (base + i)).edgeFinsets.IsTransversal T ↔
            Hs'[i].edgeFinsets.IsTransversal T := by
        intro T
        simp only [Finset.isTransversal_iff]
        refine ⟨fun h E hE => h E (hsub1 hE), fun h E' hE' => ?_⟩
        obtain ⟨E, hE, hEE'⟩ := hsub2 E' hE'
        exact (h E hE).mono (Finset.inter_subset_inter_left hEE')
      ext T
      rw [mem_TransHyp_iff, mem_TransHyp_iff, isMinimalHittingSet_iff_isMinimalTransversal,
        isMinimalHittingSet_iff_isMinimalTransversal, Finset.isMinimalTransversal_iff,
        Finset.isMinimalTransversal_iff]
      simp only [htr_iff]
    -- 3. Complete `Set.BijOn` from `EnumFD db` to `TransHypUnion Hs'`
    have hEnumFD_char : ∀ X a, (X, a) ∈ EnumFD db ↔
        ∃ (i : ℕ) (hi : i < d), a = base + i ∧ X ∈ TransHyp Hs'[i] := by
      intro X a
      rw [mem_EnumFD_iff]
      constructor
      · rintro ⟨hmin, haX⟩
        have haS := hmin.prop.2.1
        rw [hsch, Finset.mem_union, List.mem_toFinset, Finset.mem_image] at haS
        rcases haS with haV | ⟨i, hi_r, hbi⟩
        · exact absurd ⟨hmin.prop, haX⟩ (hno_V_rhs a haV X)
        · have hi : i < d := Finset.mem_range.1 hi_r
          subst hbi
          refine ⟨i, hi, rfl, ?_⟩
          rw [← hpunct_eq i hi, mem_TransHyp_iff]
          exact (RelDatabase.isMinimalFD_and_notMem_iff_punctured hmin.prop.2.1 X).1 ⟨hmin, haX⟩
      · rintro ⟨i, hi, rfl, hX⟩
        have hxi_S : base + i ∈ db.schema := by
          rw [hsch]
          exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_range.2 hi))
        rw [← hpunct_eq i hi, mem_TransHyp_iff] at hX
        exact (RelDatabase.isMinimalFD_and_notMem_iff_punctured hxi_S X).2 hX
    clear hsch hdb_raw hr0_len hedge_len hmask_len hr0_mem hedgeRow_mem hmaskRow_mem hmem_rows
      hallEdges_prop hno_V_rhs hpunct_eq r0 edgeRow maskRow
    change Set.BijOn (fun y => g (Hs', y))
      (EnumFD db : Set (Finset ℕ × ℕ)) (TransHypUnion Hs' : Set (ℕ × Finset ℕ))
    generalize hdb_eq : db = db₀ at hEnumFD_char ⊢
    clear hdb_eq db
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨X, a⟩ hmem
      rw [Finset.mem_coe] at hmem
      obtain ⟨i, hi, ha_eq, hX⟩ := (hEnumFD_char X a).1 hmem
      rw [Finset.mem_coe, mem_TransHypUnion_iff]
      dsimp only [g]
      rw [ha_eq, Nat.add_sub_cancel_left]
      exact ⟨hi, hX⟩
    · rintro ⟨X₁, a₁⟩ h₁ ⟨X₂, a₂⟩ h₂ heq
      rw [Finset.mem_coe] at h₁ h₂
      obtain ⟨i₁, -, ha₁, -⟩ := (hEnumFD_char X₁ a₁).1 h₁
      obtain ⟨i₂, -, ha₂, -⟩ := (hEnumFD_char X₂ a₂).1 h₂
      dsimp only [g] at heq
      obtain ⟨hi_eq, rfl⟩ := Prod.mk.inj heq
      rw [ha₁, ha₂, Nat.add_sub_cancel_left, Nat.add_sub_cancel_left] at hi_eq
      rw [ha₁, ha₂, hi_eq]
    · rintro ⟨i, X⟩ hmem
      rw [Finset.mem_coe, mem_TransHypUnion_iff] at hmem
      obtain ⟨hi, hX⟩ := hmem
      refine ⟨(X, base + i), ?_, ?_⟩
      · rw [Finset.mem_coe]
        exact (hEnumFD_char X (base + i)).2 ⟨i, hi, rfl, hX⟩
      · dsimp only [g]
        rw [Nat.add_sub_cancel_left]

/-- **Lemma 9 (`lem:parsimonious_transHyp_union`)**: `EnumFD ≡_pars TransHypUnion`, and
`EnumFDfixed ≤_pars TransHyp`. -/
theorem lem_parsimonious_transHyp_union :
    EnumParsimoniousEquiv encRelDatabase (encPair encFinsetNat encNat)
      (encList encFinHypergraph) (encPair encNat encFinsetNat) EnumFD TransHypUnion ∧
    EnumParsimoniousReducible encFDFixedInput encFinsetNat encFinHypergraph encFinsetNat
      EnumFDfixed TransHyp :=
  ⟨⟨enumFD_parsimonious_transHypUnion, transHypUnion_parsimonious_enumFD⟩,
    enumFDfixed_parsimonious_transHyp⟩

/-! ### `TransHyp ≤_pars TransHypUnion`, `TransHyp ≤_pars EnumFD`, and Theorem 3 -/

/-- `TransHyp` reduces parsimoniously to `TransHypUnion` via singleton tuples `H ↦ [H]`. -/
theorem transHyp_parsimonious_transHypUnion :
    EnumParsimoniousReducible encFinHypergraph encFinsetNat
      (encList encFinHypergraph) (encPair encNat encFinsetNat) TransHyp TransHypUnion := by
  have hf : ComputableInPolyTime (fun H : FinHypergraph => [H])
      encFinHypergraph (encList encFinHypergraph) :=
    ComputableInPolyTime.cons' .id' (.const [])
  have hg : ComputableInPolyTime
      (fun p : FinHypergraph × (ℕ × Finset ℕ) => p.2.2)
      (encPair encFinHypergraph (encPair encNat encFinsetNat)) encFinsetNat :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)
  refine ⟨fun H => [H], fun p => p.2.2, hf, hg, fun H => ⟨?_, ?_, ?_⟩⟩
  · rintro ⟨i, T⟩ hmem
    rw [Finset.mem_coe, mem_TransHypUnion_iff] at hmem
    obtain ⟨hi, hT⟩ := hmem
    have hi0 : i = 0 := by simp at hi; omega
    subst hi0
    simpa using hT
  · rintro ⟨i₁, T₁⟩ h₁ ⟨i₂, T₂⟩ h₂ heq
    rw [Finset.mem_coe, mem_TransHypUnion_iff] at h₁ h₂
    have h10 : i₁ = 0 := by have := h₁.1; simp at this; omega
    have h20 : i₂ = 0 := by have := h₂.1; simp at this; omega
    dsimp only at heq
    subst h10 h20 heq; rfl
  · intro T hT
    refine ⟨(0, T), ?_, rfl⟩
    rw [Finset.mem_coe, mem_TransHypUnion_iff]
    exact ⟨by simp, by simpa using hT⟩

/-- `TransHyp` reduces parsimoniously to `EnumFD` unconditionally. -/
theorem transHyp_parsimonious_enumFD :
    EnumParsimoniousReducible encFinHypergraph encFinsetNat
      encRelDatabase (encPair encFinsetNat encNat) TransHyp EnumFD :=
  transHyp_parsimonious_transHypUnion.trans transHypUnion_parsimonious_enumFD

/-- **Theorem 3 (`thm:equiv_transHyp`)**:
1. `EnumFDfixed ≡_pars TransHyp` unconditionally, and `EnumUnique ≤_pars EnumFDfixed` and
   `EnumUnique ≤_pars TransHyp` unconditionally; on non-empty-edge hypergraphs and feasible
   fixed-RHS FD inputs (where `TransHyp` and `EnumFDfixed` are non-empty, matching
   `(EnumUnique db).Nonempty`), all three problems are mutually parsimoniously equivalent:
   `EnumUnique ≡_pars EnumFDfixedFeasible ≡_pars TransHypNonempty`.
2. `EnumFD ≡_pars TransHypUnion` unconditionally.
3. Both `EnumFD` and `TransHypUnion` are at least as hard as `TransHyp` (`TransHyp ≤_pars EnumFD`
   and `TransHyp ≤_pars TransHypUnion`). -/
theorem thm_equiv_transHyp :
    EnumParsimoniousEquiv encFDFixedInput encFinsetNat encFinHypergraph encFinsetNat
      EnumFDfixed TransHyp ∧
    EnumParsimoniousEquiv encRelDatabase encFinsetNat encNonemptyEdgeHypergraph encFinsetNat
      EnumUnique TransHypNonempty ∧
    EnumParsimoniousEquiv encRelDatabase encFinsetNat encFeasibleFDFixedInput encFinsetNat
      EnumUnique EnumFDfixedFeasible ∧
    EnumParsimoniousEquiv encFeasibleFDFixedInput encFinsetNat
      encNonemptyEdgeHypergraph encFinsetNat EnumFDfixedFeasible TransHypNonempty ∧
    EnumParsimoniousEquiv encRelDatabase (encPair encFinsetNat encNat)
      (encList encFinHypergraph) (encPair encNat encFinsetNat) EnumFD TransHypUnion ∧
    EnumParsimoniousReducible encFinHypergraph encFinsetNat
      (encList encFinHypergraph) (encPair encNat encFinsetNat) TransHyp TransHypUnion ∧
    EnumParsimoniousReducible encFinHypergraph encFinsetNat
      encRelDatabase (encPair encFinsetNat encNat) TransHyp EnumFD :=
  ⟨enumFDfixed_equiv_transHyp,
   enumUnique_equiv_transHypNonempty,
   enumUnique_equiv_enumFDfixedFeasible,
   enumFDfixedFeasible_equiv_transHypNonempty,
   ⟨enumFD_parsimonious_transHypUnion, transHypUnion_parsimonious_enumFD⟩,
   transHyp_parsimonious_transHypUnion,
   transHyp_parsimonious_enumFD⟩

end Papers.arxiv_2103_13331
