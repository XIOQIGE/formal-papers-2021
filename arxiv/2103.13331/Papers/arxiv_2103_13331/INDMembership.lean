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
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD

/-!
# `W[3]`-Membership of Inclusion Dependency Detection (§4.2, Lemmas 10–11)

This module formalizes Section 4.2 (**Lemmas 10 and 11**) of Bläsius, Friedrich, and Schirneck
(`arXiv:2103.13331`):

- **Lemma 10 (`lem_ind_with_or_without_mapping`)**: `INDIdentity ≤_FPT IND` by adjoining a row
  `t^×` of distinct fresh symbols across all attributes.
- **Lemma 11 (`lem_ind_to_wans_without_mapping`)**: `IND ≤_FPT WA3NS` via attribute-pair Boolean
  variables, injectivity clauses `φ_map`, and forbidden-pair conjunctive clauses `M_{ℓ, m}`.
-/

public section

open PaperLib PaperLib.Complexity PaperLib.ParameterizedComplexity
open Cslib.Complexity Turing.MultiTapeTM

namespace Papers.arxiv_2103_13331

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

/-! ### Lemma 10: `INDIdentity ≤_FPT IND` -/

/-- Transform a same-schema database pair `P = (r, s)` into a general database pair `(r', s')` over
the same schema such that general INDs `(X, σ)` of `(r', s')` correspond bijectively to identity
INDs `X` of `(r, s)` (Lemma 10). When `r ≠ ∅` and `s = ∅`, both have zero valid INDs and `(r, s)` is
returned unchanged; otherwise a fresh-symbol row `t^×` is adjoined to both `r` and `s`. -/
def indIdentityToGeneralPair (P : SameSchemaDBPair) : GeneralDBPair :=
  if !decide (P.leftDB.rows = []) && decide (P.rightDB.rows = []) then
    ⟨P.leftDB, P.rightDB⟩
  else
    let base := (P.leftDB.rows.flatten ++ P.rightDB.rows.flatten).sum + 1
    let n := P.distinctAttrs.length
    let tCross := (List.range n).map (base + ·)
    ⟨{ headAttr := P.headAttr
       tailAttrs := P.tailAttrs
       rawRows := P.leftDB.rows ++ [tCross] },
     { headAttr := P.headAttr
       tailAttrs := P.tailAttrs
       rawRows := P.rightDB.rows ++ [tCross] }⟩

/-- `indIdentityToGeneralPair` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_indIdentityToGeneralPair :
    ComputableInPolyTime indIdentityToGeneralPair encSameSchemaDBPair encGeneralDBPair := by
  open scoped SameSchemaDBPair GeneralDBPair RelDatabase in
  have hL := SameSchemaDBPair.computableInPolyTime_leftDB
  have hR := SameSchemaDBPair.computableInPolyTime_rightDB
  have hrowsL := RelDatabase.computableInPolyTime_rows.comp hL
  have hrowsR := RelDatabase.computableInPolyTime_rows.comp hR
  have hV := RelDatabase.computableInPolyTime_distinctAttrs.comp hL
  have hn : ComputableInPolyTime (fun P : SameSchemaDBPair => P.distinctAttrs.length)
      encSameSchemaDBPair encUnary :=
    (by fun_prop : ComputableInPolyTime List.length (encList encNat) encUnary).comp
      SameSchemaDBPair.computableInPolyTime_distinctAttrs
  have hbase : ComputableInPolyTime
      (fun P : SameSchemaDBPair => (P.leftDB.rows.flatten ++ P.rightDB.rows.flatten).sum + 1)
      encSameSchemaDBPair encNat := by
    polytime
  have htCross : ComputableInPolyTime
      (fun P : SameSchemaDBPair =>
        let base := (P.leftDB.rows.flatten ++ P.rightDB.rows.flatten).sum + 1
        (List.range P.distinctAttrs.length).map (base + ·))
      encSameSchemaDBPair (encList encNat) := by
    refine (ComputableInPolyTime.range.comp hn).mapWithInput ?_
    have hi := ComputableInPolyTime.unary_to_binary.comp
      (by fun_prop : ComputableInPolyTime (fun q : SameSchemaDBPair × ℕ => q.2)
        (encPair encSameSchemaDBPair encUnary) encUnary)
    polytime
  unfold indIdentityToGeneralPair
  exact ComputableInPolyTime.ite' (by polytime)
    (encGeneralDBPair_mk_polyTime hL hR)
    (encGeneralDBPair_mk_polyTime
      (encRelDatabase_mk_polyTime (by fun_prop) (by fun_prop)
        (hrowsL.listAppend' (.cons' htCross (.const []))))
      (encRelDatabase_mk_polyTime (by fun_prop) (by fun_prop)
        (hrowsR.listAppend' (.cons' htCross (.const [])))))

/-- Exact characterization of valid IND graphs in `indIdentityToGeneralPair P`: `G` is a valid IND
graph of `indIdentityToGeneralPair P` iff `G = X.image (fun a => (a, a))` for a valid identity IND
`X` of `P`. -/
theorem isINDGraph_indIdentityToGeneralPair_iff (P : SameSchemaDBPair) (G : Finset (ℕ × ℕ)) :
    (indIdentityToGeneralPair P).IsINDGraph G ↔
      ∃ X : Finset ℕ, P.IsINDIdentity X ∧ G = X.image (fun a => (a, a)) := by
  unfold indIdentityToGeneralPair
  by_cases hcase : (!decide (P.leftDB.rows = []) && decide (P.rightDB.rows = [])) = true
  · simp only [hcase, ↓reduceIte]
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
      decide_eq_true_eq] at hcase
    obtain ⟨hr_ne, hs_emp⟩ := hcase
    obtain ⟨r₀, hr₀⟩ := List.exists_mem_of_ne_nil P.leftDB.rows hr_ne
    have hs_empty_set : P.rightDB.rowSet = ∅ := P.rightDB.rowSet_eq_empty_of_rows_nil hs_emp
    refine iff_of_false ?_ ?_
    · rintro ⟨_, hrows⟩
      obtain ⟨s, hs, -⟩ := hrows r₀ (RelDatabase.mem_rowSet.2 hr₀)
      rw [hs_empty_set] at hs
      exact Finset.notMem_empty s hs
    · rintro ⟨X, ⟨_, hrows⟩, _⟩
      obtain ⟨s, hs, -⟩ := hrows r₀ (RelDatabase.mem_rowSet.2 hr₀)
      rw [hs_empty_set] at hs
      exact Finset.notMem_empty s hs
  · simp only [hcase, Bool.false_eq_true, ↓reduceIte]
    simp only [Bool.not_eq_true, Bool.and_eq_false_iff, Bool.not_eq_false',
      decide_eq_true_eq, decide_eq_false_iff_not] at hcase
    set base := (P.leftDB.rows.flatten ++ P.rightDB.rows.flatten).sum + 1
    set attrs := P.distinctAttrs
    set n := attrs.length
    set tCross := (List.range n).map (base + ·)
    set P' : GeneralDBPair :=
      ⟨{ headAttr := P.headAttr, tailAttrs := P.tailAttrs, rawRows := P.leftDB.rows ++ [tCross] },
       { headAttr := P.headAttr, tailAttrs := P.tailAttrs, rawRows := P.rightDB.rows ++ [tCross] }⟩
    have hschL : P'.leftDB.schema = P.schema := rfl
    have hschR : P'.rightDB.schema = P.schema := rfl
    have hdistL : P'.leftDB.distinctAttrs = attrs := rfl
    have hdistR : P'.rightDB.distinctAttrs = attrs := rfl
    have hdistPL : P.leftDB.distinctAttrs = attrs := rfl
    have hdistPR : P.rightDB.distinctAttrs = attrs := rfl
    have hevalL : ∀ r a, P'.leftDB.eval r a = P.leftDB.eval r a := fun _ _ => rfl
    have hevalR : ∀ s a, P'.rightDB.eval s a = P.rightDB.eval s a := fun _ _ => rfl
    have htCross_eval : ∀ a ∈ P.schema, P.leftDB.eval tCross a = base + attrs.idxOf a := by
      intro a ha
      have hain : a ∈ P.leftDB.distinctAttrs := RelDatabase.mem_schema.1 ha
      have hidx : P.leftDB.distinctAttrs.idxOf a < tCross.length := by
        simp only [tCross, List.length_map, List.length_range]
        exact List.idxOf_lt_length_iff.2 hain
      rw [P.leftDB.eval_of_mem_schema tCross ha, List.getD_eq_getElem _ _ hidx]
      simp only [tCross, List.getElem_map, List.getElem_range, hdistPL]
    have hvalL_lt : ∀ r ∈ P.leftDB.rowSet, ∀ a ∈ P.schema, P.leftDB.eval r a < base := by
      intro r hr a ha
      have hrin := RelDatabase.mem_rowSet.1 hr
      have hain : a ∈ P.leftDB.distinctAttrs := RelDatabase.mem_schema.1 ha
      have hidx : P.leftDB.distinctAttrs.idxOf a < P.leftDB.distinctAttrs.length :=
        List.idxOf_lt_length_iff.2 hain
      have hrl := P.leftDB.length_of_mem_rows hrin
      rw [P.leftDB.eval_of_mem_schema r ha, List.getD_eq_getElem _ _ (hrl ▸ hidx)]
      have hmem : r[P.leftDB.distinctAttrs.idxOf a]'(hrl ▸ hidx) ∈
          P.leftDB.rows.flatten ++ P.rightDB.rows.flatten :=
        List.mem_append_left _ (List.mem_flatten.2 ⟨r, hrin, List.getElem_mem _⟩)
      have := le_list_sum hmem; omega
    have hvalR_lt : ∀ s ∈ P.rightDB.rowSet, ∀ a ∈ P.schema, P.rightDB.eval s a < base := by
      intro s hs a ha
      have hsin := RelDatabase.mem_rowSet.1 hs
      have haR : a ∈ P.rightDB.schema := P.rightDB_schema.symm ▸ ha
      have hain : a ∈ P.rightDB.distinctAttrs := RelDatabase.mem_schema.1 haR
      have hidx : P.rightDB.distinctAttrs.idxOf a < P.rightDB.distinctAttrs.length :=
        List.idxOf_lt_length_iff.2 hain
      have hsl := P.rightDB.length_of_mem_rows hsin
      rw [P.rightDB.eval_of_mem_schema s haR, List.getD_eq_getElem _ _ (hsl ▸ hidx)]
      have hmem : s[P.rightDB.distinctAttrs.idxOf a]'(hsl ▸ hidx) ∈
          P.leftDB.rows.flatten ++ P.rightDB.rows.flatten :=
        List.mem_append_right _ (List.mem_flatten.2 ⟨s, hsin, List.getElem_mem _⟩)
      have := le_list_sum hmem; omega
    have htCross_L : tCross ∈ P'.leftDB.rowSet := by
      rw [RelDatabase.mem_rowSet, RelDatabase.mem_rows_iff]
      refine ⟨tCross, List.mem_append_right _ (List.mem_singleton_self _),
        normalizeRow_eq_self (by rw [hdistL]; simp [tCross, n])⟩
    have htCross_R : tCross ∈ P'.rightDB.rowSet := by
      rw [RelDatabase.mem_rowSet, RelDatabase.mem_rows_iff]
      refine ⟨tCross, List.mem_append_right _ (List.mem_singleton_self _),
        normalizeRow_eq_self (by rw [hdistR]; simp [tCross, n])⟩
    have hsubL : P.leftDB.rowSet ⊆ P'.leftDB.rowSet := by
      intro r hr
      rw [RelDatabase.mem_rowSet] at hr ⊢
      rw [RelDatabase.mem_rows_iff]
      exact ⟨r, List.mem_append_left _ hr,
        normalizeRow_eq_self (by rw [hdistL, ← hdistPL]; exact P.leftDB.length_of_mem_rows hr)⟩
    have hsubR : P.rightDB.rowSet ⊆ P'.rightDB.rowSet := by
      intro s hs
      rw [RelDatabase.mem_rowSet] at hs ⊢
      rw [RelDatabase.mem_rows_iff]
      exact ⟨s, List.mem_append_left _ hs,
        normalizeRow_eq_self (by rw [hdistR, ← hdistPR]; exact P.rightDB.length_of_mem_rows hs)⟩
    have hmemR' : ∀ s ∈ P'.rightDB.rowSet, s ∈ P.rightDB.rowSet ∨ s = tCross := by
      intro s hs
      rw [RelDatabase.mem_rowSet, RelDatabase.mem_rows_iff] at hs
      obtain ⟨raw, hraw, rfl⟩ := hs
      rcases List.mem_append.1 hraw with hold | hnew
      · left
        rw [hdistR, ← hdistPR, normalizeRow_eq_self (P.rightDB.length_of_mem_rows hold)]
        exact RelDatabase.mem_rowSet.2 hold
      · right
        rw [List.mem_singleton.1 hnew]
        exact normalizeRow_eq_self (by rw [hdistR]; simp [tCross, n])
    have hmemL' : ∀ r ∈ P'.leftDB.rowSet, r ∈ P.leftDB.rowSet ∨ r = tCross := by
      intro r hr
      rw [RelDatabase.mem_rowSet, RelDatabase.mem_rows_iff] at hr
      obtain ⟨raw, hraw, rfl⟩ := hr
      rcases List.mem_append.1 hraw with hold | hnew
      · left
        rw [hdistL, ← hdistPL, normalizeRow_eq_self (P.leftDB.length_of_mem_rows hold)]
        exact RelDatabase.mem_rowSet.2 hold
      · right
        rw [List.mem_singleton.1 hnew]
        exact normalizeRow_eq_self (by rw [hdistL]; simp [tCross, n])
    constructor
    · rintro ⟨⟨hGprod, _, _⟩, hrows⟩
      rw [hschL, hschR] at hGprod
      obtain ⟨s_cross, hs_cross, hall_cross⟩ := hrows tCross htCross_L
      have hdiag : ∀ p ∈ G, p.1 = p.2 := by
        intro ⟨a, b⟩ hp
        obtain ⟨ha, hb⟩ := Finset.mem_product.1 (hGprod hp)
        have heq := hall_cross (a, b) hp
        dsimp only at heq
        rw [hevalL, hevalR, htCross_eval a ha] at heq
        rcases hmemR' s_cross hs_cross with hs_old | rfl
        · have hlt := hvalR_lt s_cross hs_old b hb; omega
        · change base + attrs.idxOf a = P.leftDB.eval tCross b at heq
          rw [htCross_eval b hb] at heq
          have hidx_eq : attrs.idxOf a = attrs.idxOf b := by omega
          have hain : a ∈ attrs := RelDatabase.mem_schema.1 ha
          have hbin : b ∈ attrs := RelDatabase.mem_schema.1 hb
          have := congrArg (fun j => attrs.getD j 0) hidx_eq
          rwa [List.getD_eq_getElem _ _ (List.idxOf_lt_length_iff.2 hain), List.getElem_idxOf,
            List.getD_eq_getElem _ _ (List.idxOf_lt_length_iff.2 hbin), List.getElem_idxOf] at this
      let X := G.image Prod.fst
      have hG_eq : G = X.image (fun a => (a, a)) := by
        ext ⟨a, b⟩
        simp only [X, Finset.mem_image, Prod.mk.injEq]
        constructor
        · intro hp
          have hab : a = b := hdiag (a, b) hp
          subst hab
          exact ⟨a, ⟨(a, a), hp, rfl⟩, rfl, rfl⟩
        · rintro ⟨a', ⟨⟨c, d⟩, hcd, rfl⟩, rfl, rfl⟩
          have hcd_eq : c = d := hdiag (c, d) hcd
          subst hcd_eq
          exact hcd
      have hXsub : X ⊆ P.schema := by
        intro a ha
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 ha
        exact (Finset.mem_product.1 (hGprod hp)).1
      refine ⟨X, ⟨hXsub, fun r hr => ?_⟩, hG_eq⟩
      obtain ⟨s, hs, hall⟩ := hrows r (hsubL hr)
      rcases hmemR' s hs with hs_old | rfl
      · refine ⟨s, hs_old, fun a ha => ?_⟩
        exact hall (a, a) (hG_eq ▸ Finset.mem_image_of_mem _ ha)
      · by_cases hXne : X.Nonempty
        · obtain ⟨a, ha⟩ := hXne
          have heq := hall (a, a) (hG_eq ▸ Finset.mem_image_of_mem _ ha)
          rw [hevalL, hevalR] at heq
          change P.leftDB.eval r a = P.leftDB.eval tCross a at heq
          rw [htCross_eval a (hXsub ha)] at heq
          have hlt := hvalL_lt r hr a (hXsub ha)
          omega
        · rw [Finset.not_nonempty_iff_eq_empty] at hXne
          rcases hcase with hr_nil | hs_ne
          · exfalso
            have := RelDatabase.mem_rowSet.1 hr
            rw [hr_nil] at this; cases this
          · obtain ⟨s₀, hs₀⟩ := List.exists_mem_of_ne_nil P.rightDB.rows hs_ne
            exact ⟨s₀, RelDatabase.mem_rowSet.2 hs₀, by simp [hXne]⟩
    · rintro ⟨X, ⟨hXsub, hXrows⟩, rfl⟩
      refine ⟨⟨?_, ?_, ?_⟩, fun r hr => ?_⟩
      · intro p hp
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hp
        exact Finset.mem_product.2 ⟨hXsub ha, hXsub ha⟩
      · intro p hp q hq heq
        obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hp
        obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 hq
        exact heq
      · intro p hp q hq heq
        obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hp
        obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 hq
        exact heq
      · rcases hmemL' r hr with hr_old | rfl
        · obtain ⟨s, hs, hall⟩ := hXrows r hr_old
          refine ⟨s, hsubR hs, fun p hp => ?_⟩
          obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hp
          exact hall a ha
        · refine ⟨tCross, htCross_R, fun p hp => ?_⟩
          obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hp
          rfl

/-- **Lemma 10 (`lem:ind-with-or-without-mapping`)**: `INDIdentity` FPT-reduces to `IND`. -/
theorem lem_ind_with_or_without_mapping :
    FPTReducible encINDIdentityInstance encINDInstance (·.k) (·.k) INDIdentity IND := by
  have hpoly : ComputableInPolyTime
      (fun x : INDIdentityInstance => (⟨indIdentityToGeneralPair x.pair, x.k⟩ : INDInstance))
      encINDIdentityInstance encINDInstance := by
    open scoped INDIdentityInstance INDInstance in
    have h := computableInPolyTime_indIdentityToGeneralPair
    fun_prop
  refine FPTReducible.of_computableInPolyTime hpoly (h := id) (fun _ => le_rfl) fun x => ?_
  rw [mem_IND_iff_graph]
  simp only [mem_INDIdentity, isINDGraph_indIdentityToGeneralPair_iff]
  constructor
  · rintro ⟨X, hX, hcard⟩
    refine ⟨X.image (fun a => (a, a)), ⟨X, hX, rfl⟩, ?_⟩
    rw [Finset.card_image_of_injective _ fun _ _ h => (Prod.mk.inj h).1, hcard]
  · rintro ⟨G, ⟨X, hX, rfl⟩, hcard⟩
    rw [Finset.card_image_of_injective _ fun _ _ h => (Prod.mk.inj h).1] at hcard
    exact ⟨X, hX, hcard⟩

/-! ### Lemma 11: `IND ≤_FPT WA3NS` -/

/-- Antimonotone `3`-normalized formula `φ_map ∧ φ` constructed from `P : GeneralDBPair` in
Lemma 11 (`lem:ind-to-wans-without-mapping`). Variable `i * |S| + j` encodes the attribute pair
`(R[i], S[j])`. -/
def indToWA3NSFormula (P : GeneralDBPair) : WA3NSFormula :=
  let R := P.leftDB.distinctAttrs
  let S := P.rightDB.distinctAttrs
  let nR := R.length
  let nS := S.length
  let mapRowDNFs : List (List (List ℕ)) :=
    (List.range nR).flatMap fun i =>
      (List.range nS).flatMap fun j₁ =>
        (List.range nS).flatMap fun j₂ =>
          if decide (j₁ < j₂) then [[[i * nS + j₁], [i * nS + j₂]]] else []
  let mapColDNFs : List (List (List ℕ)) :=
    (List.range nS).flatMap fun j =>
      (List.range nR).flatMap fun i₁ =>
        (List.range nR).flatMap fun i₂ =>
          if decide (i₁ < i₂) then [[[i₁ * nS + j], [i₂ * nS + j]]] else []
  let rowDNFs : List (List (List ℕ)) :=
    P.leftDB.rows.map fun r =>
      P.rightDB.rows.map fun s =>
        (List.range nR).flatMap fun i =>
          ((List.range nS).filter fun j =>
            !decide (P.leftDB.eval r (R.getD i 0) = P.rightDB.eval s (S.getD j 0))).map
              fun j => i * nS + j
  { headVar := 0
    tailVars := List.range (nR * nS)
    dnfs := mapRowDNFs ++ mapColDNFs ++ rowDNFs }

/-- `indToWA3NSFormula` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_indToWA3NSFormula :
    ComputableInPolyTime indToWA3NSFormula encGeneralDBPair encWA3NSFormula := by
  open scoped GeneralDBPair WA3NSFormula in
  have hR := RelDatabase.computableInPolyTime_distinctAttrs.comp
    (by fun_prop : ComputableInPolyTime GeneralDBPair.leftDB encGeneralDBPair encRelDatabase)
  have hS := RelDatabase.computableInPolyTime_distinctAttrs.comp
    (by fun_prop : ComputableInPolyTime GeneralDBPair.rightDB encGeneralDBPair encRelDatabase)
  have hrowsL := RelDatabase.computableInPolyTime_rows.comp
    (by fun_prop : ComputableInPolyTime GeneralDBPair.leftDB encGeneralDBPair encRelDatabase)
  have hrowsR := RelDatabase.computableInPolyTime_rows.comp
    (by fun_prop : ComputableInPolyTime GeneralDBPair.rightDB encGeneralDBPair encRelDatabase)
  have hnR : ComputableInPolyTime (fun P : GeneralDBPair => P.leftDB.distinctAttrs.length)
      encGeneralDBPair encUnary := by fun_prop
  have hnS : ComputableInPolyTime (fun P : GeneralDBPair => P.rightDB.distinctAttrs.length)
      encGeneralDBPair encUnary := by fun_prop
  have htail : ComputableInPolyTime
      (fun P : GeneralDBPair =>
        List.range (P.leftDB.distinctAttrs.length * P.rightDB.distinctAttrs.length))
      encGeneralDBPair (encList encNat) :=
    computableInPolyTime_unaryList_to_natList (by fun_prop)
  have hu3_to_n3 : ∀ (f : GeneralDBPair → List (List (List ℕ))),
      ComputableInPolyTime f encGeneralDBPair (encList (encList (encList encUnary))) →
      ComputableInPolyTime f encGeneralDBPair (encList (encList (encList encNat))) :=
    fun f hf => ((ComputableInPolyTime.map (ComputableInPolyTime.map
      (ComputableInPolyTime.map ComputableInPolyTime.unary_to_binary))).comp hf).of_enc_eq
      fun a => by
        dsimp only [Function.comp_apply]
        induction f a with
        | nil => rfl
        | cons D Ds ih => simp [ih]
  have hmap1 : ComputableInPolyTime
      (fun P : GeneralDBPair =>
        let nR := P.leftDB.distinctAttrs.length
        let nS := P.rightDB.distinctAttrs.length
        (List.range nR).flatMap fun i =>
          (List.range nS).flatMap fun j₁ =>
            (List.range nS).flatMap fun j₂ =>
              if decide (j₁ < j₂) then [[[i * nS + j₁], [i * nS + j₂]]] else [])
      encGeneralDBPair (encList (encList (encList encNat))) := by
    refine hu3_to_n3 _ ?_
    have hrR := ComputableInPolyTime.range.comp hnR
    have hrS := ComputableInPolyTime.range.comp hnS
    refine hrR.flatMapWithInput
      ((hrS.comp (ComputableInPolyTime.fst _ _)).flatMapWithInput
        ((hrS.comp (by fun_prop)).flatMapWithInput ?_))
    exact ComputableInPolyTime.ite' (by polytime)
      (.cons' (.cons' (.cons' (by fun_prop) (.const []))
        (.cons' (.cons' (by fun_prop) (.const [])) (.const []))) (.const []))
      (.const [])
  have hmap2 : ComputableInPolyTime
      (fun P : GeneralDBPair =>
        let nS := P.rightDB.distinctAttrs.length
        let nR := P.leftDB.distinctAttrs.length
        (List.range nS).flatMap fun j =>
          (List.range nR).flatMap fun i₁ =>
            (List.range nR).flatMap fun i₂ =>
              if decide (i₁ < i₂) then [[[i₁ * nS + j], [i₂ * nS + j]]] else [])
      encGeneralDBPair (encList (encList (encList encNat))) := by
    refine hu3_to_n3 _ ?_
    have hrR := ComputableInPolyTime.range.comp hnR
    have hrS := ComputableInPolyTime.range.comp hnS
    refine hrS.flatMapWithInput
      ((hrR.comp (ComputableInPolyTime.fst _ _)).flatMapWithInput
        ((hrR.comp (by fun_prop)).flatMapWithInput ?_))
    exact ComputableInPolyTime.ite' (by polytime)
      (.cons' (.cons' (.cons' (by fun_prop) (.const []))
        (.cons' (.cons' (by fun_prop) (.const [])) (.const []))) (.const []))
      (.const [])
  have hrowDNFs : ComputableInPolyTime
      (fun P : GeneralDBPair =>
        let R := P.leftDB.distinctAttrs
        let S := P.rightDB.distinctAttrs
        let nR := R.length
        let nS := S.length
        P.leftDB.rows.map fun r =>
          P.rightDB.rows.map fun s =>
            (List.range nR).flatMap fun i =>
              ((List.range nS).filter fun j =>
                !decide (P.leftDB.eval r (R.getD i 0) = P.rightDB.eval s (S.getD j 0))).map
                  fun j => i * nS + j)
      encGeneralDBPair (encList (encList (encList encNat))) := by
    refine hu3_to_n3 _ ?_
    refine hrowsL.mapWithInput ?_
    refine (hrowsR.comp (ComputableInPolyTime.fst _ _)).mapWithInput ?_
    have hp2_P : ComputableInPolyTime
        (fun p : (GeneralDBPair × List ℕ) × List ℕ => p.1.1)
        (encPair (encPair encGeneralDBPair (encList encNat)) (encList encNat))
        encGeneralDBPair :=
      (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
    refine ((ComputableInPolyTime.range.comp hnR).comp hp2_P).flatMapWithInput ?_
    let encQ :=
      encPair (encPair (encPair encGeneralDBPair (encList encNat)) (encList encNat)) encUnary
    let encZ := encPair encQ encUnary
    have hq_P : ComputableInPolyTime
        (fun q : ((GeneralDBPair × List ℕ) × List ℕ) × ℕ => q.1.1.1) encQ encGeneralDBPair :=
      hp2_P.comp (ComputableInPolyTime.fst _ _)
    have hz_P : ComputableInPolyTime
        (fun z : (((GeneralDBPair × List ℕ) × List ℕ) × ℕ) × ℕ => z.1.1.1.1)
        encZ encGeneralDBPair :=
      hq_P.comp (ComputableInPolyTime.fst _ _)
    have hz_L : ComputableInPolyTime
        (fun z : (((GeneralDBPair × List ℕ) × List ℕ) × ℕ) × ℕ => z.1.1.1.1.leftDB)
        encZ encRelDatabase :=
      (by fun_prop : ComputableInPolyTime GeneralDBPair.leftDB encGeneralDBPair encRelDatabase).comp
        hz_P
    have hz_R : ComputableInPolyTime
        (fun z : (((GeneralDBPair × List ℕ) × List ℕ) × ℕ) × ℕ => z.1.1.1.1.rightDB)
        encZ encRelDatabase :=
      (by fun_prop :
        ComputableInPolyTime GeneralDBPair.rightDB encGeneralDBPair encRelDatabase).comp hz_P
    have hz_r : ComputableInPolyTime
        (fun z : (((GeneralDBPair × List ℕ) × List ℕ) × ℕ) × ℕ => z.1.1.1.2)
        encZ (encList encNat) :=
      (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp
        ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)))
    have hz_s : ComputableInPolyTime
        (fun z : (((GeneralDBPair × List ℕ) × List ℕ) × ℕ) × ℕ => z.1.1.2)
        encZ (encList encNat) :=
      (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp
        (ComputableInPolyTime.fst _ _))
    have hz_i : ComputableInPolyTime
        (fun z : (((GeneralDBPair × List ℕ) × List ℕ) × ℕ) × ℕ => z.1.2) encZ encUnary :=
      (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
    have hz_j : ComputableInPolyTime
        (fun z : (((GeneralDBPair × List ℕ) × List ℕ) × ℕ) × ℕ => z.2) encZ encUnary :=
      ComputableInPolyTime.snd _ _
    have hnS_z : ComputableInPolyTime
        (fun z : (((GeneralDBPair × List ℕ) × List ℕ) × ℕ) × ℕ =>
          z.1.1.1.1.rightDB.distinctAttrs.length)
        encZ encUnary :=
      hnS.comp hz_P
    refine (ComputableInPolyTime.filterWithInput
      ((ComputableInPolyTime.range.comp hnS).comp hq_P) ?_).mapWithInput ?_
    · have hRi := ComputableInPolyTime.listGetDWithInput (hR.comp hz_P) hz_i 0
      have hSj := ComputableInPolyTime.listGetDWithInput (hS.comp hz_P) hz_j 0
      have hevL := RelDatabase.computableInPolyTime_eval hz_L hz_r hRi
      have hevR := RelDatabase.computableInPolyTime_eval hz_R hz_s hSj
      exact (by fun_prop : ComputableInPolyTime Bool.not encBool encBool).comp
        (ComputableInPolyTime.decide_eq' hevL hevR)
    · fun_prop
  unfold indToWA3NSFormula
  exact encWA3NSFormula_mk_polyTime (.const 0) htail
    ((hmap1.listAppend' hmap2).listAppend' hrowDNFs)

/-- Decode a variable set `A ⊆ var(indToWA3NSFormula P)` into its attribute-pair graph
`G ⊆ R × S`. -/
@[expose] def decodeINDVars (P : GeneralDBPair) (A : Finset ℕ) : Finset (ℕ × ℕ) :=
  let R := P.leftDB.distinctAttrs
  let S := P.rightDB.distinctAttrs
  let nS := S.length
  A.image fun v => (R.getD (v / nS) 0, S.getD (v % nS) 0)

/-- Membership in `decodeINDVars P A`. -/
theorem mem_decodeINDVars_iff (P : GeneralDBPair) (A : Finset ℕ) (pair : ℕ × ℕ) :
    pair ∈ decodeINDVars P A ↔
      ∃ v ∈ A,
        (P.leftDB.distinctAttrs.getD (v / P.rightDB.distinctAttrs.length) 0,
          P.rightDB.distinctAttrs.getD (v % P.rightDB.distinctAttrs.length) 0) = pair := by
  simp [decodeINDVars]

/-- Encode an attribute-pair graph `G ⊆ R × S` into a variable set
`A ⊆ var(indToWA3NSFormula P)`. -/
def encodeINDGraph (P : GeneralDBPair) (G : Finset (ℕ × ℕ)) : Finset ℕ :=
  let R := P.leftDB.distinctAttrs
  let S := P.rightDB.distinctAttrs
  let nS := S.length
  G.image fun p => R.idxOf p.1 * nS + S.idxOf p.2

/-- Exact order-isomorphism between satisfying assignments of `indToWA3NSFormula P` and valid IND
graphs of `P` (Lemma 11). -/
theorem satisfies_indToWA3NSFormula_iff (P : GeneralDBPair) :
    (∀ A : Finset ℕ, (indToWA3NSFormula P).Satisfies A ↔
      A ⊆ (indToWA3NSFormula P).varSet ∧
        P.IsINDGraph (decodeINDVars P A) ∧ (decodeINDVars P A).card = A.card) ∧
    (∀ G : Finset (ℕ × ℕ), P.IsINDGraph G →
      (indToWA3NSFormula P).Satisfies (encodeINDGraph P G) ∧
        decodeINDVars P (encodeINDGraph P G) = G ∧
        (encodeINDGraph P G).card = G.card) ∧
    (∀ A : Finset ℕ, A ⊆ (indToWA3NSFormula P).varSet →
      encodeINDGraph P (decodeINDVars P A) = A) := by
  set R := P.leftDB.distinctAttrs
  set S := P.rightDB.distinctAttrs
  set nR := R.length
  set nS := S.length
  have hnR_pos : 0 < nR := by
    obtain ⟨a, ha⟩ := P.leftDB.schema_nonempty
    exact List.length_pos_of_mem (RelDatabase.mem_schema.1 ha)
  have hnS_pos : 0 < nS := by
    obtain ⟨b, hb⟩ := P.rightDB.schema_nonempty
    exact List.length_pos_of_mem (RelDatabase.mem_schema.1 hb)
  have hvar_iff : ∀ v, v ∈ (indToWA3NSFormula P).distinctVars ↔ v < nR * nS := by
    intro v
    rw [WA3NSFormula.mem_distinctVars]
    simp only [indToWA3NSFormula, List.mem_range]
    have hpos : 0 < nR * nS := Nat.mul_pos hnR_pos hnS_pos
    change v = 0 ∨ v < nR * nS ↔ v < nR * nS
    omega
  have hvarSet_iff : ∀ v, v ∈ (indToWA3NSFormula P).varSet ↔ v < nR * nS := by
    intro v; rw [WA3NSFormula.mem_varSet, hvar_iff]
  have hlt_mul : ∀ {i j}, i < nR → j < nS → i * nS + j < nR * nS := fun {i j} hi hj => by
    calc i * nS + j < i * nS + nS := Nat.add_lt_add_left hj _
      _ = (i + 1) * nS := by ring
      _ ≤ nR * nS := Nat.mul_le_mul_right nS hi
  have hdiv_mod : ∀ {i j}, j < nS → (i * nS + j) / nS = i ∧ (i * nS + j) % nS = j := by
    intro i j hj
    refine ⟨?_, ?_⟩
    · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hnS_pos, Nat.div_eq_of_lt hj, zero_add]
    · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]
  have hclean_eq : (indToWA3NSFormula P).cleanDNFs = (indToWA3NSFormula P).dnfs := by
    refine WA3NSFormula.cleanDNFs_eq_dnfs fun D hD M hM v hv => (hvar_iff v).2 ?_
    simp only [indToWA3NSFormula, List.mem_append] at hD
    rcases hD with (h1 | h2) | h3
    · simp only [List.mem_flatMap, List.mem_range] at h1
      obtain ⟨i, hi, j₁, hj₁, j₂, hj₂, hite⟩ := h1
      split_ifs at hite
      swap; · cases hite
      simp only [List.mem_singleton] at hite; subst hite
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hM
      rcases hM with rfl | rfl <;> (rw [List.mem_singleton] at hv; subst hv; exact hlt_mul hi ‹_›)
    · simp only [List.mem_flatMap, List.mem_range] at h2
      obtain ⟨j, hj, i₁, hi₁, i₂, hi₂, hite⟩ := h2
      split_ifs at hite
      swap; · cases hite
      simp only [List.mem_singleton] at hite; subst hite
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hM
      rcases hM with rfl | rfl <;> (rw [List.mem_singleton] at hv; subst hv; exact hlt_mul ‹_› hj)
    · simp only [List.mem_map] at h3
      obtain ⟨r, -, rfl⟩ := h3
      obtain ⟨s, -, rfl⟩ := List.mem_map.1 hM
      simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range] at hv
      obtain ⟨i, hi, j, ⟨hj, -⟩, rfl⟩ := hv
      exact hlt_mul hi hj
  have hdiv_add : ∀ v, (v / nS) * nS + v % nS = v := fun v => by
    rw [mul_comm, Nat.div_add_mod]
  have hinj_decode : ∀ v₁ < nR * nS, ∀ v₂ < nR * nS,
      (R.getD (v₁ / nS) 0, S.getD (v₁ % nS) 0) = (R.getD (v₂ / nS) 0, S.getD (v₂ % nS) 0) →
      v₁ = v₂ := by
    intro v₁ hv₁ v₂ hv₂ heq
    obtain ⟨heqR, heqS⟩ := Prod.mk.inj heq
    have hq₁ : v₁ / nS < nR := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
    have hq₂ : v₂ / nS < nR := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
    have hr₁ : v₁ % nS < nS := Nat.mod_lt _ hnS_pos
    have hr₂ : v₂ % nS < nS := Nat.mod_lt _ hnS_pos
    rw [List.getD_eq_getElem _ _ hq₁, List.getD_eq_getElem _ _ hq₂] at heqR
    rw [List.getD_eq_getElem _ _ hr₁, List.getD_eq_getElem _ _ hr₂] at heqS
    have hdiv_eq := (List.Nodup.getElem_inj_iff P.leftDB.nodup_distinctAttrs).1 heqR
    have hmod_eq := (List.Nodup.getElem_inj_iff P.rightDB.nodup_distinctAttrs).1 heqS
    rw [← hdiv_add v₁, ← hdiv_add v₂, hdiv_eq, hmod_eq]
  have henc_dec : ∀ A : Finset ℕ, A ⊆ (indToWA3NSFormula P).varSet →
      encodeINDGraph P (decodeINDVars P A) = A := by
    intro A hA
    ext v
    simp only [encodeINDGraph, decodeINDVars, Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      have hw_lt : w < nR * nS := (hvarSet_iff w).1 (hA hw)
      have hq : w / nS < nR := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
      have hr : w % nS < nS := Nat.mod_lt _ hnS_pos
      rw [List.getD_eq_getElem _ _ hq, List.getD_eq_getElem _ _ hr,
        P.leftDB.nodup_distinctAttrs.idxOf_getElem _ hq,
        P.rightDB.nodup_distinctAttrs.idxOf_getElem _ hr]
      rwa [show (w / nS) * P.rightDB.distinctAttrs.length + w % nS = w from hdiv_add w]
    · intro hv
      have hv_lt : v < nR * nS := (hvarSet_iff v).1 (hA hv)
      have hq : v / nS < nR := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
      have hr : v % nS < nS := Nat.mod_lt _ hnS_pos
      refine ⟨(R.getD (v / nS) 0, S.getD (v % nS) 0), ⟨v, hv, rfl⟩, ?_⟩
      rw [List.getD_eq_getElem _ _ hq, List.getD_eq_getElem _ _ hr,
        P.leftDB.nodup_distinctAttrs.idxOf_getElem _ hq,
        P.rightDB.nodup_distinctAttrs.idxOf_getElem _ hr]
      exact hdiv_add v
  have hpart1 : ∀ A : Finset ℕ, (indToWA3NSFormula P).Satisfies A ↔
      A ⊆ (indToWA3NSFormula P).varSet ∧
        P.IsINDGraph (decodeINDVars P A) ∧ (decodeINDVars P A).card = A.card := by
    intro A
    rw [WA3NSFormula.satisfies_iff, hclean_eq]
    refine and_congr_right fun hAV => ?_
    have hcard_eq : (decodeINDVars P A).card = A.card :=
      Finset.card_image_of_injOn fun v₁ hv₁ v₂ hv₂ =>
        hinj_decode v₁ ((hvarSet_iff v₁).1 (hAV hv₁)) v₂ ((hvarSet_iff v₂).1 (hAV hv₂))
    simp only [hcard_eq, and_true]
    constructor
    · intro hsat
      refine ⟨⟨?_, ?_, ?_⟩, fun r hr => ?_⟩
      · intro p hp
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hp
        have hv_lt : v < nR * nS := (hvarSet_iff v).1 (hAV hv)
        have hq : v / nS < nR := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
        have hr : v % nS < nS := Nat.mod_lt _ hnS_pos
        rw [List.getD_eq_getElem _ _ hq, List.getD_eq_getElem _ _ hr]
        exact Finset.mem_product.2 ⟨RelDatabase.mem_schema.2 (List.getElem_mem hq),
          RelDatabase.mem_schema.2 (List.getElem_mem hr)⟩
      · intro p hp q hq heq1
        obtain ⟨v₁, hv₁, rfl⟩ := Finset.mem_image.1 hp
        obtain ⟨v₂, hv₂, rfl⟩ := Finset.mem_image.1 hq
        have hlt₁ : v₁ < nR * nS := (hvarSet_iff v₁).1 (hAV hv₁)
        have hlt₂ : v₂ < nR * nS := (hvarSet_iff v₂).1 (hAV hv₂)
        have hq₁ : v₁ / nS < nR := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
        have hq₂ : v₂ / nS < nR := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
        have hr₁ : v₁ % nS < nS := Nat.mod_lt _ hnS_pos
        have hr₂ : v₂ % nS < nS := Nat.mod_lt _ hnS_pos
        simp only at heq1 ⊢
        rw [List.getD_eq_getElem _ _ hq₁, List.getD_eq_getElem _ _ hq₂] at heq1
        have hi_eq := (List.Nodup.getElem_inj_iff P.leftDB.nodup_distinctAttrs).1 heq1
        by_contra hneS
        have hj_ne : v₁ % nS ≠ v₂ % nS := fun h => hneS (congrArg (S.getD · 0) h)
        have hv₁_eq : (v₁ / nS) * nS + v₁ % nS = v₁ := hdiv_add v₁
        have hv₂_eq : (v₁ / nS) * nS + v₂ % nS = v₂ := by rw [hi_eq]; exact hdiv_add v₂
        rcases lt_or_gt_of_ne hj_ne with hlt | hlt
        · obtain ⟨M, hM, hdisj⟩ := hsat [[v₁], [v₂]]
            (by
              simp only [indToWA3NSFormula, List.mem_append]
              left; left
              simp only [List.mem_flatMap, List.mem_range]
              refine ⟨v₁ / nS, hq₁, v₁ % nS, hr₁, v₂ % nS, hr₂, ?_⟩
              simp only [hlt, decide_true, ↓reduceIte, List.mem_singleton]
              exact congrArg₂ (fun x y => [[x], [y]]) hv₁_eq hv₂_eq |>.symm)
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hM
          rcases hM with rfl | rfl
          · exact hdisj v₁ (List.mem_singleton_self _) hv₁
          · exact hdisj v₂ (List.mem_singleton_self _) hv₂
        · obtain ⟨M, hM, hdisj⟩ := hsat [[v₂], [v₁]]
            (by
              simp only [indToWA3NSFormula, List.mem_append]
              left; left
              simp only [List.mem_flatMap, List.mem_range]
              refine ⟨v₁ / nS, hq₁, v₂ % nS, hr₂, v₁ % nS, hr₁, ?_⟩
              simp only [hlt, decide_true, ↓reduceIte, List.mem_singleton]
              exact congrArg₂ (fun x y => [[x], [y]]) hv₂_eq hv₁_eq |>.symm)
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hM
          rcases hM with rfl | rfl
          · exact hdisj v₂ (List.mem_singleton_self _) hv₂
          · exact hdisj v₁ (List.mem_singleton_self _) hv₁
      · intro p hp q hq heq2
        obtain ⟨v₁, hv₁, rfl⟩ := Finset.mem_image.1 hp
        obtain ⟨v₂, hv₂, rfl⟩ := Finset.mem_image.1 hq
        have hlt₁ : v₁ < nR * nS := (hvarSet_iff v₁).1 (hAV hv₁)
        have hlt₂ : v₂ < nR * nS := (hvarSet_iff v₂).1 (hAV hv₂)
        have hq₁ : v₁ / nS < nR := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
        have hq₂ : v₂ / nS < nR := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
        have hr₁ : v₁ % nS < nS := Nat.mod_lt _ hnS_pos
        have hr₂ : v₂ % nS < nS := Nat.mod_lt _ hnS_pos
        simp only at heq2 ⊢
        rw [List.getD_eq_getElem _ _ hr₁, List.getD_eq_getElem _ _ hr₂] at heq2
        have hj_eq := (List.Nodup.getElem_inj_iff P.rightDB.nodup_distinctAttrs).1 heq2
        by_contra hneR
        have hi_ne : v₁ / nS ≠ v₂ / nS := fun h => hneR (congrArg (R.getD · 0) h)
        have hv₁_eq : (v₁ / nS) * nS + v₁ % nS = v₁ := hdiv_add v₁
        have hv₂_eq : (v₂ / nS) * nS + v₁ % nS = v₂ := by rw [hj_eq]; exact hdiv_add v₂
        rcases lt_or_gt_of_ne hi_ne with hlt | hlt
        · obtain ⟨M, hM, hdisj⟩ := hsat [[v₁], [v₂]]
            (by
              simp only [indToWA3NSFormula, List.mem_append]
              left; right
              simp only [List.mem_flatMap, List.mem_range]
              refine ⟨v₁ % nS, hr₁, v₁ / nS, hq₁, v₂ / nS, hq₂, ?_⟩
              simp only [hlt, decide_true, ↓reduceIte, List.mem_singleton]
              exact congrArg₂ (fun x y => [[x], [y]]) hv₁_eq hv₂_eq |>.symm)
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hM
          rcases hM with rfl | rfl
          · exact hdisj v₁ (List.mem_singleton_self _) hv₁
          · exact hdisj v₂ (List.mem_singleton_self _) hv₂
        · obtain ⟨M, hM, hdisj⟩ := hsat [[v₂], [v₁]]
            (by
              simp only [indToWA3NSFormula, List.mem_append]
              left; right
              simp only [List.mem_flatMap, List.mem_range]
              refine ⟨v₁ % nS, hr₁, v₂ / nS, hq₂, v₁ / nS, hq₁, ?_⟩
              simp only [hlt, decide_true, ↓reduceIte, List.mem_singleton]
              exact congrArg₂ (fun x y => [[x], [y]]) hv₂_eq hv₁_eq |>.symm)
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hM
          rcases hM with rfl | rfl
          · exact hdisj v₂ (List.mem_singleton_self _) hv₂
          · exact hdisj v₁ (List.mem_singleton_self _) hv₁
      · obtain ⟨M, hM, hdisj⟩ := hsat
          (P.rightDB.rows.map fun s =>
            (List.range nR).flatMap fun i =>
              ((List.range nS).filter fun j =>
                !decide (P.leftDB.eval r (R.getD i 0) = P.rightDB.eval s (S.getD j 0))).map
                  fun j => i * nS + j)
          (by
            simp only [indToWA3NSFormula, List.mem_append, List.mem_map]
            exact Or.inr ⟨r, RelDatabase.mem_rowSet.1 hr, rfl⟩)
        obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hM
        refine ⟨s, RelDatabase.mem_rowSet.2 hs, fun p hp => ?_⟩
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hp
        have hv_lt : v < nR * nS := (hvarSet_iff v).1 (hAV hv)
        have hq : v / nS < nR := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
        have hr_lt : v % nS < nS := Nat.mod_lt _ hnS_pos
        by_contra hne_val
        change ¬P.leftDB.eval r (R.getD (v / nS) 0) =
          P.rightDB.eval s (S.getD (v % nS) 0) at hne_val
        have hv_in_M : v ∈ (List.range nR).flatMap fun i =>
            ((List.range nS).filter fun j =>
              !decide (P.leftDB.eval r (R.getD i 0) = P.rightDB.eval s (S.getD j 0))).map
                fun j => i * nS + j := by
          rw [List.mem_flatMap]
          refine ⟨v / nS, List.mem_range.2 hq, List.mem_map.2 ⟨v % nS,
            List.mem_filter.2 ⟨List.mem_range.2 hr_lt,
              by simp only [hne_val, decide_false, Bool.not_false]⟩, hdiv_add v⟩⟩
        exact hdisj v hv_in_M hv
    · rintro ⟨⟨hGprod, hfun, hinj⟩, hrows⟩ D hD
      simp only [indToWA3NSFormula, List.mem_append] at hD
      rcases hD with (h1 | h2) | h3
      · simp only [List.mem_flatMap, List.mem_range] at h1
        obtain ⟨i, hi, j₁, hj₁, j₂, hj₂, hite⟩ := h1
        split_ifs at hite with hlt
        swap; · cases hite
        simp only [List.mem_singleton] at hite; subst hite
        rw [decide_eq_true_eq] at hlt
        by_cases h1A : i * nS + j₁ ∈ A
        · refine ⟨[i * nS + j₂], List.mem_cons_of_mem _ (List.mem_singleton_self _),
            fun v hv h2A => ?_⟩
          rw [List.mem_singleton.1 hv] at h2A
          have hp₁ : (R.getD i 0, S.getD j₁ 0) ∈ decodeINDVars P A := by
            have := Finset.mem_image_of_mem
              (fun v => (R.getD (v / nS) 0, S.getD (v % nS) 0)) h1A
            rwa [(hdiv_mod hj₁).1, (hdiv_mod hj₁).2] at this
          have hp₂ : (R.getD i 0, S.getD j₂ 0) ∈ decodeINDVars P A := by
            have := Finset.mem_image_of_mem
              (fun v => (R.getD (v / nS) 0, S.getD (v % nS) 0)) h2A
            rwa [(hdiv_mod hj₂).1, (hdiv_mod hj₂).2] at this
          have hSeq := hfun _ hp₁ _ hp₂ rfl
          rw [List.getD_eq_getElem _ _ hj₁, List.getD_eq_getElem _ _ hj₂] at hSeq
          have := (List.Nodup.getElem_inj_iff P.rightDB.nodup_distinctAttrs).1 hSeq
          omega
        · exact ⟨[i * nS + j₁], List.mem_cons_self, fun v hv => List.mem_singleton.1 hv ▸ h1A⟩
      · simp only [List.mem_flatMap, List.mem_range] at h2
        obtain ⟨j, hj, i₁, hi₁, i₂, hi₂, hite⟩ := h2
        split_ifs at hite with hlt
        swap; · cases hite
        simp only [List.mem_singleton] at hite; subst hite
        rw [decide_eq_true_eq] at hlt
        by_cases h1A : i₁ * nS + j ∈ A
        · refine ⟨[i₂ * nS + j], List.mem_cons_of_mem _ (List.mem_singleton_self _),
            fun v hv h2A => ?_⟩
          rw [List.mem_singleton.1 hv] at h2A
          have hp₁ : (R.getD i₁ 0, S.getD j 0) ∈ decodeINDVars P A := by
            have := Finset.mem_image_of_mem
              (fun v => (R.getD (v / nS) 0, S.getD (v % nS) 0)) h1A
            rwa [(hdiv_mod hj).1, (hdiv_mod hj).2] at this
          have hp₂ : (R.getD i₂ 0, S.getD j 0) ∈ decodeINDVars P A := by
            have := Finset.mem_image_of_mem
              (fun v => (R.getD (v / nS) 0, S.getD (v % nS) 0)) h2A
            rwa [(hdiv_mod hj).1, (hdiv_mod hj).2] at this
          have hReq := hinj _ hp₁ _ hp₂ rfl
          rw [List.getD_eq_getElem _ _ hi₁, List.getD_eq_getElem _ _ hi₂] at hReq
          have := (List.Nodup.getElem_inj_iff P.leftDB.nodup_distinctAttrs).1 hReq
          omega
        · exact ⟨[i₁ * nS + j], List.mem_cons_self, fun v hv => List.mem_singleton.1 hv ▸ h1A⟩
      · simp only [List.mem_map] at h3
        obtain ⟨r, hr, rfl⟩ := h3
        obtain ⟨s, hs, hall⟩ := hrows r (RelDatabase.mem_rowSet.2 hr)
        refine ⟨_, List.mem_map.2 ⟨s, RelDatabase.mem_rowSet.1 hs, rfl⟩, fun v hv hvA => ?_⟩
        simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
          Bool.not_eq_true', decide_eq_false_iff_not] at hv
        obtain ⟨i, hi, j, ⟨hj, hne_val⟩, rfl⟩ := hv
        have hp : (R.getD i 0, S.getD j 0) ∈ decodeINDVars P A := by
          have := Finset.mem_image_of_mem
            (fun w => (R.getD (w / nS) 0, S.getD (w % nS) 0)) hvA
          rwa [(hdiv_mod hj).1, (hdiv_mod hj).2] at this
        exact hne_val (hall _ hp)
  refine ⟨hpart1, fun G hG => ?_, henc_dec⟩
  have hsub_enc : encodeINDGraph P G ⊆ (indToWA3NSFormula P).varSet := by
    intro v hv
    obtain ⟨⟨a, b⟩, hp, rfl⟩ := Finset.mem_image.1 hv
    obtain ⟨ha, hb⟩ := Finset.mem_product.1 (hG.1.1 hp)
    rw [hvarSet_iff]
    exact hlt_mul (List.idxOf_lt_length_iff.2 (RelDatabase.mem_schema.1 ha))
      (List.idxOf_lt_length_iff.2 (RelDatabase.mem_schema.1 hb))
  have hdec_enc : decodeINDVars P (encodeINDGraph P G) = G := by
    ext ⟨a, b⟩
    simp only [decodeINDVars, encodeINDGraph, Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨⟨a', b'⟩, hp, rfl⟩, heq⟩
      obtain ⟨ha', hb'⟩ := Finset.mem_product.1 (hG.1.1 hp)
      have hi' : R.idxOf a' < nR := List.idxOf_lt_length_iff.2 (RelDatabase.mem_schema.1 ha')
      have hj' : S.idxOf b' < nS := List.idxOf_lt_length_iff.2 (RelDatabase.mem_schema.1 hb')
      rw [(hdiv_mod hj').1, (hdiv_mod hj').2,
        List.getD_eq_getElem _ _ hi', List.getElem_idxOf,
        List.getD_eq_getElem _ _ hj', List.getElem_idxOf] at heq
      exact heq ▸ hp
    · intro hp
      obtain ⟨ha, hb⟩ := Finset.mem_product.1 (hG.1.1 hp)
      have hi : R.idxOf a < nR := List.idxOf_lt_length_iff.2 (RelDatabase.mem_schema.1 ha)
      have hj : S.idxOf b < nS := List.idxOf_lt_length_iff.2 (RelDatabase.mem_schema.1 hb)
      refine ⟨R.idxOf a * nS + S.idxOf b, ⟨(a, b), hp, rfl⟩, ?_⟩
      rw [(hdiv_mod hj).1, (hdiv_mod hj).2,
        List.getD_eq_getElem _ _ hi, List.getElem_idxOf,
        List.getD_eq_getElem _ _ hj, List.getElem_idxOf]
  have hcard_enc : (encodeINDGraph P G).card = G.card := by
    refine Finset.card_image_of_injOn fun ⟨a₁, b₁⟩ hp₁ ⟨a₂, b₂⟩ hp₂ heq => ?_
    obtain ⟨ha₁, hb₁⟩ := Finset.mem_product.1 (hG.1.1 hp₁)
    obtain ⟨ha₂, hb₂⟩ := Finset.mem_product.1 (hG.1.1 hp₂)
    have hj₁ : S.idxOf b₁ < nS := List.idxOf_lt_length_iff.2 (RelDatabase.mem_schema.1 hb₁)
    have hj₂ : S.idxOf b₂ < nS := List.idxOf_lt_length_iff.2 (RelDatabase.mem_schema.1 hb₂)
    have hdiv_eq : R.idxOf a₁ = R.idxOf a₂ := by
      have := congrArg (· / nS) heq
      rwa [(hdiv_mod hj₁).1, (hdiv_mod hj₂).1] at this
    have hmod_eq : S.idxOf b₁ = S.idxOf b₂ := by
      have := congrArg (· % nS) heq
      rwa [(hdiv_mod hj₁).2, (hdiv_mod hj₂).2] at this
    have hi₁ : R.idxOf a₁ < nR := List.idxOf_lt_length_iff.2 (RelDatabase.mem_schema.1 ha₁)
    have hi₂ : R.idxOf a₂ < nR := List.idxOf_lt_length_iff.2 (RelDatabase.mem_schema.1 ha₂)
    have ha_eq : a₁ = a₂ := by
      have := congrArg (R.getD · 0) hdiv_eq
      rwa [List.getD_eq_getElem _ _ hi₁, List.getElem_idxOf,
        List.getD_eq_getElem _ _ hi₂, List.getElem_idxOf] at this
    have hb_eq : b₁ = b₂ := by
      have := congrArg (S.getD · 0) hmod_eq
      rwa [List.getD_eq_getElem _ _ hj₁, List.getElem_idxOf,
        List.getD_eq_getElem _ _ hj₂, List.getElem_idxOf] at this
    exact Prod.ext ha_eq hb_eq
  refine ⟨(hpart1 _).2 ⟨hsub_enc, hdec_enc.symm ▸ hG, hdec_enc.symm ▸ hcard_enc.symm⟩,
    hdec_enc, hcard_enc⟩

/-- Membership in `(indToWA3NSFormula P).varSet`. -/
theorem mem_indToWA3NSFormula_varSet_iff (P : GeneralDBPair) (v : ℕ) :
    v ∈ (indToWA3NSFormula P).varSet ↔
      v < P.leftDB.distinctAttrs.length * P.rightDB.distinctAttrs.length := by
  set n := P.leftDB.distinctAttrs.length * P.rightDB.distinctAttrs.length
  obtain ⟨a, ha⟩ := P.leftDB.schema_nonempty
  obtain ⟨b, hb⟩ := P.rightDB.schema_nonempty
  have hnR_pos : 0 < P.leftDB.distinctAttrs.length :=
    List.length_pos_of_mem (RelDatabase.mem_schema.1 ha)
  have hnS_pos : 0 < P.rightDB.distinctAttrs.length :=
    List.length_pos_of_mem (RelDatabase.mem_schema.1 hb)
  rw [WA3NSFormula.mem_varSet, WA3NSFormula.mem_distinctVars]
  simp only [indToWA3NSFormula, List.mem_range]
  have hpos : 0 < n := Nat.mul_pos hnR_pos hnS_pos
  change v = 0 ∨ v < n ↔ v < n
  omega

/-- `encodeINDGraph P` is monotone with respect to `⊆`. -/
theorem encodeINDGraph_mono (P : GeneralDBPair) {G₁ G₂ : Finset (ℕ × ℕ)} (h : G₁ ⊆ G₂) :
    encodeINDGraph P G₁ ⊆ encodeINDGraph P G₂ :=
  Finset.image_subset_image h

/-- **Lemma 11 (`lem:ind-to-wans-without-mapping`)**: `IND` FPT-reduces to `WA3NS`. -/
theorem lem_ind_to_wans_without_mapping :
    FPTReducible encINDInstance encWA3NSInstance (·.k) (·.k) IND WA3NS := by
  have hpoly : ComputableInPolyTime
      (fun x : INDInstance => (⟨indToWA3NSFormula x.pair, x.k⟩ : WA3NSInstance))
      encINDInstance encWA3NSInstance := by
    open scoped INDInstance WA3NSInstance in
    have h := computableInPolyTime_indToWA3NSFormula
    fun_prop
  refine FPTReducible.of_computableInPolyTime hpoly (h := id) (fun _ => le_rfl) fun x => ?_
  rw [mem_IND_iff_graph, mem_WA3NS]
  obtain ⟨hp1, hp2, -⟩ := satisfies_indToWA3NSFormula_iff x.pair
  constructor
  · rintro ⟨G, hG, hcard⟩
    obtain ⟨hsat, _, hcard'⟩ := hp2 G hG
    exact ⟨encodeINDGraph x.pair G, hsat, hcard'.trans hcard⟩
  · rintro ⟨A, hsat, hcard⟩
    obtain ⟨_, hG, hcard'⟩ := (hp1 A).1 hsat
    exact ⟨decodeINDVars x.pair A, hG, hcard'.trans hcard⟩

end Papers.arxiv_2103_13331
