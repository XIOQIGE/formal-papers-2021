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

public import Papers.arxiv_2103_13331.UCCReductions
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
# `W[2]`-Completeness of UCC and FD Detection (§3.2, Lemma 8, Theorem 1)

This module completes Section 3.2 and **Theorem 1** (`thm:unique_fd_W[2]`) of Bläsius, Friedrich,
and Schirneck (`arXiv:2103.13331`):

- **Lemma 8 (`lem_fd_to_ws2`)**: `FD ≤_FPT WS2` via a `(k + 1)`-weight CNF encoding over left-hand
  and right-hand attribute variables.
- **At-most-`k` FD reductions**: `FDFixedAtMost ≤_FPT FDFixed`, `Unique ≤_FPT FDFixedAtMost`,
  `FDAtMost ≤_FPT FD`, and `FDFixed ≤_FPT FDAtMost`.
- **Theorem 1 (`thm_unique_fd_W2`)**: `Unique`, `FDFixed`, `FD`, `FDFixedAtMost`, and `FDAtMost` are
  all `W[2]`-complete.
- **Intended-domain witness (`figure1_style_ucc_fd_witness`)**: 4-row, 5-attribute relational
  database modeled on Figure 1.
-/

public section

open PaperLib PaperLib.Hypergraph PaperLib.Complexity PaperLib.ParameterizedComplexity
open Cslib.Complexity Turing.MultiTapeTM

namespace Papers.arxiv_2103_13331

private theorem computableInPolyTime_unaryList_to_natList {γ : Type} {encIn : γ ↪ List Bool}
    {f : γ → List ℕ} (hf : ComputableInPolyTime f encIn (encList encUnary)) :
    ComputableInPolyTime f encIn (encList encNat) :=
  ((ComputableInPolyTime.map ComputableInPolyTime.unary_to_binary).comp hf).of_enc_eq fun _ => by
    simp

/-! ### Lemma 8: `FD ≤_FPT WS2` -/

/-- CNF (`WS2Formula`) encoding of `FD` from Lemma 8 (`lem:fd_to_ws2`). -/
def fdToWS2Formula (db : RelDatabase) : WS2Formula :=
  let V := db.distinctAttrs
  let n := V.length
  let cRhs : List (ℕ × Bool) := (List.range n).map fun i => (2 * i + 1, true)
  let cDisj : List (List (ℕ × Bool)) :=
    (List.range n).map fun i => [(2 * i + 1, false), (2 * i, false)]
  let cFD : List (List (ℕ × Bool)) :=
    (List.range n).flatMap fun i =>
      let a := V.getD i 0
      db.rows.flatMap fun r =>
        db.rows.flatMap fun s =>
          if decide (db.eval r a = db.eval s a) then []
          else
            [(2 * i + 1, false) ::
              (((List.range n).filter fun j =>
                !decide (j = i) &&
                  !decide (db.eval r (V.getD j 0) = db.eval s (V.getD j 0))).map
                    fun j => (2 * j, true))]
  { headVar := 0
    tailVars := List.range (2 * n)
    clauses := cRhs :: (cDisj ++ cFD) }

/-- Map `(db, k) : FDInstance` to `(fdToWS2Formula db, k + 1) : WS2Instance`. -/
def fdToWS2 (x : FDInstance) : WS2Instance :=
  ⟨fdToWS2Formula x.db, x.k + 1⟩

/-- Correctness of `fdToWS2`. -/
theorem fdToWS2_mem_WS2_iff (x : FDInstance) :
    fdToWS2 x ∈ WS2 ↔ x ∈ FD := by
  classical
  set db := x.db
  set V := db.distinctAttrs
  set n := V.length
  have hn_pos : 0 < n := by
    obtain ⟨a, ha⟩ := db.schema_nonempty
    exact List.length_pos_of_mem (RelDatabase.mem_schema.1 ha)
  have hvar_iff : ∀ v, v ∈ (fdToWS2Formula db).distinctVars ↔ v < 2 * n := by
    intro v
    rw [WS2Formula.mem_distinctVars]
    simp only [fdToWS2Formula, List.mem_range]
    have : 0 < 2 * n := by omega
    change v = 0 ∨ v < 2 * n ↔ v < 2 * n
    omega
  have hclean_eq : (fdToWS2Formula x.db).cleanClauses = (fdToWS2Formula db).clauses := by
    refine WS2Formula.cleanClauses_eq_clauses fun C hC lit hlit => (hvar_iff lit.1).2 ?_
    simp only [fdToWS2Formula, List.mem_cons, List.mem_append, List.mem_map,
      List.mem_flatMap] at hC
    rcases hC with rfl | ⟨i, hi, rfl⟩ | ⟨i, hi, r, -, s, -, hite⟩
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hlit
      have : j < n := List.mem_range.1 hj; change 2 * j + 1 < 2 * n; omega
    · have : i < n := List.mem_range.1 hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hlit
      rcases hlit with rfl | rfl <;> (change _ < 2 * n; omega)
    · split_ifs at hite
      · cases hite
      simp only [List.mem_singleton] at hite
      subst hite
      rcases List.mem_cons.1 hlit with rfl | hlit'
      · have : i < n := List.mem_range.1 hi; change 2 * i + 1 < 2 * n; omega
      · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hlit'
        have : j < n := List.mem_range.1 (List.mem_filter.1 hj).1; change 2 * j < 2 * n; omega
  simp only [fdToWS2, mem_WS2, mem_FD, WS2Formula.satisfies_iff, hclean_eq]
  constructor
  · rintro ⟨A, ⟨hAV, hAsat⟩, hAcard⟩
    let Xidx : Finset ℕ := (Finset.range n).filter fun i => 2 * i ∈ A
    let Yidx : Finset ℕ := (Finset.range n).filter fun i => 2 * i + 1 ∈ A
    have hA_eq : A = Xidx.image (2 * ·) ∪ Yidx.image (2 * · + 1) := by
      ext v
      simp only [Finset.mem_union, Finset.mem_image, Xidx, Yidx, Finset.mem_filter,
        Finset.mem_range]
      constructor
      · intro hv
        have hlt : v < 2 * n := (hvar_iff v).1 (WS2Formula.mem_varSet.1 (hAV hv))
        rcases Nat.mod_two_eq_zero_or_one v with h0 | h1
        · exact Or.inl ⟨v / 2, ⟨by omega, by rwa [show 2 * (v / 2) = v by omega]⟩, by omega⟩
        · exact Or.inr ⟨v / 2, ⟨by omega, by rwa [show 2 * (v / 2) + 1 = v by omega]⟩, by omega⟩
      · rintro (⟨i, ⟨_, hi⟩, rfl⟩ | ⟨i, ⟨_, hi⟩, rfl⟩) <;> exact hi
    have hdisj_img : Disjoint (Xidx.image (2 * ·)) (Yidx.image (2 * · + 1)) := by
      rw [Finset.disjoint_left]
      intro v hv₁ hv₂
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hv₁
      obtain ⟨j, -, h⟩ := Finset.mem_image.1 hv₂
      omega
    have hcard_sum : A.card = Xidx.card + Yidx.card := by
      rw [hA_eq, Finset.card_union_of_disjoint hdisj_img,
        Finset.card_image_of_injective _ (fun _ _ h => by omega),
        Finset.card_image_of_injective _ (fun _ _ h => by omega)]
    have hY_ne : Yidx.Nonempty := by
      obtain ⟨lit, hlit, hsat⟩ := hAsat ((List.range n).map fun i => (2 * i + 1, true))
        (by simp [fdToWS2Formula, V, n])
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hlit
      simp only [decide_eq_true_eq] at hsat
      exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_range.2 (List.mem_range.1 hi), hsat⟩⟩
    have hXY_disj : Disjoint Xidx Yidx := by
      rw [Finset.disjoint_left]
      intro i hiX hiY
      rw [Finset.mem_filter, Finset.mem_range] at hiX hiY
      obtain ⟨lit, hlit, hsat⟩ := hAsat [(2 * i + 1, false), (2 * i, false)] (by
        simp only [fdToWS2Formula, List.mem_cons, List.mem_append, List.mem_map]
        exact Or.inr (Or.inl ⟨i, List.mem_range.2 hiX.1, rfl⟩))
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hlit
      rcases hlit with rfl | rfl
      · simp [hiY.2] at hsat
      · simp [hiX.2] at hsat
    obtain ⟨i₀, hi₀Y⟩ := hY_ne
    have hi₀_lt : i₀ < n := Finset.mem_range.1 (Finset.mem_filter.1 hi₀Y).1
    have hi₀_A : 2 * i₀ + 1 ∈ A := (Finset.mem_filter.1 hi₀Y).2
    have hX_sub_erase : Xidx ⊆ (Finset.range n).erase i₀ := fun j hj =>
      Finset.mem_erase.2 ⟨fun h => Finset.disjoint_left.1 hXY_disj hj (h ▸ hi₀Y),
        (Finset.mem_filter.1 hj).1⟩
    have hXY_le : Xidx.card + Yidx.card ≤ n := by
      rw [← Finset.card_union_of_disjoint hXY_disj]
      exact (Finset.card_le_card (Finset.union_subset
        (fun _ h => (Finset.mem_filter.1 h).1)
        (fun _ h => (Finset.mem_filter.1 h).1))).trans_eq (Finset.card_range n)
    have hY_pos : 1 ≤ Yidx.card := Finset.card_pos.2 ⟨i₀, hi₀Y⟩
    have hX_le_k : Xidx.card ≤ x.k := by omega
    have hk_le_erase : x.k ≤ ((Finset.range n).erase i₀).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_range.2 hi₀_lt), Finset.card_range]
      omega
    obtain ⟨Xidx', hXX', hX'sub, hX'card⟩ :=
      exists_superset_subset_card_eq hX_sub_erase hX_le_k hk_le_erase
    let X : Finset ℕ := Xidx'.image (fun j => V.getD j 0)
    let a : ℕ := V[i₀]'hi₀_lt
    have hinj_range : Set.InjOn (fun j => V.getD j 0) (Finset.range n : Set ℕ) := by
      intro j₁ hj₁ j₂ hj₂ heq
      dsimp only at heq
      rw [Finset.mem_coe, Finset.mem_range] at hj₁ hj₂
      rw [List.getD_eq_getElem _ _ hj₁, List.getD_eq_getElem _ _ hj₂] at heq
      exact (List.Nodup.getElem_inj_iff db.nodup_distinctAttrs).1 heq
    have hX'range : (Xidx' : Set ℕ) ⊆ (Finset.range n : Set ℕ) := fun j hj =>
      Finset.mem_of_mem_erase (hX'sub hj)
    have hXcard : X.card = x.k := by
      rw [Finset.card_image_of_injOn (hinj_range.mono hX'range), hX'card]
    have ha_not_X : a ∉ X := by
      simp only [X, Finset.mem_image]
      rintro ⟨j, hj, heq⟩
      have hj_erase := hX'sub hj
      have hj_lt : j < n := Finset.mem_range.1 (Finset.mem_of_mem_erase hj_erase)
      have hj_ne : j ≠ i₀ := (Finset.mem_erase.1 hj_erase).1
      rw [List.getD_eq_getElem _ _ hj_lt] at heq
      exact hj_ne ((List.Nodup.getElem_inj_iff db.nodup_distinctAttrs).1 heq)
    have hXsub : X ⊆ db.schema := by
      intro b hb
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hb
      have hj_lt : j < n := Finset.mem_range.1 (Finset.mem_of_mem_erase (hX'sub hj))
      rw [List.getD_eq_getElem _ _ hj_lt]
      exact RelDatabase.mem_schema.2 (List.getElem_mem hj_lt)
    have ha_in : a ∈ db.schema := RelDatabase.mem_schema.2 (List.getElem_mem hi₀_lt)
    refine ⟨X, a, ⟨hXsub, ha_in, fun r hr s hs hall => ?_⟩, ha_not_X, hXcard⟩
    by_contra hne_a
    let C := (2 * i₀ + 1, false) ::
      (((List.range n).filter fun j =>
        !decide (j = i₀) &&
          !decide (db.eval r (V.getD j 0) = db.eval s (V.getD j 0))).map fun j => (2 * j, true))
    have hC_mem : C ∈ (fdToWS2Formula db).clauses := by
      simp only [fdToWS2Formula, List.mem_cons, List.mem_append, List.mem_flatMap]
      refine Or.inr (Or.inr ⟨i₀, List.mem_range.2 hi₀_lt, r, RelDatabase.mem_rowSet.1 hr,
        s, RelDatabase.mem_rowSet.1 hs, ?_⟩)
      dsimp only [C, V, n]
      rw [List.getD_eq_getElem _ _ hi₀_lt]
      have hdec : decide (db.eval r db.distinctAttrs[i₀] = db.eval s db.distinctAttrs[i₀]) =
          false :=
        decide_eq_false hne_a
      rw [hdec]
      exact List.mem_singleton_self _
    obtain ⟨lit, hlit, hsat⟩ := hAsat C hC_mem
    rcases List.mem_cons.1 hlit with rfl | hlit'
    · simp [hi₀_A] at hsat
    · obtain ⟨j, hj_filt, rfl⟩ := List.mem_map.1 hlit'
      obtain ⟨hj_range, hj_cond⟩ := List.mem_filter.1 hj_filt
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hj_cond
      simp only [decide_eq_true_eq] at hsat
      have hjX' : j ∈ Xidx' := hXX' (Finset.mem_filter.2 ⟨Finset.mem_range.2
        (List.mem_range.1 hj_range), hsat⟩)
      have hbX : V.getD j 0 ∈ X := Finset.mem_image_of_mem _ hjX'
      exact hj_cond.2 (hall _ hbX)
  · rintro ⟨X, a, ⟨hXsub, ha_in, hfd⟩, haX, hXcard⟩
    have hain : a ∈ V := RelDatabase.mem_schema.1 ha_in
    let i₀ := V.idxOf a
    have hi₀_lt : i₀ < n := List.idxOf_lt_length_iff.2 hain
    have hVi₀ : V.getD i₀ 0 = a := by
      rw [List.getD_eq_getElem _ _ hi₀_lt, List.getElem_idxOf]
    let Xidx : Finset ℕ := X.image (fun b => V.idxOf b)
    have hinj_idx : Set.InjOn (fun b => V.idxOf b) (X : Set ℕ) := by
      intro b₁ hb₁ b₂ hb₂ heq
      have h1 : b₁ ∈ V := RelDatabase.mem_schema.1 (hXsub hb₁)
      have h2 : b₂ ∈ V := RelDatabase.mem_schema.1 (hXsub hb₂)
      have := congrArg (fun j => V.getD j 0) heq
      rwa [List.getD_eq_getElem _ _ (List.idxOf_lt_length_iff.2 h1), List.getElem_idxOf,
        List.getD_eq_getElem _ _ (List.idxOf_lt_length_iff.2 h2), List.getElem_idxOf] at this
    let A : Finset ℕ := insert (2 * i₀ + 1) (Xidx.image (2 * ·))
    have hnotMem : 2 * i₀ + 1 ∉ Xidx.image (2 * ·) := by
      simp only [Finset.mem_image, not_exists, not_and]
      intro j _ h; omega
    have hAcard : A.card = x.k + 1 := by
      rw [Finset.card_insert_of_notMem hnotMem,
        Finset.card_image_of_injective _ (fun _ _ h => by omega),
        Finset.card_image_of_injOn hinj_idx, hXcard, add_comm]
    refine ⟨A, ⟨?_, ?_⟩, hAcard⟩
    · intro v hv
      rw [WS2Formula.mem_varSet, hvar_iff]
      simp only [A, Xidx, Finset.mem_insert, Finset.mem_image] at hv
      rcases hv with rfl | ⟨_, ⟨b, hb, rfl⟩, rfl⟩
      · omega
      · have hbin : b ∈ V := RelDatabase.mem_schema.1 (hXsub hb)
        have : V.idxOf b < n := List.idxOf_lt_length_iff.2 hbin
        omega
    · intro C hC
      simp only [fdToWS2Formula, List.mem_cons, List.mem_append, List.mem_map,
        List.mem_flatMap] at hC
      rcases hC with rfl | ⟨i, hi, rfl⟩ | ⟨i, hi, r, hr, s, hs, hite⟩
      · exact ⟨(2 * i₀ + 1, true), List.mem_map.2 ⟨i₀, List.mem_range.2 hi₀_lt, rfl⟩,
          decide_eq_true (Finset.mem_insert_self _ _)⟩
      · by_cases hi_eq : i = i₀
        · subst hi_eq
          refine ⟨(2 * i₀, false), List.mem_cons_of_mem _ (List.mem_singleton_self _), ?_⟩
          rw [decide_eq_false_iff_not]
          rintro hmem
          rcases Finset.mem_insert.1 hmem with h1 | h2
          · omega
          · obtain ⟨j, hj, h2j⟩ := Finset.mem_image.1 h2
            obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hj
            have hjb : V.idxOf b = V.idxOf a := by omega
            have hba : b = a := by
              have h1 : b ∈ V := RelDatabase.mem_schema.1 (hXsub hb)
              have := congrArg (fun idx => V.getD idx 0) hjb
              rwa [List.getD_eq_getElem _ _ (List.idxOf_lt_length_iff.2 h1), List.getElem_idxOf,
                hVi₀] at this
            exact haX (hba ▸ hb)
        · refine ⟨(2 * i + 1, false), List.mem_cons_self, ?_⟩
          rw [decide_eq_false_iff_not]
          rintro hmem
          rcases Finset.mem_insert.1 hmem with h1 | h2
          · omega
          · obtain ⟨j, -, h2j⟩ := Finset.mem_image.1 h2; omega
      · split_ifs at hite with heq_a
        · cases hite
        simp only [List.mem_singleton] at hite
        subst hite
        simp only [decide_eq_true_eq] at heq_a
        by_cases hi_eq : i = i₀
        · subst hi_eq
          rw [hVi₀] at heq_a
          have hex : ∃ b ∈ X, db.eval r b ≠ db.eval s b := by
            by_contra! hall
            exact heq_a (hfd r (RelDatabase.mem_rowSet.2 hr) s (RelDatabase.mem_rowSet.2 hs) hall)
          obtain ⟨b, hb, hneb⟩ := hex
          have hbin : b ∈ V := RelDatabase.mem_schema.1 (hXsub hb)
          let j := V.idxOf b
          have hj_lt : j < n := List.idxOf_lt_length_iff.2 hbin
          have hVj : V.getD j 0 = b := by
            rw [List.getD_eq_getElem _ _ hj_lt, List.getElem_idxOf]
          have hji₀ : j ≠ i₀ := fun h => haX (by
            have hba := congrArg (fun idx => V.getD idx 0) h
            rw [hVj, hVi₀] at hba
            exact hba ▸ hb)
          refine ⟨(2 * j, true), List.mem_cons_of_mem _ (List.mem_map.2 ⟨j,
            List.mem_filter.2 ⟨List.mem_range.2 hj_lt, ?_⟩, rfl⟩), ?_⟩
          · rw [show db.distinctAttrs.getD j 0 = b from hVj]
            simp [hji₀, hneb]
          · rw [decide_eq_true_eq]
            exact Finset.mem_insert_of_mem
              (Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hb))
        · refine ⟨(2 * i + 1, false), List.mem_cons_self, ?_⟩
          rw [decide_eq_false_iff_not]
          rintro hmem
          rcases Finset.mem_insert.1 hmem with h1 | h2
          · omega
          · obtain ⟨j, -, h2j⟩ := Finset.mem_image.1 h2; omega

/-- **Lemma 8 (`lem:fd_to_ws2`)**: `FD` FPT-reduces to `WS2`. -/
theorem lem_fd_to_ws2 :
    FPTReducible encFDInstance encWS2Instance (·.k) (·.k) FD WS2 := by
  have hF_poly : ComputableInPolyTime fdToWS2Formula encRelDatabase encWS2Formula := by
    open scoped RelDatabase WS2Formula in
    have hV := RelDatabase.computableInPolyTime_distinctAttrs
    have hR := RelDatabase.computableInPolyTime_rows
    have hn : ComputableInPolyTime (fun db : RelDatabase => db.distinctAttrs.length)
        encRelDatabase encUnary := by fun_prop
    have htail : ComputableInPolyTime
        (fun db : RelDatabase => List.range (2 * db.distinctAttrs.length))
        encRelDatabase (encList encNat) :=
      computableInPolyTime_unaryList_to_natList (by fun_prop)
    have hcRhs : ComputableInPolyTime
        (fun db : RelDatabase => (List.range db.distinctAttrs.length).map
          fun i => ((2 * i + 1, true) : ℕ × Bool))
        encRelDatabase (encList (encPair encNat encBool)) := by
      refine (ComputableInPolyTime.range.comp hn).mapWithInput ?_
      exact (ComputableInPolyTime.unary_to_binary.comp (by fun_prop)).prod
        (ComputableInPolyTime.const (encOut := encBool) true)
    have hcDisj : ComputableInPolyTime
        (fun db : RelDatabase => (List.range db.distinctAttrs.length).map
          fun i => ([((2 * i + 1, false) : ℕ × Bool), (2 * i, false)]))
        encRelDatabase (encList (encList (encPair encNat encBool))) := by
      refine (ComputableInPolyTime.range.comp hn).mapWithInput ?_
      have h1 := (ComputableInPolyTime.unary_to_binary.comp
        (by fun_prop : ComputableInPolyTime (fun p : RelDatabase × ℕ => 2 * p.2 + 1)
          (encPair encRelDatabase encUnary) encUnary)).prod
        (ComputableInPolyTime.const (encOut := encBool) false)
      have h2 := (ComputableInPolyTime.unary_to_binary.comp
        (by fun_prop : ComputableInPolyTime (fun p : RelDatabase × ℕ => 2 * p.2)
          (encPair encRelDatabase encUnary) encUnary)).prod
        (ComputableInPolyTime.const (encOut := encBool) false)
      exact .cons' h1 (.cons' h2 (.const []))
    have hgetV : ∀ {γ : Type} {encG : γ ↪ List Bool} {dbf : γ → RelDatabase} {jf : γ → ℕ},
        ComputableInPolyTime dbf encG encRelDatabase →
        ComputableInPolyTime jf encG encUnary →
        ComputableInPolyTime (fun q => (dbf q).distinctAttrs.getD (jf q) 0) encG encNat :=
      fun hd hj => ComputableInPolyTime.listGetDWithInput (hV.comp hd) hj 0
    have hcFD : ComputableInPolyTime
        (fun db : RelDatabase => (List.range db.distinctAttrs.length).flatMap fun i =>
          let a := db.distinctAttrs.getD i 0
          db.rows.flatMap fun r =>
            db.rows.flatMap fun s =>
              if decide (db.eval r a = db.eval s a) then []
              else
                [(2 * i + 1, false) ::
                  (((List.range db.distinctAttrs.length).filter fun j =>
                    !decide (j = i) &&
                      !decide (db.eval r (db.distinctAttrs.getD j 0) =
                        db.eval s (db.distinctAttrs.getD j 0))).map
                        fun j => (2 * j, true))])
        encRelDatabase (encList (encList (encPair encNat encBool))) := by
      refine (ComputableInPolyTime.range.comp hn).flatMapWithInput ?_
      refine (hR.comp (ComputableInPolyTime.fst _ _)).flatMapWithInput ?_
      have hp2_db : ComputableInPolyTime
          (fun p : (RelDatabase × ℕ) × List ℕ => p.1.1)
          (encPair (encPair encRelDatabase encUnary) (encList encNat)) encRelDatabase :=
        (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
      refine (hR.comp hp2_db).flatMapWithInput ?_
      let encQ :=
        encPair (encPair (encPair encRelDatabase encUnary) (encList encNat)) (encList encNat)
      let encZ := encPair encQ encUnary
      have hq_db : ComputableInPolyTime
          (fun q : ((RelDatabase × ℕ) × List ℕ) × List ℕ => q.1.1.1) encQ encRelDatabase :=
        hp2_db.comp (ComputableInPolyTime.fst _ _)
      have hq_i : ComputableInPolyTime
          (fun q : ((RelDatabase × ℕ) × List ℕ) × List ℕ => q.1.1.2) encQ encUnary :=
        (ComputableInPolyTime.snd _ _).comp
          ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
      have hq_r : ComputableInPolyTime
          (fun q : ((RelDatabase × ℕ) × List ℕ) × List ℕ => q.1.2) encQ (encList encNat) :=
        (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
      have hq_s : ComputableInPolyTime
          (fun q : ((RelDatabase × ℕ) × List ℕ) × List ℕ => q.2) encQ (encList encNat) :=
        ComputableInPolyTime.snd _ _
      have ha_val := hgetV hq_db hq_i
      have hev_qr := RelDatabase.computableInPolyTime_eval hq_db hq_r ha_val
      have hev_qs := RelDatabase.computableInPolyTime_eval hq_db hq_s ha_val
      refine ComputableInPolyTime.ite' (ComputableInPolyTime.decide_eq' hev_qr hev_qs)
        (.const []) (.cons' ?_ (.const []))
      have hhead := (ComputableInPolyTime.unary_to_binary.comp
        (by fun_prop : ComputableInPolyTime
          (fun q : ((RelDatabase × ℕ) × List ℕ) × List ℕ => 2 * q.1.1.2 + 1) encQ encUnary)).prod
        (ComputableInPolyTime.const (encOut := encBool) false)
      refine .cons' hhead ?_
      have hz_db : ComputableInPolyTime
          (fun z : (((RelDatabase × ℕ) × List ℕ) × List ℕ) × ℕ => z.1.1.1.1)
          encZ encRelDatabase :=
        hq_db.comp (ComputableInPolyTime.fst _ _)
      have hz_i : ComputableInPolyTime
          (fun z : (((RelDatabase × ℕ) × List ℕ) × List ℕ) × ℕ => z.1.1.1.2) encZ encUnary :=
        hq_i.comp (ComputableInPolyTime.fst _ _)
      have hz_r : ComputableInPolyTime
          (fun z : (((RelDatabase × ℕ) × List ℕ) × List ℕ) × ℕ => z.1.1.2)
          encZ (encList encNat) :=
        hq_r.comp (ComputableInPolyTime.fst _ _)
      have hz_s : ComputableInPolyTime
          (fun z : (((RelDatabase × ℕ) × List ℕ) × List ℕ) × ℕ => z.1.2)
          encZ (encList encNat) :=
        hq_s.comp (ComputableInPolyTime.fst _ _)
      have hz_j : ComputableInPolyTime
          (fun z : (((RelDatabase × ℕ) × List ℕ) × List ℕ) × ℕ => z.2) encZ encUnary :=
        ComputableInPolyTime.snd _ _
      refine (ComputableInPolyTime.filterWithInput
        ((ComputableInPolyTime.range.comp hn).comp hq_db) ?_).mapWithInput ?_
      · have hj_val := hgetV hz_db hz_j
        have hev_zr := RelDatabase.computableInPolyTime_eval hz_db hz_r hj_val
        have hev_zs := RelDatabase.computableInPolyTime_eval hz_db hz_s hj_val
        have hdeq1 := ComputableInPolyTime.decide_eq' hz_j hz_i
        have hdeq2 := ComputableInPolyTime.decide_eq' hev_zr hev_zs
        exact ComputableInPolyTime.bool_and'
          ((by fun_prop : ComputableInPolyTime Bool.not encBool encBool).comp hdeq1)
          ((by fun_prop : ComputableInPolyTime Bool.not encBool encBool).comp hdeq2)
      · exact (ComputableInPolyTime.unary_to_binary.comp
          (by fun_prop : ComputableInPolyTime
            (fun z : (((RelDatabase × ℕ) × List ℕ) × List ℕ) × ℕ => 2 * z.2) encZ encUnary)).prod
          (ComputableInPolyTime.const (encOut := encBool) true)
    unfold fdToWS2Formula
    exact encWS2Formula_mk_polyTime (.const 0) htail
      (ComputableInPolyTime.cons' hcRhs (hcDisj.listAppend' hcFD))
  have hpoly : ComputableInPolyTime fdToWS2 encFDInstance encWS2Instance := by
    open scoped FDInstance WS2Instance in
    unfold fdToWS2
    fun_prop
  exact FPTReducible.of_computableInPolyTime hpoly (h := fun k => k + 1)
    (fun _ => le_rfl) fun x => (fdToWS2_mem_WS2_iff x).symm

/-! ### At-most-`k` FD variants and Theorem 1 (`thm:unique_fd_W[2]`) -/

private def hasNontrivialFDFor (db : RelDatabase) (a : ℕ) : Bool :=
  db.rows.all fun r => db.rows.all fun s =>
    !((db.distinctAttrs.filter fun b => !decide (b = a)).all fun b =>
        decide (db.eval r b = db.eval s b)) ||
      decide (db.eval r a = db.eval s a)

private theorem computableInPolyTime_hasNontrivialFDFor {γ : Type} {encIn : γ ↪ List Bool}
    {dbf : γ → RelDatabase} {af : γ → ℕ}
    (hdb : ComputableInPolyTime dbf encIn encRelDatabase)
    (ha : ComputableInPolyTime af encIn encNat) :
    ComputableInPolyTime (fun x => hasNontrivialFDFor (dbf x) (af x)) encIn encBool := by
  have hV := RelDatabase.computableInPolyTime_distinctAttrs.comp hdb
  have hR := RelDatabase.computableInPolyTime_rows.comp hdb
  unfold hasNontrivialFDFor
  polytime

private theorem hasNontrivialFDFor_eq_true_iff {db : RelDatabase} {a : ℕ} (ha : a ∈ db.schema) :
    hasNontrivialFDFor db a = true ↔ db.HoldsFD (db.schema.erase a) a := by
  simp only [hasNontrivialFDFor, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    List.all_eq_false, decide_eq_true_eq, RelDatabase.holdsFD_iff, Finset.erase_subset, ha,
    true_and]
  constructor
  · intro h r hr s hs hall
    rcases h r (RelDatabase.mem_rowSet.1 hr) s (RelDatabase.mem_rowSet.1 hs) with
      ⟨b, hb_filt, hne⟩ | heq
    · exfalso
      obtain ⟨hbin, hba⟩ := List.mem_filter.1 hb_filt
      simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hba
      exact hne (hall b (Finset.mem_erase.2 ⟨hba, RelDatabase.mem_schema.2 hbin⟩))
    · exact heq
  · intro hfd r hr s hs
    by_cases hall : ∀ b ∈ db.schema.erase a, db.eval r b = db.eval s b
    · exact Or.inr (hfd r (RelDatabase.mem_rowSet.2 hr) s (RelDatabase.mem_rowSet.2 hs) hall)
    · push Not at hall
      obtain ⟨b, hb, hne⟩ := hall
      obtain ⟨hba, hbS⟩ := Finset.mem_erase.1 hb
      exact Or.inl ⟨b, List.mem_filter.2 ⟨RelDatabase.mem_schema.1 hbS, by simp [hba]⟩, hne⟩

/-- FPT-reduction from `FDFixedAtMost` (`|X| ≤ k`) to `FDFixed` (`|X| = k`). -/
theorem fptReducible_FDFixedAtMost_FDFixed :
    FPTReducible encFDFixedInstance encFDFixedInstance (·.k) (·.k) FDFixedAtMost FDFixed := by
  let yesInst : FDFixedInstance := ⟨⟨⟨0, [], []⟩, 0⟩, 0⟩
  let noInst : FDFixedInstance := ⟨⟨⟨0, [], [[0], [1]]⟩, 0⟩, 0⟩
  have hyes : yesInst ∈ FDFixed := by
    refine ⟨∅, ⟨by simp, by decide, ?_⟩, Finset.notMem_empty _, rfl⟩
    have hemp : yesInst.input.db.rowSet = ∅ := by decide
    intro r hr; rw [hemp] at hr; exact absurd hr (Finset.notMem_empty r)
  have hno : noInst ∉ FDFixed := by
    rintro ⟨X, ⟨hX, -, hfd⟩, haX, hcard⟩
    have hXemp : X = ∅ := Finset.card_eq_zero.1 hcard
    subst hXemp
    have hr0 : [0] ∈ noInst.input.db.rowSet := by decide
    have hr1 : [1] ∈ noInst.input.db.rowSet := by decide
    have heq := hfd [0] hr0 [1] hr1 (by simp)
    exact absurd heq (by decide)
  let red : FDFixedInstance → FDFixedInstance := fun x =>
    if !decide (x.input.db.distinctAttrs.length ≤ x.k) then x
    else if hasNontrivialFDFor x.input.db x.input.rhs then yesInst
    else noInst
  have hpoly : ComputableInPolyTime red encFDFixedInstance encFDFixedInstance := by
    open scoped FDFixedInstance FDFixedInput in
    have hdb : ComputableInPolyTime (fun x : FDFixedInstance => x.input.db)
        encFDFixedInstance encRelDatabase := by fun_prop
    have hV := RelDatabase.computableInPolyTime_distinctAttrs.comp hdb
    have hrhs := FDFixedInput.computableInPolyTime_rhs.comp
      (by fun_prop : ComputableInPolyTime FDFixedInstance.input encFDFixedInstance encFDFixedInput)
    have hlen : ComputableInPolyTime (fun x : FDFixedInstance => x.input.db.distinctAttrs.length)
        encFDFixedInstance encNat :=
      ComputableInPolyTime.unary_to_binary.comp (by fun_prop)
    have hhas := computableInPolyTime_hasNontrivialFDFor hdb hrhs
    have hcond : ComputableInPolyTime
        (fun x : FDFixedInstance => !decide (x.input.db.distinctAttrs.length ≤ x.k))
        encFDFixedInstance encBool := by polytime
    unfold red
    exact ComputableInPolyTime.ite' hcond .id'
      (ComputableInPolyTime.ite' hhas (.const yesInst) (.const noInst))
  refine FPTReducible.of_computableInPolyTime hpoly (h := id)
    (fun x => by dsimp only [red]; split_ifs <;> simp [yesInst, noInst]) fun x => ?_
  dsimp only [red]
  have hcard_sch : x.input.db.schema.card = x.input.db.distinctAttrs.length :=
    List.toFinset_card_of_nodup x.input.db.nodup_distinctAttrs
  have ha := x.input.rhs_mem_schema
  split_ifs with hlt hhas
  · simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_le] at hlt
    simp only [mem_FDFixedAtMost, mem_FDFixed]
    refine ⟨?_, fun ⟨X, h1, h2, h3⟩ => ⟨X, h1, h2, h3.le⟩⟩
    rintro ⟨X, hfd, haX, hle⟩
    have hXerase : X ⊆ x.input.db.schema.erase x.input.rhs := fun b hb =>
      Finset.mem_erase.2 ⟨fun h => haX (h ▸ hb), hfd.1 hb⟩
    have herase_card : (x.input.db.schema.erase x.input.rhs).card =
        x.input.db.distinctAttrs.length - 1 := by
      rw [Finset.card_erase_of_mem ha, hcard_sch]
    obtain ⟨X', hXX', hX'sub, hX'card⟩ :=
      exists_superset_subset_card_eq hXerase hle (by omega)
    exact ⟨X', hfd.mono hXX' (hX'sub.trans (Finset.erase_subset _ _)),
      fun h => (Finset.mem_erase.1 (hX'sub h)).1 rfl, hX'card⟩
  · refine iff_of_true ?_ hyes
    have hfd_max := (hasNontrivialFDFor_eq_true_iff ha).1 hhas
    have hge : x.input.db.distinctAttrs.length ≤ x.k := by simpa using hlt
    refine ⟨x.input.db.schema.erase x.input.rhs, hfd_max, Finset.notMem_erase _ _, ?_⟩
    rw [Finset.card_erase_of_mem ha, hcard_sch]; omega
  · refine iff_of_false ?_ hno
    rintro ⟨X, hfd, haX, _⟩
    have hXerase : X ⊆ x.input.db.schema.erase x.input.rhs := fun b hb =>
      Finset.mem_erase.2 ⟨fun h => haX (h ▸ hb), hfd.1 hb⟩
    exact hhas ((hasNontrivialFDFor_eq_true_iff ha).2
      (hfd.mono hXerase (Finset.erase_subset _ _)))

/-- FPT-reduction from `Unique` to `FDFixedAtMost`. -/
theorem fptReducible_Unique_FDFixedAtMost :
    FPTReducible encUniqueInstance encFDFixedInstance (·.k) (·.k) Unique FDFixedAtMost := by
  let noInst : FDFixedInstance := ⟨⟨⟨0, [], [[0], [1]]⟩, 0⟩, 0⟩
  have hno : noInst ∉ FDFixedAtMost := by
    rintro ⟨X, ⟨hX, -, hfd⟩, haX, _⟩
    have hsch : noInst.input.db.schema = {0} := by decide
    have hrhs0 : noInst.input.rhs = 0 := by decide
    have hXemp : X = ∅ := by
      ext b; simp only [Finset.notMem_empty, iff_false]
      intro hb; have hb0 := Finset.mem_singleton.1 (hsch ▸ hX hb)
      rw [hb0, ← hrhs0] at hb
      exact haX hb
    subst hXemp
    have hr0 : [0] ∈ noInst.input.db.rowSet := by decide
    have hr1 : [1] ∈ noInst.input.db.rowSet := by decide
    exact absurd (hfd [0] hr0 [1] hr1 (by simp)) (by decide)
  let red : UniqueInstance → FDFixedInstance := fun x =>
    if decide (x.k ≤ x.db.distinctAttrs.length) then ⟨uniqueToFDFixedInput x.db, x.k⟩
    else noInst
  have hpoly : ComputableInPolyTime red encUniqueInstance encFDFixedInstance := by
    open scoped UniqueInstance FDFixedInstance in
    have hV := RelDatabase.computableInPolyTime_distinctAttrs.comp
      (by fun_prop : ComputableInPolyTime UniqueInstance.db encUniqueInstance encRelDatabase)
    have hlen : ComputableInPolyTime (fun x : UniqueInstance => x.db.distinctAttrs.length)
        encUniqueInstance encNat :=
      ComputableInPolyTime.unary_to_binary.comp (by fun_prop)
    have hu := computableInPolyTime_uniqueToFDFixedInput
    have hcond : ComputableInPolyTime
        (fun x : UniqueInstance => decide (x.k ≤ x.db.distinctAttrs.length))
        encUniqueInstance encBool := by polytime
    unfold red
    exact ComputableInPolyTime.ite' hcond
      (encFDFixedInstance_mk_polyTime (hu.comp (by fun_prop)) (by fun_prop))
      (.const noInst)
  refine FPTReducible.of_computableInPolyTime hpoly (h := id)
    (fun x => by dsimp only [red]; split_ifs <;> simp [noInst]) fun x => ?_
  dsimp only [red]
  have hcard_sch : x.db.schema.card = x.db.distinctAttrs.length :=
    List.toFinset_card_of_nodup x.db.nodup_distinctAttrs
  split_ifs with hle
  · rw [decide_eq_true_eq] at hle
    simp only [mem_Unique, mem_FDFixedAtMost, uniqueToFDFixedInput_rhs,
      uniqueToFDFixedInput_db]
    constructor
    · rintro ⟨U, hU, hcard⟩
      obtain ⟨hfd, haU⟩ := (holdsFD_uniqueToFDFixedDB_iff x.db U).2 hU
      exact ⟨U, hfd, haU, hcard.le⟩
    · rintro ⟨X, hfd, haX, hXle⟩
      have hU := (holdsFD_uniqueToFDFixedDB_iff x.db X).1 ⟨hfd, haX⟩
      obtain ⟨U', hXU', hU'sub, hU'card⟩ :=
        exists_superset_subset_card_eq hU.1 hXle (by omega)
      refine ⟨U', ⟨hU'sub, fun r hr s hs hall =>
        hU.2 r hr s hs fun b hb => hall b (hXU' hb)⟩, hU'card⟩
  · refine iff_of_false ?_ hno
    rintro ⟨U, hU, hcard⟩
    have := Finset.card_le_card hU.1
    rw [hcard, hcard_sch] at this
    exact hle (decide_eq_true this)

/-- FPT-reduction from `FDAtMost` (`|X| ≤ k`) to `FD` (`|X| = k`). -/
theorem fptReducible_FDAtMost_FD :
    FPTReducible encFDInstance encFDInstance (·.k) (·.k) FDAtMost FD := by
  let yesInst : FDInstance := ⟨⟨0, [], []⟩, 0⟩
  let noInst : FDInstance := ⟨⟨0, [], [[0], [1]]⟩, 0⟩
  have hyes : yesInst ∈ FD := by
    refine ⟨∅, 0, ⟨by simp, by decide, ?_⟩, Finset.notMem_empty 0, rfl⟩
    have hemp : yesInst.db.rowSet = ∅ := by decide
    intro r hr; rw [hemp] at hr; exact absurd hr (Finset.notMem_empty r)
  have hno : noInst ∉ FD := by
    rintro ⟨X, a, ⟨hX, ha, hfd⟩, haX, hcard⟩
    have hXemp : X = ∅ := Finset.card_eq_zero.1 hcard
    subst hXemp
    have hsch : noInst.db.schema = {0} := by decide
    have ha0 : a = 0 := Finset.mem_singleton.1 (hsch ▸ ha)
    subst ha0
    have hr0 : [0] ∈ noInst.db.rowSet := by decide
    have hr1 : [1] ∈ noInst.db.rowSet := by decide
    exact absurd (hfd [0] hr0 [1] hr1 (by simp)) (by decide)
  let red : FDInstance → FDInstance := fun x =>
    if !decide (x.db.distinctAttrs.length ≤ x.k) then x
    else if x.db.distinctAttrs.any (hasNontrivialFDFor x.db) then yesInst
    else noInst
  have hpoly : ComputableInPolyTime red encFDInstance encFDInstance := by
    open scoped FDInstance in
    have hdb : ComputableInPolyTime FDInstance.db encFDInstance encRelDatabase := by fun_prop
    have hV := RelDatabase.computableInPolyTime_distinctAttrs.comp hdb
    have hlen : ComputableInPolyTime (fun x : FDInstance => x.db.distinctAttrs.length)
        encFDInstance encNat :=
      ComputableInPolyTime.unary_to_binary.comp (by fun_prop)
    have hany : ComputableInPolyTime
        (fun x : FDInstance => x.db.distinctAttrs.any (hasNontrivialFDFor x.db))
        encFDInstance encBool :=
      hV.anyWithInput (computableInPolyTime_hasNontrivialFDFor
        (hdb.comp (ComputableInPolyTime.fst _ _)) (ComputableInPolyTime.snd _ _))
    have hcond : ComputableInPolyTime
        (fun x : FDInstance => !decide (x.db.distinctAttrs.length ≤ x.k))
        encFDInstance encBool := by polytime
    unfold red
    exact ComputableInPolyTime.ite' hcond .id'
      (ComputableInPolyTime.ite' hany (.const yesInst) (.const noInst))
  refine FPTReducible.of_computableInPolyTime hpoly (h := id)
    (fun x => by dsimp only [red]; split_ifs <;> simp [yesInst, noInst]) fun x => ?_
  dsimp only [red]
  have hcard_sch : x.db.schema.card = x.db.distinctAttrs.length :=
    List.toFinset_card_of_nodup x.db.nodup_distinctAttrs
  split_ifs with hlt hany
  · simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_le] at hlt
    simp only [mem_FDAtMost, mem_FD]
    refine ⟨?_, fun ⟨X, a, h1, h2, h3⟩ => ⟨X, a, h1, h2, h3.le⟩⟩
    rintro ⟨X, a, hfd, haX, hle⟩
    have hXerase : X ⊆ x.db.schema.erase a := fun b hb =>
      Finset.mem_erase.2 ⟨fun h => haX (h ▸ hb), hfd.1 hb⟩
    have herase_card : (x.db.schema.erase a).card = x.db.distinctAttrs.length - 1 := by
      rw [Finset.card_erase_of_mem hfd.2.1, hcard_sch]
    obtain ⟨X', hXX', hX'sub, hX'card⟩ :=
      exists_superset_subset_card_eq hXerase hle (by omega)
    exact ⟨X', a, hfd.mono hXX' (hX'sub.trans (Finset.erase_subset _ _)),
      fun h => (Finset.mem_erase.1 (hX'sub h)).1 rfl, hX'card⟩
  · refine iff_of_true ?_ hyes
    obtain ⟨a, hain, hhas⟩ := List.any_eq_true.1 hany
    have ha : a ∈ x.db.schema := RelDatabase.mem_schema.2 hain
    have hfd_max := (hasNontrivialFDFor_eq_true_iff ha).1 hhas
    have hge : x.db.distinctAttrs.length ≤ x.k := by simpa using hlt
    refine ⟨x.db.schema.erase a, a, hfd_max, Finset.notMem_erase _ _, ?_⟩
    rw [Finset.card_erase_of_mem ha, hcard_sch]; omega
  · refine iff_of_false ?_ hno
    rintro ⟨X, a, hfd, haX, _⟩
    have hXerase : X ⊆ x.db.schema.erase a := fun b hb =>
      Finset.mem_erase.2 ⟨fun h => haX (h ▸ hb), hfd.1 hb⟩
    have htrue := (hasNontrivialFDFor_eq_true_iff hfd.2.1).2
      (hfd.mono hXerase (Finset.erase_subset _ _))
    exact hany (List.any_eq_true.2 ⟨a, RelDatabase.mem_schema.1 hfd.2.1, htrue⟩)

/-- FPT-reduction from `FDFixed` to `FDAtMost`. -/
theorem fptReducible_FDFixed_FDAtMost :
    FPTReducible encFDFixedInstance encFDInstance (·.k) (·.k) FDFixed FDAtMost := by
  let noInst : FDInstance := ⟨⟨0, [], [[0], [1]]⟩, 0⟩
  have hno : noInst ∉ FDAtMost := by
    rintro ⟨X, a, ⟨hX, ha, hfd⟩, haX, _⟩
    have hsch : noInst.db.schema = {0} := by decide
    have ha0 : a = 0 := Finset.mem_singleton.1 (hsch ▸ ha)
    subst ha0
    have hXemp : X = ∅ := by
      ext b; simp only [Finset.notMem_empty, iff_false]
      intro hb; exact haX (Finset.mem_singleton.1 (hsch ▸ hX hb) ▸ hb)
    subst hXemp
    have hr0 : [0] ∈ noInst.db.rowSet := by decide
    have hr1 : [1] ∈ noInst.db.rowSet := by decide
    exact absurd (hfd [0] hr0 [1] hr1 (by simp)) (by decide)
  let red : FDFixedInstance → FDInstance := fun x =>
    if !decide (x.input.db.distinctAttrs.length ≤ x.k) then fdfixedToFD x
    else noInst
  have hpoly : ComputableInPolyTime red encFDFixedInstance encFDInstance := by
    open scoped FDFixedInstance FDInstance in
    have hV := RelDatabase.computableInPolyTime_distinctAttrs.comp
      (by fun_prop : ComputableInPolyTime (fun x : FDFixedInstance => x.input.db)
        encFDFixedInstance encRelDatabase)
    have hlen : ComputableInPolyTime (fun x : FDFixedInstance => x.input.db.distinctAttrs.length)
        encFDFixedInstance encNat :=
      ComputableInPolyTime.unary_to_binary.comp (by fun_prop)
    have hcond : ComputableInPolyTime
        (fun x : FDFixedInstance => !decide (x.input.db.distinctAttrs.length ≤ x.k))
        encFDFixedInstance encBool := by polytime
    unfold red
    exact ComputableInPolyTime.ite' hcond computableInPolyTime_fdfixedToFD (.const noInst)
  refine FPTReducible.of_computableInPolyTime hpoly (h := id)
    (fun x => by dsimp only [red]; split_ifs <;> simp [noInst]) fun x => ?_
  dsimp only [red]
  have hcard_sch : x.input.db.schema.card = x.input.db.distinctAttrs.length :=
    List.toFinset_card_of_nodup x.input.db.nodup_distinctAttrs
  split_ifs with hlt
  · simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_le] at hlt
    rw [← fdfixedToFD_mem_FD_iff]
    have hsch_eq : (fdfixedToFD x).db.schema = x.input.db.schema := fdfixedToFD_db_schema x
    simp only [mem_FD, mem_FDAtMost]
    refine ⟨fun ⟨X, a, h1, h2, h3⟩ => ⟨X, a, h1, h2, h3.le⟩, ?_⟩
    rintro ⟨X, a, hfd, haX, hle⟩
    have hXerase : X ⊆ (fdfixedToFD x).db.schema.erase a := fun b hb =>
      Finset.mem_erase.2 ⟨fun h => haX (h ▸ hb), hfd.1 hb⟩
    have herase_card : ((fdfixedToFD x).db.schema.erase a).card =
        x.input.db.distinctAttrs.length - 1 := by
      rw [Finset.card_erase_of_mem hfd.2.1, hsch_eq, hcard_sch]
    obtain ⟨X', hXX', hX'sub, hX'card⟩ :=
      exists_superset_subset_card_eq hXerase hle
        (by rw [herase_card, fdfixedToFD_k]; omega)
    exact ⟨X', a, hfd.mono hXX' (hX'sub.trans (Finset.erase_subset _ _)),
      fun h => (Finset.mem_erase.1 (hX'sub h)).1 rfl, hX'card⟩
  · refine iff_of_false ?_ hno
    rintro ⟨X, hfd, haX, hcard⟩
    have hXerase : X ⊆ x.input.db.schema.erase x.input.rhs := fun b hb =>
      Finset.mem_erase.2 ⟨fun h => haX (h ▸ hb), hfd.1 hb⟩
    have := Finset.card_le_card hXerase
    rw [Finset.card_erase_of_mem x.input.rhs_mem_schema, hcard, hcard_sch] at this
    have hpos : 1 ≤ x.input.db.distinctAttrs.length :=
      hcard_sch ▸ Finset.card_pos.2 x.input.db.schema_nonempty
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_not] at hlt
    omega

/-- **`Unique` belongs to `W[2]`**. -/
theorem Unique_mem_W2 : Unique ∈ W 2 encUniqueInstance (·.k) :=
  (lem_unique_to_fd.trans lem_fd_to_ws2).mem_W WS2_mem_W

/-- **`Unique` is `W[2]`-hard**. -/
theorem Unique_wHard2 : WHard 2 encUniqueInstance (·.k) Unique :=
  HittingSet_wHard.trans lem_hs_to_unique

/-- **`FDFixed` belongs to `W[2]`**. -/
theorem FDFixed_mem_W2 : FDFixed ∈ W 2 encFDFixedInstance (·.k) :=
  (lem_fdfixed_to_fd.trans lem_fd_to_ws2).mem_W WS2_mem_W

/-- **`FDFixed` is `W[2]`-hard**. -/
theorem FDFixed_wHard2 : WHard 2 encFDFixedInstance (·.k) FDFixed :=
  Unique_wHard2.trans lem_unique_to_fdfixed

/-- **`FD` belongs to `W[2]`**. -/
theorem FD_mem_W2 : FD ∈ W 2 encFDInstance (·.k) :=
  lem_fd_to_ws2.mem_W WS2_mem_W

/-- **`FD` is `W[2]`-hard**. -/
theorem FD_wHard2 : WHard 2 encFDInstance (·.k) FD :=
  FDFixed_wHard2.trans lem_fdfixed_to_fd

/-- **`FDFixedAtMost` belongs to `W[2]`**. -/
theorem FDFixedAtMost_mem_W2 : FDFixedAtMost ∈ W 2 encFDFixedInstance (·.k) :=
  fptReducible_FDFixedAtMost_FDFixed.mem_W FDFixed_mem_W2

/-- **`FDFixedAtMost` is `W[2]`-hard**. -/
theorem FDFixedAtMost_wHard2 : WHard 2 encFDFixedInstance (·.k) FDFixedAtMost :=
  Unique_wHard2.trans fptReducible_Unique_FDFixedAtMost

/-- **`FDAtMost` belongs to `W[2]`**. -/
theorem FDAtMost_mem_W2 : FDAtMost ∈ W 2 encFDInstance (·.k) :=
  fptReducible_FDAtMost_FD.mem_W FD_mem_W2

/-- **`FDAtMost` is `W[2]`-hard**. -/
theorem FDAtMost_wHard2 : WHard 2 encFDInstance (·.k) FDAtMost :=
  FDFixed_wHard2.trans fptReducible_FDFixed_FDAtMost

/-- **Theorem 1 (`thm:unique_fd_W[2]`)**: Detecting a unique column combination of size `k` and
detecting a valid non-trivial functional dependency with left-hand side of size `k` (or at most
`k`), both with arbitrary right-hand side and with a fixed right-hand side given in the input, are
all `W[2]`-complete when parameterized by `k`. -/
theorem thm_unique_fd_W2 :
    (Unique ∈ W 2 encUniqueInstance (·.k) ∧ WHard 2 encUniqueInstance (·.k) Unique) ∧
    (FDFixed ∈ W 2 encFDFixedInstance (·.k) ∧ WHard 2 encFDFixedInstance (·.k) FDFixed) ∧
    (FD ∈ W 2 encFDInstance (·.k) ∧ WHard 2 encFDInstance (·.k) FD) ∧
    (FDFixedAtMost ∈ W 2 encFDFixedInstance (·.k) ∧
      WHard 2 encFDFixedInstance (·.k) FDFixedAtMost) ∧
    (FDAtMost ∈ W 2 encFDInstance (·.k) ∧ WHard 2 encFDInstance (·.k) FDAtMost) :=
  ⟨⟨Unique_mem_W2, Unique_wHard2⟩,
   ⟨FDFixed_mem_W2, FDFixed_wHard2⟩,
   ⟨FD_mem_W2, FD_wHard2⟩,
   ⟨FDFixedAtMost_mem_W2, FDFixedAtMost_wHard2⟩,
   ⟨FDAtMost_mem_W2, FDAtMost_wHard2⟩⟩

/-! ### Non-degenerate intended-domain witness (modeled on Figure 1 of `arXiv:2103.13331`) -/

/-- Non-degenerate 4-row, 5-attribute relational database witness verifying joint satisfiability of
UCCs and FDs of size `2` without size-`1` solutions. -/
theorem figure1_style_ucc_fd_witness :
    ∃ db : RelDatabase,
      db.schema.card = 5 ∧ db.rowSet.card = 4 ∧
      (⟨db, 2⟩ : UniqueInstance) ∈ Unique ∧
      (⟨db, 1⟩ : UniqueInstance) ∉ Unique ∧
      (⟨⟨db, 4⟩, 2⟩ : FDFixedInstance) ∈ FDFixed ∧
      (⟨db, 2⟩ : FDInstance) ∈ FD := by
  let db : RelDatabase :=
    ⟨0, [1, 2, 3, 4],
      [[1, 1, 1, 1, 10],
       [1, 2, 1, 2, 20],
       [2, 1, 2, 1, 20],
       [2, 2, 1, 1, 30]]⟩
  refine ⟨db, by decide, by decide, ?_, ?_, ?_, ?_⟩
  · refine ⟨{0, 1}, ?_, by decide⟩
    decide
  · rintro ⟨U, hU, hcard⟩
    have hnone : ∀ S ∈ db.schema.powersetCard 1, !decide (db.IsUCC S) = true := by decide
    have hmem : U ∈ db.schema.powersetCard 1 := Finset.mem_powersetCard.2 ⟨hU.1, hcard⟩
    have hbad := hnone U hmem
    simp [hU] at hbad
  · refine ⟨{0, 1}, ?_, by decide, by decide⟩
    change db.HoldsFD {0, 1} (⟨db, 4⟩ : FDFixedInput).rhs
    decide
  · refine ⟨{0, 1}, 4, ?_, by decide, by decide⟩
    decide

end Papers.arxiv_2103_13331
