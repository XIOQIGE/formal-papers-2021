module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Katrin Casel, Markus L. Schmid,
   "Fine-Grained Complexity of Regular Path Queries", arXiv:2101.01945,
   https://arxiv.org/abs/2101.01945, DOI: https://doi.org/10.46298/lmcs-19(4:15)2023. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_01945.EnumUpperDynamicPrep

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 6 (Theorem 6.1 Initialization Phase: `dynEnumInit` & `DynEnumCursorInv`)

Completes the `O(|D'| |q|)` initialization routine `dynEnumInit` for **Theorem 6.1**:
runs `dynCSRBuildProg`, invokes `buildProductCSRProg` via `RAMProg.embedSub`, reverses the product
graph via `reverseCSRProg`, performs a backward `bfsTagProg` from all `(j, 1)` targets, compacts
the active source rows into `bank 14`, and establishes `DynEnumCursorInv D' q`.
-/

namespace Papers.arxiv_2101_01945

public section

/-- Unembedded product-graph CSR builder program for `dynEnumInit`. -/
@[expose] def dynProdProg : RAMProg :=
  buildProductCSRProg 0 1 2 3 4 5 10 10 11 12 13 14 15 1 2

/-- Embedded `buildProductCSRProg` invocation for `dynEnumInit` (register offset `50`, slice `100`,
input banks in registers `44..47` and lengths in registers `40..43`, fallback zero bank in `39`
and zero length in `49`). -/
@[expose] def dynProdSubProg : RAMProg :=
  dynProdProg.embedSub 50 (.reg 48)
    (fun b ↦ if b = 0 then 40 else if b = 1 then 41 else if b = 2 then 42
             else if b = 3 then 43 else 49)
    (fun b ↦ .reg (if b = 0 then 44 else if b = 1 then 45 else if b = 2 then 46
                   else if b = 3 then 47 else 39))

/-- Register setup for embedded `buildProductCSRProg`. -/
@[expose] def dynInitSetupProg : RAMProg :=
  RAMProg.seqList
    [ .assign 40 (.lit 3)
    , .assign 41 (.binOp .add (.binOp .mul (.reg 16) (.reg 0)) (.lit 1))
    , .assign 42 (.reg 4)
    , .assign 43 (.reg 38)
    , .assign 49 (.lit 0)
    , .assign 44 (.lit 21)
    , .assign 45 (.lit 22)
    , .assign 46 (.lit 23)
    , .assign 47 (.lit 24)
    , .assign 39 (.lit 35)
    , .assign 48 (.lit 100) ]

/-- Copy `Q`, `N*Q`, `Mprod` from embedded output registers `53..55` to `17..19`. -/
@[expose] def dynInitCopyProg : RAMProg :=
  RAMProg.seqList [ .assign 17 (.reg 53), .assign 18 (.reg 54), .assign 19 (.reg 55) ]

/-- Loop body for seeding backward BFS from target `(r30, 1)`. -/
@[expose] def dynSeedBody : RAMProg :=
  RAMProg.seqList
    [ .assign 31 (.binOp .add (.binOp .mul (.reg 30) (.reg 17)) (.lit 1))
    , .store (.lit 30) (.reg 31) (.lit 1)
    , .store (.lit 31) (.reg 30) (.reg 31) ]

/-- Seed backward BFS queue with all target vertices `(j, 1)` and set `r32 := 0, r33 := N`. -/
@[expose] def dynInitSeedProg : RAMProg :=
  RAMProg.seqList
    [ .forRange 30 (.reg 16) dynSeedBody
    , .assign 32 (.lit 0)
    , .assign 33 (.reg 16) ]

/-- Loop body for compacting active source rows (`tag[r30 * Q] ≠ 0`) into bank `14`. -/
@[expose] def dynCompBody : RAMProg :=
  RAMProg.seqList
    [ .assign 31 (.binOp .mul (.reg 30) (.reg 17))
    , .load 32 (.lit 30) (.reg 31)
    , .ite (.reg 32)
        (RAMProg.seqList
          [ .store (.lit 14) (.reg 20) (.reg 30)
          , .assign 20 (.binOp .add (.reg 20) (.lit 1)) ])
        .skip ]

/-- Compact active source rows (`tag[i*Q] ≠ 0`) into bank `14` and count in `r20`. -/
@[expose] def dynInitCompProg : RAMProg :=
  RAMProg.seqList
    [ .assign 20 (.lit 0)
    , .forRange 30 (.reg 16) dynCompBody ]

/-- Zero-initialize enumeration cursor registers `21..25`. -/
@[expose] def dynInitCursProg : RAMProg :=
  RAMProg.seqList
    [ .assign 21 (.lit 0), .assign 22 (.lit 0), .assign 23 (.lit 0),
      .assign 24 (.lit 0), .assign 25 (.lit 0) ]

/-- Full `O(|D'| |q|)` initialization program for `crossProductDynEnum`. -/
@[expose] def dynEnumInit : RAMProg :=
  RAMProg.seqList
    [ dynCSRBuildProg
    , dynInitSetupProg
    , dynProdSubProg
    , dynInitCopyProg
    , reverseCSRProg 18 50 (Nat.pair 100 1) (Nat.pair 100 2) 26 27 28 29
    , dynInitSeedProg
    , bfsTagProg 18 32 33 50 26 27 30 31
    , dynInitCompProg
    , dynInitCursProg ]

/-- List of all active compressed row indices `i < D.vList.length` that have at least one target
`j < D.vList.length` with `(D.vList[i], D.vList[j]) ∈ rpqEval D.toGraphDB q`, in strictly
increasing order. -/
@[expose] noncomputable def activeRowList {Sym : Type*} [DecidableEq Sym]
    (D : DynGraphDB Sym) (q : RE Sym) : List ℕ :=
  (List.range D.vList.length).filter fun i ↦
    if hi : i < D.vList.length then
      @decide (∃ (j : Fin D.vList.length),
        (D.vList[i]'hi, D.vList[j.val]'j.isLt) ∈ rpqEval D.toGraphDB q)
        (Classical.propDecidable _)
    else false

theorem activeRowList_eq {Sym : Type*} [DecidableEq Sym] (D : DynGraphDB Sym) (q : RE Sym) :
    activeRowList D q =
      (List.range D.vList.length).filter fun i ↦
        if hi : i < D.vList.length then
          @decide (∃ (j : Fin D.vList.length),
            (D.vList[i]'hi, D.vList[j.val]'j.isLt) ∈ rpqEval D.toGraphDB q)
            (Classical.propDecidable _)
        else false := rfl

/-- List of all compressed target indices `j < D.vList.length` reachable from `D.vList[i]` under
`q`, in strictly increasing order. -/
@[expose] noncomputable def rowTargetList {Sym : Type*} [DecidableEq Sym]
    (D : DynGraphDB Sym) (q : RE Sym) (i : ℕ) (hi : i < D.vList.length) : List ℕ :=
  (List.range D.vList.length).filter fun j ↦
    if hj : j < D.vList.length then
      @decide ((D.vList[i]'hi, D.vList[j]'hj) ∈ rpqEval D.toGraphDB q)
        (Classical.propDecidable _)
    else false

theorem rowTargetList_eq {Sym : Type*} [DecidableEq Sym] (D : DynGraphDB Sym) (q : RE Sym) (i : ℕ)
    (hi : i < D.vList.length) :
    rowTargetList D q i hi =
      (List.range D.vList.length).filter fun j ↦
        if hj : j < D.vList.length then
          @decide ((D.vList[i]'hi, D.vList[j]'hj) ∈ rpqEval D.toGraphDB q)
            (Classical.propDecidable _)
        else false := rfl

/-- Cursor invariant maintained after `dynEnumInit` and across every `dynEnumNext` call. -/
@[expose] noncomputable def DynEnumCursorInv {Sym : Type*} [DecidableEq Sym]
    (D : DynGraphDB Sym) (q : RE Sym) (st : RAMState) : Prop :=
  let N := D.vList.length
  let Q := 2 * q.nodeCount
  let rows := activeRowList D q
  ∃ (G : CSRGraph),
    G.numVerts = N * Q ∧
    G.numEdges ≤ 2 * Q * (N + D.edges.card) ∧
    (∀ i ≤ N * Q, st.mem (Nat.pair 100 1) i = G.off i) ∧
    (∀ k < G.numEdges, st.mem (Nat.pair 100 2) k = G.dst k) ∧
    (∀ (u v : Fin N), G.reaches (u.val * Q + 0) (v.val * Q + 1) ↔
      (D.vList[u.val], D.vList[v.val]) ∈ rpqEval D.toGraphDB q) ∧
    st.regs 16 = N ∧
    st.regs 17 = Q ∧
    st.regs 18 = N * Q ∧
    st.regs 19 = G.numEdges ∧
    st.regs 20 = rows.length ∧
    (∀ (i : ℕ) (hi : i < N), st.mem 10 i = D.vList[i]'hi) ∧
    (∀ (k : ℕ) (hk : k < rows.length), st.mem 14 k = rows[k]'hk) ∧
    st.regs 21 ≤ rows.length ∧
    st.regs 24 ≤ st.regs 23 ∧
    (st.regs 24 < st.regs 23 →
      ∃ (hu : st.regs 22 < N),
        let tgts := rowTargetList D q (st.regs 22) hu
        st.regs 23 = tgts.length ∧
        (∀ (k : ℕ) (hk : k < tgts.length), st.mem 15 k = tgts[k]'hk))

private theorem csrGraph_reaches_rev_iff (G GR : CSRGraph)
    (hV : GR.numVerts = G.numVerts)
    (hrev : ∀ u v, GR.hasEdge u v ↔ G.hasEdge v u) (a b : ℕ) :
    GR.reaches a b ↔ G.reaches b a := by
  constructor
  · rintro ⟨ha, hb, h⟩
    refine ⟨hV ▸ hb, hV ▸ ha, ?_⟩
    clear ha hb
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hstep ih => exact Relation.ReflTransGen.head ((hrev _ _).mp hstep) ih
  · rintro ⟨hb, ha, h⟩
    refine ⟨hV.symm ▸ ha, hV.symm ▸ hb, ?_⟩
    clear ha hb
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hstep ih => exact Relation.ReflTransGen.head ((hrev _ _).mpr hstep) ih

private theorem encodeDBQuery_baseBound_le {Sym : Type*} [Fintype Sym] [DecidableEq Sym]
    (D : AdjGraphDB Sym) (q : RE Sym) :
    (encodeDBQuery (D, q)).baseBound ≤
      5 * max (D.numVerts * (Fintype.card Sym + 1) + 1)
        (max D.toGraphDB.edges.card (max (Fintype.card Sym + 4) (q.nodeCount + 4))) := by
  set K := Fintype.card Sym + 1
  set M := D.toGraphDB.edges.card
  set L := q.nodeCount
  set B := max (D.numVerts * K + 1) (max M (max (Fintype.card Sym + 4) (L + 4)))
  have hAdj := encodeAdjGraph_spec D.toAdjSigmaGraph
  have hN_B : D.numVerts ≤ B := by
    have : D.numVerts ≤ D.numVerts * K := Nat.le_mul_of_pos_right _ (by omega)
    exact (by omega : D.numVerts ≤ D.numVerts * K + 1).trans (le_max_left _ _)
  have hK_B : K ≤ B := by
    have : K ≤ Fintype.card Sym + 4 := by omega
    exact this.trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hM_B : M ≤ B := (le_max_left _ _).trans (le_max_right _ _)
  have hL_B : L ≤ B := (by omega : L ≤ L + 4).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hNK1_B : D.numVerts * K + 1 ≤ B := le_max_left _ _
  have htok_le : ∀ i, q.toPrefixTokens.getD i 0 ≤ Fintype.card Sym + 3 := by
    intro i
    have hall : ∀ t ∈ q.toPrefixTokens, t ≤ Fintype.card Sym + 3 := by
      clear * -
      induction q with
      | atom a =>
        cases a with
        | none => intro t ht; simp at ht; omega
        | some a =>
          intro t ht; simp only [RE.toPrefixTokens_atom_some,
            List.mem_singleton] at ht
          have := (Fintype.equivFin Sym a).isLt; omega
      | plus _ ih =>
        intro t ht; simp only [
          RE.toPrefixTokens_plus,
          List.mem_cons] at ht
        rcases ht with rfl | h; · omega
        · exact ih t h
      | concat _ _ ih₁ ih₂ =>
        intro t ht; simp only [
          RE.toPrefixTokens_concat,
          List.mem_cons, List.mem_append] at ht
        rcases ht with rfl | h | h; · omega
        · exact ih₁ t h
        · exact ih₂ t h
      | alt _ _ ih₁ ih₂ =>
        intro t ht; simp only [
          RE.toPrefixTokens_alt,
          List.mem_cons, List.mem_append] at ht
        rcases ht with rfl | h | h; · omega
        · exact ih₁ t h
        · exact ih₂ t h
    by_cases hi : i < q.toPrefixTokens.length
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
      exact hall _ (List.getElem_mem hi)
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]
      exact Nat.zero_le _
  have hCSR_mono : ∀ a b, a ≤ b → b ≤ D.numVerts * K →
      (encodeAdjGraph D.toAdjSigmaGraph).read 1 a ≤
        (encodeAdjGraph D.toAdjSigmaGraph).read 1 b := by
    intro a b hab hb
    have : ∀ d, a + d ≤ D.numVerts * K →
        (encodeAdjGraph D.toAdjSigmaGraph).read 1 a ≤
          (encodeAdjGraph D.toAdjSigmaGraph).read 1 (a + d) := by
      intro d; induction d with
      | zero => intro _; exact le_rfl
      | succ d ih =>
        intro hd
        exact (ih (by omega)).trans
          (hAdj.2.2.2.2.2.2.2.2.1 (a + d) (by dsimp only [K] at hd; omega))
    simpa [Nat.add_sub_of_le hab] using this (b - a) (by omega)
  have h3_B : 3 ≤ B :=
    (by omega : 3 ≤ Fintype.card Sym + 4).trans
      (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
  have hlen0 : (encodeAdjGraph D.toAdjSigmaGraph).len 0 = 3 := by
    simp [encodeAdjGraph_eq]
  have hlen1 : (encodeAdjGraph D.toAdjSigmaGraph).len 1 = D.numVerts * K + 1 := by
    have := hAdj.2.1; simpa [RAMInput.bankLen_eq, encodeAdjGraph_eq, K] using this
  have hlen2 : (encodeAdjGraph D.toAdjSigmaGraph).len 2 = M := by
    have := hAdj.2.2.1
    simpa [RAMInput.bankLen_eq, encodeAdjGraph_eq, M, GraphDB.edges_eq,
      AdjGraphDB.toGraphDB_eq, AdjSigmaGraph.toSigmaGraph_eq] using this
  have htw : (encodeDBQuery (D, q)).totalWords ≤ 4 * B := by
    simp only [RAMInput.totalWords_eq, encodeDBQuery_eq, Finset.sum_range_succ,
      Finset.range_zero, Finset.sum_empty, zero_add]
    simp only [show (0 : ℕ) < 3 by omega, show (1 : ℕ) < 3 by omega, show (2 : ℕ) < 3 by omega,
      show ¬ (3 : ℕ) < 3 by omega, ↓reduceIte, hlen0, hlen1, hlen2, RE.length_toPrefixTokens]
    omega
  have hmw : (encodeDBQuery (D, q)).maxWord ≤ B := by
    simp only [RAMInput.maxWord_eq, encodeDBQuery_eq, Finset.sup_le_iff, Finset.mem_range]
    intro b hb i hi
    have hnb3 : (encodeAdjGraph D.toAdjSigmaGraph).numBanks = 3 := rfl
    by_cases h0 : b = 0
    · subst h0
      simp only [show (0 : ℕ) < 3 by omega, ↓reduceIte, hlen0] at hi ⊢
      have hrd : (encodeAdjGraph D.toAdjSigmaGraph).data 0 i =
          (encodeAdjGraph D.toAdjSigmaGraph).read 0 i := by
        simp only [RAMInput.read_eq, hnb3, hlen0, show (0 : ℕ) < 3 by omega, hi, and_self,
          ↓reduceIte]
      rw [hrd]
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
      · rw [hAdj.2.2.2.1]; exact hN_B
      · rw [hAdj.2.2.2.2.1]; exact hK_B
      · rw [hAdj.2.2.2.2.2.1]; exact hM_B
    · by_cases h1 : b = 1
      · subst h1
        simp only [show (1 : ℕ) < 3 by omega, ↓reduceIte, hlen1] at hi ⊢
        have hrd : (encodeAdjGraph D.toAdjSigmaGraph).data 1 i =
            (encodeAdjGraph D.toAdjSigmaGraph).read 1 i := by
          simp only [RAMInput.read_eq, hnb3, hlen1, show (1 : ℕ) < 3 by omega, hi, and_self,
            ↓reduceIte]
        rw [hrd]
        exact ((hCSR_mono i (D.numVerts * K) (by omega) le_rfl).trans
          hAdj.2.2.2.2.2.2.2.1.le).trans hM_B
      · by_cases h2 : b = 2
        · subst h2
          simp only [show (2 : ℕ) < 3 by omega, ↓reduceIte, hlen2] at hi ⊢
          have hrd : (encodeAdjGraph D.toAdjSigmaGraph).data 2 i =
              (encodeAdjGraph D.toAdjSigmaGraph).read 2 i := by
            simp only [RAMInput.read_eq, hnb3, hlen2, show (2 : ℕ) < 3 by omega, hi, and_self,
              ↓reduceIte]
          rw [hrd]
          exact (Nat.le_of_lt (hAdj.2.2.2.2.2.2.2.2.2.1 i hi)).trans hN_B
        · have h3 : b = 3 := by omega
          subst h3
          simp only [show ¬ (3 : ℕ) < 3 by omega, ↓reduceIte]
          exact (htok_le i).trans (by omega)
  simp only [RAMInput.baseBound_eq]
  exact max_le (by omega) (by omega)

private theorem dynInitSetup_spec {Sym : Type*} [Fintype Sym] [DecidableEq Sym]
    (D₀ : AdjGraphDB Sym) (D' : DynGraphDB Sym) (q : RE Sym) (st st1 : RAMState)
    (hinv : DynStateInv D' st)
    (h1r0 : st1.regs 0 = Fintype.card Sym + 1)
    (h1r4 : st1.regs 4 = D'.edges.card)
    (h1r16 : st1.regs 16 = D'.vList.length)
    (h1r38 : st1.regs 38 = q.nodeCount)
    (h1m21 : ∀ a, st1.mem 21 a = (encodeDBQuery (compactDB D' st hinv, q)).read 0 a)
    (h1m22 : ∀ a, st1.mem 22 a = (encodeDBQuery (compactDB D' st hinv, q)).read 1 a)
    (h1m23 : ∀ a, st1.mem 23 a = (encodeDBQuery (compactDB D' st hinv, q)).read 2 a)
    (h1m24 : ∀ a, st1.mem 24 a = (encodeDBQuery (compactDB D' st hinv, q)).read 3 a)
    (h1z26 : ∀ b ≥ 26, ∀ a, st1.mem b a = 0) :
    let inp := encodeDBQuery (D₀, q)
    let inpC := encodeDBQuery (compactDB D' st hinv, q)
    let N := D'.vList.length
    let M := D'.edges.card
    let K := Fintype.card Sym + 1
    let L := q.nodeCount
    ∃ st2 s2 m2,
      dynInitSetupProg.exec inp st1 = (st2, s2, m2) ∧
      st2.regs 48 = 100 ∧
      st2.regs 16 = N ∧
      (∀ b a, st2.mem b a = st1.mem b a) ∧
      (∀ b, st2.regs (if b = 0 then 40 else if b = 1 then 41 else if b = 2 then 42
        else if b = 3 then 43 else 49) = inpC.bankLen b) ∧
      (∀ b a, st2.mem (st2.regs (if b = 0 then 44 else if b = 1 then 45
        else if b = 2 then 46 else if b = 3 then 47 else 39)) a = inpC.read b a) ∧
      (∀ b, st2.regs (if b = 0 then 44 else if b = 1 then 45
        else if b = 2 then 46 else if b = 3 then 47 else 39) < 100) ∧
      s2 = 13 ∧
      m2 ≤ max (N * K + 1) (max K (max M (max L 100))) := by
  set inp := encodeDBQuery (D₀, q)
  set Dc := compactDB D' st hinv
  set inpC := encodeDBQuery (Dc, q)
  set N := D'.vList.length; set M := D'.edges.card
  set K := Fintype.card Sym + 1; set L := q.nodeCount
  set st2 : RAMState :=
    (((((((((((st1.setReg 40 3).setReg 41 (N * K + 1)).setReg 42 M).setReg 43 L).setReg 49
      0).setReg 44 21).setReg 45 22).setReg 46 23).setReg 47 24).setReg 39 35).setReg 48 100)
  have hAdjC := encodeAdjGraph_spec Dc.toAdjSigmaGraph
  have hDc_M : Dc.toGraphDB.edges.card = M := compactDB_edges_card D' st hinv
  have hSetup_e : dynInitSetupProg.exec inp st1 =
      (st2, 13, max 3 (max (max (N * K + 1) (max (max (N * K) (max N K)) 1))
        (max M (max L (max 0 (max 21 (max 22 (max 23 (max 24 (max 35 100)))))))))) := by
    dsimp [-ne_eq, dynInitSetupProg, RAMProg.exec_ite, RAMProg.exec_forRange,
      RAMProg.exec_whileFuel]
    simp only [RAMState.setReg_regs_ne _ (by decide : (16 : ℕ) ≠ 40),
      RAMState.setReg_regs_ne _ (by decide : (0 : ℕ) ≠ 40),
      RAMState.setReg_regs_ne _ (by decide : (4 : ℕ) ≠ 41),
      RAMState.setReg_regs_ne _ (by decide : (4 : ℕ) ≠ 40),
      RAMState.setReg_regs_ne _ (by decide : (38 : ℕ) ≠ 42),
      RAMState.setReg_regs_ne _ (by decide : (38 : ℕ) ≠ 41),
      RAMState.setReg_regs_ne _ (by decide : (38 : ℕ) ≠ 40),
      h1r16, h1r0, h1r4, h1r38]
    rfl
  refine ⟨st2, 13, _, hSetup_e, by simp [st2], by simp [st2, h1r16], fun _ _ ↦ rfl,
    fun b ↦ ?_, fun b a ↦ ?_, fun b ↦ ?_, rfl, ?_⟩
  · by_cases hb0 : b = 0
    · subst hb0
      have h0 : (encodeAdjGraph Dc.toAdjSigmaGraph).len 0 = 3 := by simp [encodeAdjGraph_eq]
      simp [st2, inpC, encodeDBQuery_eq, h0]
    · by_cases hb1 : b = 1
      · subst hb1
        have h1 : (encodeAdjGraph Dc.toAdjSigmaGraph).len 1 = N * K + 1 := by
          have h := hAdjC.2.1
          simp only [RAMInput.bankLen_eq, encodeAdjGraph_eq, show (1 : ℕ) < 3 by decide,
            ↓reduceIte] at h
          exact h
        simp [st2, inpC, encodeDBQuery_eq, h1]
      · by_cases hb2 : b = 2
        · subst hb2
          have h2 : (encodeAdjGraph Dc.toAdjSigmaGraph).len 2 = M := by
            have h := hAdjC.2.2.1
            simp only [RAMInput.bankLen_eq, encodeAdjGraph_eq, show (2 : ℕ) < 3 by decide,
              ↓reduceIte] at h
            exact h.trans hDc_M
          simp [st2, inpC, encodeDBQuery_eq, h2]
        · by_cases hb3 : b = 3
          · subst hb3
            simp [st2, inpC, encodeDBQuery_eq, RE.length_toPrefixTokens, L]
          · simp [st2, inpC, encodeDBQuery_eq, RAMInput.bankLen_eq, hb0, hb1, hb2, hb3,
              show ¬ b < 3 by omega]
  · by_cases hb0 : b = 0
    · subst hb0; simpa [st2] using h1m21 a
    · by_cases hb1 : b = 1
      · subst hb1; simpa [st2] using h1m22 a
      · by_cases hb2 : b = 2
        · subst hb2; simpa [st2] using h1m23 a
        · by_cases hb3 : b = 3
          · subst hb3; simpa [st2] using h1m24 a
          · have hge4 : ¬ b < 4 := by omega
            have hz : st2.mem 35 a = 0 := by simpa [st2] using h1z26 35 (by omega) a
            simpa [st2, hb0, hb1, hb2, hb3, inpC, encodeDBQuery_eq, RAMInput.read_eq, hge4] using hz
  · split_ifs <;> simp [st2]
  · set U := max (N * K + 1) (max K (max M (max L 100)))
    have hNK1 : N * K + 1 ≤ U := le_max_left _ _
    have hNK : N * K ≤ U := (Nat.le_succ _).trans hNK1
    have hN : N ≤ U := (Nat.le_mul_of_pos_right N (by omega)).trans hNK
    have hK : K ≤ U := (le_max_left _ _).trans (le_max_right _ _)
    have hM : M ≤ U := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    have hL : L ≤ U := (le_max_left _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
    have hc : ∀ c ≤ 100, c ≤ U := fun _ hc ↦ hc.trans
      ((le_max_right _ _).trans
        ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))
    clear * - hNK1 hNK hN hK hM hL hc
    repeat' first
      | apply max_le | exact hNK1 | exact hNK | exact hN | exact hK | exact hM | exact hL
      | exact hc _ (by decide)

private theorem sq_add_one_le_cube (x : ℕ) (hx : 2 ≤ x) : x ^ 2 + 1 ≤ x ^ 3 := by
  have h1 : x ^ 2 * 2 ≤ x ^ 3 := by
    calc x ^ 2 * 2 ≤ x ^ 2 * x := Nat.mul_le_mul_left _ hx
      _ = x ^ 3 := by ring
  have h2 : 1 ≤ x ^ 2 := Nat.one_le_pow _ _ (by omega)
  omega

private theorem two_Q_NM_le_cube (Q N M B : ℕ) (hNM : N + M ≤ B) :
    2 * Q * (N + M) + Q + 100 ≤ (B + Q + 200) ^ 3 := by
  have h3 : 2 * Q * (N + M) + Q + 100 ≤ 3 * (B + Q + 200) ^ 2 := by
    have hq : Q * (N + M) ≤ (B + Q + 200) ^ 2 := by
      rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
    have h2q : 2 * Q * (N + M) = 2 * (Q * (N + M)) := by ring
    have : Q + 100 ≤ (B + Q + 200) ^ 2 := by nlinarith
    omega
  have h4 : 3 * (B + Q + 200) ^ 2 ≤ (B + Q + 200) ^ 3 := by
    calc 3 * (B + Q + 200) ^ 2 ≤ (B + Q + 200) * (B + Q + 200) ^ 2 :=
          Nat.mul_le_mul_right _ (by omega)
      _ = (B + Q + 200) ^ 3 := by ring
  omega

private theorem dynInitProd_spec {Sym : Type*} [Fintype Sym] [DecidableEq Sym]
    (D₀ : AdjGraphDB Sym) (D' : DynGraphDB Sym) (q : RE Sym) (st st2 : RAMState)
    (hinv : DynStateInv D' st)
    (h2r48 : st2.regs 48 = 100) (h2r16 : st2.regs 16 = D'.vList.length)
    (hinpC_bl : ∀ b, st2.regs (if b = 0 then 40 else if b = 1 then 41 else if b = 2 then 42
      else if b = 3 then 43 else 49) = (encodeDBQuery (compactDB D' st hinv, q)).bankLen b)
    (hinpC_dat : ∀ b a, st2.mem (st2.regs (if b = 0 then 44 else if b = 1 then 45
      else if b = 2 then 46 else if b = 3 then 47 else 39)) a =
      (encodeDBQuery (compactDB D' st hinv, q)).read b a)
    (h2blt : ∀ b, st2.regs (if b = 0 then 44 else if b = 1 then 45
      else if b = 2 then 46 else if b = 3 then 47 else 39) < 100) :
    let inp := encodeDBQuery (D₀, q)
    let N := D'.vList.length; let M := D'.edges.card
    let K := Fintype.card Sym + 1; let Q := 2 * q.nodeCount
    let B := max inp.baseBound (max (D'.vList.foldr max 0) (max (N + M) K))
    ∃ (st3 : RAMState) (s3 m3 : ℕ) (G : CSRGraph),
      dynProdSubProg.exec inp st2 = (st3, s3, m3) ∧
      G.numVerts = N * Q ∧
      G.numEdges ≤ 2 * Q * (N + M) ∧
      (∀ i, st3.mem (Nat.pair 100 1) i = G.off i) ∧
      (∀ k, st3.mem (Nat.pair 100 2) k = G.dst k) ∧
      (∀ (u v : Fin N), G.reaches (u.val * Q + 0) (v.val * Q + 1) ↔
        (D'.vList[u.val], D'.vList[v.val]) ∈ rpqEval D'.toGraphDB q) ∧
      st3.regs 16 = N ∧ st3.regs 53 = Q ∧ st3.regs 54 = N * Q ∧ st3.regs 55 = G.numEdges ∧
      (∀ b < 100, ∀ a, st3.mem b a = st2.mem b a) ∧
      s3 ≤ 630 * (Q * (N * K + M + 1)) + 165 ∧
      m3 ≤ (B + Q + 200) ^ 8 := by
  let inp := encodeDBQuery (D₀, q)
  set Dc := compactDB D' st hinv
  let inpC := encodeDBQuery (Dc, q)
  set N := D'.vList.length; set M := D'.edges.card
  set K := Fintype.card Sym + 1; set L := q.nodeCount; set Q := 2 * L
  set B := max inp.baseBound (max (D'.vList.foldr max 0) (max (N + M) K))
  set Z := (B + Q + 200) ^ 8
  have hK_pos : 1 ≤ K := by omega
  have hN_B : N ≤ B := (by omega : N ≤ N + M).trans
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hM_B : M ≤ B := (by omega : M ≤ N + M).trans
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hK_B : K ≤ B := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hL_B : L ≤ B := by
    have hbl3 : inp.bankLen 3 = L := by
      simp [inp, encodeDBQuery_eq, RE.length_toPrefixTokens, L]
    exact (hbl3 ▸ inp.bankLen_le_baseBound 3).trans (le_max_left _ _)
  have hsq_B4 : ∀ x, x ≤ (B + Q + 200) ^ 4 → x ^ 2 ≤ Z := fun x hx ↦ by
    calc x ^ 2 ≤ ((B + Q + 200) ^ 4) ^ 2 := Nat.pow_le_pow_left hx 2
      _ = Z := by dsimp only [Z]; ring
  have hNK1_B4 : N * K + 1 ≤ (B + Q + 200) ^ 3 := by
    have h1 : N * K ≤ (B + Q + 200) ^ 2 := by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
    have h2 := sq_add_one_le_cube (B + Q + 200) (by omega)
    omega
  have h2QNM_B4 : 2 * Q * (N + M) + Q + 100 ≤ (B + Q + 200) ^ 3 :=
    two_Q_NM_le_cube Q N M B
      ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hB3_B4 : (B + Q + 200) ^ 3 + 200 ≤ (B + Q + 200) ^ 4 := by
    have h1 : (B + Q + 200) ^ 3 * 2 ≤ (B + Q + 200) ^ 4 := by
      calc (B + Q + 200) ^ 3 * 2 ≤ (B + Q + 200) ^ 3 * (B + Q + 200) :=
            Nat.mul_le_mul_left _ (by omega)
        _ = (B + Q + 200) ^ 4 := by ring
    have h2 : 200 ≤ (B + Q + 200) ^ 3 :=
      (by omega : 200 ≤ B + Q + 200).trans (Nat.le_self_pow (by decide : 3 ≠ 0) _)
    omega
  let stSubIn : RAMState :=
    { regs := fun r ↦ st2.regs (50 + r)
      mem := fun b a ↦ st2.mem (Nat.pair 100 b) a }
  have hProd := buildProductCSRProg_spec 0 1 2 3 4 5 10 10 11 12 13 14 15 1 2
    (by decide) (by omega) (by decide) Dc q stSubIn
  rcases hpSub : dynProdProg.exec inpC stSubIn with ⟨stSubOut, sSub, mSub⟩
  have hprod_eq : dynProdProg = buildProductCSRProg 0 1 2 3 4 5 10 10 11 12 13 14 15 1 2 := rfl
  dsimp -iota only at hProd
  rw [← hprod_eq, hpSub] at hProd
  dsimp only at hProd
  rcases hProd with ⟨_, _, _, hSubQ, hSubNQ, hSubMprod, hSubOff0, hSubOffEnd, hSubMono,
    hSubDstLt, hSubEdge, _, _, hsSub, hmSub⟩
  set Mprod := stSubOut.regs 5
  have hDc_N : Dc.numVerts = N := rfl
  have hDc_M : Dc.toGraphDB.edges.card = M := compactDB_edges_card D' st hinv
  have hpair100_ge : ∀ b', 10000 ≤ Nat.pair 100 b' := fun b' ↦ by
    dsimp only [Nat.pair]; split_ifs with h
    · have : 100 * 100 ≤ b' * b' := Nat.mul_le_mul (by omega) (by omega); omega
    · omega
  have hEmb := RAMProg.exec_embedSub dynProdProg 50 48 (by omega)
    (fun b ↦ if b = 0 then 40 else if b = 1 then 41 else if b = 2 then 42
             else if b = 3 then 43 else 49)
    (fun b ↦ by split_ifs <;> omega)
    (fun b ↦ if b = 0 then 44 else if b = 1 then 45 else if b = 2 then 46
             else if b = 3 then 47 else 39)
    (fun b ↦ by split_ifs <;> omega)
    inpC inp stSubIn st2 (fun _ ↦ rfl) (fun _ _ ↦ by simp [stSubIn, h2r48]) hinpC_bl hinpC_dat
    (fun b b' ↦ by have hge := hpair100_ge b'; have hlt := h2blt b; rw [h2r48]; omega)
    (fun b ↦ by have hlt := h2blt b; rw [h2r48]; omega)
  have hsub_eq : dynProdSubProg = dynProdProg.embedSub 50 (.reg 48)
      (fun b ↦ if b = 0 then 40 else if b = 1 then 41 else if b = 2 then 42
               else if b = 3 then 43 else 49)
      (fun b ↦ .reg (if b = 0 then 44 else if b = 1 then 45 else if b = 2 then 46
                     else if b = 3 then 47 else 39)) := rfl
  rcases hpEmb : dynProdSubProg.exec inp st2 with ⟨st3, s3, m3⟩
  rw [hpSub, h2r48, ← hsub_eq] at hEmb
  dsimp -iota only at hEmb
  rw [hpEmb] at hEmb; dsimp only at hEmb
  rcases hEmb with ⟨h3hiR, h3loR, h3slM, h3othM, hs3, hm3⟩
  have h3off_eq : ∀ i, st3.mem (Nat.pair 100 1) i = stSubOut.mem 1 i := fun i ↦ h3slM 1 i
  have h3dst_eq : ∀ k, st3.mem (Nat.pair 100 2) k = stSubOut.mem 2 k := fun k ↦ h3slM 2 k
  let G : CSRGraph :=
    { numVerts := N * Q
      off := fun i ↦ st3.mem (Nat.pair 100 1) i
      dst := fun k ↦ st3.mem (Nat.pair 100 2) k
      hoff0 := by rw [h3off_eq]; exact hSubOff0
      hmono := fun i hi ↦ by rw [h3off_eq, h3off_eq]; exact hSubMono i (by simpa [hDc_N] using hi)
      hdst := fun k hk ↦ by
        rw [h3dst_eq]; apply hSubDstLt k
        have heq : st3.mem (Nat.pair 100 1) (N * Q) = Mprod := by
          rw [h3off_eq]; simpa [hDc_N] using hSubOffEnd
        exact heq ▸ hk }
  have hG_edges : G.numEdges = Mprod := by
    dsimp only [CSRGraph.numEdges_eq, G]; rw [h3off_eq]; simpa [hDc_N] using hSubOffEnd
  have hG_reaches : ∀ (u v : Fin N),
      G.reaches (u.val * Q + 0) (v.val * Q + 1) ↔
        (D'.vList[u.val], D'.vList[v.val]) ∈ rpqEval D'.toGraphDB q := by
    intro u v
    rw [← compactDB_rpqEval_iff D' st hinv q u v]
    exact productCSR_reaches_iff_rpqEval Dc q G rfl (fun u' v' p p' ↦ by
      simp only [G, h3off_eq, h3dst_eq]; exact hSubEdge u' v' p p') u v
  refine ⟨st3, s3, m3, G, hpEmb, rfl, by rw [hG_edges]; simpa [hDc_N, hDc_M] using hSubMprod,
    fun _ ↦ rfl, fun _ ↦ rfl, hG_reaches,
    (h3loR 16 (by omega)).trans h2r16, (h3hiR 3).trans hSubQ,
    (h3hiR 4).trans (by simpa [hDc_N] using hSubNQ), (h3hiR 5).trans hG_edges.symm,
    fun b hb a ↦ h3othM b a (fun b' ↦ by have := hpair100_ge b'; omega), ?_, ?_⟩
  · have hN_le_NK : N ≤ N * K := Nat.le_mul_of_pos_right N hK_pos
    have : 210 * Q * (N + M) ≤ 210 * (Q * (N * K + M + 1)) := by
      have := Nat.mul_le_mul_left (210 * Q) (show N + M ≤ N * K + M + 1 by omega)
      linarith
    have hsSub' : sSub ≤ 210 * Q * (N + M) + 55 := by simpa [hDc_N, hDc_M] using hsSub
    dsimp only [N] at hsSub' this ⊢
    clear * - hs3 hsSub' this; omega
  · have hmSub_B4 : mSub ≤ (B + Q + 200) ^ 3 + 100 := by
      have hmSub' : mSub ≤ max (2 * Q * (N + M) + Q + 2)
          (max (N * K + 1) (max (K + 3)
            (max 10 (max 11 (max 12 (max 13 (max 14 (max 15 (max 1 (max 2 2)))))))))) := by
        simpa [hDc_N, hDc_M, K, Q] using hmSub
      have h15 : 15 ≤ (B + Q + 200) ^ 3 + 100 :=
        (by omega : 15 ≤ B + Q + 200).trans
          ((Nat.le_self_pow (by decide : 3 ≠ 0) _).trans (Nat.le_add_right _ _))
      have hK3 : K + 3 ≤ (B + Q + 200) ^ 3 + 100 :=
        (by omega : K + 3 ≤ B + Q + 200).trans
          ((Nat.le_self_pow (by decide : 3 ≠ 0) _).trans (Nat.le_add_right _ _))
      have hQNM : 2 * Q * (N + M) + Q + 2 ≤ (B + Q + 200) ^ 3 + 100 := by
        clear * - h2QNM_B4; omega
      have hNK1' : N * K + 1 ≤ (B + Q + 200) ^ 3 + 100 := by clear * - hNK1_B4; omega
      have hle15 : ∀ c ≤ 15, c ≤ (B + Q + 200) ^ 3 + 100 := fun _ hc ↦ hc.trans h15
      refine hmSub'.trans ?_
      clear * - hQNM hNK1' hK3 hle15
      repeat' first
        | apply max_le | exact hQNM | exact hNK1' | exact hK3
        | exact hle15 _ (by decide)
    have hinpC_B4 : inpC.baseBound + 1 ≤ (B + Q + 200) ^ 3 + 100 := by
      have hbd := encodeDBQuery_baseBound_le Dc q
      rw [hDc_M, hDc_N] at hbd
      have hmax_B2 : max (N * K + 1) (max M (max (Fintype.card Sym + 4) (L + 4))) ≤
          (B + Q + 200) ^ 2 := by
        have hNK_B2 : N * K + 1 ≤ (B + Q + 200) ^ 2 := by
          have h1 : N * K ≤ B * B := Nat.mul_le_mul hN_B hK_B
          have h2 : B * B + 1 ≤ (B + 1) * (B + 1) := by ring_nf; omega
          have h3 : (B + 1) * (B + 1) ≤ (B + Q + 200) * (B + Q + 200) :=
            Nat.mul_le_mul (by omega) (by omega)
          rw [sq]; omega
        have hlin_B2 : ∀ x, x ≤ B + Q + 200 → x ≤ (B + Q + 200) ^ 2 := fun x hx ↦
          hx.trans (Nat.le_self_pow (by decide : 2 ≠ 0) _)
        exact max_le hNK_B2 (max_le (hlin_B2 _ (by omega))
          (max_le (hlin_B2 _ (by omega)) (hlin_B2 _ (by omega))))
      have h5_B3 : 5 * (B + Q + 200) ^ 2 ≤ (B + Q + 200) ^ 3 := by
        calc 5 * (B + Q + 200) ^ 2 ≤ (B + Q + 200) * (B + Q + 200) ^ 2 :=
              Nat.mul_le_mul_right _ (by omega)
          _ = (B + Q + 200) ^ 3 := by ring
      have hbd' : inpC.baseBound ≤ (B + Q + 200) ^ 3 :=
        hbd.trans ((Nat.mul_le_mul_left 5 hmax_B2).trans h5_B3)
      clear * - hbd'; omega
    refine hm3.trans (hsq_B4 _ ?_)
    have h100 : 100 ≤ (B + Q + 200) ^ 3 + 100 := Nat.le_add_left _ _
    have hmax : max (max 100 mSub) (inpC.baseBound + 1) ≤ (B + Q + 200) ^ 3 + 100 :=
      max_le (max_le h100 hmSub_B4) hinpC_B4
    clear * - hmax hB3_B4; omega

private theorem dynEnumInit_phase13 {Sym : Type*} [Fintype Sym] [DecidableEq Sym]
    (D₀ : AdjGraphDB Sym) (D' : DynGraphDB Sym) (q : RE Sym) (st : RAMState)
    (hinv : DynStateInv D' st) (hzero6 : ∀ b ≥ 6, ∀ a, st.mem b a = 0) :
    let inp := encodeDBQuery (D₀, q)
    let N := D'.vList.length; let M := D'.edges.card
    let K := Fintype.card Sym + 1; let Q := 2 * q.nodeCount
    let B := max inp.baseBound (max (D'.vList.foldr max 0) (max (N + M) K))
    let p13 := RAMProg.seqList [dynCSRBuildProg, dynInitSetupProg, dynProdSubProg, dynInitCopyProg]
    ∃ (st4 : RAMState) (s13 m13 : ℕ) (G : CSRGraph),
      p13.exec inp st = (st4, s13, m13) ∧
      G.numVerts = N * Q ∧
      G.numEdges ≤ 2 * Q * (N + M) ∧
      (∀ i ≤ N * Q, st4.mem (Nat.pair 100 1) i = G.off i) ∧
      (∀ k < G.numEdges, st4.mem (Nat.pair 100 2) k = G.dst k) ∧
      (∀ (u v : Fin N), G.reaches (u.val * Q + 0) (v.val * Q + 1) ↔
        (D'.vList[u.val], D'.vList[v.val]) ∈ rpqEval D'.toGraphDB q) ∧
      st4.regs 16 = N ∧ st4.regs 17 = Q ∧ st4.regs 18 = N * Q ∧ st4.regs 19 = G.numEdges ∧
      (∀ (i : ℕ) (hi : i < N), st4.mem 10 i = D'.vList[i]'hi) ∧
      (∀ b, 26 ≤ b → b < 100 → ∀ a, st4.mem b a = 0) ∧
      s13 ≤ 700 * Q * (N * K + M + 1) + 220 ∧
      m13 ≤ (B + Q + 200) ^ 8 := by
  let inp := encodeDBQuery (D₀, q)
  set N := D'.vList.length; set M := D'.edges.card
  set K := Fintype.card Sym + 1; set L := q.nodeCount; set Q := 2 * L
  set B := max inp.baseBound (max (D'.vList.foldr max 0) (max (N + M) K))
  set Z := (B + Q + 200) ^ 8
  have hQ_ge2 : 2 ≤ Q := by have := q.one_le_nodeCount; omega
  have hK_pos : 1 ≤ K := by omega
  have hN_B : N ≤ B := (by omega : N ≤ N + M).trans
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hM_B : M ≤ B := (by omega : M ≤ N + M).trans
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hK_B : K ≤ B := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hL_B : L ≤ B := by
    have hbl3 : inp.bankLen 3 = L := by
      simp [inp, encodeDBQuery_eq, RE.length_toPrefixTokens, L]
    exact (hbl3 ▸ inp.bankLen_le_baseBound 3).trans (le_max_left _ _)
  have hB4_Z : (B + Q + 200) ^ 4 ≤ Z := Nat.pow_le_pow_right (by omega) (by decide)
  have hle_B4 : ∀ x, x ≤ B + Q + 200 → x ≤ (B + Q + 200) ^ 4 := fun x hx ↦
    hx.trans (Nat.le_self_pow (by decide : 4 ≠ 0) _)
  have hNK1_B4 : N * K + 1 ≤ (B + Q + 200) ^ 3 := by
    have h1 : N * K ≤ (B + Q + 200) ^ 2 := by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
    have h2 := sq_add_one_le_cube (B + Q + 200) (by omega)
    omega
  have h2QNM_B4 : 2 * Q * (N + M) + Q + 100 ≤ (B + Q + 200) ^ 3 :=
    two_Q_NM_le_cube Q N M B
      ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hB3_Z : ∀ x, x ≤ (B + Q + 200) ^ 3 → x ≤ Z := fun x hx ↦
    hx.trans (Nat.pow_le_pow_right (by omega) (by decide))
  have hlin_Z : ∀ x, x ≤ B + Q + 200 → x ≤ Z := fun x hx ↦ (hle_B4 x hx).trans hB4_Z
  -- Phase 1-2: `dynCSRBuildProg`
  have hPrep := dynCSRBuildProg_spec D₀ D' q st hinv hzero6
  rcases hpPrep : dynCSRBuildProg.exec inp st with ⟨st1, s1, m1⟩
  dsimp -iota only at hPrep
  rw [hpPrep] at hPrep; dsimp only at hPrep
  rcases hPrep with ⟨h1r0, h1r4, h1r16, h1r38, h1m10, h1m21, h1m22, h1m23, h1m24, h1z26, hs1, hm1⟩
  -- Setup -> st2
  obtain ⟨st2, s2, m2, hSetup_e, h2r48, h2r16, h2mem, hinpC_bl, hinpC_dat, h2blt, hs2, hm2⟩ :=
    dynInitSetup_spec D₀ D' q st st1 hinv h1r0 h1r4 h1r16 h1r38 h1m21 h1m22 h1m23 h1m24 h1z26
  -- Embedded product graph -> st3
  obtain ⟨st3, s3, m3, G, hpEmb, hG_N, hG_Mle, h3off, h3dst, hG_reaches, h3r16, h3r53, h3r54,
    h3r55, h3oth, hs3, hm3⟩ :=
    dynInitProd_spec D₀ D' q st st2 hinv h2r48 h2r16 hinpC_bl hinpC_dat h2blt
  set Mprod := G.numEdges
  set st4 := ((st3.setReg 17 Q).setReg 18 (N * Q)).setReg 19 Mprod
  have hCopy_e : dynInitCopyProg.exec inp st3 =
      (st4, 3, max Q (max (N * Q) Mprod)) := by
    dsimp [-ne_eq, dynInitCopyProg, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
    simp only [RAMState.setReg_regs_ne _ (by decide : (54 : ℕ) ≠ 17),
      RAMState.setReg_regs_ne _ (by decide : (55 : ℕ) ≠ 18),
      RAMState.setReg_regs_ne _ (by decide : (55 : ℕ) ≠ 17), h3r53, h3r54, h3r55]
    rfl
  have hrun13 : (RAMProg.seqList [dynCSRBuildProg, dynInitSetupProg, dynProdSubProg,
      dynInitCopyProg]).exec inp st =
      (st4, s1 + s2 + s3 + 3,
       max m1 (max m2 (max m3 (max Q (max (N * Q) Mprod))))) := by
    have hseq : ∀ p q s, (RAMProg.seq p q).exec inp s =
        let r1 := p.exec inp s; let r2 := q.exec inp r1.1
        (r2.1, r1.2.1 + r2.2.1, max r1.2.2 r2.2.2) := fun _ _ _ ↦ rfl
    dsimp only [RAMProg.seqList_cons_cons, RAMProg.seqList_singleton]
    rw [hseq, hpPrep]; dsimp only
    rw [hseq, hSetup_e]; dsimp only
    rw [hseq, hpEmb]; dsimp only
    rw [hCopy_e]; dsimp only
    simp only [add_assoc]
  refine ⟨st4, _, _, G, hrun13, hG_N, hG_Mle, fun i _ ↦ h3off i, fun k _ ↦ h3dst k, hG_reaches,
    by simp [st4, h3r16, N], by simp [st4, L, Q], by simp [st4, N, L, Q], by simp [st4, Mprod],
    fun i hi ↦ ((h3oth 10 (by omega) i).trans (h2mem 10 i)).trans (h1m10 i hi),
    fun b hb1 hb2 a ↦ ((h3oth b hb2 a).trans (h2mem b a)).trans (h1z26 b hb1 a), ?_, ?_⟩
  · have hN_le_NK : N ≤ N * K := Nat.le_mul_of_pos_right N hK_pos
    have hNK_le : N * K ≤ Q * (N * K + M + 1) := by
      calc N * K ≤ 1 * (N * K + M + 1) := by omega
        _ ≤ Q * (N * K + M + 1) := Nat.mul_le_mul_right _ (by omega)
    have hM_le : M ≤ Q * (N * K + M + 1) := by
      calc M ≤ 1 * (N * K + M + 1) := by omega
        _ ≤ Q * (N * K + M + 1) := Nat.mul_le_mul_right _ (by omega)
    have hL_le : L ≤ Q * (N * K + M + 1) := by
      calc L ≤ Q * 1 := by omega
        _ ≤ Q * (N * K + M + 1) := Nat.mul_le_mul_left Q (by omega)
    have h700 : 700 * Q * (N * K + M + 1) = 700 * (Q * (N * K + M + 1)) := by ring
    dsimp only [N, M, K, L, Q] at hN_le_NK hNK_le hM_le hL_le h700 ⊢
    clear * - hs1 hs2 hs3 hN_le_NK hNK_le hM_le hL_le h700; omega
  · have hm1_Z : m1 ≤ Z := hm1.trans hB4_Z
    have hMprod_Z : Mprod ≤ Z := hB3_Z _ (by
      have hG_Mle' : Mprod ≤ 2 * Q * (N + M) := hG_Mle
      clear * - hG_Mle' h2QNM_B4; omega)
    have hNQ_Z : N * Q ≤ Z := hB3_Z _ (by
      have h1 : N * Q ≤ (B + Q + 200) ^ 2 := by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
      have h2 : (B + Q + 200) ^ 2 ≤ (B + Q + 200) ^ 3 := Nat.pow_le_pow_right (by omega) (by decide)
      exact h1.trans h2)
    have hNK1_Z : N * K + 1 ≤ Z := hB3_Z _ hNK1_B4
    have hK_Z : K ≤ Z := hlin_Z K (by omega)
    have hM_Z : M ≤ Z := hlin_Z M (by omega)
    have hL_Z : L ≤ Z := hlin_Z L (by omega)
    have hQ_Z : Q ≤ Z := hlin_Z Q (by omega)
    have hc_Z : ∀ c ≤ 200, c ≤ Z := fun c hc ↦ hlin_Z c (by omega)
    have hm2_Z : m2 ≤ Z := hm2.trans
      (max_le hNK1_Z (max_le hK_Z (max_le hM_Z (max_le hL_Z (hc_Z 100 (by decide))))))
    clear * - hm1_Z hm2_Z hm3 hMprod_Z hNQ_Z hQ_Z
    exact max_le hm1_Z (max_le hm2_Z (max_le hm3 (max_le hQ_Z (max_le hNQ_Z hMprod_Z))))

private theorem dynEnumInit_phase45 {Sym : Type*} [Fintype Sym] [DecidableEq Sym]
    (D₀ : AdjGraphDB Sym) (D' : DynGraphDB Sym) (q : RE Sym) (st4 : RAMState) (G : CSRGraph)
    (hG_N : G.numVerts = D'.vList.length * (2 * q.nodeCount))
    (hG_Mle : G.numEdges ≤ 2 * (2 * q.nodeCount) * (D'.vList.length + D'.edges.card))
    (h4offG : ∀ i ≤ D'.vList.length * (2 * q.nodeCount), st4.mem (Nat.pair 100 1) i = G.off i)
    (h4dstG : ∀ k < G.numEdges, st4.mem (Nat.pair 100 2) k = G.dst k)
    (hG_reaches : ∀ u v : Fin D'.vList.length,
      G.reaches (u.val * (2 * q.nodeCount) + 0) (v.val * (2 * q.nodeCount) + 1) ↔
        (D'.vList[u.val], D'.vList[v.val]) ∈ rpqEval D'.toGraphDB q)
    (h4r16 : st4.regs 16 = D'.vList.length) (h4r17 : st4.regs 17 = 2 * q.nodeCount)
    (h4r18 : st4.regs 18 = D'.vList.length * (2 * q.nodeCount))
    (h4r19 : st4.regs 19 = G.numEdges)
    (h4m10 : ∀ (i : ℕ) (hi : i < D'.vList.length), st4.mem 10 i = D'.vList[i]'hi)
    (h4z26 : ∀ b, 26 ≤ b → b < 100 → ∀ a, st4.mem b a = 0) :
    let inp := encodeDBQuery (D₀, q)
    let N := D'.vList.length; let M := D'.edges.card
    let K := Fintype.card Sym + 1; let Q := 2 * q.nodeCount
    let B := max inp.baseBound (max (D'.vList.foldr max 0) (max (N + M) K))
    let p45 := RAMProg.seqList
      [reverseCSRProg 18 50 (Nat.pair 100 1) (Nat.pair 100 2) 26 27 28 29,
       dynInitSeedProg, bfsTagProg 18 32 33 50 26 27 30 31]
    ∃ (st7 : RAMState) (s45 m45 : ℕ),
      p45.exec inp st4 = (st7, s45, m45) ∧
      st7.regs 16 = N ∧ st7.regs 17 = Q ∧ st7.regs 18 = N * Q ∧ st7.regs 19 = G.numEdges ∧
    (∀ i ≤ N * Q, st7.mem (Nat.pair 100 1) i = G.off i) ∧
    (∀ k < G.numEdges, st7.mem (Nat.pair 100 2) k = G.dst k) ∧
    (∀ (i : ℕ) (hi : i < N), st7.mem 10 i = D'.vList[i]'hi) ∧
    (∀ (i : ℕ) (hi : i < N), st7.mem 30 (i * Q) ≠ 0 ↔
      ∃ j : Fin N, (D'.vList[i]'hi, D'.vList[j.val]) ∈ rpqEval D'.toGraphDB q) ∧
    (∀ i < N, st7.mem 30 (i * Q) ≤ 1) ∧
    s45 ≤ 50 * (N * Q) + 44 * G.numEdges + 8 * N + 50 ∧
    m45 ≤ (B + Q + 200) ^ 8 := by
  set inp := encodeDBQuery (D₀, q)
  set N := D'.vList.length
  set M := D'.edges.card
  set K := Fintype.card Sym + 1
  set Q := 2 * q.nodeCount
  set B := max inp.baseBound (max (D'.vList.foldr max 0) (max (N + M) K))
  set Z := (B + Q + 200) ^ 8
  set Mprod := G.numEdges
  have hQ_ge2 : 2 ≤ Q := by have := q.one_le_nodeCount; omega
  have hN_B : N ≤ B := (by omega : N ≤ N + M).trans
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hB4_Z : (B + Q + 200) ^ 4 ≤ Z := Nat.pow_le_pow_right (by omega) (by decide)
  have hle_B4 : ∀ x, x ≤ B + Q + 200 → x ≤ (B + Q + 200) ^ 4 := fun x hx ↦
    hx.trans (Nat.le_self_pow (by decide : 4 ≠ 0) _)
  have h2QNM_B4 : 2 * Q * (N + M) + Q + 100 ≤ (B + Q + 200) ^ 3 :=
    two_Q_NM_le_cube Q N M B
      ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hB3_B4 : (B + Q + 200) ^ 3 + 200 ≤ (B + Q + 200) ^ 4 := by
    have h1 : (B + Q + 200) ^ 3 * 2 ≤ (B + Q + 200) ^ 4 := by
      calc (B + Q + 200) ^ 3 * 2 ≤ (B + Q + 200) ^ 3 * (B + Q + 200) :=
            Nat.mul_le_mul_left _ (by omega)
        _ = (B + Q + 200) ^ 4 := by ring
    have h2 : 200 ≤ (B + Q + 200) ^ 3 :=
      (by omega : 200 ≤ B + Q + 200).trans (Nat.le_self_pow (by decide : 3 ≠ 0) _)
    omega
  have hlin_Z : ∀ x, x ≤ B + Q + 200 → x ≤ Z := fun x hx ↦ (hle_B4 x hx).trans hB4_Z
  have hB3_Z : ∀ x, x ≤ (B + Q + 200) ^ 3 → x ≤ Z := fun x hx ↦ by omega
  have hpair100_ge : ∀ b', 10000 ≤ Nat.pair 100 b' := fun b' ↦ by
    dsimp only [Nat.pair]; split_ifs with h
    · have : 100 * 100 ≤ b' * b' := Nat.mul_le_mul (by omega) (by omega); omega
    · omega
  have hRev := reverseCSRProg_spec 18 50 (Nat.pair 100 1) (Nat.pair 100 2) 26 27 28 29
    (by omega)
    (by
      have h1 := hpair100_ge 1; have h2 := hpair100_ge 2
      have hne12 : Nat.pair 100 1 ≠ Nat.pair 100 2 := by
        intro h; have := (Nat.pair_eq_pair.mp h).2; omega
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, ← ne_eq,
        List.nodup_nil, not_false_eq_true, and_true]
      refine ⟨⟨hne12, by omega, by omega, by omega, by omega⟩,
        ⟨by omega, by omega, by omega, by omega⟩,
        ⟨by decide, by decide, by decide⟩, ⟨by decide, by decide⟩, by decide⟩)
    G inp st4 (by rw [h4r18, hG_N]) (fun i hi ↦ h4offG i (by omega))
    (fun k hk ↦ h4dstG k hk) (fun v _ ↦ h4z26 28 (by decide) (by decide) v)
  rcases hpRev : (reverseCSRProg 18 50 (Nat.pair 100 1) (Nat.pair 100 2) 26 27 28 29).exec inp st4
    with ⟨st5, s5, m5⟩
  rw [hpRev] at hRev; dsimp only at hRev
  rcases hRev with ⟨⟨GR, hGR_N, hGR_M, h5offR, h5dstR, hGR_edge⟩, h5othM, h5loR, hs5, hm5⟩
  have h5r16 : st5.regs 16 = N := (h5loR 16 (by omega)).trans h4r16
  have h5r17 : st5.regs 17 = Q := (h5loR 17 (by omega)).trans h4r17
  have h5r18 : st5.regs 18 = N * Q := (h5loR 18 (by omega)).trans h4r18
  have h5r19 : st5.regs 19 = Mprod := (h5loR 19 (by omega)).trans h4r19
  have hSeed := RAMProg.execFor_inv 30 (dynSeedBody.exec inp) N
    (fun k s ↦
      s.regs 16 = N ∧ s.regs 17 = Q ∧ s.regs 18 = N * Q ∧ s.regs 19 = Mprod ∧
      (∀ b, b ≠ 30 → b ≠ 31 → ∀ a, s.mem b a = st5.mem b a) ∧
      (∀ y, s.mem 30 y = if ∃ j < k, y = j * Q + 1 then 1 else 0) ∧
      (∀ j < k, s.mem 31 j = j * Q + 1))
    (fun _ ↦ 7) Z
    (fun j hj s ⟨h16, h17, h18, h19, hoth, hm30, hm31⟩ ↦ by
      have hjQ1_lt : j * Q + 1 < N * Q := by
        calc j * Q + 1 < j * Q + Q := by omega
          _ = (j + 1) * Q := by ring
          _ ≤ N * Q := Nat.mul_le_mul_right Q hj
      have hjQ1_Z : j * Q + 1 ≤ Z := hB3_Z _ (by
        have : N * Q ≤ (B + Q + 200) ^ 2 := by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
        have : (B + Q + 200) ^ 2 ≤ (B + Q + 200) ^ 3 := Nat.pow_le_pow_right (by omega) (by decide)
        omega)
      dsimp [-ne_eq, dynSeedBody, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
      simp only [RAMState.setReg_regs_self,
        RAMState.setReg_regs_ne _ (by decide : (17 : ℕ) ≠ 30),
        RAMState.setReg_regs_ne _ (by decide : (30 : ℕ) ≠ 31),
        h17]
      refine ⟨⟨by simp [h16], by simp [h17], by simp [h18], by simp [h19],
        fun b hb1 hb2 a ↦ by simp [RAMState.setMem_eq, hb1, hb2, hoth b hb1 hb2 a],
        fun y ↦ ?_, fun k hk ↦ ?_⟩, by omega, ?_⟩
      · by_cases hy : y = j * Q + 1
        · subst hy
          have hex : ∃ j' < j + 1, j * Q + 1 = j' * Q + 1 := ⟨j, by omega, rfl⟩
          simp only [RAMState.setMem_eq, show (30 : ℕ) ≠ 31 by decide, false_and, ↓reduceIte,
            and_self, eq_true hex]
        · simp only [RAMState.setMem_eq, show (30 : ℕ) ≠ 31 by decide, false_and, ↓reduceIte,
            hy, and_false, RAMState.setReg_mem]
          rw [hm30 y]
          by_cases hex : ∃ j' < j, y = j' * Q + 1
          · have hex' : ∃ j' < j + 1, y = j' * Q + 1 := by
              rcases hex with ⟨j', hj', rfl⟩; exact ⟨j', by omega, rfl⟩
            simp only [eq_true hex, eq_true hex', ↓reduceIte]
          · have hex' : ¬ ∃ j' < j + 1, y = j' * Q + 1 := by
              rintro ⟨j', hj', rfl⟩
              by_cases hjj : j' = j
              · exact hy (by rw [hjj])
              · exact hex ⟨j', by omega, rfl⟩
            simp only [eq_false hex, eq_false hex', ↓reduceIte]
      · by_cases hkj : k = j
        · subst hkj; simp [RAMState.setMem_eq]
        · simp [RAMState.setMem_eq, hkj, hm31 k (by omega)]
      · repeat' first | apply max_le | exact hjQ1_Z | exact hlin_Z _ (by omega) | omega)
    st5
    ⟨h5r16, h5r17, h5r18, h5r19, fun _ _ _ _ ↦ rfl,
     fun y ↦ by
       simp only [Nat.not_lt_zero, false_and, exists_false, ↓reduceIte]
       rw [h5othM 30 (by decide) (by decide) (by decide) (by decide)]
       exact h4z26 30 (by decide) (by decide) y,
     fun _ hj ↦ by omega⟩
  rcases hpSeed : RAMProg.execFor 30 (dynSeedBody.exec inp) N 0 st5 with ⟨st6, s6, m6⟩
  rw [hpSeed] at hSeed; dsimp only at hSeed
  rcases hSeed with ⟨⟨h6r16, h6r17, h6r18, h6r19, h6othM, h6m30, h6m31⟩, hs6, hm6⟩
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at hs6
  set st6b := (st6.setReg 32 0).setReg 33 N
  have hBfs := bfsTagProg_spec 18 32 33 50 26 27 30 31
    (by omega) (by omega) (by omega) (by decide) (by decide) (by decide) (by decide)
    GR inp st6b 1
    (by rw [show st6b.regs 18 = st6.regs 18 from rfl, h6r18, hGR_N, hG_N])
    (by simp [st6b])
    (by
      rw [show st6b.regs 33 = N from by simp [st6b], hGR_N, hG_N]
      exact Nat.le_mul_of_pos_right N (by omega))
    (fun i hi ↦ by rw [show st6b.mem 26 i = st6.mem 26 i from rfl, h6othM 26 (by decide)
      (by decide)]; exact h5offR i (by omega))
    (fun p hp ↦ by rw [show st6b.mem 27 p = st6.mem 27 p from rfl, h6othM 27 (by decide)
      (by decide)]; exact h5dstR p (by omega))
    (fun x _ ↦ by
      rw [show st6b.mem 30 x = st6.mem 30 x from rfl, h6m30 x]
      split_ifs <;> omega)
    (fun k hk ↦ by
      have hkN : k < N := by simpa [st6b] using hk
      rw [show st6b.mem 31 k = st6.mem 31 k from rfl, h6m31 k hkN,
        show st6b.mem 30 (k * Q + 1) = st6.mem 30 (k * Q + 1) from rfl, h6m30 (k * Q + 1)]
      have hlt : k * Q + 1 < N * Q := by
        calc k * Q + 1 < k * Q + Q := by omega
          _ = (k + 1) * Q := by ring
          _ ≤ N * Q := Nat.mul_le_mul_right Q hkN
      have hex : ∃ j' < N, k * Q + 1 = j' * Q + 1 := ⟨k, hkN, rfl⟩
      refine ⟨by omega, ?_⟩
      simp only [eq_true hex, ↓reduceIte, ne_eq, one_ne_zero, not_false_eq_true])
    (fun a ha b hb hne ↦ by
      have haN : a < N := by simpa [st6b] using ha
      have hbN : b < N := by simpa [st6b] using hb
      rw [show st6b.mem 31 a = st6.mem 31 a from rfl, show st6b.mem 31 b = st6.mem 31 b from rfl,
        h6m31 a haN, h6m31 b hbN]
      intro heq
      have hdiv : (a * Q + 1) / Q = (b * Q + 1) / Q := congrArg (· / Q) heq
      rw [Nat.mul_comm a Q, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega),
        Nat.mul_comm b Q, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega)] at hdiv
      omega)
    (fun y _ hne ↦ by
      rw [show st6b.mem 30 y = st6.mem 30 y from rfl, h6m30 y] at hne
      split_ifs at hne with hex
      · rcases hex with ⟨j, hj, rfl⟩
        exact ⟨j, by simpa [st6b] using hj,
          by rw [show st6b.mem 31 j = st6.mem 31 j from rfl, h6m31 j hj]⟩
      · exact absurd rfl hne)
  rcases hpBfs : (bfsTagProg 18 32 33 50 26 27 30 31).exec inp st6b with ⟨st7, s7, m7⟩
  rw [hpBfs] at hBfs; dsimp only at hBfs
  rcases hBfs with ⟨h7tag, h7othM, h7loR, hs7, hm7⟩
  have hSeed_e : dynInitSeedProg.exec inp st5 =
      (st6b, 1 + s6 + 2, max (max N m6) (max 0 N)) := by
    have hseq : ∀ p q s, (RAMProg.seq p q).exec inp s =
        let r1 := p.exec inp s; let r2 := q.exec inp r1.1
        (r2.1, r1.2.1 + r2.2.1, max r1.2.2 r2.2.2) := fun _ _ _ ↦ rfl
    dsimp only [dynInitSeedProg, RAMProg.seqList_cons_cons, RAMProg.seqList_singleton]; rw [hseq]
    have hfor : (RAMProg.forRange 30 (.reg 16) dynSeedBody).exec inp st5 =
        (st6, 1 + s6, max N m6) := by
      dsimp [-ne_eq, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
      rw [h5r16, hpSeed]
    rw [hfor]; dsimp [-ne_eq, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
    rw [RAMState.setReg_regs_ne _ (by decide : (16 : ℕ) ≠ 32), h6r16]
  have hrun : (RAMProg.seqList
      [reverseCSRProg 18 50 (Nat.pair 100 1) (Nat.pair 100 2) 26 27 28 29,
       dynInitSeedProg, bfsTagProg 18 32 33 50 26 27 30 31]).exec inp st4 =
      (st7, s5 + (1 + s6 + 2) + s7, max m5 (max (max (max N m6) (max 0 N)) m7)) := by
    have hseq : ∀ p q s, (RAMProg.seq p q).exec inp s =
        let r1 := p.exec inp s; let r2 := q.exec inp r1.1
        (r2.1, r1.2.1 + r2.2.1, max r1.2.2 r2.2.2) := fun _ _ _ ↦ rfl
    dsimp only [RAMProg.seqList_cons_cons, RAMProg.seqList_singleton]
    rw [hseq, hpRev]; dsimp only; rw [hseq, hSeed_e]; dsimp only; rw [hpBfs]; dsimp only
    exact Prod.ext rfl (Prod.ext (Nat.add_assoc _ _ _).symm rfl)
  refine ⟨st7, _, _, hrun, (h7loR 16 (by omega) (by decide) (by decide)).trans
      (by simp [st6b, RAMState.setReg_eq, h6r16, N]),
    (h7loR 17 (by omega) (by decide) (by decide)).trans (by simp [st6b, RAMState.setReg_eq, h6r17]),
    (h7loR 18 (by omega) (by decide) (by decide)).trans
      (by simp [st6b, RAMState.setReg_eq, h6r18, N]),
    (h7loR 19 (by omega) (by decide) (by decide)).trans (by simp [st6b, RAMState.setReg_eq, h6r19]),
    fun i hi ↦ by
      have hge := hpair100_ge 1
      rw [h7othM _ (by omega) (by omega), show st6b.mem (Nat.pair 100 1) i =
        st6.mem (Nat.pair 100 1) i from rfl, h6othM _ (by omega) (by omega),
        h5othM _ (by omega) (by omega) (by omega) (by omega)]; exact h4offG i hi,
    fun k hk ↦ by
      have hge := hpair100_ge 2
      rw [h7othM _ (by omega) (by omega), show st6b.mem (Nat.pair 100 2) k =
        st6.mem (Nat.pair 100 2) k from rfl, h6othM _ (by omega) (by omega),
        h5othM _ (by omega) (by omega) (by omega) (by omega)]; exact h4dstG k hk,
    fun i hi ↦ by
      rw [h7othM 10 (by decide) (by decide), show st6b.mem 10 i = st6.mem 10 i from rfl,
        h6othM 10 (by decide) (by decide),
        h5othM 10 (by decide) (by decide) (by decide) (by decide)]; exact h4m10 i hi,
    fun i hi ↦ ?_, fun i hi ↦ ?_, ?_, ?_⟩
  · have hiQ_lt : i * Q < GR.numVerts := by
      rw [hGR_N, hG_N]
      exact Nat.mul_lt_mul_of_pos_right hi (by omega)
    rw [(h7tag (i * Q) hiQ_lt).1]
    constructor
    · rintro ⟨s, _, hsne, hreach⟩
      rw [show st6b.mem 30 s = st6.mem 30 s from rfl, h6m30 s] at hsne
      split_ifs at hsne with hex
      · rcases hex with ⟨j, hj, rfl⟩
        have hGr : G.reaches (i * Q + 0) (j * Q + 1) :=
          (csrGraph_reaches_rev_iff G GR hGR_N hGR_edge (j * Q + 1) (i * Q)).mp hreach
        exact ⟨⟨j, hj⟩, (hG_reaches ⟨i, hi⟩ ⟨j, hj⟩).mp hGr⟩
      · exact absurd rfl hsne
    · rintro ⟨j, hj_mem⟩
      have hGr : G.reaches (i * Q + 0) (j.val * Q + 1) := (hG_reaches ⟨i, hi⟩ j).mpr hj_mem
      have hGRr : GR.reaches (j.val * Q + 1) (i * Q) :=
        (csrGraph_reaches_rev_iff G GR hGR_N hGR_edge (j.val * Q + 1) (i * Q)).mpr hGr
      have hjQ1_lt : j.val * Q + 1 < GR.numVerts := by
        rw [hGR_N, hG_N]
        calc j.val * Q + 1 < j.val * Q + Q := by omega
          _ = (j.val + 1) * Q := by ring
          _ ≤ N * Q := Nat.mul_le_mul_right Q j.isLt
      refine ⟨j.val * Q + 1, hjQ1_lt, ?_, hGRr⟩
      rw [show st6b.mem 30 (j.val * Q + 1) = st6.mem 30 (j.val * Q + 1) from rfl, h6m30]
      have hex : ∃ j' < N, j.val * Q + 1 = j' * Q + 1 := ⟨j.val, j.isLt, rfl⟩
      simp only [eq_true hex, ↓reduceIte, ne_eq, one_ne_zero, not_false_eq_true]
  · by_cases hne : st7.mem 30 (i * Q) = 0
    · omega
    · have hiQ_lt : i * Q < GR.numVerts := by
        rw [hGR_N, hG_N]
        exact Nat.mul_lt_mul_of_pos_right hi (by omega)
      obtain ⟨y, _, hy, _⟩ := (h7tag (i * Q) hiQ_lt).2 hne
      rw [← hy, show st6b.mem 30 y = st6.mem 30 y from rfl, h6m30 y]; split_ifs <;> omega
  · have hs5' : s5 ≤ 30 * (N * Q) + 30 * Mprod + 30 := by simpa [hG_N, Mprod] using hs5
    have hs7' : s7 ≤ 20 * (N * Q) + 14 * Mprod + 15 := by
      simpa [hGR_N, hGR_M, hG_N, Mprod] using hs7
    dsimp only [N] at hs5' hs7' hs6
    clear * - hs5' hs6 hs7'; omega
  · have hMprod_Z : Mprod ≤ Z := hB3_Z _ (by omega)
    have hNQ_Z : N * Q ≤ Z := hB3_Z _ (by
      have h1 : N * Q ≤ (B + Q + 200) ^ 2 := by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
      have h2 : (B + Q + 200) ^ 2 ≤ (B + Q + 200) ^ 3 := Nat.pow_le_pow_right (by omega) (by decide)
      exact h1.trans h2)
    have hp100_1 : Nat.pair 100 1 ≤ Z := by
      have : Nat.pair 100 1 ≤ 102 ^ 2 := by decide
      have : 102 ^ 2 ≤ (B + Q + 200) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      have : (B + Q + 200) ^ 2 ≤ Z := Nat.pow_le_pow_right (by omega) (by decide)
      omega
    have hp100_2 : Nat.pair 100 2 ≤ Z := by
      have : Nat.pair 100 2 ≤ 103 ^ 2 := by decide
      have : 103 ^ 2 ≤ (B + Q + 200) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      have : (B + Q + 200) ^ 2 ≤ Z := Nat.pow_le_pow_right (by omega) (by decide)
      omega
    have hN_Z : N ≤ Z := hlin_Z N (by omega)
    have hc_Z : ∀ c ≤ 200, c ≤ Z := fun c hc ↦ hlin_Z c (by omega)
    have hm5_Z : m5 ≤ Z := by
      refine hm5.trans ?_; rw [hG_N]
      clear * - hNQ_Z hMprod_Z hp100_1 hp100_2 hc_Z
      repeat' first
        | apply max_le | exact hNQ_Z | exact hMprod_Z | exact hp100_1 | exact hp100_2
        | exact hc_Z _ (by decide)
    have hm6_Z : m6 ≤ Z := hm6.trans (max_le hN_Z le_rfl)
    have hm7_Z : m7 ≤ Z := by
      refine hm7.trans ?_; rw [hGR_N, hGR_M, hG_N]
      have hNQ1_Z : N * Q + 1 ≤ Z := hB3_Z _ (by
        have h1 : N * Q ≤ (B + Q + 200) ^ 2 := by
          rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
        have h2 := sq_add_one_le_cube (B + Q + 200) (by omega)
        clear * - h1 h2; omega)
      clear * - hNQ1_Z hMprod_Z hc_Z
      repeat' first
        | apply max_le | exact hNQ1_Z | exact hMprod_Z | exact hc_Z _ (by decide)
    clear * - hm5_Z hm6_Z hm7_Z hN_Z hc_Z
    repeat' first
      | apply max_le | exact hm5_Z | exact hm6_Z | exact hm7_Z | exact hN_Z
      | exact hc_Z _ (by decide)

private theorem dynEnumInit_phase6 {Sym : Type*} [Fintype Sym] [DecidableEq Sym]
    (D₀ : AdjGraphDB Sym) (D' : DynGraphDB Sym) (q : RE Sym) (st7 : RAMState) (Mprod : ℕ)
    (h7r16 : st7.regs 16 = D'.vList.length) (h7r17 : st7.regs 17 = 2 * q.nodeCount)
    (h7r18 : st7.regs 18 = D'.vList.length * (2 * q.nodeCount)) (h7r19 : st7.regs 19 = Mprod)
    (h7_active_iff : ∀ (i : ℕ) (hi : i < D'.vList.length),
      st7.mem 30 (i * (2 * q.nodeCount)) ≠ 0 ↔
        ∃ j : Fin D'.vList.length, (D'.vList[i]'hi, D'.vList[j.val]) ∈ rpqEval D'.toGraphDB q)
    (h7m30_le : ∀ i < D'.vList.length, st7.mem 30 (i * (2 * q.nodeCount)) ≤ 1) :
    let inp := encodeDBQuery (D₀, q)
    let N := D'.vList.length; let M := D'.edges.card
    let K := Fintype.card Sym + 1; let Q := 2 * q.nodeCount
    let B := max inp.baseBound (max (D'.vList.foldr max 0) (max (N + M) K))
    ∃ st8 s8 m8,
      dynInitCompProg.exec inp st7 = (st8, s8, m8) ∧
      st8.regs 16 = N ∧ st8.regs 17 = Q ∧ st8.regs 18 = N * Q ∧ st8.regs 19 = Mprod ∧
      st8.regs 20 = (activeRowList D' q).length ∧
      (∀ b, b ≠ 14 → ∀ a, st8.mem b a = st7.mem b a) ∧
      (∀ (idx : ℕ) (hidx : idx < (activeRowList D' q).length),
        st8.mem 14 idx = (activeRowList D' q)[idx]'hidx) ∧
      s8 ≤ 10 * N + 2 ∧
      m8 ≤ (B + Q + 200) ^ 8 := by
  set inp := encodeDBQuery (D₀, q)
  set N := D'.vList.length; set M := D'.edges.card
  set K := Fintype.card Sym + 1; set Q := 2 * q.nodeCount
  set B := max inp.baseBound (max (D'.vList.foldr max 0) (max (N + M) K))
  set Z := (B + Q + 200) ^ 8
  have hN_B : N ≤ B := (by omega : N ≤ N + M).trans
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hB4_Z : (B + Q + 200) ^ 4 ≤ Z := Nat.pow_le_pow_right (by omega) (by decide)
  have hle_B4 : ∀ x, x ≤ B + Q + 200 → x ≤ (B + Q + 200) ^ 4 := fun x hx ↦
    hx.trans (Nat.le_self_pow (by decide : 4 ≠ 0) _)
  have hlin_Z : ∀ x, x ≤ B + Q + 200 → x ≤ Z := fun x hx ↦ (hle_B4 x hx).trans hB4_Z
  have hB3_Z : ∀ x, x ≤ (B + Q + 200) ^ 3 → x ≤ Z := fun x hx ↦
    hx.trans (Nat.pow_le_pow_right (by omega) (by decide))
  set st8a := st7.setReg 20 0
  let rowPred : ℕ → Bool := fun i ↦
    if hi : i < N then
      @decide (∃ j : Fin N, (D'.vList[i]'hi, D'.vList[j.val]) ∈ rpqEval D'.toGraphDB q)
        (Classical.propDecidable _)
    else false
  have hComp := RAMProg.execFor_inv 30 (dynCompBody.exec inp) N
    (fun k s ↦
      let pref := (List.range k).filter rowPred
      s.regs 16 = N ∧ s.regs 17 = Q ∧ s.regs 18 = N * Q ∧ s.regs 19 = Mprod ∧
      s.regs 20 = pref.length ∧
      (∀ b, b ≠ 14 → ∀ a, s.mem b a = st7.mem b a) ∧
      (∀ (idx : ℕ) (hidx : idx < pref.length), s.mem 14 idx = pref[idx]'hidx))
    (fun _ ↦ 9) Z
    (fun i hi s ⟨h16, h17, h18, h19, h20, hoth, hbuf⟩ ↦ by
      have hm30 : s.mem 30 (i * Q) = st7.mem 30 (i * Q) := hoth 30 (by decide) _
      have hm30_le : st7.mem 30 (i * Q) ≤ 1 := h7m30_le i hi
      have hlen_le : ((List.range i).filter rowPred).length ≤ i :=
        (List.length_filter_le _ _).trans (by simp)
      have hiQ_Z : i * Q ≤ Z := hB3_Z _ (by
        have : N * Q ≤ (B + Q + 200) ^ 2 := by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
        have : (B + Q + 200) ^ 2 ≤ (B + Q + 200) ^ 3 := Nat.pow_le_pow_right (by omega) (by decide)
        have : i * Q ≤ N * Q := Nat.mul_le_mul_right Q hi.le
        omega)
      have hi_Z : i ≤ Z := hlin_Z i (by omega)
      have hQ_Z : Q ≤ Z := hlin_Z Q (by omega)
      have hlen_Z : ((List.range i).filter rowPred).length ≤ Z := hlin_Z _ (by omega)
      have hlen1_Z : ((List.range i).filter rowPred).length + 1 ≤ Z := hlin_Z _ (by omega)
      have hm30_Z : st7.mem 30 (i * Q) ≤ Z := hlin_Z _ (by omega)
      have hc_Z : ∀ c ≤ 100, c ≤ Z := fun _ hc ↦ hlin_Z _ (by omega)
      dsimp [-ne_eq, dynCompBody, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
      simp only [RAMState.setReg_regs_self,
        RAMState.setReg_regs_ne _ (by decide : (17 : ℕ) ≠ 30),
        RAMState.setReg_regs_ne _ (by decide : (20 : ℕ) ≠ 32),
        RAMState.setReg_regs_ne _ (by decide : (20 : ℕ) ≠ 31),
        RAMState.setReg_regs_ne _ (by decide : (20 : ℕ) ≠ 30),
        RAMState.setReg_regs_ne _ (by decide : (30 : ℕ) ≠ 32),
        RAMState.setReg_regs_ne _ (by decide : (30 : ℕ) ≠ 31),
        h17, h20, hm30]
      by_cases hact : st7.mem 30 (i * Q) = 0
      · have hrp : rowPred i = false := by
          dsimp only [rowPred]; simp only [hi, ↓reduceDIte, decide_eq_false_iff_not]
          intro hex; exact ((h7_active_iff i hi).mpr hex) hact
        simp only [hact, ne_eq, not_true_eq_false, ↓reduceIte]
        refine ⟨⟨by simp [h16], by simp [h17], by simp [h18], by simp [h19], ?_,
          fun b hb a ↦ by simp [hoth b hb a], fun idx hidx ↦ ?_⟩, by omega, ?_⟩
        · rw [filter_range_prefix_step, hrp]; simp [h20]
        · have hf : (List.range (i + 1)).filter rowPred = (List.range i).filter rowPred := by
            rw [filter_range_prefix_step, hrp]; simp
          simp only [hf] at hidx ⊢; exact hbuf idx hidx
        · clear * - hiQ_Z hi_Z hQ_Z hc_Z
          repeat' first
            | apply max_le | exact hiQ_Z | exact hi_Z | exact hQ_Z | exact hc_Z _ (by decide)
      · have hrp : rowPred i = true := by
          dsimp only [rowPred]; simp only [hi, ↓reduceDIte, decide_eq_true_eq]
          exact (h7_active_iff i hi).mp hact
        simp only [hact, ne_eq, not_false_eq_true, ↓reduceIte]
        refine ⟨⟨by simp [h16], by simp [h17], by simp [h18], by simp [h19], ?_,
          fun b hb a ↦ by simp [RAMState.setMem_eq, hb, hoth b hb a], fun idx hidx ↦ ?_⟩,
          by omega, ?_⟩
        · rw [filter_range_prefix_step, hrp]; simp
        · have hf : (List.range (i + 1)).filter rowPred = (List.range i).filter rowPred ++ [i] := by
            rw [filter_range_prefix_step, hrp]; simp
          simp only [hf] at hidx ⊢
          rw [List.length_append, List.length_singleton] at hidx
          by_cases hlt : idx < ((List.range i).filter rowPred).length
          · rw [List.getElem_append_left hlt]
            simp [RAMState.setMem_eq, show idx ≠ ((List.range i).filter rowPred).length by omega,
              hbuf idx hlt]
          · have heq : idx = ((List.range i).filter rowPred).length := by omega
            subst heq; rw [List.getElem_append_right le_rfl]; simp [RAMState.setMem_eq]
        · clear * - hiQ_Z hi_Z hQ_Z hlen_Z hlen1_Z hm30_Z hc_Z
          repeat' first
            | apply max_le | exact hiQ_Z | exact hi_Z | exact hQ_Z | exact hlen_Z
            | exact hlen1_Z | exact hm30_Z | exact hc_Z _ (by decide))
    st8a
    ⟨by simp [st8a, h7r16, N], by simp [st8a, h7r17, Q], by simp [st8a, h7r18, N, Q],
     by simp [st8a, h7r19], by simp [st8a], fun _ _ _ ↦ rfl, fun _ hidx ↦ by simp at hidx⟩
  rcases hpComp : RAMProg.execFor 30 (dynCompBody.exec inp) N 0 st8a with ⟨st8, s8, m8⟩
  rw [hpComp] at hComp; dsimp only at hComp
  rcases hComp with ⟨⟨h8r16, h8r17, h8r18, h8r19, h8r20, h8othM, h8buf⟩, hs8, hm8⟩
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at hs8
  have hComp_e : dynInitCompProg.exec inp st7 =
      (st8, 1 + (1 + s8), max 0 (max N m8)) := by
    dsimp [-ne_eq, dynInitCompProg, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
    rw [show st7.setReg 20 0 = st8a from rfl]
    rw [show st8a.regs 16 = N from by simp [st8a, h7r16, N], hpComp]
  have hrows_eq : (List.range N).filter rowPred = activeRowList D' q := rfl
  have hm8_Z : m8 ≤ Z := hm8.trans (max_le (hlin_Z _ (by omega)) le_rfl)
  have hN_Z : N ≤ Z := hlin_Z N (by omega)
  refine ⟨st8, 1 + (1 + s8), max 0 (max N m8), hComp_e, h8r16, h8r17, h8r18, h8r19,
    hrows_eq ▸ h8r20, h8othM, fun idx hidx ↦ by simpa [hrows_eq] using h8buf idx (hrows_eq ▸ hidx),
    by omega, max_le (Nat.zero_le _) (max_le hN_Z hm8_Z)⟩

/-- Exact `O(|D'| |q|)` specification of `dynEnumInit` starting from any persistent state `st`
satisfying `DynStateInv D' st` and `∀ b ≥ 6, ∀ a, st.mem b a = 0`. -/
theorem dynEnumInit_spec {Sym : Type*} [Fintype Sym] [DecidableEq Sym]
    (D₀ : AdjGraphDB Sym) (D' : DynGraphDB Sym) (q : RE Sym) (st : RAMState)
    (hinv : DynStateInv D' st) (hzero6 : ∀ b ≥ 6, ∀ a, st.mem b a = 0) :
    let inp := encodeDBQuery (D₀, q)
    let N := D'.vList.length; let M := D'.edges.card
    let K := Fintype.card Sym + 1; let Q := 2 * q.nodeCount
    let B := max inp.baseBound (max (D'.vList.foldr max 0) (max (N + M) K))
    ∃ (st' : RAMState) (steps maxW : ℕ),
      dynEnumInit.exec inp st = (st', steps, maxW) ∧
      DynEnumCursorInv D' q st' ∧
      st'.regs 21 = 0 ∧ st'.regs 23 = 0 ∧ st'.regs 24 = 0 ∧
      steps ≤ 900 * Q * (N * K + M + 1) + 300 ∧
      maxW ≤ (B + Q + 200) ^ 8 := by
  let inp := encodeDBQuery (D₀, q)
  set N := D'.vList.length; set M := D'.edges.card
  set K := Fintype.card Sym + 1; set Q := 2 * q.nodeCount
  set B := max inp.baseBound (max (D'.vList.foldr max 0) (max (N + M) K))
  set Z := (B + Q + 200) ^ 8
  have hQ_ge2 : 2 ≤ Q := by have := q.one_le_nodeCount; omega
  have hK_pos : 1 ≤ K := by omega
  have hpair100_ge : ∀ b', 10000 ≤ Nat.pair 100 b' := fun b' ↦ by
    dsimp only [Nat.pair]; split_ifs with h
    · have : 100 * 100 ≤ b' * b' := Nat.mul_le_mul (by omega) (by omega); omega
    · omega
  obtain ⟨st4, s13, m13, G, hp13, hG_N, hG_Mle, h4offG, h4dstG, hG_reaches, h4r16, h4r17, h4r18,
    h4r19, h4m10, h4z26, hs13, hm13⟩ := dynEnumInit_phase13 D₀ D' q st hinv hzero6
  set Mprod := G.numEdges
  obtain ⟨st7, s45, m45, hp45, h7r16, h7r17, h7r18, h7r19, h7offG, h7dstG, h7m10, h7_active_iff,
    h7m30_le, hs45, hm45⟩ := dynEnumInit_phase45 D₀ D' q st4 G hG_N hG_Mle h4offG h4dstG
      hG_reaches h4r16 h4r17 h4r18 h4r19 h4m10 h4z26
  obtain ⟨st8, s8, m8, hComp_e, h8r16, h8r17, h8r18, h8r19, h8r20, h8othM, h8buf, hs8, hm8⟩ :=
    dynEnumInit_phase6 D₀ D' q st7 Mprod h7r16 h7r17 h7r18 h7r19 h7_active_iff h7m30_le
  set stF := ((((st8.setReg 21 0).setReg 22 0).setReg 23 0).setReg 24 0).setReg 25 0
  have hCurs_e : dynInitCursProg.exec inp st8 =
      (stF, 5, max 0 (max 0 (max 0 (max 0 0)))) := rfl
  have hseqList_app : ∀ (ps₁ ps₂ : List RAMProg) (s : RAMState),
      ps₁ ≠ [] → ps₂ ≠ [] →
      (RAMProg.seqList (ps₁ ++ ps₂)).exec inp s =
        let r1 := (RAMProg.seqList ps₁).exec inp s
        let r2 := (RAMProg.seqList ps₂).exec inp r1.1
        (r2.1, r1.2.1 + r2.2.1, max r1.2.2 r2.2.2) := by
    intro ps₁ ps₂
    induction ps₁ with
    | nil => intro _ h; exact (h rfl).elim
    | cons a rest ih =>
      intro s _ h2
      cases rest with
      | nil => cases ps₂ with | nil => exact (h2 rfl).elim | cons b bs => rfl
      | cons a' rest' =>
        have hstep : (RAMProg.seqList (a :: (a' :: rest' ++ ps₂))).exec inp s =
            let r1 := a.exec inp s
            let r2 := (RAMProg.seqList (a' :: rest' ++ ps₂)).exec inp r1.1
            (r2.1, r1.2.1 + r2.2.1, max r1.2.2 r2.2.2) := rfl
        have hrhs : (RAMProg.seqList (a :: a' :: rest')).exec inp s =
            let r1 := a.exec inp s
            let r2 := (RAMProg.seqList (a' :: rest')).exec inp r1.1
            (r2.1, r1.2.1 + r2.2.1, max r1.2.2 r2.2.2) := rfl
        rw [List.cons_append, hstep]; dsimp only
        rw [ih _ (List.cons_ne_nil _ _) h2, hrhs]; dsimp only
        exact Prod.ext rfl (Prod.ext (Nat.add_assoc _ _ _).symm (max_assoc _ _ _).symm)
  have hrun : dynEnumInit.exec inp st =
      (stF, s13 + s45 + s8 + 5,
       max m13 (max m45 (max m8 (max 0 (max 0 (max 0 (max 0 0))))))) := by
    have hsplit1 : dynEnumInit = RAMProg.seqList
        ([dynCSRBuildProg, dynInitSetupProg, dynProdSubProg, dynInitCopyProg] ++
         ([reverseCSRProg 18 50 (Nat.pair 100 1) (Nat.pair 100 2) 26 27 28 29,
           dynInitSeedProg, bfsTagProg 18 32 33 50 26 27 30 31] ++
          [dynInitCompProg, dynInitCursProg])) := rfl
    rw [hsplit1,
      hseqList_app _ _ _ (List.cons_ne_nil _ _)
        (List.append_ne_nil_of_left_ne_nil (List.cons_ne_nil _ _) _), hp13]; dsimp only
    rw [hseqList_app _ _ _ (List.cons_ne_nil _ _) (List.cons_ne_nil _ _), hp45]; dsimp only
    have hseq : ∀ p q s, (RAMProg.seq p q).exec inp s =
        let r1 := p.exec inp s; let r2 := q.exec inp r1.1
        (r2.1, r1.2.1 + r2.2.1, max r1.2.2 r2.2.2) := fun _ _ _ ↦ rfl
    dsimp only [RAMProg.seqList_cons_cons, RAMProg.seqList_singleton]
    rw [hseq, hComp_e]; dsimp only; rw [hCurs_e]; dsimp only
    refine Prod.ext rfl (Prod.ext ?_ rfl); dsimp only; omega
  have hF_m100_1 : ∀ i ≤ N * Q, stF.mem (Nat.pair 100 1) i = G.off i := fun i hi ↦ by
    have hge := hpair100_ge 1
    simp only [stF, RAMState.setReg_mem]; rw [h8othM _ (by omega)]; exact h7offG i hi
  have hF_m100_2 : ∀ k < G.numEdges, stF.mem (Nat.pair 100 2) k = G.dst k := fun k hk ↦ by
    have hge := hpair100_ge 2
    simp only [stF, RAMState.setReg_mem]; rw [h8othM _ (by omega)]; exact h7dstG k hk
  have hF_m10 : ∀ (i : ℕ) (hi : i < N), stF.mem 10 i = D'.vList[i]'hi := fun i hi ↦ by
    simp only [stF, RAMState.setReg_mem]; rw [h8othM 10 (by decide)]; exact h7m10 i hi
  refine ⟨stF, _, _, hrun, ⟨G, hG_N, hG_Mle, hF_m100_1, hF_m100_2,
    hG_reaches, by simp [stF, h8r16], by simp [stF, h8r17], by simp [stF, h8r18],
    by simp [stF, h8r19, Mprod], by simp [stF, h8r20], hF_m10,
    fun k hk ↦ by simpa [stF] using h8buf k hk,
    by simp [stF], by simp [stF], fun h ↦ by simp [stF] at h⟩,
    by simp [stF], by simp [stF], by simp [stF], ?_, ?_⟩
  · have hN_le_NK : N ≤ N * K := Nat.le_mul_of_pos_right N hK_pos
    have hNQ_le : N * Q ≤ Q * (N * K + M + 1) := by
      rw [Nat.mul_comm N Q]; exact Nat.mul_le_mul_left Q (by omega)
    have hMprod_le2 : Mprod ≤ 2 * Q * (N * K + M + 1) := by
      calc Mprod ≤ 2 * Q * (N + M) := hG_Mle
        _ ≤ 2 * Q * (N * K + M + 1) := Nat.mul_le_mul_left _ (by omega)
    have hN_le_Q : N ≤ Q * (N * K + M + 1) := by
      calc N ≤ N * Q := Nat.le_mul_of_pos_right N (by omega)
        _ ≤ Q * (N * K + M + 1) := hNQ_le
    dsimp only [N, M, K, Q] at hN_le_Q hNQ_le hMprod_le2 ⊢
    simp only [Nat.mul_assoc] at hs13 hMprod_le2 hN_le_Q hNQ_le ⊢
    clear * - hs13 hs45 hs8 hN_le_Q hNQ_le hMprod_le2; omega
  · clear * - hm13 hm45 hm8
    exact max_le hm13 (max_le hm45 (max_le hm8
      (max_le (Nat.zero_le _) (max_le (Nat.zero_le _)
        (max_le (Nat.zero_le _) (max_le (Nat.zero_le _) (Nat.zero_le _)))))))

end

end Papers.arxiv_2101_01945
