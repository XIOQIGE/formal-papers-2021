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

public import Papers.arxiv_2101_01945.DynGraphDBUpdate
public import Papers.arxiv_2101_01945.EnumUpperDynamicInit

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 6 (Theorem 6.1): Dynamic Sorted RPQ Enumeration

Completes **Theorem 6.1** (`crossProductEnumTheorem`):
- `dynEnumInitFast`: wraps `dynEnumInit` with an `O(1)` fast path when `|V_{D'}| = 0`.
- `dynEnumNext`: cursor-advancing routine emitting buffered targets in `O(1)` or running a single
  forward `bfsTagProg` on the next active row in `O(|D'| |q|)` worst-case steps.
- `crossProductDynEnum`: complete `RAMDynamicEnumerator` achieving `O(|D₀|)` preprocessing,
  `O(1)` worst-case updates, and `O(|D'| |q|)` worst-case delay in strict `D'.PairLt` order.
- `crossProductEnumTheorem`: formal statement and proof of **Theorem 6.1**.
-/

namespace Papers.arxiv_2101_01945

public section

/-! ### 1. Sorted Target-Pair Stream Semantics -/

/-- Sorted list of emitted pairs `(D.vList[i], D.vList[j])` for row index `i`. -/
@[expose] noncomputable def rowPairs {Sym : Type*} [DecidableEq Sym]
    (D : DynGraphDB Sym) (q : RE Sym) (i : ℕ) : List (ℕ × ℕ) :=
  if hi : i < D.vList.length then
    (rowTargetList D q i hi).map fun j ↦ (D.vList[i]'hi, D.vList.getD j 0)
  else []

/-- Full lexicographically sorted list of all pairs in `rpqEval D.toGraphDB q`. -/
@[expose] noncomputable def allSortedPairs {Sym : Type*} [DecidableEq Sym]
    (D : DynGraphDB Sym) (q : RE Sym) : List (ℕ × ℕ) :=
  (activeRowList D q).flatMap (rowPairs D q)

theorem allSortedPairs_eq {Sym : Type*} [DecidableEq Sym] (D : DynGraphDB Sym) (q : RE Sym) :
    allSortedPairs D q = (activeRowList D q).flatMap (rowPairs D q) := rfl

theorem mem_activeRowList_iff {Sym : Type*} [DecidableEq Sym]
    (D : DynGraphDB Sym) (q : RE Sym) (i : ℕ) :
    i ∈ activeRowList D q ↔
      ∃ hi : i < D.vList.length,
        ∃ (j : Fin D.vList.length),
          (D.vList[i]'hi, D.vList[j.val]) ∈ rpqEval D.toGraphDB q := by
  simp only [activeRowList_eq, List.mem_filter, List.mem_range]
  constructor
  · rintro ⟨hi, hpred⟩
    simp only [hi, ↓reduceDIte, decide_eq_true_eq] at hpred
    exact ⟨hi, hpred⟩
  · rintro ⟨hi, h⟩
    refine ⟨hi, ?_⟩
    simp only [hi, ↓reduceDIte, decide_eq_true_eq]
    exact h

theorem mem_rowTargetList_iff {Sym : Type*} [DecidableEq Sym]
    (D : DynGraphDB Sym) (q : RE Sym) (i : ℕ) (hi : i < D.vList.length) (j : ℕ) :
    j ∈ rowTargetList D q i hi ↔
      ∃ hj : j < D.vList.length, (D.vList[i]'hi, D.vList[j]'hj) ∈ rpqEval D.toGraphDB q := by
  simp only [rowTargetList_eq, List.mem_filter, List.mem_range]
  constructor
  · rintro ⟨hj, hpred⟩
    simp only [hj, ↓reduceDIte, decide_eq_true_eq] at hpred
    exact ⟨hj, hpred⟩
  · rintro ⟨hj, h⟩
    refine ⟨hj, ?_⟩
    simp only [hj, ↓reduceDIte, decide_eq_true_eq]
    exact h

private theorem list_getD_eq {α : Type*} (l : List α) (d : α) {i : ℕ} (hi : i < l.length) :
    l.getD i d = l[i]'hi := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

private theorem list_idxOf_getElem {α : Type*} [BEq α] [LawfulBEq α] {l : List α}
    (hnd : l.Nodup) (i : ℕ) (hi : i < l.length) :
    l.idxOf (l[i]'hi) = i := by
  have hlt : l.idxOf (l[i]'hi) < l.length := List.idxOf_lt_length_of_mem (List.getElem_mem hi)
  exact (hnd.getElem_inj_iff (hi := hlt) (hj := hi)).mp (List.getElem_idxOf hlt)

theorem rowTargetList_nonempty_of_mem_active {Sym : Type*} [DecidableEq Sym]
    (D : DynGraphDB Sym) (q : RE Sym) (i : ℕ) (hmem : i ∈ activeRowList D q) :
    ∃ hi : i < D.vList.length, 0 < (rowTargetList D q i hi).length := by
  obtain ⟨hi, j, hj⟩ := (mem_activeRowList_iff D q i).mp hmem
  exact ⟨hi, List.length_pos_of_mem ((mem_rowTargetList_iff D q i hi j.val).mpr ⟨j.isLt, hj⟩)⟩

theorem pairwise_lt_activeRowList {Sym : Type*} [DecidableEq Sym]
    (D : DynGraphDB Sym) (q : RE Sym) :
    (activeRowList D q).Pairwise (· < ·) :=
  List.pairwise_lt_range.filter _

theorem pairwise_lt_rowTargetList {Sym : Type*} [DecidableEq Sym]
    (D : DynGraphDB Sym) (q : RE Sym) (i : ℕ) (hi : i < D.vList.length) :
    (rowTargetList D q i hi).Pairwise (· < ·) :=
  List.pairwise_lt_range.filter _

theorem mem_allSortedPairs_iff {Sym : Type*} [DecidableEq Sym]
    (D : DynGraphDB Sym) (q : RE Sym) (p : ℕ × ℕ) :
    p ∈ allSortedPairs D q ↔ p ∈ rpqEval D.toGraphDB q := by
  rcases p with ⟨u, v⟩
  simp only [allSortedPairs, List.mem_flatMap, mem_activeRowList_iff]
  constructor
  · rintro ⟨i, ⟨hi, _⟩, hp⟩
    simp only [rowPairs, hi, ↓reduceDIte, List.mem_map, Prod.mk.injEq] at hp
    rcases hp with ⟨j, hjmem, rfl, rfl⟩
    obtain ⟨hj, hrel⟩ := (mem_rowTargetList_iff D q i hi j).mp hjmem
    rwa [list_getD_eq _ _ hj]
  · intro hrel
    have huV : u ∈ D.vList := List.mem_toFinset.mp hrel.1
    have hvV : v ∈ D.vList := List.mem_toFinset.mp hrel.2.1
    set i := D.vList.idxOf u
    set j := D.vList.idxOf v
    have hi : i < D.vList.length := List.idxOf_lt_length_of_mem huV
    have hj : j < D.vList.length := List.idxOf_lt_length_of_mem hvV
    have hgi : D.vList[i]'hi = u := List.getElem_idxOf hi
    have hgj : D.vList[j]'hj = v := List.getElem_idxOf hj
    refine ⟨i, ⟨hi, ⟨j, hj⟩, by rwa [hgi, hgj]⟩, ?_⟩
    simp only [rowPairs, hi, ↓reduceDIte, List.mem_map, Prod.mk.injEq]
    refine ⟨j, (mem_rowTargetList_iff D q i hi j).mpr ⟨hj, by rwa [hgi, hgj]⟩, hgi, ?_⟩
    rw [list_getD_eq _ _ hj, hgj]

theorem pairwise_allSortedPairs {Sym : Type*} [DecidableEq Sym]
    (D : DynGraphDB Sym) (q : RE Sym) :
    (allSortedPairs D q).Pairwise D.PairLt := by
  rw [allSortedPairs, List.pairwise_flatMap]
  refine ⟨fun i hi_mem ↦ ?_, ?_⟩
  · obtain ⟨hi, _⟩ := (mem_activeRowList_iff D q i).mp hi_mem
    simp only [rowPairs, hi, ↓reduceDIte, List.pairwise_map]
    refine (pairwise_lt_rowTargetList D q i hi).imp_of_mem fun {j₁ j₂} hj₁ hj₂ hlt ↦ ?_
    obtain ⟨hj₁', _⟩ := (mem_rowTargetList_iff D q i hi j₁).mp hj₁
    obtain ⟨hj₂', _⟩ := (mem_rowTargetList_iff D q i hi j₂).mp hj₂
    refine Or.inr ⟨rfl, ?_⟩
    rw [list_getD_eq _ _ hj₁', list_getD_eq _ _ hj₂',
      list_idxOf_getElem D.vList_nodup j₁ hj₁', list_idxOf_getElem D.vList_nodup j₂ hj₂']
    exact hlt
  · refine (pairwise_lt_activeRowList D q).imp_of_mem fun {i₁ i₂} hi₁ hi₂ hlt ↦ ?_
    obtain ⟨hi₁', _⟩ := (mem_activeRowList_iff D q i₁).mp hi₁
    obtain ⟨hi₂', _⟩ := (mem_activeRowList_iff D q i₂).mp hi₂
    intro a ha b hb
    simp only [rowPairs, hi₁', hi₂', ↓reduceDIte, List.mem_map] at ha hb
    rcases ha with ⟨j₁, _, rfl⟩
    rcases hb with ⟨j₂, _, rfl⟩
    refine Or.inl ?_
    dsimp only
    rw [list_idxOf_getElem D.vList_nodup i₁ hi₁', list_idxOf_getElem D.vList_nodup i₂ hi₂']
    exact hlt

theorem nodup_allSortedPairs {Sym : Type*} [DecidableEq Sym]
    (D : DynGraphDB Sym) (q : RE Sym) :
    (allSortedPairs D q).Nodup := by
  refine (pairwise_allSortedPairs D q).imp fun {a b} h hab ↦ ?_
  subst hab
  rcases h with hlt | ⟨_, hlt⟩ <;> exact Nat.lt_irrefl _ hlt

theorem length_allSortedPairs {Sym : Type*} [DecidableEq Sym]
    (D : DynGraphDB Sym) (q : RE Sym) :
    (allSortedPairs D q).length = (rpqEvalFinset D.toGraphDB q).card := by
  rw [← List.toFinset_card_of_nodup (nodup_allSortedPairs D q)]
  congr 1
  ext p
  rw [List.mem_toFinset, mem_allSortedPairs_iff, mem_rpqEvalFinset_iff]

/-- Remaining suffix of `allSortedPairs D q` encoded by a cursor state `st`. -/
@[expose] noncomputable def cursorRemaining {Sym : Type*} [DecidableEq Sym]
    (D : DynGraphDB Sym) (q : RE Sym) (st : RAMState) : List (ℕ × ℕ) :=
  (if st.regs 24 < st.regs 23 then (rowPairs D q (st.regs 22)).drop (st.regs 24) else []) ++
    ((activeRowList D q).drop (st.regs 21)).flatMap (rowPairs D q)

theorem cursorRemaining_eq {Sym : Type*} [DecidableEq Sym] (D : DynGraphDB Sym) (q : RE Sym)
    (st : RAMState) :
    cursorRemaining D q st =
      (if st.regs 24 < st.regs 23 then (rowPairs D q (st.regs 22)).drop (st.regs 24) else []) ++
        ((activeRowList D q).drop (st.regs 21)).flatMap (rowPairs D q) := rfl

/-! ### 2. `dynEnumInitFast`, `dynEnumNext`, and `crossProductDynEnum` -/

/-- `dynEnumInit` with an `O(1)` fast path when `D'` has zero vertices (`reg 3 = 0`). -/
@[expose] def dynEnumInitFast : RAMProg :=
  .ite (.reg 3)
    dynEnumInit
    (RAMProg.seqList
      [ .assign 16 (.lit 0)
      , .assign 17 (.lit 0)
      , .assign 18 (.lit 0)
      , .assign 19 (.lit 0)
      , .assign 20 (.lit 0)
      , .assign 21 (.lit 0)
      , .assign 22 (.lit 0)
      , .assign 23 (.lit 0)
      , .assign 24 (.lit 0)
      , .assign 25 (.lit 0) ])

theorem dynEnumInitFast_eq :
    dynEnumInitFast =
      .ite (.reg 3)
        dynEnumInit
        (RAMProg.seqList
          [ .assign 16 (.lit 0)
          , .assign 17 (.lit 0)
          , .assign 18 (.lit 0)
          , .assign 19 (.lit 0)
          , .assign 20 (.lit 0)
          , .assign 21 (.lit 0)
          , .assign 22 (.lit 0)
          , .assign 23 (.lit 0)
          , .assign 24 (.lit 0)
          , .assign 25 (.lit 0) ]) := rfl

/-- Cursor-advancing program for **Theorem 6.1**:
- If buffered targets remain (`reg 24 < reg 23`), emits `(idx2id[r22], idx2id[buf[r24]])` in `O(1)`.
- Else if active rows remain (`reg 21 < reg 20`), runs one forward `bfsTagProg` from `(curRow, 0)`,
  compacts reachable `(j, 1)` targets into `bank 15`, and emits the first target in `O(|D'| |q|)`.
- Else terminates by setting `reg 26 := 0` in `O(1)`. -/
@[expose] def dynEnumNext : RAMProg :=
  .ite (.binOp .lt (.reg 24) (.reg 23))
    (RAMProg.seqList
      [ .load 27 (.lit 10) (.reg 22)
      , .load 29 (.lit 15) (.reg 24)
      , .load 28 (.lit 10) (.reg 29)
      , .assign 24 (.binOp .add (.reg 24) (.lit 1))
      , .assign 26 (.lit 1) ])
    (.ite (.binOp .lt (.reg 21) (.reg 20))
      (RAMProg.seqList
        [ .load 22 (.lit 14) (.reg 21)
        , .assign 21 (.binOp .add (.reg 21) (.lit 1))
        , .forRange 30 (.reg 18) (.store (.lit 32) (.reg 30) (.lit 0))
        , .assign 31 (.binOp .mul (.reg 22) (.reg 17))
        , .store (.lit 32) (.reg 31) (.lit 1)
        , .store (.lit 33) (.lit 0) (.reg 31)
        , .assign 34 (.lit 0)
        , .assign 35 (.lit 1)
        , bfsTagProg 18 34 35 50 (Nat.pair 100 1) (Nat.pair 100 2) 32 33
        , .assign 23 (.lit 0)
        , .forRange 30 (.reg 16)
            (RAMProg.seqList
              [ .assign 31 (.binOp .add (.binOp .mul (.reg 30) (.reg 17)) (.lit 1))
              , .load 36 (.lit 32) (.reg 31)
              , .ite (.reg 36)
                  (RAMProg.seqList
                    [ .store (.lit 15) (.reg 23) (.reg 30)
                    , .assign 23 (.binOp .add (.reg 23) (.lit 1)) ])
                  .skip ])
        , .load 27 (.lit 10) (.reg 22)
        , .load 29 (.lit 15) (.lit 0)
        , .load 28 (.lit 10) (.reg 29)
        , .assign 24 (.lit 1)
        , .assign 26 (.lit 1) ])
      (.assign 26 (.lit 0)))

theorem dynEnumNext_eq :
    dynEnumNext =
      .ite (.binOp .lt (.reg 24) (.reg 23))
        (RAMProg.seqList
          [ .load 27 (.lit 10) (.reg 22)
          , .load 29 (.lit 15) (.reg 24)
          , .load 28 (.lit 10) (.reg 29)
          , .assign 24 (.binOp .add (.reg 24) (.lit 1))
          , .assign 26 (.lit 1) ])
        (.ite (.binOp .lt (.reg 21) (.reg 20))
          (RAMProg.seqList
            [ .load 22 (.lit 14) (.reg 21)
            , .assign 21 (.binOp .add (.reg 21) (.lit 1))
            , .forRange 30 (.reg 18) (.store (.lit 32) (.reg 30) (.lit 0))
            , .assign 31 (.binOp .mul (.reg 22) (.reg 17))
            , .store (.lit 32) (.reg 31) (.lit 1)
            , .store (.lit 33) (.lit 0) (.reg 31)
            , .assign 34 (.lit 0)
            , .assign 35 (.lit 1)
            , bfsTagProg 18 34 35 50 (Nat.pair 100 1) (Nat.pair 100 2) 32 33
            , .assign 23 (.lit 0)
            , .forRange 30 (.reg 16)
                (RAMProg.seqList
                  [ .assign 31 (.binOp .add (.binOp .mul (.reg 30) (.reg 17)) (.lit 1))
                  , .load 36 (.lit 32) (.reg 31)
                  , .ite (.reg 36)
                      (RAMProg.seqList
                        [ .store (.lit 15) (.reg 23) (.reg 30)
                        , .assign 23 (.binOp .add (.reg 23) (.lit 1)) ])
                      .skip ])
            , .load 27 (.lit 10) (.reg 22)
            , .load 29 (.lit 15) (.lit 0)
            , .load 28 (.lit 10) (.reg 29)
            , .assign 24 (.lit 1)
            , .assign 26 (.lit 1) ])
          (.assign 26 (.lit 0))) := rfl

/-- Complete dynamic Word-RAM enumerator for **Theorem 6.1** (`crossProductEnumTheorem`). -/
@[expose] def crossProductDynEnum : RAMDynamicEnumerator where
  wExp := 32
  hwExp := by decide
  hasItemReg := 26
  outFstReg := 27
  outSndReg := 28
  updTagReg := 6
  updArg1Reg := 7
  updArg2Reg := 8
  updArg3Reg := 9
  prep := dynEnumPrep
  update := dynEnumUpdate
  enumInit := dynEnumInitFast
  enumNext := dynEnumNext

theorem crossProductDynEnum_wExp :
    crossProductDynEnum.wExp = 32 := rfl
theorem crossProductDynEnum_hasItemReg :
    crossProductDynEnum.hasItemReg = 26 := rfl
theorem crossProductDynEnum_outFstReg :
    crossProductDynEnum.outFstReg = 27 := rfl
theorem crossProductDynEnum_outSndReg :
    crossProductDynEnum.outSndReg = 28 := rfl
theorem crossProductDynEnum_updTagReg :
    crossProductDynEnum.updTagReg = 6 := rfl
theorem crossProductDynEnum_updArg1Reg :
    crossProductDynEnum.updArg1Reg = 7 := rfl
theorem crossProductDynEnum_updArg2Reg :
    crossProductDynEnum.updArg2Reg = 8 := rfl
theorem crossProductDynEnum_updArg3Reg :
    crossProductDynEnum.updArg3Reg = 9 := rfl
theorem crossProductDynEnum_prep :
    crossProductDynEnum.prep = dynEnumPrep := rfl
theorem crossProductDynEnum_update :
    crossProductDynEnum.update = dynEnumUpdate := rfl
theorem crossProductDynEnum_enumInit :
    crossProductDynEnum.enumInit = dynEnumInitFast := rfl
theorem crossProductDynEnum_enumNext :
    crossProductDynEnum.enumNext = dynEnumNext := rfl

/-! ### 3. Specification of `dynEnumNext` -/

private def compTgtBody : RAMProg := RAMProg.seqList
  [ .assign 31 (.binOp .add (.binOp .mul (.reg 30) (.reg 17)) (.lit 1))
  , .load 36 (.lit 32) (.reg 31)
  , .ite (.reg 36)
      (RAMProg.seqList
        [ .store (.lit 15) (.reg 23) (.reg 30)
        , .assign 23 (.binOp .add (.reg 23) (.lit 1)) ])
      .skip ]

private theorem dynEnumNext_compTgt (inp : RAMInput) (st4 : RAMState)
    (N Q E R_len rowPos r B Z : ℕ) (tgtPred : ℕ → Bool)
    (hQ_ge2 : 2 ≤ Q) (hN_B : N ≤ B) (hlin_Z : ∀ x ≤ B + Q + 200, x ≤ Z)
    (hNQ_Z : N * Q + 1 ≤ Z)
    (h4m32_iff : ∀ j < N, st4.mem 32 (j * Q + 1) ≠ 0 ↔ tgtPred j = true)
    (h4m32_le1 : ∀ y < N * Q, st4.mem 32 y ≤ 1)
    (h4r16 : st4.regs 16 = N) (h4r17 : st4.regs 17 = Q) (h4r18 : st4.regs 18 = N * Q)
    (h4r19 : st4.regs 19 = E) (h4r20 : st4.regs 20 = R_len)
    (h4r21 : st4.regs 21 = rowPos + 1) (h4r22 : st4.regs 22 = r) :
    let res := RAMProg.execFor 30 (compTgtBody.exec inp) N 0 (st4.setReg 23 0)
    let pref := (List.range N).filter tgtPred
    res.1.regs 16 = N ∧ res.1.regs 17 = Q ∧ res.1.regs 18 = N * Q ∧ res.1.regs 19 = E ∧
    res.1.regs 20 = R_len ∧ res.1.regs 21 = rowPos + 1 ∧ res.1.regs 22 = r ∧
    res.1.regs 23 = pref.length ∧
    (∀ b, b ≠ 15 → ∀ a, res.1.mem b a = st4.mem b a) ∧
    (∀ (idx : ℕ) (hidx : idx < pref.length), res.1.mem 15 idx = pref[idx]'hidx) ∧
    res.2.1 ≤ N + N * 10 ∧ res.2.2 ≤ max N Z := by
  have hComp := RAMProg.execFor_inv 30 (compTgtBody.exec inp) N
    (fun k s ↦
      let pref := (List.range k).filter tgtPred
      s.regs 16 = N ∧ s.regs 17 = Q ∧ s.regs 18 = N * Q ∧ s.regs 19 = E ∧
      s.regs 20 = R_len ∧ s.regs 21 = rowPos + 1 ∧ s.regs 22 = r ∧
      s.regs 23 = pref.length ∧
      (∀ b, b ≠ 15 → ∀ a, s.mem b a = st4.mem b a) ∧
      (∀ (idx : ℕ) (hidx : idx < pref.length), s.mem 15 idx = pref[idx]'hidx))
    (fun _ ↦ 10) Z
    (fun j hj s ⟨h16, h17, h18, h19, h20, h21, h22, h23, hoth, hmb⟩ ↦ by
      have hjQ1_lt : j * Q + 1 < N * Q := by
        calc j * Q + 1 < j * Q + Q := by omega
          _ = (j + 1) * Q := by ring
          _ ≤ N * Q := Nat.mul_le_mul_right Q hj
      have hm32 : s.mem 32 (j * Q + 1) = st4.mem 32 (j * Q + 1) := hoth 32 (by decide) _
      have hm32_le : st4.mem 32 (j * Q + 1) ≤ 1 := h4m32_le1 _ hjQ1_lt
      have hlen_le : ((List.range j).filter tgtPred).length ≤ j :=
        (List.length_filter_le _ _).trans (by simp)
      have hfilt_succ : (List.range (j + 1)).filter tgtPred =
          (List.range j).filter tgtPred ++ if tgtPred j then [j] else [] := by
        simp [List.range_succ, List.filter_append, List.filter_cons]
      dsimp [-ne_eq, compTgtBody, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
      simp only [RAMState.setReg_regs_self,
        RAMState.setReg_regs_ne _ (by decide : (17 : ℕ) ≠ 30),
        RAMState.setReg_regs_ne _ (by decide : (23 : ℕ) ≠ 30),
        RAMState.setReg_regs_ne _ (by decide : (23 : ℕ) ≠ 31),
        RAMState.setReg_regs_ne _ (by decide : (23 : ℕ) ≠ 36),
        RAMState.setReg_regs_ne _ (by decide : (30 : ℕ) ≠ 31),
        RAMState.setReg_regs_ne _ (by decide : (30 : ℕ) ≠ 36),
        h17, h23, hm32]
      by_cases hp : tgtPred j = true
      · have hne0 : st4.mem 32 (j * Q + 1) ≠ 0 := (h4m32_iff j hj).mpr hp
        simp only [ne_eq, hne0, not_false_eq_true, ↓reduceIte, hfilt_succ, hp]
        refine ⟨⟨by simp [h16], by simp [h17], by simp [h18], by simp [h19], by simp [h20],
          by simp [h21], by simp [h22], by simp,
          fun b hb a ↦ by simp [RAMState.setMem_eq, hb, hoth b hb a], fun idx hidx ↦ ?_⟩,
          by omega, ?_⟩
        · simp only [List.length_append, List.length_singleton] at hidx
          by_cases hlt : idx < ((List.range j).filter tgtPred).length
          · rw [List.getElem_append_left hlt]
            simp [RAMState.setMem_eq, show idx ≠ ((List.range j).filter tgtPred).length by omega,
              hmb idx hlt]
          · have heq : idx = ((List.range j).filter tgtPred).length := by omega
            subst heq; rw [List.getElem_append_right le_rfl]; simp [RAMState.setMem_eq]
        · repeat'
            first
            | apply max_le
            | exact hlin_Z _ (by omega)
            | omega
      · have heq0 : st4.mem 32 (j * Q + 1) = 0 := by
          by_contra hne0; exact hp ((h4m32_iff j hj).mp hne0)
        have hpf : tgtPred j = false := Bool.eq_false_iff.mpr hp
        simp only [ne_eq, heq0, not_true_eq_false, ↓reduceIte, hfilt_succ, hpf,
          Bool.false_eq_true, List.append_nil]
        refine ⟨⟨by simp [h16], by simp [h17], by simp [h18], by simp [h19], by simp [h20],
          by simp [h21], by simp [h22], by simp [h23],
          fun b hb a ↦ by simp [hoth b hb a], fun idx hidx ↦ by simp [hmb idx hidx]⟩,
          by omega, ?_⟩
        · repeat'
            first
            | apply max_le
            | exact hlin_Z _ (by omega)
            | omega)
    (st4.setReg 23 0)
    ⟨by simp [h4r16], by simp [h4r17], by simp [h4r18], by simp [h4r19], by simp [h4r20],
     by simp [h4r21], by simp [h4r22], by simp, fun _ _ _ ↦ rfl, fun _ h ↦ by simp at h⟩
  rcases hComp with ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩, hs, hm⟩
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at hs
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, hs, hm⟩

private theorem exec_seq_eq {p q : RAMProg} {inp : RAMInput} {st st1 st2 : RAMState}
    {s1 m1 s2 m2 : ℕ} (h1 : p.exec inp st = (st1, s1, m1))
    (h2 : q.exec inp st1 = (st2, s2, m2)) :
    (RAMProg.seq p q).exec inp st = (st2, s1 + s2, max m1 m2) := by
  simp only [
    RAMProg.exec_seq,
    h1, h2]

private theorem exec_ite_eq {c : RAMExpr} {p1 p2 : RAMProg} {inp : RAMInput} {st : RAMState} :
    (RAMProg.ite c p1 p2).exec inp st =
      let r := if c.eval inp st.regs ≠ 0 then p1.exec inp st else p2.exec inp st
      (r.1, 1 + c.ops + r.2.1, max (c.maxVal inp st.regs) r.2.2) := rfl

private theorem branchB1_steps_le {s2 s4 s5 a b c d : ℕ}
    (h1 : s2 ≤ a + a * 2) (h2 : s4 ≤ 20 * a + 14 * c + 15) (h3 : s5 ≤ b + b * 10)
    (h4 : a ≤ d) (h5 : 2 * b ≤ d) (h6 : c ≤ 2 * d) :
    2 + (2 + (1 + (2 + (1 + s2 + (2 + (1 + (1 + (1 + (1 + (s4 + (1 + (1 + s5 + 5)))))))))))) ≤
      60 * d + 120 := by
  omega

private theorem branchB1_maxW_le {c0 r24 r23 rowPos rlen r Q N m2 m4 m5 vr j0 vj0 B Z : ℕ}
    (hlin : ∀ x ≤ B + Q + 200, x ≤ Z) (hNQ : N * Q + 1 ≤ Z)
    (hc0 : c0 ≤ Z) (hr24 : r24 ≤ N) (hr23 : r23 ≤ N) (hrow : rowPos < rlen) (hrlen : rlen ≤ N)
    (hN : N ≤ B) (hr : r < N) (hrQ : r * Q < N * Q) (hm2 : m2 ≤ Z) (hm4 : m4 ≤ Z) (hm5 : m5 ≤ Z)
    (hvr : vr ≤ B) (hj0 : j0 < N) (hvj0 : vj0 ≤ B) :
    max (max c0 (max r24 r23))
      (max (max 1 (max rowPos rlen))
        (max (max (max 14 rowPos) r)
          (max (max (rowPos + 1) (max rowPos 1))
            (max (max (N * Q) m2)
              (max (max (r * Q) (max r Q))
                (max (max 32 (max (r * Q) 1))
                  (max (max 33 (max 0 (r * Q)))
                    (max 0 (max 1 (max m4 (max 0 (max (max N m5)
                      (max (max (max 10 r) vr)
                        (max (max (max 15 0) j0)
                          (max (max (max 10 j0) vj0) (max 1 1)))))))))))))))) ≤ Z := by
  repeat'
    first
    | apply max_le
    | exact hc0
    | exact hm2
    | exact hm4
    | exact hm5
    | exact hlin _ (by omega)
    | omega

private theorem dynEnumNext_branchB1 {Sym : Type*} [Fintype Sym] [DecidableEq Sym]
    (D : DynGraphDB Sym) (q : RE Sym) (inp : RAMInput) (st : RAMState)
    (hinv : DynEnumCursorInv D q st) (hr23_le : st.regs 23 ≤ D.vList.length)
    (hltBuf : ¬ st.regs 24 < st.regs 23) (hltRow : st.regs 21 < st.regs 20) :
    let N := D.vList.length
    let M := D.edges.card
    let Q := 2 * q.nodeCount
    let B := max (D.vList.foldr max 0) (max (N + M) (Fintype.card Sym + 1))
    ∃ (st' : RAMState) (steps maxW : ℕ),
      dynEnumNext.exec inp st = (st', steps, maxW) ∧
      (cursorRemaining D q st = [] →
        st'.regs 26 = 0 ∧ steps ≤ 15 ∧ maxW ≤ (B + Q + 200) ^ 4) ∧
      (∀ p rest, cursorRemaining D q st = p :: rest →
        DynEnumCursorInv D q st' ∧
        st'.regs 23 ≤ D.vList.length ∧
        st'.regs 26 = 1 ∧
        (st'.regs 27, st'.regs 28) = p ∧
        cursorRemaining D q st' = rest ∧
        steps ≤ 60 * Q * (N + M + 1) + 120 ∧
        maxW ≤ (B + Q + 200) ^ 4) := by
  set N := D.vList.length
  set M := D.edges.card
  set Q := 2 * q.nodeCount
  set B := max (D.vList.foldr max 0) (max (N + M) (Fintype.card Sym + 1))
  set Z := (B + Q + 200) ^ 4
  have hQ_ge2 : 2 ≤ Q := by have := q.one_le_nodeCount; omega
  have hN_B : N ≤ B := (by omega : N ≤ N + M).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hM_B : M ≤ B := (by omega : M ≤ N + M).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hV_le_B : ∀ x ∈ D.vList, x ≤ B := fun x hx ↦ by
    have hfold : ∀ (L : List ℕ), x ∈ L → x ≤ L.foldr max 0 := by
      intro L
      induction L with
      | nil => intro h; simp at h
      | cons hd tl ih =>
        intro h
        rcases List.mem_cons.mp h with rfl | htl
        · exact le_max_left _ _
        · exact (ih htl).trans (le_max_right _ _)
    exact (hfold D.vList hx).trans (le_max_left _ _)
  have hlin_Z : ∀ x, x ≤ B + Q + 200 → x ≤ Z := fun x hx ↦
    hx.trans (Nat.le_self_pow (by decide : 4 ≠ 0) _)
  have hB3_Z : ∀ x, x ≤ (B + Q + 200) ^ 3 → x ≤ Z := fun x hx ↦
    hx.trans (Nat.pow_le_pow_right (by omega) (by decide))
  have hNQ_Z : N * Q + 1 ≤ Z := hB3_Z _ (by
    have h1 : N * Q ≤ (B + Q + 200) ^ 2 := by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
    have h2 : (B + Q + 200) ^ 2 * 2 ≤ (B + Q + 200) ^ 3 := by
      calc (B + Q + 200) ^ 2 * 2 ≤ (B + Q + 200) ^ 2 * (B + Q + 200) :=
            Nat.mul_le_mul_left _ (by omega)
        _ = (B + Q + 200) ^ 3 := by ring
    have h3 : 1 ≤ (B + Q + 200) ^ 2 := Nat.one_le_pow _ _ (by omega)
    omega)
  rcases hinv with ⟨G, hGN, hGM, hGoff, hGdst, hGreach, hr16, hr17, hr18, hr19, hr20,
    hm10, hm14, hr21_le, hr24_le, hbuf⟩
  have hGN' : G.numVerts = N * Q := hGN
  have hGM_Z : G.numEdges ≤ Z := hB3_Z _ (by
    have h1 : Q * (N + M) ≤ (B + Q + 200) ^ 2 := by
      rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
    have h1' : 2 * Q * (N + M) ≤ 2 * (B + Q + 200) ^ 2 := by
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 2 h1
    have h2 : 2 * (B + Q + 200) ^ 2 ≤ (B + Q + 200) ^ 3 := by
      calc 2 * (B + Q + 200) ^ 2 ≤ (B + Q + 200) * (B + Q + 200) ^ 2 :=
            Nat.mul_le_mul_right _ (by omega)
        _ = (B + Q + 200) ^ 3 := by ring
    exact hGM.trans (h1'.trans h2))
  have hrows_len_le : (activeRowList D q).length ≤ N :=
    (List.length_filter_le _ _).trans (by simp [N])
  set rowPos := st.regs 21
  have hrowPos_lt : rowPos < (activeRowList D q).length := by omega
  set r := (activeRowList D q)[rowPos]'hrowPos_lt
  have hr_mem : r ∈ activeRowList D q := List.getElem_mem hrowPos_lt
  obtain ⟨hr_lt, htgts_pos⟩ := rowTargetList_nonempty_of_mem_active D q r hr_mem
  set tgts := rowTargetList D q r hr_lt
  have htgts_le : tgts.length ≤ N := (List.length_filter_le _ _).trans (by simp [N])
  have h14_pos : st.mem 14 rowPos = r := hm14 rowPos hrowPos_lt
  set st1 := (st.setReg 22 r).setReg 21 (rowPos + 1)
  -- Sub-phase 1: clear bank 32 on [0, N * Q)
  let clrBody : RAMProg := .store (.lit 32) (.reg 30) (.lit 0)
  have hClr := RAMProg.execFor_inv 30 (clrBody.exec inp) (N * Q)
    (fun k s ↦
      s.regs 16 = N ∧ s.regs 17 = Q ∧ s.regs 18 = N * Q ∧ s.regs 19 = G.numEdges ∧
      s.regs 20 = (activeRowList D q).length ∧ s.regs 21 = rowPos + 1 ∧ s.regs 22 = r ∧
      (∀ b, b ≠ 32 → ∀ a, s.mem b a = st1.mem b a) ∧
      (∀ y < k, s.mem 32 y = 0))
    (fun _ ↦ 2) Z
    (fun y hy s ⟨h16, h17, h18, h19, h20, h21, h22, hoth, hz⟩ ↦ by
      dsimp [-ne_eq, clrBody, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
      simp only [RAMState.setReg_regs_self]
      refine ⟨⟨by simp [h16], by simp [h17], by simp [h18], by simp [h19], by simp [h20],
        by simp [h21], by simp [h22],
        fun b hb a ↦ by simp [RAMState.setMem_eq, hb, hoth b hb a],
        fun x hx ↦ by
          by_cases hxy : x = y
          · subst hxy; simp [RAMState.setMem_eq]
          · simp [RAMState.setMem_eq, hxy, hz x (by omega)]⟩, by omega,
        max_le (hlin_Z _ (by omega)) (max_le (by omega) (Nat.zero_le _))⟩)
    st1
    ⟨by simp [st1, hr16, N], by simp [st1, hr17, Q], by simp [st1, hr18, N, Q],
     by simp [st1, hr19], by simp [st1, hr20], by simp [st1], by simp [st1],
     fun _ _ _ ↦ rfl, fun _ h ↦ by omega⟩
  rcases hpClr : RAMProg.execFor 30 (clrBody.exec inp) (N * Q) 0 st1 with ⟨st2, s2, m2⟩
  rw [hpClr] at hClr; dsimp only at hClr
  rcases hClr with ⟨⟨h2r16, h2r17, h2r18, h2r19, h2r20, h2r21, h2r22, h2oth, h2z⟩, hs2, hm2⟩
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at hs2
  -- Sub-phase 2: seed `(r, 0) = r * Q` and run `bfsTagProg`
  have hrQ_lt : r * Q < N * Q := by
    calc r * Q < (r + 1) * Q := by nlinarith
      _ ≤ N * Q := Nat.mul_le_mul_right Q hr_lt
  set st3 :=
    ((((st2.setReg 31 (r * Q)).setMem 32 (r * Q) 1).setMem 33 0 (r * Q)).setReg 34 0).setReg 35 1
  have hBfs := bfsTagProg_spec 18 34 35 50 (Nat.pair 100 1) (Nat.pair 100 2) 32 33
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) G inp st3 1
    (by simp [st3, h2r18, hGN']) (by simp [st3]) (by simp [st3, hGN']; omega)
    (fun i hi ↦ by
      have hne32 : Nat.pair 100 1 ≠ 32 := by decide
      have hne33 : Nat.pair 100 1 ≠ 33 := by decide
      simp only [st3, RAMState.setReg_mem, RAMState.setMem_eq, hne33, hne32, false_and, ↓reduceIte]
      rw [h2oth _ hne32]; simp [st1, hGoff i (by omega)])
    (fun k hk ↦ by
      have hne32 : Nat.pair 100 2 ≠ 32 := by decide
      have hne33 : Nat.pair 100 2 ≠ 33 := by decide
      simp only [st3, RAMState.setReg_mem, RAMState.setMem_eq, hne33, hne32, false_and, ↓reduceIte]
      rw [h2oth _ hne32]; simp [st1, hGdst k hk])
    (fun x hx ↦ by
      by_cases hx0 : x = r * Q
      · subst hx0; simp [st3, RAMState.setMem_eq]
      · simp [st3, RAMState.setMem_eq, hx0, h2z x (by omega)])
    (fun i hi ↦ by
      have hi0 : i = 0 := by simp [st3] at hi; omega
      subst hi0; simp [st3, RAMState.setMem_eq, hGN', hrQ_lt])
    (fun i hi j hj hne ↦ by simp [st3] at hi hj; omega)
    (fun x hx hne ↦ by
      by_cases hx0 : x = r * Q
      · subst hx0; exact ⟨0, by simp [st3], by simp [st3, RAMState.setMem_eq]⟩
      · simp [st3, RAMState.setMem_eq, hx0, h2z x (by omega)] at hne)
  rcases hpBfs : (bfsTagProg 18 34 35 50 (Nat.pair 100 1) (Nat.pair 100 2) 32 33).exec
    inp st3 with ⟨st4, s4, m4⟩
  rw [hpBfs] at hBfs; dsimp only at hBfs
  rcases hBfs with ⟨h4tag, h4othM, h4othR, hs4, hm4⟩
  have h4m32_iff : ∀ (j : ℕ) (hj : j < N),
      st4.mem 32 (j * Q + 1) ≠ 0 ↔
        (D.vList[r]'hr_lt, D.vList[j]'hj) ∈ rpqEval D.toGraphDB q := by
    intro j hj
    have hjQ1_lt : j * Q + 1 < G.numVerts := by
      rw [hGN']
      calc j * Q + 1 < j * Q + Q := by omega
        _ = (j + 1) * Q := by ring
        _ ≤ N * Q := Nat.mul_le_mul_right Q hj
    rw [(h4tag (j * Q + 1) hjQ1_lt).1, ← hGreach ⟨r, hr_lt⟩ ⟨j, hj⟩]
    constructor
    · rintro ⟨s, hs, hsne, hreach⟩
      have hsr : s = r * Q := by
        by_contra hne
        simp [st3, RAMState.setMem_eq, hne, h2z s (by omega)] at hsne
      subst hsr; simpa using hreach
    · intro hreach
      exact ⟨r * Q, by omega, by simp [st3, RAMState.setMem_eq], by simpa using hreach⟩
  have h4m32_le1 : ∀ y < N * Q, st4.mem 32 y ≤ 1 := fun y hy ↦ by
    by_cases hne : st4.mem 32 y = 0
    · omega
    · obtain ⟨s, hs, hseq, _⟩ := (h4tag y (by omega)).2 hne
      rw [← hseq]
      by_cases hsr : s = r * Q
      · subst hsr; simp [st3, RAMState.setMem_eq]
      · simp [st3, RAMState.setMem_eq, hsr, h2z s (by omega)]
  -- Sub-phase 3: compact reachable targets `j < N` into `bank 15`
  set st4a := st4.setReg 23 0
  let tgtPred : ℕ → Bool := fun j ↦
    if hj : j < N then
      @decide ((D.vList[r]'hr_lt, D.vList[j]'hj) ∈ rpqEval D.toGraphDB q)
        (Classical.propDecidable _)
    else false
  have h4r16 : st4.regs 16 = N := (h4othR 16 (by decide) (by decide) (by decide)).trans
    (by simp [st3, h2r16])
  have h4r17 : st4.regs 17 = Q := (h4othR 17 (by decide) (by decide) (by decide)).trans
    (by simp [st3, h2r17])
  have h4r18 : st4.regs 18 = N * Q := (h4othR 18 (by decide) (by decide) (by decide)).trans
    (by simp [st3, h2r18])
  have h4r19 : st4.regs 19 = G.numEdges :=
    (h4othR 19 (by decide) (by decide) (by decide)).trans (by simp [st3, h2r19])
  have h4r20 : st4.regs 20 = (activeRowList D q).length :=
    (h4othR 20 (by decide) (by decide) (by decide)).trans (by simp [st3, h2r20])
  have h4r21 : st4.regs 21 = rowPos + 1 :=
    (h4othR 21 (by decide) (by decide) (by decide)).trans (by simp [st3, h2r21])
  have h4r22 : st4.regs 22 = r :=
    (h4othR 22 (by decide) (by decide) (by decide)).trans (by simp [st3, h2r22])
  have hComp := dynEnumNext_compTgt inp st4 N Q G.numEdges (activeRowList D q).length
    rowPos r B Z tgtPred hQ_ge2 hN_B hlin_Z hNQ_Z
    (fun j hj ↦ (h4m32_iff j hj).trans (by simp [tgtPred, hj]))
    h4m32_le1 h4r16 h4r17 h4r18 h4r19 h4r20 h4r21 h4r22
  rcases hpComp : RAMProg.execFor 30 (compTgtBody.exec inp) N 0 st4a with ⟨st5, s5, m5⟩
  dsimp -iota only at hComp
  rw [show st4.setReg 23 0 = st4a from rfl, hpComp] at hComp; dsimp only at hComp
  rcases hComp with ⟨h5r16, h5r17, h5r18, h5r19, h5r20, h5r21, h5r22, h5r23, h5oth, h5mb,
    hs5, hm5⟩
  have htgts_eq : (List.range N).filter tgtPred = tgts := rfl
  rw [htgts_eq] at h5r23 h5mb
  -- Emit `tgts[0]`
  set j0 := tgts[0]'htgts_pos
  have hj0_mem : j0 ∈ tgts := List.getElem_mem htgts_pos
  obtain ⟨hj0_lt, _⟩ := (mem_rowTargetList_iff D q r hr_lt j0).mp hj0_mem
  have h5m10 : ∀ (i : ℕ) (hi : i < N), st5.mem 10 i = D.vList[i]'hi := fun i hi ↦ by
    rw [h5oth 10 (by decide), h4othM 10 (by decide) (by decide)]
    simp only [st3, RAMState.setReg_mem, RAMState.setMem_eq, show (10 : ℕ) ≠ 33 by decide,
      show (10 : ℕ) ≠ 32 by decide, false_and, ↓reduceIte]
    rw [h2oth 10 (by decide)]; simp [st1, hm10 i hi]
  have h5m14 : ∀ (k : ℕ) (hk : k < (activeRowList D q).length),
      st5.mem 14 k = (activeRowList D q)[k]'hk := fun k hk ↦ by
    rw [h5oth 14 (by decide), h4othM 14 (by decide) (by decide)]
    simp only [st3, RAMState.setReg_mem, RAMState.setMem_eq, show (14 : ℕ) ≠ 33 by decide,
      show (14 : ℕ) ≠ 32 by decide, false_and, ↓reduceIte]
    rw [h2oth 14 (by decide)]; simp [st1, hm14 k hk]
  have h5mGoff : ∀ i ≤ N * Q, st5.mem (Nat.pair 100 1) i = G.off i := fun i hi ↦ by
    have hne15 : Nat.pair 100 1 ≠ 15 := by decide
    have hne32 : Nat.pair 100 1 ≠ 32 := by decide
    have hne33 : Nat.pair 100 1 ≠ 33 := by decide
    rw [h5oth _ hne15, h4othM _ hne32 hne33]
    simp only [st3, RAMState.setReg_mem, RAMState.setMem_eq, hne33, hne32, false_and, ↓reduceIte]
    rw [h2oth _ hne32]; simp [st1, hGoff i hi]
  have h5mGdst : ∀ k < G.numEdges, st5.mem (Nat.pair 100 2) k = G.dst k := fun k hk ↦ by
    have hne15 : Nat.pair 100 2 ≠ 15 := by decide
    have hne32 : Nat.pair 100 2 ≠ 32 := by decide
    have hne33 : Nat.pair 100 2 ≠ 33 := by decide
    rw [h5oth _ hne15, h4othM _ hne32 hne33]
    simp only [st3, RAMState.setReg_mem, RAMState.setMem_eq, hne33, hne32, false_and, ↓reduceIte]
    rw [h2oth _ hne32]; simp [st1, hGdst k hk]
  set stF :=
    ((((st5.setReg 27 (D.vList[r]'hr_lt)).setReg 29 j0).setReg 28
      (D.vList[j0]'hj0_lt)).setReg 24 1).setReg 26 1
  have hF5 : (RAMProg.seq (.load 27 (.lit 10) (.reg 22))
      (RAMProg.seq (.load 29 (.lit 15) (.lit 0))
        (RAMProg.seq (.load 28 (.lit 10) (.reg 29))
          (RAMProg.seq (.assign 24 (.lit 1)) (.assign 26 (.lit 1)))))).exec inp st5 =
      (stF, 5,
       max (max (max 10 r) (D.vList[r]'hr_lt))
         (max (max (max 15 0) j0)
           (max (max (max 10 j0) (D.vList[j0]'hj0_lt)) (max 1 1)))) := by
    dsimp [-ne_eq, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
    simp only [h5r22, h5m10 r hr_lt, RAMState.setReg_regs_self,
      h5mb 0 htgts_pos, show tgts[0]'htgts_pos = j0 from rfl, h5m10 j0 hj0_lt, stF]
  have hComp1 : (RAMProg.forRange 30 (.reg 16) compTgtBody).exec inp st4a =
      (st5, 1 + s5, max N m5) := by
    dsimp [-ne_eq, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
    rw [show st4a.regs 16 = N by simp [st4a, h4r16], hpComp]
  have hAss23 : (RAMProg.assign 23 (.lit 0)).exec inp st4 = (st4a, 1, 0) := rfl
  have hPrepBfs : ∀ (tail : RAMProg) (stT : RAMState) (sT mT : ℕ),
      tail.exec inp st3 = (stT, sT, mT) →
      (RAMProg.seq (.assign 31 (.binOp .mul (.reg 22) (.reg 17)))
        (RAMProg.seq (.store (.lit 32) (.reg 31) (.lit 1))
          (RAMProg.seq (.store (.lit 33) (.lit 0) (.reg 31))
            (RAMProg.seq (.assign 34 (.lit 0))
              (RAMProg.seq (.assign 35 (.lit 1)) tail))))).exec inp st2 =
      (stT, 2 + (1 + (1 + (1 + (1 + sT)))),
       max (max (r * Q) (max r Q)) (max (max 32 (max (r * Q) 1))
         (max (max 33 (max 0 (r * Q))) (max 0 (max 1 mT))))) := by
    intro tail stT sT mT hT
    have ha35 : (RAMProg.assign 35 (.lit 1)).exec inp
        ((((st2.setReg 31 (r * Q)).setMem 32 (r * Q) 1).setMem 33 0 (r * Q)).setReg 34 0) =
        (st3, 1, 1) := rfl
    have ha34 : (RAMProg.assign 34 (.lit 0)).exec inp
        (((st2.setReg 31 (r * Q)).setMem 32 (r * Q) 1).setMem 33 0 (r * Q)) =
        (((((st2.setReg 31 (r * Q)).setMem 32 (r * Q) 1).setMem 33 0 (r * Q)).setReg 34 0),
          1, 0) := rfl
    have hs33 : (RAMProg.store (.lit 33) (.lit 0) (.reg 31)).exec inp
        ((st2.setReg 31 (r * Q)).setMem 32 (r * Q) 1) =
        ((((st2.setReg 31 (r * Q)).setMem 32 (r * Q) 1).setMem 33 0 (r * Q)),
          1, max 33 (max 0 (r * Q))) := by
      simp
    have hs32 : (RAMProg.store (.lit 32) (.reg 31) (.lit 1)).exec inp
        (st2.setReg 31 (r * Q)) =
        (((st2.setReg 31 (r * Q)).setMem 32 (r * Q) 1), 1, max 32 (max (r * Q) 1)) := by
      simp
    have ha31 : (RAMProg.assign 31 (.binOp .mul (.reg 22) (.reg 17))).exec inp st2 =
        (st2.setReg 31 (r * Q), 2, max (r * Q) (max r Q)) := by
      simp [h2r22, h2r17]
    exact exec_seq_eq ha31 (exec_seq_eq hs32 (exec_seq_eq hs33
      (exec_seq_eq ha34 (exec_seq_eq ha35 hT))))
  have hClr1 : (RAMProg.forRange 30 (.reg 18) clrBody).exec inp st1 =
      (st2, 1 + s2, max (N * Q) m2) := by
    dsimp [-ne_eq, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
    rw [show st1.regs 18 = N * Q by simp [st1, hr18, N, Q], hpClr]
  have hInc21 : (RAMProg.assign 21 (.binOp .add (.reg 21) (.lit 1))).exec inp
      (st.setReg 22 r) = (st1, 2, max (rowPos + 1) (max rowPos 1)) := by
    simp [st1, rowPos]
  have hLd22 : (RAMProg.load 22 (.lit 14) (.reg 21)).exec inp st =
      (st.setReg 22 r, 1, max (max 14 rowPos) r) := by
    simp [h14_pos, rowPos]
  have hBody := exec_seq_eq hLd22 (exec_seq_eq hInc21 (exec_seq_eq hClr1
    (hPrepBfs _ _ _ _ (exec_seq_eq hpBfs (exec_seq_eq hAss23 (exec_seq_eq hComp1 hF5))))))
  have hOuter : dynEnumNext.exec inp st =
      let rB := (RAMProg.seq (.load 22 (.lit 14) (.reg 21))
        (RAMProg.seq (.assign 21 (.binOp .add (.reg 21) (.lit 1)))
          (RAMProg.seq (.forRange 30 (.reg 18) clrBody)
            (RAMProg.seq (.assign 31 (.binOp .mul (.reg 22) (.reg 17)))
              (RAMProg.seq (.store (.lit 32) (.reg 31) (.lit 1))
                (RAMProg.seq (.store (.lit 33) (.lit 0) (.reg 31))
                  (RAMProg.seq (.assign 34 (.lit 0))
                    (RAMProg.seq (.assign 35 (.lit 1))
                      (RAMProg.seq (bfsTagProg 18 34 35 50 (Nat.pair 100 1) (Nat.pair 100 2)
                          32 33)
                        (RAMProg.seq (.assign 23 (.lit 0))
                          (RAMProg.seq (.forRange 30 (.reg 16) compTgtBody)
                            (RAMProg.seq (.load 27 (.lit 10) (.reg 22))
                              (RAMProg.seq (.load 29 (.lit 15) (.lit 0))
                                (RAMProg.seq (.load 28 (.lit 10) (.reg 29))
                                  (RAMProg.seq (.assign 24 (.lit 1))
                                    (.assign 26 (.lit 1))))))))))))))))).exec inp st
      (rB.1, 2 + (2 + rB.2.1),
       max (max (if st.regs 24 < st.regs 23 then 1 else 0) (max (st.regs 24) (st.regs 23)))
         (max (max 1 (max rowPos (activeRowList D q).length)) rB.2.2)) := by
    unfold dynEnumNext
    rw [exec_ite_eq]
    dsimp only [RAMExpr.eval_binOp, RAMExpr.eval_reg, RAMExpr.ops_binOp, RAMExpr.ops_reg,
      RAMExpr.maxVal_binOp, RAMExpr.maxVal_reg, RAMBinOp.eval_def]
    simp only [hltBuf, ↓reduceIte, ne_eq, not_true_eq_false]
    rw [exec_ite_eq]
    dsimp only [RAMExpr.eval_binOp, RAMExpr.eval_reg, RAMExpr.ops_binOp, RAMExpr.ops_reg,
      RAMExpr.maxVal_binOp, RAMExpr.maxVal_reg, RAMBinOp.eval_def]
    simp only [show st.regs 21 = rowPos from rfl, hr20, hrowPos_lt, ↓reduceIte, ne_eq,
      one_ne_zero, not_false_eq_true]
    dsimp only [RAMProg.seqList_cons_cons, RAMProg.seqList_singleton, clrBody, compTgtBody]
  have hrem_cons : cursorRemaining D q st =
      (D.vList[r]'hr_lt, D.vList[j0]'hj0_lt) ::
        ((if 1 < tgts.length then (rowPairs D q r).drop 1 else []) ++
          ((activeRowList D q).drop (rowPos + 1)).flatMap (rowPairs D q)) := by
    have hdrop_row : (activeRowList D q).drop rowPos =
        r :: (activeRowList D q).drop (rowPos + 1) :=
      List.drop_eq_getElem_cons hrowPos_lt
    have hrp_cons : rowPairs D q r =
        (D.vList[r]'hr_lt, D.vList[j0]'hj0_lt) :: (rowPairs D q r).drop 1 := by
      have h1 : (rowPairs D q r).drop 0 =
          (D.vList[r]'hr_lt, D.vList[j0]'hj0_lt) :: (rowPairs D q r).drop 1 := by
        simp only [rowPairs, hr_lt, ↓reduceDIte]
        rw [List.drop_eq_getElem_cons (by simp; omega)]
        have hj0_eq : (rowTargetList D q r hr_lt)[0]'(by simpa [tgts] using htgts_pos) =
            j0 := rfl
        simp only [List.getElem_map, hj0_eq, list_getD_eq _ _ hj0_lt]
      simpa using h1
    have htail : (if 1 < tgts.length then (rowPairs D q r).drop 1 else []) =
        (rowPairs D q r).drop 1 := by
      split_ifs with h1
      · rfl
      · symm; apply List.drop_eq_nil_of_le
        simp only [rowPairs, hr_lt, ↓reduceDIte, List.length_map]
        dsimp only [tgts] at h1; omega
    rw [htail]
    simp only [cursorRemaining, hltBuf, ↓reduceIte, List.nil_append,
      show st.regs 21 = rowPos from rfl, hdrop_row, List.flatMap_cons]
    conv_lhs => rw [hrp_cons, List.cons_append]
  have hExecEq : dynEnumNext.exec inp st =
      (stF,
       2 + (2 + (1 + (2 + (1 + s2 + (2 + (1 + (1 + (1 + (1 + (s4 + (1 + (1 + s5 + 5)))))))))))),
       max (max (if st.regs 24 < st.regs 23 then 1 else 0) (max (st.regs 24) (st.regs 23)))
         (max (max 1 (max rowPos (activeRowList D q).length))
           (max (max (max 14 rowPos) r)
             (max (max (rowPos + 1) (max rowPos 1))
               (max (max (N * Q) m2)
                 (max (max (r * Q) (max r Q))
                   (max (max 32 (max (r * Q) 1))
                     (max (max 33 (max 0 (r * Q)))
                       (max 0 (max 1 (max m4 (max 0 (max (max N m5)
                         (max (max (max 10 r) (D.vList[r]'hr_lt))
                           (max (max (max 15 0) j0)
                             (max (max (max 10 j0) (D.vList[j0]'hj0_lt))
                               (max 1 1))))))))))))))))) := by
    rw [hOuter, hBody]
  refine ⟨stF, _, _, hExecEq, ?_, ?_⟩
  · intro hnil; rw [hrem_cons] at hnil; simp at hnil
  · intro p rest hEq
    rw [hrem_cons] at hEq
    rcases List.cons.inj hEq with ⟨rfl, rfl⟩
    refine ⟨?_, by simp [stF, h5r23, htgts_le], by simp [stF], by simp [stF], ?_, ?_, ?_⟩
    · refine ⟨G, hGN, hGM, fun i hi ↦ by simp [stF, h5mGoff i hi],
        fun k hk ↦ by simp [stF, h5mGdst k hk], hGreach,
        by simp [stF, h5r16, N], by simp [stF, h5r17, Q], by simp [stF, h5r18, N, Q],
        by simp [stF, h5r19], by simp [stF, h5r20],
        fun i hi ↦ by simp [stF, h5m10 i hi], fun k hk ↦ by simp [stF, h5m14 k hk],
        by simp [stF, h5r21]; omega, by simp [stF, h5r23]; omega, fun _ ↦ ?_⟩
      refine ⟨by simpa [stF, h5r22] using hr_lt, by simpa [stF, h5r22, tgts] using h5r23,
        fun k hk ↦ by
          simpa [stF, h5r22, tgts] using h5mb k (by simpa [stF, h5r22, tgts] using hk)⟩
    · simp [cursorRemaining, stF, h5r23, h5r22, h5r21]
    · have hs4' : s4 ≤ 20 * (N * Q) + 14 * G.numEdges + 15 := by simpa [hGN] using hs4
      have hNQ : N * Q ≤ Q * (N + M + 1) := by
        rw [Nat.mul_comm]; exact Nat.mul_le_mul_left Q (by omega)
      have h2N_le : 2 * N ≤ Q * (N + M + 1) := by
        calc 2 * N ≤ Q * N := Nat.mul_le_mul_right N hQ_ge2
          _ ≤ Q * (N + M + 1) := Nat.mul_le_mul_left Q (by omega)
      have hGM0 : G.numEdges ≤ 2 * Q * (N + M) := hGM
      have hGM' : G.numEdges ≤ 2 * (Q * (N + M + 1)) := by
        have h1 : 2 * Q * (N + M) = 2 * (Q * (N + M)) := by ring
        have h2 : Q * (N + M) ≤ Q * (N + M + 1) := Nat.mul_le_mul_left Q (by omega)
        exact hGM0.trans (h1 ▸ Nat.mul_le_mul_left 2 h2)
      have h60 : 60 * Q * (N + M + 1) = 60 * (Q * (N + M + 1)) := by ring
      rw [h60]
      exact branchB1_steps_le hs2 hs4' hs5 hNQ h2N_le hGM'
    · have hr_id_B : D.vList[r]'hr_lt ≤ B := hV_le_B _ (List.getElem_mem hr_lt)
      have hj0_id_B : D.vList[j0]'hj0_lt ≤ B := hV_le_B _ (List.getElem_mem hj0_lt)
      have hm2_Z : m2 ≤ Z := hm2.trans (max_le (by omega) le_rfl)
      have hm5_Z : m5 ≤ Z := hm5.trans (max_le (hlin_Z _ (by omega)) le_rfl)
      have hpair1_Z : Nat.pair 100 1 ≤ Z := hB3_Z _ (by
        have h1 : Nat.pair 100 1 ≤ 102 ^ 2 := by decide
        have h2 : 102 ^ 2 ≤ (B + Q + 200) ^ 2 := Nat.pow_le_pow_left (by omega) 2
        exact h1.trans (h2.trans (Nat.pow_le_pow_right (by omega) (by decide))))
      have hpair2_Z : Nat.pair 100 2 ≤ Z := hB3_Z _ (by
        have h1 : Nat.pair 100 2 ≤ 103 ^ 2 := by decide
        have h2 : 103 ^ 2 ≤ (B + Q + 200) ^ 2 := Nat.pow_le_pow_left (by omega) 2
        exact h1.trans (h2.trans (Nat.pow_le_pow_right (by omega) (by decide))))
      have hm4_Z : m4 ≤ Z := hm4.trans (by
        repeat'
          first
          | apply max_le
          | exact hpair1_Z
          | exact hpair2_Z
          | exact hlin_Z _ (by omega)
          | omega)
      have hite_Z : (if st.regs 24 < st.regs 23 then 1 else 0) ≤ Z := by
        split_ifs; exact hlin_Z _ (by omega)
      exact branchB1_maxW_le hlin_Z hNQ_Z hite_Z (hr24_le.trans hr23_le) hr23_le hrowPos_lt
        hrows_len_le hN_B hr_lt hrQ_lt hm2_Z hm4_Z hm5_Z hr_id_B hj0_lt hj0_id_B

-- `dynEnumNext_spec` verifies all 3 cursor branches (buffer fast path, BFS refill, termination).
/-- Exact step-by-step specification of `dynEnumNext` under `DynEnumCursorInv`. -/
theorem dynEnumNext_spec {Sym : Type*} [Fintype Sym] [DecidableEq Sym]
    (D : DynGraphDB Sym) (q : RE Sym) (inp : RAMInput) (st : RAMState)
    (hinv : DynEnumCursorInv D q st) (hr23_le : st.regs 23 ≤ D.vList.length) :
    let N := D.vList.length
    let M := D.edges.card
    let Q := 2 * q.nodeCount
    let B := max (D.vList.foldr max 0) (max (N + M) (Fintype.card Sym + 1))
    let (st', steps, maxW) := dynEnumNext.exec inp st
    (cursorRemaining D q st = [] →
      st'.regs 26 = 0 ∧ steps ≤ 15 ∧ maxW ≤ (B + Q + 200) ^ 4) ∧
    (∀ p rest, cursorRemaining D q st = p :: rest →
      DynEnumCursorInv D q st' ∧
      st'.regs 23 ≤ D.vList.length ∧
      st'.regs 26 = 1 ∧
      (st'.regs 27, st'.regs 28) = p ∧
      cursorRemaining D q st' = rest ∧
      steps ≤ 60 * Q * (N + M + 1) + 120 ∧
      maxW ≤ (B + Q + 200) ^ 4) := by
  set N := D.vList.length
  set M := D.edges.card
  set Q := 2 * q.nodeCount
  set B := max (D.vList.foldr max 0) (max (N + M) (Fintype.card Sym + 1))
  set Z := (B + Q + 200) ^ 4
  have hQ_ge2 : 2 ≤ Q := by have := q.one_le_nodeCount; omega
  have hN_B : N ≤ B := (by omega : N ≤ N + M).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hM_B : M ≤ B := (by omega : M ≤ N + M).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hV_le_B : ∀ x ∈ D.vList, x ≤ B := fun x hx ↦ by
    have hfold : ∀ (L : List ℕ), x ∈ L → x ≤ L.foldr max 0 := by
      intro L
      induction L with
      | nil => intro h; simp at h
      | cons hd tl ih =>
        intro h
        rcases List.mem_cons.mp h with rfl | htl
        · exact le_max_left _ _
        · exact (ih htl).trans (le_max_right _ _)
    exact (hfold D.vList hx).trans (le_max_left _ _)
  have hlin_Z : ∀ x, x ≤ B + Q + 200 → x ≤ Z := fun x hx ↦
    hx.trans (Nat.le_self_pow (by decide : 4 ≠ 0) _)
  have hB3_Z : ∀ x, x ≤ (B + Q + 200) ^ 3 → x ≤ Z := fun x hx ↦
    hx.trans (Nat.pow_le_pow_right (by omega) (by decide))
  have hNQ_Z : N * Q + 1 ≤ Z := hB3_Z _ (by
    have h1 : N * Q ≤ (B + Q + 200) ^ 2 := by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
    have h2 : (B + Q + 200) ^ 2 * 2 ≤ (B + Q + 200) ^ 3 := by
      calc (B + Q + 200) ^ 2 * 2 ≤ (B + Q + 200) ^ 2 * (B + Q + 200) :=
            Nat.mul_le_mul_left _ (by omega)
        _ = (B + Q + 200) ^ 3 := by ring
    have h3 : 1 ≤ (B + Q + 200) ^ 2 := Nat.one_le_pow _ _ (by omega)
    omega)
  have hinv0 := hinv
  obtain ⟨G, hGN, hGM, hGoff, hGdst, hGreach, hr16, hr17, hr18, hr19, hr20,
    hm10, hm14, hr21_le, hr24_le, hbuf⟩ := hinv
  have hGN' : G.numVerts = N * Q := hGN
  have hGM_Z : G.numEdges ≤ Z := hB3_Z _ (by
    have h1 : Q * (N + M) ≤ (B + Q + 200) ^ 2 := by
      rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
    have h1' : 2 * Q * (N + M) ≤ 2 * (B + Q + 200) ^ 2 := by
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 2 h1
    have h2 : 2 * (B + Q + 200) ^ 2 ≤ (B + Q + 200) ^ 3 := by
      calc 2 * (B + Q + 200) ^ 2 ≤ (B + Q + 200) * (B + Q + 200) ^ 2 :=
            Nat.mul_le_mul_right _ (by omega)
        _ = (B + Q + 200) ^ 3 := by ring
    exact hGM.trans (h1'.trans h2))
  have hrows_len_le : (activeRowList D q).length ≤ N :=
    (List.length_filter_le _ _).trans (by simp [N])
  by_cases hltBuf : st.regs 24 < st.regs 23
  · -- Branch A: fast O(1) emission from buffer `bank 15`
    obtain ⟨hu, hr23_eq, hm15⟩ := hbuf hltBuf
    set tgts := rowTargetList D q (st.regs 22) hu
    have htgts_le : tgts.length ≤ N := (List.length_filter_le _ _).trans (by simp [N])
    set pos := st.regs 24
    have hpos_lt : pos < tgts.length := by omega
    set j := tgts[pos]'hpos_lt
    have hj_mem : j ∈ tgts := List.getElem_mem hpos_lt
    obtain ⟨hj_lt, _⟩ := (mem_rowTargetList_iff D q (st.regs 22) hu j).mp hj_mem
    have h15_pos : st.mem 15 (st.regs 24) = j := hm15 pos hpos_lt
    have hu_id_B : st.mem 10 (st.regs 22) ≤ B := by
      rw [hm10 _ hu]; exact hV_le_B _ (List.getElem_mem hu)
    have hv_id_B : st.mem 10 j ≤ B := by
      rw [hm10 _ hj_lt]; exact hV_le_B _ (List.getElem_mem hj_lt)
    have hrem_cons : cursorRemaining D q st =
        (D.vList[st.regs 22]'hu, D.vList[j]'hj_lt) ::
          ((if pos + 1 < tgts.length then (rowPairs D q (st.regs 22)).drop (pos + 1) else []) ++
            ((activeRowList D q).drop (st.regs 21)).flatMap (rowPairs D q)) := by
      have hdrop : (rowPairs D q (st.regs 22)).drop pos =
          (D.vList[st.regs 22]'hu, D.vList[j]'hj_lt) ::
            (rowPairs D q (st.regs 22)).drop (pos + 1) := by
        simp only [rowPairs, hu, ↓reduceDIte]
        rw [List.drop_eq_getElem_cons (by simp; omega)]
        have hj_eq : (rowTargetList D q (st.regs 22) hu)[pos]'(by simpa [tgts] using hpos_lt) =
            j := rfl
        simp only [List.getElem_map, hj_eq, list_getD_eq _ _ hj_lt]
      have htail : (if pos + 1 < tgts.length then (rowPairs D q (st.regs 22)).drop (pos + 1)
          else []) = (rowPairs D q (st.regs 22)).drop (pos + 1) := by
        split_ifs with h1
        · rfl
        · symm; apply List.drop_eq_nil_of_le; simp [rowPairs, hu]; omega
      rw [htail]
      simp only [cursorRemaining, show st.regs 24 = pos from rfl, hltBuf, ↓reduceIte,
        hdrop, List.cons_append]
    have hbranchA : dynEnumNext.exec inp st =
        let r := (RAMProg.seqList
          [ .load 27 (.lit 10) (.reg 22), .load 29 (.lit 15) (.reg 24)
          , .load 28 (.lit 10) (.reg 29), .assign 24 (.binOp .add (.reg 24) (.lit 1))
          , .assign 26 (.lit 1) ]).exec inp st
        (r.1, 1 + 1 + r.2.1, max (max 1 (max (st.regs 24) (st.regs 23))) r.2.2) := by
      dsimp [-ne_eq, dynEnumNext, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
      simp only [show st.regs 24 < st.regs 23 from hltBuf, ↓reduceIte, ne_eq, one_ne_zero,
        not_false_eq_true]
    dsimp -iota only; rw [hbranchA]; dsimp only
    dsimp [-ne_eq, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
    simp only [RAMState.setReg_regs_self,
      RAMState.setReg_regs_ne _ (by decide : (24 : ℕ) ≠ 27),
      RAMState.setReg_regs_ne _ (by decide : (24 : ℕ) ≠ 29),
      RAMState.setReg_regs_ne _ (by decide : (24 : ℕ) ≠ 28),
      h15_pos]
    constructor
    · intro hnil; rw [hrem_cons] at hnil; simp at hnil
    · intro p rest hEq
      rw [hrem_cons] at hEq
      rcases List.cons.inj hEq with ⟨rfl, rfl⟩
      refine ⟨?_, by simp [hr23_eq, htgts_le], by simp, ?_, ?_, by omega, ?_⟩
      · refine ⟨G, hGN, hGM, fun i hi ↦ by simp [hGoff i hi], fun k hk ↦ by simp [hGdst k hk],
          hGreach, by simp [hr16], by simp [hr17], by simp [hr18], by simp [hr19], by simp [hr20],
          fun i hi ↦ by simp [hm10 i hi], fun k hk ↦ by simp [hm14 k hk],
          by simp [hr21_le], by simp; omega, fun hlt' ↦ ?_⟩
        refine ⟨by simpa using hu, by simpa [tgts] using hr23_eq,
          fun k hk ↦ by simpa [tgts] using hm15 k (by simpa [tgts] using hk)⟩
      · simp [RAMState.setReg_eq, hm10 _ hu, hm10 _ hj_lt]
      · simp [cursorRemaining, hr23_eq, pos]
      · dsimp only [pos] at hpos_lt hr24_le hltBuf
        repeat'
          first
          | apply max_le
          | exact hlin_Z _ (by omega)
  · -- Buffer exhausted (`st.regs 24 = st.regs 23`)
    by_cases hltRow : st.regs 21 < st.regs 20
    · -- Branch B1: refill buffer from next active row `r = rows[st.regs 21]` via forward BFS
      obtain ⟨st', steps, maxW, hEq, h1, h2⟩ :=
        dynEnumNext_branchB1 D q inp st hinv0 hr23_le hltBuf hltRow
      dsimp -iota only; rw [hEq]; exact ⟨h1, h2⟩
    · -- Branch B2: all active rows exhausted (`st.regs 21 = st.regs 20`)
      have hrem_nil : cursorRemaining D q st = [] := by
        simp only [cursorRemaining, hltBuf, ↓reduceIte, List.nil_append]
        have : (activeRowList D q).drop (st.regs 21) = [] :=
          List.drop_eq_nil_of_le (by omega)
        simp [this]
      have hB2 : dynEnumNext.exec inp st =
          (st.setReg 26 0, 2 + (2 + 1),
           max (max 0 (max (st.regs 24) (st.regs 23)))
             (max (max 0 (max (st.regs 21) (st.regs 20))) 0)) := by
        unfold dynEnumNext
        rw [exec_ite_eq]
        dsimp [-ne_eq]
        simp only [hltBuf, ↓reduceIte, ne_eq, not_true_eq_false]
        rw [exec_ite_eq]
        dsimp [-ne_eq]
        simp only [hltRow, ↓reduceIte, ne_eq, not_true_eq_false]
      dsimp -iota only; rw [hB2]; dsimp only
      constructor
      · intro _
        refine ⟨by simp, by omega, ?_⟩
        repeat'
          first
          | apply max_le
          | exact hlin_Z _ (by omega)
      · intro p rest hEq; rw [hrem_nil] at hEq; simp at hEq

/-! ### 4. Memory Isolation (`OnlyStoresBelow`), `dynEnumInitFast`, and Update Sequence Invariant -/

/-- Syntactic predicate asserting that a `RAMProg` only stores into literal banks `< k`. -/
@[expose] def RAMProg.OnlyStoresBelow (k : ℕ) : RAMProg → Prop
  | .skip | .assign _ _ | .readIn _ _ _ | .load _ _ _ => True
  | .store (.lit b) _ _ => b < k
  | .store _ _ _ => False
  | .seq p₁ p₂ | .ite _ p₁ p₂ => p₁.OnlyStoresBelow k ∧ p₂.OnlyStoresBelow k
  | .forRange _ _ body | .whileFuel _ _ body => body.OnlyStoresBelow k

theorem RAMProg.exec_mem_of_onlyStoresBelow {k : ℕ} {p : RAMProg} (hp : p.OnlyStoresBelow k)
    (inp : RAMInput) (st : RAMState) {b : ℕ} (hb : k ≤ b) (a : ℕ) :
    (p.exec inp st).1.mem b a = st.mem b a := by
  induction p generalizing st with
  | skip | assign _ _ | readIn _ _ _ | load _ _ _ => rfl
  | store bE aE vE =>
    cases bE with
    | lit b₀ =>
      dsimp only [OnlyStoresBelow] at hp
      dsimp [-ne_eq, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
      simp [RAMState.setMem_eq, show b ≠ b₀ by omega]
    | reg _ | inLen _ | binOp _ _ _ => exact False.elim hp
  | seq p₁ p₂ ih₁ ih₂ =>
    exact (ih₂ hp.2 (p₁.exec inp st).1).trans (ih₁ hp.1 st)
  | ite c p₁ p₂ ih₁ ih₂ =>
    dsimp [-ne_eq, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
    split_ifs
    · exact ih₁ hp.1 st
    · exact ih₂ hp.2 st
  | forRange rIdx bE body ih =>
    dsimp [-ne_eq, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
    suffices hfor : ∀ rem i s, (RAMProg.execFor rIdx (body.exec inp) rem i s).1.mem b a = s.mem b a
      from hfor _ 0 st
    intro rem
    induction rem with
    | zero => intro _ _; rfl
    | succ rem ihf =>
      intro i s
      exact (ihf (i + 1) _).trans (ih hp (s.setReg rIdx i))
  | whileFuel fE cE body ih =>
    dsimp [-ne_eq, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
    suffices hwh : ∀ f s, (RAMProg.execWhile cE inp (body.exec inp) f s).1.mem b a = s.mem b a
      from hwh _ st
    intro f
    induction f with
    | zero => intro _; rfl
    | succ f ihf =>
      intro s
      dsimp only [RAMProg.execWhile_zero, RAMProg.execWhile_succ]
      split_ifs
      · rfl
      · exact (ihf _).trans (ih hp s)

theorem dynEnumPrep_onlyStoresBelow6 : dynEnumPrep.OnlyStoresBelow 6 := by
  simp [dynEnumPrep_eq, RAMProg.OnlyStoresBelow]

theorem dynEnumUpdate_onlyStoresBelow6 : dynEnumUpdate.OnlyStoresBelow 6 := by
  simp [dynEnumUpdate_eq, RAMProg.OnlyStoresBelow]


end

end Papers.arxiv_2101_01945
