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

public import Papers.arxiv_2101_01945.RestrictedRPQSRPQPrep

import Mathlib.Tactic.Ring

/-!
# Section 7.3 (`SRPQ`): Paced Enumeration (`Theorem 7.9`) & Lower Bound (`Theorem 7.11`)

Completes the short-RPQ (`SRPQ`) upper and lower bounds from Section 7.3:
- `srpqNextProg` & `srpqEnumRAM`: semi-sorted `RAMEnumerator` for `SRPQ` with `O(|D| + |q|)`
  preprocessing (`srpqPrepProg`) and `O(max 1 Δ(D))` worst-case delay using a single
  `forRange Δ_eff` scan loop per emitted pair (zero unbounded `while` loops).
- **Theorem 7.9 (`srpqTheorem`)**: semi-sorted `RPQ-Enum(SRPQ)` with `O(|D| + |q|)` preprocessing
  and `O(Δ(D))` delay.
- **Theorem 7.11 (`shortRPQLowerBoundTheorem`)**: if `RPQ-Enum(SRPQ)` can be solved with
  preprocessing `O(|V_D|^{3 - ε} f(|q|))` and delay `O(Δ(D)^{1 - ε} f(|q|))` for some `ε > 0`,
  then `CombBMMHypothesis` fails.
-/

namespace Papers.arxiv_2101_01945
public section

/-! ### 1. Word-RAM `next` Program for `SRPQ` -/
/-- Branch `r3 = 0` (`IsSymAlt q`): emits the next `(u, w)` directly from `adj1` in `O(1)` time. -/
@[expose] def srpqNext0Prog : RAMProg :=
  .ite (.binOp .lt (.reg 6) (.reg 5))
    (RAMProg.seqList
      [ .load 14 (.lit 26) (.reg 6)
      , .load 15 (.lit 22) (.reg 14)
      , .load 16 (.lit 22) (.binOp .add (.reg 14) (.lit 1))
      , .load 17 (.lit 23) (.binOp .add (.reg 15) (.reg 9))
      , .assign 11 (.lit 1)
      , .assign 12 (.reg 14)
      , .assign 13 (.reg 17)
      , .assign 9 (.binOp .add (.reg 9) (.lit 1))
      , .ite (.binOp .lt (.binOp .add (.reg 15) (.reg 9)) (.reg 16))
          .skip
          (RAMProg.seqList
            [ .assign 9 (.lit 0)
            , .assign 6 (.binOp .add (.reg 6) (.lit 1)) ]) ])
    (.assign 11 (.lit 0))
/-- Single scan step in the `r3 = 1` (`q = r₁ · r₂`) branch: if `scanJ < h`, reads the next
neighbor `w = adj2[adj1[u][scanJ]][scanK]`, appends `w` to queue bank `30` if not yet timestamped
by `idxU + 1` in bank `29`, and advances `(scanJ, scanK)`. -/
@[expose] def srpqScanStepProg : RAMProg :=
  .ite (.binOp .lt (.reg 9) (.reg 17))
    (RAMProg.seqList
      [ .load 19 (.lit 23) (.binOp .add (.reg 15) (.reg 9))
      , .load 20 (.lit 24) (.reg 19)
      , .load 21 (.lit 24) (.binOp .add (.reg 19) (.lit 1))
      , .load 22 (.lit 25) (.binOp .add (.reg 20) (.reg 10))
      , .load 23 (.lit 29) (.reg 22)
      , .ite (.binOp .eq (.reg 23) (.binOp .add (.reg 6) (.lit 1)))
          .skip
          (RAMProg.seqList
            [ .store (.lit 29) (.reg 22) (.binOp .add (.reg 6) (.lit 1))
            , .store (.lit 30) (.reg 8) (.reg 22)
            , .assign 8 (.binOp .add (.reg 8) (.lit 1)) ])
      , .assign 10 (.binOp .add (.reg 10) (.lit 1))
      , .ite (.binOp .lt (.binOp .add (.reg 20) (.reg 10)) (.reg 21))
          .skip
          (RAMProg.seqList
            [ .assign 10 (.lit 0)
            , .assign 9 (.binOp .add (.reg 9) (.lit 1)) ]) ])
    .skip
/-- Branch `r3 = 1` (`q = r₁ · r₂`): executes `Δ_eff` scan steps via `forRange 18 (.reg 4)`, then
pops `(u, Q[qHead++])` and advances `idxU` once both scanning and draining for `u` complete. -/
@[expose] def srpqNext1Prog : RAMProg :=
  .ite (.binOp .lt (.reg 6) (.reg 5))
    (RAMProg.seqList
      [ .load 14 (.lit 26) (.reg 6)
      , .load 15 (.lit 22) (.reg 14)
      , .load 16 (.lit 22) (.binOp .add (.reg 14) (.lit 1))
      , .assign 17 (.binOp .sub (.reg 16) (.reg 15))
      , .forRange 18 (.reg 4) srpqScanStepProg
      , .load 24 (.lit 30) (.reg 7)
      , .assign 7 (.binOp .add (.reg 7) (.lit 1))
      , .assign 11 (.lit 1)
      , .assign 12 (.reg 14)
      , .assign 13 (.reg 24)
      , .ite (.binOp .lt (.reg 9) (.reg 17))
          .skip
          (.ite (.binOp .lt (.reg 7) (.reg 8))
            .skip
            (RAMProg.seqList
              [ .assign 7 (.lit 0)
              , .assign 8 (.lit 0)
              , .assign 9 (.lit 0)
              , .assign 10 (.lit 0)
              , .assign 6 (.binOp .add (.reg 6) (.lit 1)) ])) ])
    (.assign 11 (.lit 0))
/-- Combined `next` program for `srpqEnumRAM`. -/
@[expose] def srpqNextProg : RAMProg :=
  .ite (.reg 3) srpqNext1Prog srpqNext0Prog
/-- Word-RAM semi-sorted enumerator for `SRPQ` (**Theorem 7.9**). -/
@[expose] def srpqEnumRAM : RAMEnumerator where
  prep := srpqPrepProg
  next := srpqNextProg
  hasItemReg := 11
  outFstReg := 12
  outSndReg := 13
  wExp := 4
  hwExp := by omega

/-! ### 2. List & Counting Helpers -/
private theorem bankSlice_take_succ (st : RAMState) (b lo hi k : ℕ) (hk : k < hi - lo) :
    (bankSlice st b lo hi).take (k + 1) =
      (bankSlice st b lo hi).take k ++ [st.mem b (lo + k)] := by
  have hlen : k < (bankSlice st b lo hi).length := by rw [bankSlice_length]; exact hk
  rw [List.take_add_one, List.getElem?_eq_getElem hlen, Option.toList_some]
  congr 2
  simp [bankSlice_eq]
private theorem bankSlice_take_all (st : RAMState) (b lo hi : ℕ) :
    (bankSlice st b lo hi).take (hi - lo) = bankSlice st b lo hi := by
  rw [← bankSlice_length st b lo hi, List.take_length]
private theorem bankSlice_succ_right (st : RAMState) (b lo hi : ℕ) (hle : lo ≤ hi) :
    bankSlice st b lo (hi + 1) = bankSlice st b lo hi ++ [st.mem b hi] := by
  dsimp only [bankSlice_eq]
  rw [show hi + 1 - lo = (hi - lo) + 1 by omega, List.range_succ, List.map_append,
    List.map_singleton, show lo + (hi - lo) = hi by omega]
private theorem pairwise_lt_getElem_lt {l : List ℕ} (hpw : l.Pairwise (· < ·))
    {i j : ℕ} (hi : i < l.length) (hj : j < l.length) (hij : i < j) :
    l[i] < l[j] :=
  List.pairwise_iff_getElem.mp hpw i j hi hj hij
private theorem nodup_length_le_of_subset {α : Type*} {l₁ l₂ : List α}
    (hnd : l₁.Nodup) (hsub : ∀ x ∈ l₁, x ∈ l₂) : l₁.length ≤ l₂.length := by
  classical
  calc l₁.length = l₁.toFinset.card := (List.toFinset_card_of_nodup hnd).symm
    _ ≤ l₂.toFinset.card := Finset.card_le_card fun x hx ↦
        List.mem_toFinset.mpr (hsub x (List.mem_toFinset.mp hx))
    _ ≤ l₂.length := List.toFinset_card_le l₂
private theorem active_getElem_eq (st : RAMState) {t : ℕ} (ht : t < st.regs 5) :
    (bankSlice st 26 0 (st.regs 5))[t]'(by rw [bankSlice_length]; omega) = st.mem 26 t := by
  simp [bankSlice_eq]
private theorem active_lt_of_lt {st : RAMState}
    (hpw : (bankSlice st 26 0 (st.regs 5)).Pairwise (· < ·))
    {i j : ℕ} (hi : i < st.regs 5) (hj : j < st.regs 5) (hij : i < j) :
    st.mem 26 i < st.mem 26 j := by
  have h := pairwise_lt_getElem_lt hpw
    (by rw [bankSlice_length]; omega : i < (bankSlice st 26 0 (st.regs 5)).length)
    (by rw [bankSlice_length]; omega : j < (bankSlice st 26 0 (st.regs 5)).length) hij
  simpa [active_getElem_eq st hi, active_getElem_eq st hj] using h
theorem active_mem_of_lt (st : RAMState) {t : ℕ} (ht : t < st.regs 5) :
    st.mem 26 t ∈ bankSlice st 26 0 (st.regs 5) :=
  (mem_bankSlice_iff st 26 0 (st.regs 5) (st.mem 26 t)).mpr ⟨t, by omega, by simp⟩

/-! ### 3. Branch `r3 = 0` (`IsSymAlt q`) Invariant & Trace Proof -/
/-- State invariant during `r3 = 0` (`IsSymAlt q`) enumeration. -/
@[expose] def SRPQInv0 {Sym : Type*} [Fintype Sym] [DecidableEq Sym]
    (D : AdjGraphDB Sym) (q : RE Sym) (st : RAMState) : Prop :=
  let N := D.numVerts
  let E := D.toGraphDB.edges.card
  let act := bankSlice st 26 0 (st.regs 5)
  st.regs 0 = N ∧ st.regs 2 = E ∧ st.regs 3 = 0 ∧
  1 ≤ st.regs 4 ∧ st.regs 4 ≤ max 1 D.toGraphDB.maxDegree ∧
  st.regs 5 ≤ N ∧ st.regs 6 ≤ st.regs 5 ∧
  st.mem 22 N ≤ E ∧
  act.Pairwise (· < ·) ∧
  (∀ u, u ∈ act ↔ u < N ∧ st.mem 22 u < st.mem 22 (u + 1)) ∧
  (∀ u < N,
    st.mem 22 u ≤ st.mem 22 (u + 1) ∧ st.mem 22 (u + 1) ≤ st.mem 22 N ∧
    st.mem 22 (u + 1) - st.mem 22 u ≤ st.regs 4 ∧
    (bankSlice st 23 (st.mem 22 u) (st.mem 22 (u + 1))).Nodup ∧
    (∀ w, w ∈ bankSlice st 23 (st.mem 22 u) (st.mem 22 (u + 1)) ↔ (u, w) ∈ D.rpqEvalNat q)) ∧
  (st.regs 6 < st.regs 5 →
    let u := st.mem 26 (st.regs 6)
    st.regs 9 < st.mem 22 (u + 1) - st.mem 22 u) ∧
  (st.regs 6 = st.regs 5 → st.regs 9 = 0)

/-- Emitted set at state `st` during `r3 = 0` enumeration. -/
@[expose] def srpqEmitted0 {Sym : Type*} [Fintype Sym] [DecidableEq Sym]
    (D : AdjGraphDB Sym) (q : RE Sym) (st : RAMState) (p : ℕ × ℕ) : Prop :=
  (∃ t < st.regs 6, p.1 = st.mem 26 t ∧ p ∈ D.rpqEvalNat q) ∨
  (st.regs 6 < st.regs 5 ∧ p.1 = st.mem 26 (st.regs 6) ∧
    let u := st.mem 26 (st.regs 6)
    p.2 ∈ bankSlice st 23 (st.mem 22 u) (st.mem 22 u + st.regs 9))

theorem srpqNext0_step {Sym : Type*} [Fintype Sym] [DecidableEq Sym]
    (D : AdjGraphDB Sym) (q : RE Sym) (st : RAMState) (hinv : SRPQInv0 D q st) :
    let inp := encodeDBQuery (D, q)
    let N := D.numVerts
    let E := D.toGraphDB.edges.card
    let (st', s, m) := srpqNextProg.exec inp st
    s ≤ 25 ∧ m ≤ max N (max E (max (st.regs 4) 30)) ∧
    (st.regs 6 = st.regs 5 → st'.regs 11 = 0 ∧
      ∀ p ∈ D.rpqEvalNat q, srpqEmitted0 D q st p) ∧
    (st.regs 6 < st.regs 5 →
      let u := st.mem 26 (st.regs 6)
      let w := st.mem 23 (st.mem 22 u + st.regs 9)
      st'.regs 11 = 1 ∧ st'.regs 12 = u ∧ st'.regs 13 = w ∧
      (u, w) ∈ D.rpqEvalNat q ∧ ¬ srpqEmitted0 D q st (u, w) ∧
      SRPQInv0 D q st' ∧ st'.regs 4 = st.regs 4 ∧
      (∀ p, srpqEmitted0 D q st' p ↔ p = (u, w) ∨ srpqEmitted0 D q st p) ∧
      (∀ p, p ∈ D.rpqEvalNat q → ¬ srpqEmitted0 D q st' p → u ≤ p.1)) := by
  dsimp only
  set inp := encodeDBQuery (D, q)
  set N := D.numVerts
  set E := D.toGraphDB.edges.card
  rcases hinv with ⟨hr0, hr2, hr3, h4ge, h4le, h5le, h6le, h22N, hpw, hact, hu_spec, hj_lt, hj_eq⟩
  by_cases hdone : st.regs 6 = st.regs 5
  · have hlt_f : ¬ st.regs 6 < st.regs 5 := by omega
    have hexec : srpqNextProg.exec inp st = (st.setReg 11 0, 4, max (st.regs 5) (st.regs 6)) := by
      dsimp [-ne_eq, srpqNextProg, srpqNext0Prog, RAMProg.exec_ite, RAMProg.exec_forRange,
        RAMProg.exec_whileFuel]
      simp only [hr3, hlt_f, show ((0 : ℕ) ≠ 0) = False by decide, ↓reduceIte]
      refine Prod.ext rfl (Prod.ext rfl ?_)
      simp [max_comm]
    rw [hexec]; dsimp only
    refine ⟨by omega, max_le (by omega) (by omega), fun _ ↦ ⟨by simp, fun p hp ↦ ?_⟩,
      fun h ↦ by omega⟩
    have hp1_lt : p.1 < N := ((AdjGraphDB.mem_rpqEvalNat_iff D q p.1 p.2).mp hp).1
    have hmem_slice : p.2 ∈ bankSlice st 23 (st.mem 22 p.1) (st.mem 22 (p.1 + 1)) :=
      (hu_spec p.1 hp1_lt).2.2.2.2 p.2 |>.mpr hp
    rcases (mem_bankSlice_iff ..).mp hmem_slice with ⟨k, hk, _⟩
    have hp1_act : p.1 ∈ bankSlice st 26 0 (st.regs 5) := (hact p.1).mpr ⟨hp1_lt, by omega⟩
    rcases (mem_bankSlice_iff ..).mp hp1_act with ⟨t, ht, htu⟩
    simp only [Nat.zero_add] at htu
    exact Or.inl ⟨t, by omega, htu.symm, hp⟩
  · have h6lt : st.regs 6 < st.regs 5 := by omega
    set u := st.mem 26 (st.regs 6)
    have hu_act : u ∈ bankSlice st 26 0 (st.regs 5) := active_mem_of_lt st h6lt
    obtain ⟨hu_lt, hu_pos⟩ := (hact u).mp hu_act
    obtain ⟨h22u_le, h22u1_le, hdeg_le, hnd_u, hw_iff⟩ := hu_spec u hu_lt
    have hj : st.regs 9 < st.mem 22 (u + 1) - st.mem 22 u := hj_lt h6lt
    set s1 := st.mem 22 u
    set e1 := st.mem 22 (u + 1)
    set w := st.mem 23 (s1 + st.regs 9)
    have huw_in : (u, w) ∈ D.rpqEvalNat q :=
      (hw_iff w).mp ((mem_bankSlice_iff ..).mpr ⟨st.regs 9, hj, rfl⟩)
    have hw_ltN : w < N := ((AdjGraphDB.mem_rpqEvalNat_iff D q u w).mp huw_in).2.1
    have hnot_em : ¬ srpqEmitted0 D q st (u, w) := by
      rintro (⟨t, ht, htu, _⟩ | ⟨_, _, hwm⟩)
      · have hlt := active_lt_of_lt hpw (by omega : t < st.regs 5) h6lt ht
        dsimp only [u] at htu; omega
      · rcases (mem_bankSlice_iff ..).mp hwm with ⟨k, hk, hkw⟩
        have hlen := bankSlice_length st 23 s1 e1
        have h1 : k < (bankSlice st 23 s1 e1).length := by omega
        have h2 : st.regs 9 < (bankSlice st 23 s1 e1).length := by omega
        have heq_g : (bankSlice st 23 s1 e1)[k]'h1 = (bankSlice st 23 s1 e1)[st.regs 9]'h2 := by
          simpa [bankSlice_eq, w] using hkw
        have hidx := (List.Nodup.getElem_inj_iff hnd_u).mp heq_g
        omega
    set stA := (((((((st.setReg 14 u).setReg 15 s1).setReg 16 e1).setReg 17 w).setReg 11 1).setReg
      12 u).setReg 13 w).setReg 9 (st.regs 9 + 1)
    have hstA_mem : ∀ b a, stA.mem b a = st.mem b a := fun _ _ ↦ rfl
    set st' := if s1 + (st.regs 9 + 1) < e1 then stA else (stA.setReg 9 0).setReg 6 (st.regs 6 + 1)
    have hst'_mem : ∀ b a, st'.mem b a = st.mem b a := fun b a ↦ by
      dsimp only [st']; split_ifs <;> rfl
    have hexec : ∃ s m, srpqNextProg.exec inp st = (st', s, m) ∧
        s ≤ 25 ∧ m ≤ max N (max E (max (st.regs 4) 30)) := by
      dsimp [-ne_eq, srpqNextProg, srpqNext0Prog, RAMProg.exec_ite, RAMProg.exec_forRange,
        RAMProg.exec_whileFuel]
      simp only [hr3, h6lt, show ((0 : ℕ) ≠ 0) = False by decide,
        show ((1 : ℕ) ≠ 0) = True by decide, ↓reduceIte]
      simp only [RAMState.setReg_regs_self,
        RAMState.setReg_regs_ne _ (by decide : (14 : ℕ) ≠ 15),
        RAMState.setReg_regs_ne _ (by decide : (14 : ℕ) ≠ 16),
        RAMState.setReg_regs_ne _ (by decide : (14 : ℕ) ≠ 17),
        RAMState.setReg_regs_ne _ (by decide : (14 : ℕ) ≠ 11),
        RAMState.setReg_regs_ne _ (by decide : (15 : ℕ) ≠ 16),
        RAMState.setReg_regs_ne _ (by decide : (15 : ℕ) ≠ 17),
        RAMState.setReg_regs_ne _ (by decide : (15 : ℕ) ≠ 11),
        RAMState.setReg_regs_ne _ (by decide : (15 : ℕ) ≠ 12),
        RAMState.setReg_regs_ne _ (by decide : (15 : ℕ) ≠ 13),
        RAMState.setReg_regs_ne _ (by decide : (15 : ℕ) ≠ 9),
        RAMState.setReg_regs_ne _ (by decide : (16 : ℕ) ≠ 17),
        RAMState.setReg_regs_ne _ (by decide : (16 : ℕ) ≠ 11),
        RAMState.setReg_regs_ne _ (by decide : (16 : ℕ) ≠ 12),
        RAMState.setReg_regs_ne _ (by decide : (16 : ℕ) ≠ 13),
        RAMState.setReg_regs_ne _ (by decide : (16 : ℕ) ≠ 9),
        RAMState.setReg_regs_ne _ (by decide : (17 : ℕ) ≠ 11),
        RAMState.setReg_regs_ne _ (by decide : (17 : ℕ) ≠ 12),
        RAMState.setReg_regs_ne _ (by decide : (9 : ℕ) ≠ 14),
        RAMState.setReg_regs_ne _ (by decide : (9 : ℕ) ≠ 15),
        RAMState.setReg_regs_ne _ (by decide : (9 : ℕ) ≠ 16),
        RAMState.setReg_regs_ne _ (by decide : (9 : ℕ) ≠ 17),
        RAMState.setReg_regs_ne _ (by decide : (9 : ℕ) ≠ 11),
        RAMState.setReg_regs_ne _ (by decide : (9 : ℕ) ≠ 12),
        RAMState.setReg_regs_ne _ (by decide : (9 : ℕ) ≠ 13),
        RAMState.setReg_regs_ne _ (by decide : (6 : ℕ) ≠ 14),
        RAMState.setReg_regs_ne _ (by decide : (6 : ℕ) ≠ 15),
        RAMState.setReg_regs_ne _ (by decide : (6 : ℕ) ≠ 16),
        RAMState.setReg_regs_ne _ (by decide : (6 : ℕ) ≠ 17),
        RAMState.setReg_regs_ne _ (by decide : (6 : ℕ) ≠ 11),
        RAMState.setReg_regs_ne _ (by decide : (6 : ℕ) ≠ 12),
        RAMState.setReg_regs_ne _ (by decide : (6 : ℕ) ≠ 13),
        RAMState.setReg_regs_ne _ (by decide : (6 : ℕ) ≠ 9)]
      have hu_lt' : st.mem 26 (st.regs 6) < N := hu_lt
      have hs1_le : st.mem 22 (st.mem 26 (st.regs 6)) ≤ E := by change s1 ≤ E; omega
      have he1_le : st.mem 22 (st.mem 26 (st.regs 6) + 1) ≤ E := by change e1 ≤ E; omega
      have hj_le' : st.mem 22 (st.mem 26 (st.regs 6)) + st.regs 9 <
          st.mem 22 (st.mem 26 (st.regs 6) + 1) := by change s1 + st.regs 9 < e1; omega
      have hw_lt' : st.mem 23 (st.mem 22 (st.mem 26 (st.regs 6)) + st.regs 9) < N := hw_ltN
      by_cases hmore : s1 + (st.regs 9 + 1) < e1
      · have hmore' : st.mem 22 (st.mem 26 (st.regs 6)) + (st.regs 9 + 1) <
            st.mem 22 (st.mem 26 (st.regs 6) + 1) := hmore
        simp only [hmore', show ((1 : ℕ) ≠ 0) = True by decide, ↓reduceIte]
        refine ⟨_, _, Prod.ext (by simp [st', hmore, stA, u, s1, e1, w]) rfl, by omega, ?_⟩
        repeat' first | apply max_le | omega
      · have hmore' : ¬ st.mem 22 (st.mem 26 (st.regs 6)) + (st.regs 9 + 1) <
            st.mem 22 (st.mem 26 (st.regs 6) + 1) := hmore
        simp only [hmore', show ((0 : ℕ) ≠ 0) = False by decide, ↓reduceIte]
        refine ⟨_, _, Prod.ext (by simp [st', hmore, stA, u, s1, e1, w]) rfl, by omega, ?_⟩
        repeat' first | apply max_le | omega
    rcases hexec with ⟨s, m, hexec, hs_le, hm_le⟩
    rw [hexec]; dsimp only
    have hr_pres : st'.regs 0 = N ∧ st'.regs 2 = E ∧ st'.regs 3 = 0 ∧
        st'.regs 4 = st.regs 4 ∧ st'.regs 5 = st.regs 5 ∧
        st'.regs 11 = 1 ∧ st'.regs 12 = u ∧ st'.regs 13 = w := by
      dsimp only [st']; split_ifs <;> simp [stA, hr0, hr2, hr3, N, E]
    have hinv' : SRPQInv0 D q st' := by
      have hact_eq : bankSlice st' 26 0 (st'.regs 5) = bankSlice st 26 0 (st.regs 5) := by
        rw [hr_pres.2.2.2.2.1]; exact bankSlice_eq_of_agree fun _ _ ↦ hst'_mem 26 _
      refine ⟨hr_pres.1, hr_pres.2.1, hr_pres.2.2.1, by omega, by omega, by omega,
        ?_, by rw [hst'_mem]; exact h22N, by rw [hact_eq]; exact hpw,
        fun u' ↦ by rw [hact_eq]; simpa [hst'_mem] using hact u',
        fun u' hu' ↦ by
          have hsl : bankSlice st' 23 (st'.mem 22 u') (st'.mem 22 (u' + 1)) =
              bankSlice st 23 (st.mem 22 u') (st.mem 22 (u' + 1)) := by
            rw [hst'_mem, hst'_mem]; exact bankSlice_eq_of_agree fun _ _ ↦ hst'_mem 23 _
          rw [hsl]; simpa [hst'_mem, hr_pres.2.2.2.1] using hu_spec u' hu', ?_, ?_⟩
      · dsimp only [st']; split_ifs <;> simp [stA] <;> omega
      · intro h6'
        dsimp only [st'] at h6' ⊢
        split_ifs at h6' ⊢ with hmore
        · simp only [stA, RAMState.setReg_regs_self,
            RAMState.setReg_regs_ne _ (by decide : (6 : ℕ) ≠ 9),
            RAMState.setReg_regs_ne _ (by decide : (6 : ℕ) ≠ 13),
            RAMState.setReg_regs_ne _ (by decide : (6 : ℕ) ≠ 12),
            RAMState.setReg_regs_ne _ (by decide : (6 : ℕ) ≠ 11),
            RAMState.setReg_regs_ne _ (by decide : (6 : ℕ) ≠ 17),
            RAMState.setReg_regs_ne _ (by decide : (6 : ℕ) ≠ 16),
            RAMState.setReg_regs_ne _ (by decide : (6 : ℕ) ≠ 15),
            RAMState.setReg_regs_ne _ (by decide : (6 : ℕ) ≠ 14),
            RAMState.setReg_mem] at h6' ⊢
          change st.regs 9 + 1 < e1 - s1; omega
        · simp only [stA, RAMState.setReg_regs_self,
            RAMState.setReg_regs_ne _ (by decide : (9 : ℕ) ≠ 6),
            RAMState.setReg_regs_ne _ (by decide : (5 : ℕ) ≠ 6),
            RAMState.setReg_regs_ne _ (by decide : (5 : ℕ) ≠ 9),
            RAMState.setReg_regs_ne _ (by decide : (5 : ℕ) ≠ 13),
            RAMState.setReg_regs_ne _ (by decide : (5 : ℕ) ≠ 12),
            RAMState.setReg_regs_ne _ (by decide : (5 : ℕ) ≠ 11),
            RAMState.setReg_regs_ne _ (by decide : (5 : ℕ) ≠ 17),
            RAMState.setReg_regs_ne _ (by decide : (5 : ℕ) ≠ 16),
            RAMState.setReg_regs_ne _ (by decide : (5 : ℕ) ≠ 15),
            RAMState.setReg_regs_ne _ (by decide : (5 : ℕ) ≠ 14),
            RAMState.setReg_mem] at h6' ⊢
          have hmem' := (hact (st.mem 26 (st.regs 6 + 1))).mp (active_mem_of_lt st h6')
          omega
      · intro h6'
        dsimp only [st'] at h6' ⊢
        split_ifs at h6' ⊢ with hmore
        · simp only [stA, RAMState.setReg_regs_ne _ (by decide : (6 : ℕ) ≠ 9),
            RAMState.setReg_regs_ne _ (by decide : (6 : ℕ) ≠ 13),
            RAMState.setReg_regs_ne _ (by decide : (6 : ℕ) ≠ 12),
            RAMState.setReg_regs_ne _ (by decide : (6 : ℕ) ≠ 11),
            RAMState.setReg_regs_ne _ (by decide : (6 : ℕ) ≠ 17),
            RAMState.setReg_regs_ne _ (by decide : (6 : ℕ) ≠ 16),
            RAMState.setReg_regs_ne _ (by decide : (6 : ℕ) ≠ 15),
            RAMState.setReg_regs_ne _ (by decide : (6 : ℕ) ≠ 14),
            RAMState.setReg_regs_ne _ (by decide : (5 : ℕ) ≠ 9),
            RAMState.setReg_regs_ne _ (by decide : (5 : ℕ) ≠ 13),
            RAMState.setReg_regs_ne _ (by decide : (5 : ℕ) ≠ 12),
            RAMState.setReg_regs_ne _ (by decide : (5 : ℕ) ≠ 11),
            RAMState.setReg_regs_ne _ (by decide : (5 : ℕ) ≠ 17),
            RAMState.setReg_regs_ne _ (by decide : (5 : ℕ) ≠ 16),
            RAMState.setReg_regs_ne _ (by decide : (5 : ℕ) ≠ 15),
            RAMState.setReg_regs_ne _ (by decide : (5 : ℕ) ≠ 14)] at h6'
          omega
        · simp [stA]
    refine ⟨hs_le, hm_le, fun h ↦ by omega, fun _ ↦
      ⟨hr_pres.2.2.2.2.2.1, hr_pres.2.2.2.2.2.2.1, hr_pres.2.2.2.2.2.2.2, huw_in, hnot_em,
        hinv', hr_pres.2.2.2.1, fun p ↦ ?_, fun p hp hne ↦ ?_⟩⟩
    · -- `srpqEmitted0 D q st' p ↔ p = (u, w) ∨ srpqEmitted0 D q st p`
      dsimp only [srpqEmitted0]
      rw [hr_pres.2.2.2.2.1]
      dsimp only [st']
      split_ifs with hmore
      · have hr6' : stA.regs 6 = st.regs 6 := by simp [stA]
        have hr9' : stA.regs 9 = st.regs 9 + 1 := by simp [stA]
        simp only [hr6', hr9', hstA_mem]
        have hslice_add : bankSlice stA 23 s1 (s1 + (st.regs 9 + 1)) =
            bankSlice st 23 s1 (s1 + st.regs 9) ++ [w] := by
          rw [bankSlice_eq_of_agree (s₁ := stA) (s₂ := st) fun _ _ ↦ rfl, ← Nat.add_assoc,
            bankSlice_succ_right st 23 s1 (s1 + st.regs 9) (by omega)]
        change (∃ t < st.regs 6, p.1 = st.mem 26 t ∧ p ∈ D.rpqEvalNat q) ∨
            (st.regs 6 < st.regs 5 ∧ p.1 = u ∧ p.2 ∈ bankSlice stA 23 s1 (s1 + (st.regs 9 + 1))) ↔
            p = (u, w) ∨ _
        rw [hslice_add, List.mem_append, List.mem_singleton]
        constructor
        · rintro (h | ⟨_, hp1, hp2 | hp2⟩)
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr ⟨h6lt, hp1, hp2⟩)
          · exact Or.inl (Prod.ext hp1 hp2)
        · rintro (rfl | h | ⟨_, hp1, hp2⟩)
          · exact Or.inr ⟨h6lt, rfl, Or.inr rfl⟩
          · exact Or.inl h
          · exact Or.inr ⟨h6lt, hp1, Or.inl hp2⟩
      · have he1_eq : s1 + (st.regs 9 + 1) = e1 := by omega
        have hr6' : ((stA.setReg 9 0).setReg 6 (st.regs 6 + 1)).regs 6 = st.regs 6 + 1 := by
          simp [stA]
        have hr9' : ((stA.setReg 9 0).setReg 6 (st.regs 6 + 1)).regs 9 = 0 := by simp [stA]
        have hmem' : ∀ b a, ((stA.setReg 9 0).setReg 6 (st.regs 6 + 1)).mem b a = st.mem b a :=
          fun _ _ ↦ rfl
        simp only [hr6', hr9', hmem', Nat.add_zero]
        have hnil : ∀ x, bankSlice ((stA.setReg 9 0).setReg 6 (st.regs 6 + 1)) 23 x x = [] :=
          fun x ↦ by simp [bankSlice_eq]
        simp only [hnil, List.not_mem_nil, and_false, or_false]
        constructor
        · rintro ⟨t, ht, hpt, hp⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp ht with hlt | rfl
          · exact Or.inr (Or.inl ⟨t, hlt, hpt, hp⟩)
          · have hpt' : p.1 = u := hpt
            have hpm : p.2 ∈ bankSlice st 23 s1 e1 := (hw_iff p.2).mpr (by rwa [← hpt'])
            rw [← he1_eq, ← Nat.add_assoc, bankSlice_succ_right st 23 s1 (s1 + st.regs 9)
              (by omega), List.mem_append, List.mem_singleton] at hpm
            rcases hpm with h1 | h2
            · exact Or.inr (Or.inr ⟨h6lt, hpt, h1⟩)
            · exact Or.inl (Prod.ext hpt' h2)
        · rintro (rfl | ⟨t, ht, hpt, hp⟩ | ⟨_, hp1, hp2⟩)
          · exact ⟨st.regs 6, by omega, rfl, huw_in⟩
          · exact ⟨t, by omega, hpt, hp⟩
          · have hp1' : p.1 = u := hp1
            have hp_in : (u, p.2) ∈ D.rpqEvalNat q := (hw_iff p.2).mp (by
              rcases (mem_bankSlice_iff ..).mp hp2 with ⟨k, hk, hkw⟩
              exact (mem_bankSlice_iff ..).mpr ⟨k, by omega, hkw⟩)
            exact ⟨st.regs 6, by omega, hp1, (show p = (u, p.2) from Prod.ext hp1' rfl) ▸ hp_in⟩
    · -- Semi-sorted: `p ∈ target → ¬ srpqEmitted0 D q st' p → u ≤ p.1`
      have hp1_lt : p.1 < N := ((AdjGraphDB.mem_rpqEvalNat_iff D q p.1 p.2).mp hp).1
      rcases (mem_bankSlice_iff ..).mp ((hu_spec p.1 hp1_lt).2.2.2.2 p.2 |>.mpr hp) with ⟨k, hk, _⟩
      rcases (mem_bankSlice_iff ..).mp ((hact p.1).mpr ⟨hp1_lt, by omega⟩) with ⟨t, ht, htu⟩
      simp only [Nat.zero_add] at htu
      by_cases ht_lt : t < st.regs 6
      · exfalso; apply hne
        have : srpqEmitted0 D q st p := Or.inl ⟨t, ht_lt, htu.symm, hp⟩
        -- `p` was already emitted in `st`, hence in `st'`
        dsimp only [srpqEmitted0] at this ⊢
        rcases this with ⟨t', ht', h1, h2⟩ | ⟨h6', h1, h2⟩
        · left; refine ⟨t', ?_, ?_, h2⟩
          · dsimp only [st']; split_ifs <;> simp [stA] <;> omega
          · rw [hst'_mem]; exact h1
        · exfalso; have hlt' := active_lt_of_lt hpw (by omega : t < st.regs 5) h6lt ht_lt
          omega
      · by_cases ht_eq : t = st.regs 6
        · subst ht_eq; omega
        · have hlt' := active_lt_of_lt hpw h6lt (by omega : t < st.regs 5) (by omega)
          dsimp only [u]; omega

/-! ### 4. Branch `r3 = 1` (`q = r₁ · r₂`) Invariant, Pacing Lemma & Trace Proof -/

/-- Scanned neighbor stream for active vertex `u` up to cursor `(j, k)` in `adj1[u]` / `adj2`. -/
@[expose] def scannedList (st : RAMState) (u j k : ℕ) : List ℕ :=
  let s1 := st.mem 22 u
  let e1 := st.mem 22 (u + 1)
  ((List.range j).flatMap (fun t ↦
    let v := st.mem 23 (s1 + t)
    bankSlice st 25 (st.mem 24 v) (st.mem 24 (v + 1)))) ++
  (if j < e1 - s1 then
    let v := st.mem 23 (s1 + j)
    (bankSlice st 25 (st.mem 24 v) (st.mem 24 (v + 1))).take k
  else [])

theorem scannedList_eq (st : RAMState) (u j k : ℕ) :
    scannedList st u j k =
      let s1 := st.mem 22 u
        let e1 := st.mem 22 (u + 1)
        ((List.range j).flatMap (fun t ↦
          let v := st.mem 23 (s1 + t)
          bankSlice st 25 (st.mem 24 v) (st.mem 24 (v + 1)))) ++
        (if j < e1 - s1 then
          let v := st.mem 23 (s1 + j)
          (bankSlice st 25 (st.mem 24 v) (st.mem 24 (v + 1))).take k
        else []) := rfl

/-- Key counting lemma: since every `adj2[v_t]` is `Nodup` and contained in `Q`, the total number
of scanned edges `(scannedList st u j k).length` is at most `h * Q.length ≤ Δ_eff * Q.length`. -/
private theorem scannedList_length_le (st : RAMState) (u j k : ℕ)
    (_h1 : st.mem 22 u ≤ st.mem 22 (u + 1)) (hj : j ≤ st.mem 22 (u + 1) - st.mem 22 u)
    (hnd2 : ∀ t < st.mem 22 (u + 1) - st.mem 22 u,
      let v := st.mem 23 (st.mem 22 u + t)
      (bankSlice st 25 (st.mem 24 v) (st.mem 24 (v + 1))).Nodup)
    (Q : List ℕ) (hQ : ∀ w, w ∈ scannedList st u j k → w ∈ Q) :
    (scannedList st u j k).length ≤ (st.mem 22 (u + 1) - st.mem 22 u) * Q.length := by
  set h := st.mem 22 (u + 1) - st.mem 22 u
  have hflat : ∀ m ≤ j,
      ((List.range m).flatMap (fun t ↦
        let v := st.mem 23 (st.mem 22 u + t)
        bankSlice st 25 (st.mem 24 v) (st.mem 24 (v + 1)))).length ≤ m * Q.length := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ, List.flatMap_append, List.length_append, List.flatMap_singleton]
      have hlen_m : (bankSlice st 25 (st.mem 24 (st.mem 23 (st.mem 22 u + m)))
          (st.mem 24 (st.mem 23 (st.mem 22 u + m) + 1))).length ≤ Q.length := by
        apply nodup_length_le_of_subset (hnd2 m (by omega))
        intro w hw
        apply hQ w
        dsimp only [scannedList]
        exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨m, List.mem_range.mpr (by omega), hw⟩)
      have := ih (by omega)
      have hmul : (m + 1) * Q.length = m * Q.length + Q.length := by ring
      dsimp only at *
      omega
  dsimp only [scannedList]
  rw [List.length_append]
  split_ifs with hlt
  · have htake : ((bankSlice st 25 (st.mem 24 (st.mem 23 (st.mem 22 u + j)))
        (st.mem 24 (st.mem 23 (st.mem 22 u + j) + 1))).take k).length ≤ Q.length := by
      apply nodup_length_le_of_subset ((hnd2 j hlt).sublist (List.take_sublist k _))
      intro w hw
      apply hQ w
      dsimp only [scannedList]
      exact List.mem_append_right _ (by simp [hlt, hw])
    have hf := hflat j le_rfl
    have hmul : (j + 1) * Q.length ≤ h * Q.length := Nat.mul_le_mul_right Q.length (by omega)
    have hmul' : (j + 1) * Q.length = j * Q.length + Q.length := by ring
    dsimp only at hf ⊢
    omega
  · simp only [List.length_nil, Nat.add_zero]
    exact (hflat j le_rfl).trans (Nat.mul_le_mul_right Q.length hj)

/-- State invariant during `r3 = 1` (`q = .concat r₁ r₂`) enumeration. -/
@[expose] def SRPQInv1 {Sym : Type*} [Fintype Sym] [DecidableEq Sym]
    (D : AdjGraphDB Sym) (r₁ r₂ : RE Sym) (st : RAMState) : Prop :=
  let N := D.numVerts
  let E := D.toGraphDB.edges.card
  let act := bankSlice st 26 0 (st.regs 5)
  st.regs 0 = N ∧ st.regs 2 = E ∧ st.regs 3 = 1 ∧
  1 ≤ st.regs 4 ∧ st.regs 4 ≤ max 1 D.toGraphDB.maxDegree ∧
  st.regs 5 ≤ N ∧ st.regs 6 ≤ st.regs 5 ∧
  st.mem 22 N ≤ E ∧ st.mem 24 N ≤ E ∧
  act.Pairwise (· < ·) ∧
  (∀ u, u ∈ act ↔ u < N ∧ st.mem 22 u < st.mem 22 (u + 1)) ∧
  (∀ v < N,
    st.mem 24 v ≤ st.mem 24 (v + 1) ∧ st.mem 24 (v + 1) ≤ st.mem 24 N ∧
    (bankSlice st 25 (st.mem 24 v) (st.mem 24 (v + 1))).Nodup ∧
    (∀ w, w ∈ bankSlice st 25 (st.mem 24 v) (st.mem 24 (v + 1)) ↔ D.hasSymEdge r₂.symSet v w)) ∧
  (∀ u < N,
    st.mem 22 u ≤ st.mem 22 (u + 1) ∧ st.mem 22 (u + 1) ≤ st.mem 22 N ∧
    st.mem 22 (u + 1) - st.mem 22 u ≤ st.regs 4 ∧
    (bankSlice st 23 (st.mem 22 u) (st.mem 22 (u + 1))).Nodup ∧
    (∀ v, v ∈ bankSlice st 23 (st.mem 22 u) (st.mem 22 (u + 1)) ↔
      D.hasSymEdge r₁.symSet u v ∧ ∃ w, D.hasSymEdge r₂.symSet v w)) ∧
  (st.regs 6 < st.regs 5 →
    let u := st.mem 26 (st.regs 6)
    let h := st.mem 22 (u + 1) - st.mem 22 u
    let Q := bankSlice st 30 0 (st.regs 8)
    st.regs 7 ≤ st.regs 8 ∧ st.regs 8 ≤ N ∧ st.regs 9 ≤ h ∧
    (st.regs 9 < h →
      let v := st.mem 23 (st.mem 22 u + st.regs 9)
      st.regs 10 < st.mem 24 (v + 1) - st.mem 24 v) ∧
    (st.regs 9 = h → st.regs 10 = 0 ∧ st.regs 7 < st.regs 8) ∧
    (st.regs 9 < h → st.regs 7 * st.regs 4 ≤ (scannedList st u (st.regs 9) (st.regs 10)).length) ∧
    Q.Nodup ∧
    (∀ w, w ∈ Q ↔ w ∈ scannedList st u (st.regs 9) (st.regs 10)) ∧
    (∀ w, st.mem 29 w ≤ st.regs 6 + 1 ∧ (st.mem 29 w = st.regs 6 + 1 ↔ w ∈ Q))) ∧
  (st.regs 6 = st.regs 5 →
    st.regs 7 = 0 ∧ st.regs 8 = 0 ∧ st.regs 9 = 0 ∧ st.regs 10 = 0 ∧
    ∀ w, st.mem 29 w ≤ st.regs 6)

/-- Emitted set at state `st` during `r3 = 1` enumeration. -/
@[expose] def srpqEmitted1 {Sym : Type*} [Fintype Sym] [DecidableEq Sym]
    (D : AdjGraphDB Sym) (r₁ r₂ : RE Sym) (st : RAMState) (p : ℕ × ℕ) : Prop :=
  (∃ t < st.regs 6, p.1 = st.mem 26 t ∧ p ∈ D.rpqEvalNat (.concat r₁ r₂)) ∨
  (st.regs 6 < st.regs 5 ∧ p.1 = st.mem 26 (st.regs 6) ∧
    p.2 ∈ bankSlice st 30 0 (st.regs 7))

private theorem srpqScanStep_exec_lt (inp : RAMInput) (s : RAMState)
    (t uIdx s1 h v s2 e2 w B : ℕ)
    (h15 : s.regs 15 = s1) (h17 : s.regs 17 = h) (h6 : s.regs 6 = uIdx)
    (hj : s.regs 9 < h)
    (hv : s.mem 23 (s1 + s.regs 9) = v)
    (hs2 : s.mem 24 v = s2) (he2 : s.mem 24 (v + 1) = e2)
    (hw : s.mem 25 (s2 + s.regs 10) = w)
    (hB30 : 30 ≤ B) (hs1B : s1 + s.regs 9 ≤ B)
    (hhB : h ≤ B) (hvB : v + 1 ≤ B) (hs2B : s2 + (s.regs 10 + 1) ≤ B)
    (he2B : e2 ≤ B) (hwB : w ≤ B) (huB : uIdx + 1 ≤ B)
    (h8B : s.mem 29 w ≠ uIdx + 1 → s.regs 8 + 1 ≤ B) (hseenB : s.mem 29 w ≤ B) :
    let s' := s.setReg 18 t
    let stMid := (((((s'.setReg 19 v).setReg 20 s2).setReg 21 e2).setReg 22 w).setReg 23
      (s.mem 29 w))
    let stQ := if s.mem 29 w = uIdx + 1 then stMid
      else ((stMid.setMem 29 w (uIdx + 1)).setMem 30 (s.regs 8) w).setReg 8 (s.regs 8 + 1)
    let stK := stQ.setReg 10 (s.regs 10 + 1)
    let stFin := if s2 + (s.regs 10 + 1) < e2 then stK
      else (stK.setReg 10 0).setReg 9 (s.regs 9 + 1)
    ∃ sStep mStep, srpqScanStepProg.exec inp s' = (stFin, sStep, mStep) ∧
      sStep ≤ 26 ∧ mStep ≤ B := by
  dsimp [-ne_eq, srpqScanStepProg, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
  simp only [RAMState.setReg_regs_self,
    RAMState.setReg_regs_ne _ (by decide : (9 : ℕ) ≠ 18),
    RAMState.setReg_regs_ne _ (by decide : (17 : ℕ) ≠ 18),
    RAMState.setReg_regs_ne _ (by decide : (15 : ℕ) ≠ 18),
    RAMState.setReg_regs_ne _ (by decide : (10 : ℕ) ≠ 18),
    RAMState.setReg_regs_ne _ (by decide : (6 : ℕ) ≠ 18),
    RAMState.setReg_regs_ne _ (by decide : (8 : ℕ) ≠ 18),
    RAMState.setReg_regs_ne _ (by decide : (19 : ℕ) ≠ 20),
    RAMState.setReg_regs_ne _ (by decide : (20 : ℕ) ≠ 21),
    RAMState.setReg_regs_ne _ (by decide : (10 : ℕ) ≠ 19),
    RAMState.setReg_regs_ne _ (by decide : (10 : ℕ) ≠ 20),
    RAMState.setReg_regs_ne _ (by decide : (10 : ℕ) ≠ 21),
    RAMState.setReg_regs_ne _ (by decide : (6 : ℕ) ≠ 19),
    RAMState.setReg_regs_ne _ (by decide : (6 : ℕ) ≠ 20),
    RAMState.setReg_regs_ne _ (by decide : (6 : ℕ) ≠ 21),
    RAMState.setReg_regs_ne _ (by decide : (6 : ℕ) ≠ 22),
    RAMState.setReg_regs_ne _ (by decide : (6 : ℕ) ≠ 23),
    RAMState.setReg_regs_ne _ (by decide : (8 : ℕ) ≠ 19),
    RAMState.setReg_regs_ne _ (by decide : (8 : ℕ) ≠ 20),
    RAMState.setReg_regs_ne _ (by decide : (8 : ℕ) ≠ 21),
    RAMState.setReg_regs_ne _ (by decide : (8 : ℕ) ≠ 22),
    RAMState.setReg_regs_ne _ (by decide : (8 : ℕ) ≠ 23),
    h17, hj, h15, h6, hv, hs2, he2, hw, show ((1 : ℕ) ≠ 0) = True by decide, ↓reduceIte]
  by_cases hseen : s.mem 29 w = uIdx + 1
  · simp only [hseen, show ((1 : ℕ) ≠ 0) = True by decide, ↓reduceIte, RAMState.setReg_regs_self,
      RAMState.setReg_regs_ne _ (by decide : (10 : ℕ) ≠ 23),
      RAMState.setReg_regs_ne _ (by decide : (10 : ℕ) ≠ 22),
      RAMState.setReg_regs_ne _ (by decide : (10 : ℕ) ≠ 21),
      RAMState.setReg_regs_ne _ (by decide : (10 : ℕ) ≠ 20),
      RAMState.setReg_regs_ne _ (by decide : (10 : ℕ) ≠ 19),
      RAMState.setReg_regs_ne _ (by decide : (10 : ℕ) ≠ 18),
      RAMState.setReg_regs_ne _ (by decide : (20 : ℕ) ≠ 10),
      RAMState.setReg_regs_ne _ (by decide : (20 : ℕ) ≠ 23),
      RAMState.setReg_regs_ne _ (by decide : (20 : ℕ) ≠ 22),
      RAMState.setReg_regs_ne _ (by decide : (20 : ℕ) ≠ 21),
      RAMState.setReg_regs_ne _ (by decide : (21 : ℕ) ≠ 10),
      RAMState.setReg_regs_ne _ (by decide : (21 : ℕ) ≠ 23),
      RAMState.setReg_regs_ne _ (by decide : (21 : ℕ) ≠ 22),
      RAMState.setReg_regs_ne _ (by decide : (9 : ℕ) ≠ 10),
      RAMState.setReg_regs_ne _ (by decide : (9 : ℕ) ≠ 23),
      RAMState.setReg_regs_ne _ (by decide : (9 : ℕ) ≠ 22),
      RAMState.setReg_regs_ne _ (by decide : (9 : ℕ) ≠ 21),
      RAMState.setReg_regs_ne _ (by decide : (9 : ℕ) ≠ 20),
      RAMState.setReg_regs_ne _ (by decide : (9 : ℕ) ≠ 19),
      RAMState.setReg_regs_ne _ (by decide : (9 : ℕ) ≠ 18)]
    by_cases hkm : s2 + (s.regs 10 + 1) < e2
    · simp only [hkm, show ((1 : ℕ) ≠ 0) = True by decide, ↓reduceIte]
      refine ⟨_, _, rfl, by omega, ?_⟩; repeat' first | apply max_le | omega
    · simp only [hkm, show ((0 : ℕ) ≠ 0) = False by decide, ↓reduceIte]
      refine ⟨_, _, rfl, by omega, ?_⟩; repeat' first | apply max_le | omega
  · have h8B' := h8B hseen
    simp only [hseen, show ((0 : ℕ) ≠ 0) = False by decide, ↓reduceIte,
      RAMState.setReg_regs_self, RAMState.setMem_regs,
      RAMState.setReg_regs_ne _ (by decide : (22 : ℕ) ≠ 23),
      RAMState.setReg_regs_ne _ (by decide : (10 : ℕ) ≠ 8),
      RAMState.setReg_regs_ne _ (by decide : (10 : ℕ) ≠ 23),
      RAMState.setReg_regs_ne _ (by decide : (10 : ℕ) ≠ 22),
      RAMState.setReg_regs_ne _ (by decide : (10 : ℕ) ≠ 21),
      RAMState.setReg_regs_ne _ (by decide : (10 : ℕ) ≠ 20),
      RAMState.setReg_regs_ne _ (by decide : (10 : ℕ) ≠ 19),
      RAMState.setReg_regs_ne _ (by decide : (10 : ℕ) ≠ 18),
      RAMState.setReg_regs_ne _ (by decide : (20 : ℕ) ≠ 10),
      RAMState.setReg_regs_ne _ (by decide : (20 : ℕ) ≠ 8),
      RAMState.setReg_regs_ne _ (by decide : (20 : ℕ) ≠ 23),
      RAMState.setReg_regs_ne _ (by decide : (20 : ℕ) ≠ 22),
      RAMState.setReg_regs_ne _ (by decide : (20 : ℕ) ≠ 21),
      RAMState.setReg_regs_ne _ (by decide : (21 : ℕ) ≠ 10),
      RAMState.setReg_regs_ne _ (by decide : (21 : ℕ) ≠ 8),
      RAMState.setReg_regs_ne _ (by decide : (21 : ℕ) ≠ 23),
      RAMState.setReg_regs_ne _ (by decide : (21 : ℕ) ≠ 22),
      RAMState.setReg_regs_ne _ (by decide : (9 : ℕ) ≠ 10),
      RAMState.setReg_regs_ne _ (by decide : (9 : ℕ) ≠ 8),
      RAMState.setReg_regs_ne _ (by decide : (9 : ℕ) ≠ 23),
      RAMState.setReg_regs_ne _ (by decide : (9 : ℕ) ≠ 22),
      RAMState.setReg_regs_ne _ (by decide : (9 : ℕ) ≠ 21),
      RAMState.setReg_regs_ne _ (by decide : (9 : ℕ) ≠ 20),
      RAMState.setReg_regs_ne _ (by decide : (9 : ℕ) ≠ 19),
      RAMState.setReg_regs_ne _ (by decide : (9 : ℕ) ≠ 18)]
    by_cases hkm : s2 + (s.regs 10 + 1) < e2
    · simp only [hkm, show ((1 : ℕ) ≠ 0) = True by decide, ↓reduceIte]
      refine ⟨_, _, rfl, by omega, ?_⟩; repeat' first | apply max_le | omega
    · simp only [hkm, show ((0 : ℕ) ≠ 0) = False by decide, ↓reduceIte]
      refine ⟨_, _, rfl, by omega, ?_⟩; repeat' first | apply max_le | omega

private theorem srpqScan_loop_spec {Sym : Type*} [Fintype Sym] [DecidableEq Sym]
    (D : AdjGraphDB Sym) (r₁ r₂ : RE Sym) (h₁ : IsSymAlt r₁) (h₂ : IsSymAlt r₂)
    (st : RAMState) (hinv : SRPQInv1 D r₁ r₂ st) (h6lt : st.regs 6 < st.regs 5) :
    let q := RE.concat r₁ r₂
    let inp := encodeDBQuery (D, q)
    let N := D.numVerts; let E := D.toGraphDB.edges.card
    let B := max N (max E (max (st.regs 4) 30))
    let u := st.mem 26 (st.regs 6); let s1 := st.mem 22 u
    let e1 := st.mem 22 (u + 1); let h := e1 - s1
    let stS0 := (((st.setReg 14 u).setReg 15 s1).setReg 16 e1).setReg 17 h
    let (stS, sS, mS) := RAMProg.execFor 18 (srpqScanStepProg.exec inp) (st.regs 4) 0 stS0
    (stS.regs 0 = N ∧ stS.regs 2 = E ∧ stS.regs 3 = 1 ∧ stS.regs 4 = st.regs 4 ∧
     stS.regs 5 = st.regs 5 ∧ stS.regs 6 = st.regs 6 ∧ stS.regs 7 = st.regs 7 ∧
     stS.regs 14 = u ∧ stS.regs 15 = s1 ∧ stS.regs 16 = e1 ∧ stS.regs 17 = h ∧
     (∀ b, b ≠ 29 → b ≠ 30 → ∀ a, stS.mem b a = st.mem b a) ∧
     (∀ a < st.regs 8, stS.mem 30 a = st.mem 30 a) ∧
     st.regs 8 ≤ stS.regs 8 ∧ stS.regs 8 ≤ N ∧ stS.regs 9 ≤ h ∧
     (stS.regs 9 < h →
       let v := st.mem 23 (s1 + stS.regs 9)
       stS.regs 10 < st.mem 24 (v + 1) - st.mem 24 v) ∧
     (stS.regs 9 = h → stS.regs 10 = 0) ∧
     (bankSlice stS 30 0 (stS.regs 8)).Nodup ∧
     (∀ w, w ∈ bankSlice stS 30 0 (stS.regs 8) ↔ w ∈ scannedList st u (stS.regs 9) (stS.regs 10)) ∧
     (∀ w, stS.mem 29 w ≤ st.regs 6 + 1 ∧
       (stS.mem 29 w = st.regs 6 + 1 ↔ w ∈ bankSlice stS 30 0 (stS.regs 8))) ∧
     (stS.regs 9 < h →
       (scannedList st u (stS.regs 9) (stS.regs 10)).length =
         (scannedList st u (st.regs 9) (st.regs 10)).length + st.regs 4) ∧
     (st.regs 9 < h → 0 < st.regs 4 →
       (scannedList st u (st.regs 9) (st.regs 10)).length + 1 ≤
         (scannedList st u (stS.regs 9) (stS.regs 10)).length) ∧
     (st.regs 9 = h → stS.regs 9 = h)) ∧
    sS ≤ st.regs 4 + st.regs 4 * 26 ∧ mS ≤ max B (st.regs 4) := by
  dsimp only
  set q := RE.concat r₁ r₂
  set inp := encodeDBQuery (D, q)
  set N := D.numVerts
  set E := D.toGraphDB.edges.card
  set B := max N (max E (max (st.regs 4) 30))
  rcases hinv with ⟨hr0, hr2, hr3, h4ge, h4le, h5le, h6le, h22N, h24N, hpw, hact, hv_spec, hu_spec,
    hcur, _⟩
  set u := st.mem 26 (st.regs 6)
  have hu_act : u ∈ bankSlice st 26 0 (st.regs 5) := active_mem_of_lt st h6lt
  obtain ⟨hu_lt, hu_pos⟩ := (hact u).mp hu_act
  obtain ⟨h22u_le, h22u1_le, hdeg_le, hnd_u, hv_iff⟩ := hu_spec u hu_lt
  set s1 := st.mem 22 u
  set e1 := st.mem 22 (u + 1)
  set h := e1 - s1
  obtain ⟨h78, h8N, h9h, hk_lt, h9eq, hpace0, hQnd0, hQiff0, h29_0⟩ := hcur h6lt
  have hscan_sub_eval : ∀ j k w, j ≤ h → w ∈ scannedList st u j k → (u, w) ∈ D.rpqEvalNat q := by
    intro j k w hj hw
    dsimp only [scannedList] at hw
    rw [List.mem_append] at hw
    rcases hw with hw1 | hw2
    · rcases List.mem_flatMap.mp hw1 with ⟨t, ht, hwt⟩
      rw [List.mem_range] at ht
      set v := st.mem 23 (s1 + t)
      have hv_in : v ∈ bankSlice st 23 s1 e1 := (mem_bankSlice_iff ..).mpr ⟨t, by omega, rfl⟩
      obtain ⟨huv, _⟩ := (hv_iff v).mp hv_in
      have hvw : D.hasSymEdge r₂.symSet v w := (hv_spec v huv.2.1).2.2.2 w |>.mp hwt
      exact (rpqEvalNat_concat_isSymAlt D h₁ h₂ u w).mpr ⟨v, huv, hvw⟩
    · split_ifs at hw2 with hjlt
      · set v := st.mem 23 (s1 + j)
        have hv_in : v ∈ bankSlice st 23 s1 e1 := (mem_bankSlice_iff ..).mpr ⟨j, hjlt, rfl⟩
        obtain ⟨huv, _⟩ := (hv_iff v).mp hv_in
        have hwt := List.mem_of_mem_take hw2
        have hvw : D.hasSymEdge r₂.symSet v w := (hv_spec v huv.2.1).2.2.2 w |>.mp hwt
        exact (rpqEvalNat_concat_isSymAlt D h₁ h₂ u w).mpr ⟨v, huv, hvw⟩
      · simp at hw2
  set stS0 := (((st.setReg 14 u).setReg 15 s1).setReg 16 e1).setReg 17 h
  let ScanInv : ℕ → RAMState → Prop := fun t s ↦
    s.regs 0 = N ∧ s.regs 2 = E ∧ s.regs 3 = 1 ∧ s.regs 4 = st.regs 4 ∧ s.regs 5 = st.regs 5 ∧
    s.regs 6 = st.regs 6 ∧ s.regs 7 = st.regs 7 ∧ s.regs 14 = u ∧ s.regs 15 = s1 ∧
    s.regs 16 = e1 ∧ s.regs 17 = h ∧
    (∀ b, b ≠ 29 → b ≠ 30 → ∀ a, s.mem b a = st.mem b a) ∧
    (∀ a < st.regs 8, s.mem 30 a = st.mem 30 a) ∧
    st.regs 8 ≤ s.regs 8 ∧ s.regs 8 ≤ N ∧ s.regs 9 ≤ h ∧
    (s.regs 9 < h →
      let v := st.mem 23 (s1 + s.regs 9)
      s.regs 10 < st.mem 24 (v + 1) - st.mem 24 v) ∧
    (s.regs 9 = h → s.regs 10 = 0) ∧
    (bankSlice s 30 0 (s.regs 8)).Nodup ∧
    (∀ w, w ∈ bankSlice s 30 0 (s.regs 8) ↔ w ∈ scannedList st u (s.regs 9) (s.regs 10)) ∧
    (∀ w, s.mem 29 w ≤ st.regs 6 + 1 ∧
      (s.mem 29 w = st.regs 6 + 1 ↔ w ∈ bankSlice s 30 0 (s.regs 8))) ∧
    (s.regs 9 < h →
      (scannedList st u (s.regs 9) (s.regs 10)).length =
        (scannedList st u (st.regs 9) (st.regs 10)).length + t) ∧
    (st.regs 9 < h → 0 < t →
      (scannedList st u (st.regs 9) (st.regs 10)).length + 1 ≤
        (scannedList st u (s.regs 9) (s.regs 10)).length) ∧
    (t = 0 → s.regs 9 = st.regs 9) ∧
    (st.regs 9 = h → s.regs 9 = h)
  have hScan := RAMProg.execFor_inv 18 (srpqScanStepProg.exec inp) (st.regs 4) ScanInv
    (fun _ ↦ 26) B
    (fun t ht s hs ↦ by
      rcases hs with ⟨h0, h2, h3, h4, h5, h6, h7, h14, h15, h16, h17, hmo, hm30, h8ge, h8N,
        h9le, hklt, h9eq', hQnd, hQiff, h29, hlen_lt, hlen_gt, ht0_r9, hstay_eq⟩
      set s' := s.setReg 18 t
      by_cases hj : s.regs 9 < h
      · set v := st.mem 23 (s1 + s.regs 9)
        have hv_in : v ∈ bankSlice st 23 s1 e1 := (mem_bankSlice_iff ..).mpr ⟨s.regs 9, hj, rfl⟩
        obtain ⟨huv, _⟩ := (hv_iff v).mp hv_in
        have hv_lt : v < N := huv.2.1
        obtain ⟨h24v_le, h24v1_le, hnd_v, hw_iff_v⟩ := hv_spec v hv_lt
        set s2 := st.mem 24 v
        set e2 := st.mem 24 (v + 1)
        have hk : s.regs 10 < e2 - s2 := hklt hj
        set w := st.mem 25 (s2 + s.regs 10)
        have hvw : D.hasSymEdge r₂.symSet v w :=
          (hw_iff_v w).mp ((mem_bankSlice_iff ..).mpr ⟨s.regs 10, hk, rfl⟩)
        have hw_ltN : w < N := hvw.2.1
        have hseen_le : s.mem 29 w ≤ st.regs 6 + 1 := (h29 w).1
        have hj' : s.regs 9 < st.mem 22 (u + 1) - st.mem 22 u := hj
        have hsc_step : scannedList st u
            (if s2 + (s.regs 10 + 1) < e2 then s.regs 9 else s.regs 9 + 1)
            (if s2 + (s.regs 10 + 1) < e2 then s.regs 10 + 1 else 0) =
            scannedList st u (s.regs 9) (s.regs 10) ++ [w] := by
          split_ifs with hkm
          · dsimp only [scannedList]
            simp only [hj', ↓reduceIte, List.append_assoc]
            congr 1
            exact bankSlice_take_succ st 25 s2 e2 (s.regs 10) hk
          · have hk1 : s.regs 10 + 1 = e2 - s2 := by omega
            dsimp only [scannedList]
            simp only [hj', ↓reduceIte, List.range_succ, List.flatMap_append,
              List.flatMap_singleton]
            have hnil : (if s.regs 9 + 1 < e1 - s1 then
                (bankSlice st 25 (st.mem 24 (st.mem 23 (s1 + (s.regs 9 + 1))))
                  (st.mem 24 (st.mem 23 (s1 + (s.regs 9 + 1)) + 1))).take 0 else []) = [] := by
              split_ifs <;> simp
            rw [hnil, List.append_nil, List.append_assoc]
            congr 1
            have hts := bankSlice_take_succ st 25 s2 e2 (s.regs 10) hk
            rw [hk1, bankSlice_take_all] at hts
            exact hts
        set stMid := (((((s'.setReg 19 v).setReg 20 s2).setReg 21 e2).setReg 22 w).setReg 23
          (s.mem 29 w))
        set stQ := if s.mem 29 w = st.regs 6 + 1 then stMid
          else ((stMid.setMem 29 w (st.regs 6 + 1)).setMem 30 (s.regs 8) w).setReg 8 (s.regs 8 + 1)
        set stK := stQ.setReg 10 (s.regs 10 + 1)
        set stFin := if s2 + (s.regs 10 + 1) < e2 then stK
          else (stK.setReg 10 0).setReg 9 (s.regs 9 + 1)
        have h8_lt_if : s.mem 29 w ≠ st.regs 6 + 1 → s.regs 8 < N := by
          intro hnot
          have hw_not_in : w ∉ bankSlice s 30 0 (s.regs 8) := fun hm ↦ hnot ((h29 w).2.mpr hm)
          have hsub : ∀ x ∈ bankSlice s 30 0 (s.regs 8), x ∈ List.range N := fun x hx ↦
            List.mem_range.mpr ((AdjGraphDB.mem_rpqEvalNat_iff D q u x).mp
              (hscan_sub_eval (s.regs 9) (s.regs 10) x h9le ((hQiff x).mp hx))).2.1
          have hnd_add : (w :: bankSlice s 30 0 (s.regs 8)).Nodup :=
            List.nodup_cons.mpr ⟨hw_not_in, hQnd⟩
          have hlen := nodup_length_le_of_subset hnd_add (fun x hx ↦ by
            rcases List.mem_cons.mp hx with rfl | hx'
            · exact List.mem_range.mpr hw_ltN
            · exact hsub x hx')
          simp only [List.length_cons, bankSlice_length, Nat.sub_zero, List.length_range] at hlen
          omega
        have hN_B : N ≤ B := le_max_left _ _
        have hE_B : E ≤ B := le_trans (le_max_left _ _) (le_max_right _ _)
        have h30_B : 30 ≤ B :=
          le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
        have hstep_exec := srpqScanStep_exec_lt inp s t (st.regs 6) s1 h v s2 e2 w B
          h15 h17 h6 hj (hmo 23 (by decide) (by decide) _) (hmo 24 (by decide) (by decide) _)
          (hmo 24 (by decide) (by decide) _) (hmo 25 (by decide) (by decide) _)
          h30_B (le_trans (Nat.le_of_lt (Nat.add_lt_of_lt_sub' hj))
            (le_trans h22u1_le (h22N.trans hE_B)))
          (le_trans (Nat.sub_le e1 s1) (le_trans h22u1_le (h22N.trans hE_B)))
          (hv_lt.trans_le hN_B)
          (le_trans (Nat.add_le_of_le_sub' h24v_le (Nat.succ_le_of_lt hk))
            (le_trans h24v1_le (h24N.trans hE_B)))
          (le_trans h24v1_le (h24N.trans hE_B)) (hw_ltN.le.trans hN_B)
          ((h6lt.trans_le h5le).trans_le hN_B)
          (fun hnot ↦ (h8_lt_if hnot).trans_le hN_B)
          (hseen_le.trans ((h6lt.trans_le h5le).trans_le hN_B))
        rcases hstep_exec with ⟨sStep, mStep, hstep_exec, hsStep, hmStep⟩
        rw [hstep_exec]; dsimp only
        have hstQ_r8 : stQ.regs 8 = if s.mem 29 w =
          st.regs 6 + 1 then s.regs 8 else s.regs 8 + 1 := by
          dsimp only [stQ]; split_ifs <;> simp [stMid, s']
        have hstFin_r8 : stFin.regs 8 = stQ.regs 8 := by
          dsimp only [stFin]; split_ifs <;> simp [stK]
        have hstFin_r9 : stFin.regs 9 =
            if s2 + (s.regs 10 + 1) < e2 then s.regs 9 else s.regs 9 + 1 := by
          dsimp only [stFin]; split_ifs <;> dsimp only [stK, stQ] <;> split_ifs <;> simp [stMid, s']
        have hstFin_r10 : stFin.regs 10 =
            if s2 + (s.regs 10 + 1) < e2 then s.regs 10 + 1 else 0 := by
          dsimp only [stFin]; split_ifs <;> simp [stK]
        have hstFin_mem : ∀ b a, stFin.mem b a = stQ.mem b a := fun b a ↦ by
          dsimp only [stFin]; split_ifs <;> rfl
        have hQ_slice : bankSlice stFin 30 0 (stFin.regs 8) =
            if s.mem 29 w = st.regs 6 + 1 then bankSlice s 30 0 (s.regs 8)
            else bankSlice s 30 0 (s.regs 8) ++ [w] := by
          rw [hstFin_r8, hstQ_r8]
          split_ifs with hseen
          · exact bankSlice_eq_of_agree fun p _ ↦ by
              rw [hstFin_mem]; simp [stQ, hseen, stMid, s']
          · rw [bankSlice_succ_right _ 30 0 (s.regs 8) (Nat.zero_le _)]
            congr 1
            · exact bankSlice_eq_of_agree fun p hp ↦ by
                rw [hstFin_mem]; simp [stQ, hseen, stMid, s', RAMState.setMem_eq,
                  show p ≠
                  s.regs 8 by omega]
            · rw [hstFin_mem]; simp [stQ, hseen, stMid, s', RAMState.setMem_eq]
        have hQnd' : (bankSlice stFin 30 0 (stFin.regs 8)).Nodup := by
          rw [hQ_slice]; split_ifs with hseen
          · exact hQnd
          · rw [List.nodup_append]
            refine ⟨hQnd, List.nodup_singleton w, fun x hx y hy ↦ ?_⟩
            simp only [List.mem_singleton] at hy; subst hy
            intro hxw; subst hxw; exact hseen ((h29 w).2.mpr hx)
        have hQiff' : ∀ x, x ∈ bankSlice stFin 30 0 (stFin.regs 8) ↔
            x ∈ scannedList st u (stFin.regs 9) (stFin.regs 10) := by
          intro x
          rw [hQ_slice, hstFin_r9, hstFin_r10, hsc_step, List.mem_append, List.mem_singleton]
          split_ifs with hseen
          · rw [hQiff x]
            constructor
            · exact Or.inl
            · rintro (hx | rfl)
              · exact hx
              · exact (hQiff w).mp ((h29 w).2.mp hseen)
          · simp only [List.mem_append, List.mem_singleton, hQiff x]
        have h8N' : stFin.regs 8 ≤ N := by
          have hsub : ∀ x ∈ bankSlice stFin 30 0 (stFin.regs 8), x ∈ List.range N := fun x hx ↦ by
            have hsc := (hQiff' x).mp hx
            have hev := hscan_sub_eval (stFin.regs 9) (stFin.regs 10) x
              (by rw [hstFin_r9]; split_ifs <;> omega) hsc
            exact List.mem_range.mpr ((AdjGraphDB.mem_rpqEvalNat_iff D q u x).mp hev).2.1
          have := nodup_length_le_of_subset hQnd' hsub
          rw [bankSlice_length, List.length_range] at this; omega
        have hpres_regs : stFin.regs 0 = N ∧ stFin.regs 2 = E ∧ stFin.regs 3 = 1 ∧
            stFin.regs 4 = st.regs 4 ∧ stFin.regs 5 = st.regs 5 ∧ stFin.regs 6 = st.regs 6 ∧
            stFin.regs 7 = st.regs 7 ∧ stFin.regs 14 = u ∧ stFin.regs 15 = s1 ∧
            stFin.regs 16 = e1 ∧ stFin.regs 17 = h := by
          dsimp only [stFin, stK, stQ]; split_ifs <;>
            simp [stMid, s', h0, h2, h3, h4, h5, h6, h7, h14, h15, h16, h17]
        refine ⟨⟨hpres_regs.1, hpres_regs.2.1, hpres_regs.2.2.1, hpres_regs.2.2.2.1,
          hpres_regs.2.2.2.2.1, hpres_regs.2.2.2.2.2.1, hpres_regs.2.2.2.2.2.2.1,
          hpres_regs.2.2.2.2.2.2.2.1, hpres_regs.2.2.2.2.2.2.2.2.1,
          hpres_regs.2.2.2.2.2.2.2.2.2.1, hpres_regs.2.2.2.2.2.2.2.2.2.2,
          fun b hb29 hb30 a ↦ by
            rw [hstFin_mem]; dsimp only [stQ]; split_ifs <;>
              simp [stMid, s', RAMState.setMem_eq, hb29, hb30, hmo b hb29 hb30 a],
          fun a ha ↦ by
            rw [hstFin_mem]; dsimp only [stQ]; split_ifs with hseen
            · simp [stMid, s', hm30 a ha]
            · simp [stMid, s', RAMState.setMem_eq, show a ≠ s.regs 8 by omega, hm30 a ha],
          by rw [hstFin_r8, hstQ_r8]; split_ifs <;> omega, h8N',
          by rw [hstFin_r9]; split_ifs <;> omega,
          fun h9lt' ↦ by
            dsimp only at h9lt' ⊢
            rw [hstFin_r9] at h9lt' ⊢; rw [hstFin_r10]
            split_ifs at h9lt' ⊢ with hkm
            · change s.regs 10 + 1 < e2 - s2; omega
            · have hv_in' : st.mem 23 (s1 + (s.regs 9 + 1)) ∈ bankSlice st 23 s1 e1 :=
                (mem_bankSlice_iff ..).mpr ⟨s.regs 9 + 1, h9lt', rfl⟩
              obtain ⟨huv', w', hw'⟩ := (hv_iff _).mp hv_in'
              rcases (mem_bankSlice_iff ..).mp ((hv_spec _ huv'.2.1).2.2.2 w' |>.mpr hw') with
                ⟨p, hp, _⟩
              omega,
          fun h9eq'' ↦ by
            rw [hstFin_r9] at h9eq''; rw [hstFin_r10]
            split_ifs at h9eq'' ⊢ with hkm
            · omega
            · rfl,
          hQnd', hQiff',
          fun x ↦ by
            rw [hstFin_mem, hQ_slice]
            dsimp only [stQ]; split_ifs with hseen
            · exact h29 x
            · by_cases hxw : x = w
              · subst hxw
                simp only [stMid, s', RAMState.setReg_mem, RAMState.setMem_eq,
                  show (29 : ℕ) ≠ 30 by decide, false_and, ↓reduceIte, true_and, le_rfl,
                  List.mem_append, List.mem_singleton, or_true]
              · simp only [stMid, s', RAMState.setReg_mem, RAMState.setMem_eq,
                  show (29 : ℕ) ≠ 30 by decide, false_and, ↓reduceIte, hxw, and_false,
                  List.mem_append, List.mem_singleton, or_false]
                exact h29 x,
          fun _ ↦ by
            rw [hstFin_r9, hstFin_r10, hsc_step, List.length_append, List.length_singleton,
              hlen_lt hj]; omega,
          fun _ _ ↦ by
            rw [hstFin_r9, hstFin_r10, hsc_step, List.length_append, List.length_singleton,
              hlen_lt hj]; omega,
          fun ht0 ↦ by omega,
          fun heq ↦ by have := hstay_eq heq; omega⟩, hsStep, hmStep⟩
      · -- `s.regs 9 = h`: `srpqScanStepProg` skips
        have hstep_exec : srpqScanStepProg.exec inp s' = (s', 2, max (s.regs 9) h) := by
          dsimp [-ne_eq, srpqScanStepProg, RAMProg.exec_ite, RAMProg.exec_forRange,
            RAMProg.exec_whileFuel]
          simp only [s', RAMState.setReg_regs_ne _ (by decide : (9 : ℕ) ≠ 18),
            RAMState.setReg_regs_ne _ (by decide : (17 : ℕ) ≠ 18), h17, hj,
            show ((0 : ℕ) ≠ 0) = False by decide, ↓reduceIte]
          exact Prod.ext rfl (Prod.ext rfl (by simp))
        rw [hstep_exec]; dsimp only
        have hs'Q : bankSlice s' 30 0 (s'.regs 8) = bankSlice s 30 0 (s.regs 8) := by
          simp [s', bankSlice_eq]
        refine ⟨⟨by simp [s', h0], by simp [s', h2], by simp [s', h3], by simp [s', h4],
          by simp [s', h5], by simp [s', h6], by simp [s', h7], by simp [s', h14],
          by simp [s', h15], by simp [s', h16], by simp [s', h17],
          fun b hb29 hb30 a ↦ hmo b hb29 hb30 a, fun a ha ↦ hm30 a ha, h8ge, h8N,
          by simp [s', h9le], fun h9lt' ↦ by simp [s'] at h9lt'; omega,
          fun _ ↦ by simp [s', h9eq' (by omega)],
          by rw [hs'Q]; exact hQnd,
          fun x ↦ by rw [hs'Q]; simp only [s', RAMState.setReg_regs_ne _ (by decide : (9 : ℕ) ≠ 18),
            RAMState.setReg_regs_ne _ (by decide : (10 : ℕ) ≠ 18)]; exact hQiff x,
          fun x ↦ by rw [hs'Q]; exact h29 x,
          fun h9lt' ↦ by simp [s'] at h9lt'; omega,
          fun hst9 _ ↦ by
            have ht_pos : 0 < t := by
              by_contra ht0
              have hr9 := ht0_r9 (by omega)
              omega
            simpa [s'] using hlen_gt hst9 ht_pos,
          fun ht0 ↦ by omega,
          fun _ ↦ by simp [s']; omega⟩, by omega, max_le (by omega) (by omega)⟩)
    stS0
    ⟨by simp [stS0, hr0, N], by simp [stS0, hr2, E], by simp [stS0, hr3], by simp [stS0],
      by simp [stS0], by simp [stS0], by simp [stS0], by simp [stS0], by simp [stS0],
      by simp [stS0], by simp [stS0], fun _ _ _ _ ↦ rfl, fun _ _ ↦ rfl,
      by simp [stS0], by simpa [stS0] using h8N, by simpa [stS0] using h9h,
      fun h9 ↦ by simpa [stS0] using hk_lt (by simpa [stS0] using h9),
      fun h9 ↦ by simpa [stS0] using (h9eq (by simpa [stS0] using h9)).1,
      by rw [show bankSlice stS0 30 0 (stS0.regs 8) = bankSlice st 30 0 (st.regs 8) by
        simp [stS0, bankSlice_eq]]; exact hQnd0,
      fun x ↦ by
        rw [show bankSlice stS0 30 0 (stS0.regs 8) = bankSlice st 30 0 (st.regs 8) by
          simp [stS0, bankSlice_eq]]
        simpa [stS0] using hQiff0 x,
      fun x ↦ by
        rw [show bankSlice stS0 30 0 (stS0.regs 8) = bankSlice st 30 0 (st.regs 8) by
          simp [stS0, bankSlice_eq]]
        exact h29_0 x,
      fun _ ↦ by simp [stS0], fun _ ht0 ↦ by omega, fun _ ↦ by simp [stS0],
      fun heq ↦ by simp [stS0, heq]⟩
  rcases hpScan : RAMProg.execFor 18 (srpqScanStepProg.exec inp) (st.regs 4) 0 stS0
    with ⟨stS, sS, mS⟩
  rw [hpScan] at hScan; dsimp only at hScan ⊢
  rcases hScan with ⟨⟨hS0, hS2, hS3, hS4, hS5, hS6, hS7, hS14, hS15, hS16, hS17, hSmo, hSm30,
    hS8ge, hS8N, hS9le, hSklt, hS9eq, hSQnd, hSQiff, hS29, hSlen_lt, hSlen_gt, _, hS_stay⟩,
    hsS, hmS⟩
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at hsS
  exact ⟨⟨hS0, hS2, hS3, hS4, hS5, hS6, hS7, hS14, hS15, hS16, hS17, hSmo, hSm30,
    hS8ge, hS8N, hS9le, hSklt, hS9eq, hSQnd, hSQiff, hS29, hSlen_lt, hSlen_gt, hS_stay⟩,
    hsS, hmS.trans (le_of_eq (max_comm _ _))⟩

private theorem srpqNext1_exec_run (inp : RAMInput) (st stS : RAMState)
    (sS mS B : ℕ)
    (hr3 : st.regs 3 = 1) (h6lt : st.regs 6 < st.regs 5)
    (hS6 : stS.regs 6 = st.regs 6) (hS7 : stS.regs 7 = st.regs 7)
    (hS14 : stS.regs 14 = st.mem 26 (st.regs 6))
    (hS17 : stS.regs 17 = st.mem 22 (st.mem 26 (st.regs 6) + 1) -
      st.mem 22 (st.mem 26 (st.regs 6)))
    (hpScan : RAMProg.execFor 18 (srpqScanStepProg.exec inp) (st.regs 4) 0
      ((((st.setReg 14 (st.mem 26 (st.regs 6))).setReg 15
        (st.mem 22 (st.mem 26 (st.regs 6)))).setReg 16
        (st.mem 22 (st.mem 26 (st.regs 6) + 1))).setReg 17
        (st.mem 22 (st.mem 26 (st.regs 6) + 1) - st.mem 22 (st.mem 26 (st.regs 6)))) =
      (stS, sS, mS))
    (hsS : sS ≤ st.regs 4 + st.regs 4 * 26) (hmS : mS ≤ B)
    (hB30 : 30 ≤ B) (h4B : st.regs 4 ≤ B) (h5B : st.regs 5 ≤ B)
    (huB : st.mem 26 (st.regs 6) + 1 ≤ B)
    (hs1B : st.mem 22 (st.mem 26 (st.regs 6)) ≤ B)
    (he1B : st.mem 22 (st.mem 26 (st.regs 6) + 1) ≤ B)
    (h7lt8 : st.regs 7 < stS.regs 8) (h8B : stS.regs 8 ≤ B)
    (h9B : stS.regs 9 ≤ B) (hwB : stS.mem 30 (st.regs 7) ≤ B) :
    let u := st.mem 26 (st.regs 6); let h := st.mem 22 (u + 1) - st.mem 22 u
    let w := stS.mem 30 (st.regs 7)
    let stE := ((((stS.setReg 24 w).setReg 7 (st.regs 7 + 1)).setReg 11 1).setReg 12 u).setReg 13 w
    let st' := if stS.regs 9 < h ∨ st.regs 7 + 1 < stS.regs 8 then stE
      else ((((stE.setReg 7 0).setReg 8 0).setReg 9 0).setReg 10 0).setReg 6 (st.regs 6 + 1)
    ∃ sF mF, srpqNextProg.exec inp st = (st', sF, mF) ∧
      sF ≤ 27 * st.regs 4 + 35 ∧ mF ≤ B := by
  dsimp [-ne_eq, srpqNextProg, srpqNext1Prog, RAMProg.exec_ite, RAMProg.exec_forRange,
    RAMProg.exec_whileFuel]
  simp only [hr3, h6lt, show ((1 : ℕ) ≠ 0) = True by decide, ↓reduceIte]
  simp only [RAMState.setReg_regs_self,
    RAMState.setReg_regs_ne _ (by decide : (14 : ℕ) ≠ 15),
    RAMState.setReg_regs_ne _ (by decide : (15 : ℕ) ≠ 16),
    RAMState.setReg_regs_ne _ (by decide : (4 : ℕ) ≠ 14),
    RAMState.setReg_regs_ne _ (by decide : (4 : ℕ) ≠ 15),
    RAMState.setReg_regs_ne _ (by decide : (4 : ℕ) ≠ 16),
    RAMState.setReg_regs_ne _ (by decide : (4 : ℕ) ≠ 17)]
  rw [hpScan]; dsimp only
  simp only [hS7, hS14, hS17, RAMState.setReg_regs_self,
    RAMState.setReg_regs_ne _ (by decide : (7 : ℕ) ≠ 24),
    RAMState.setReg_regs_ne _ (by decide : (7 : ℕ) ≠ 11),
    RAMState.setReg_regs_ne _ (by decide : (7 : ℕ) ≠ 12),
    RAMState.setReg_regs_ne _ (by decide : (7 : ℕ) ≠ 13),
    RAMState.setReg_regs_ne _ (by decide : (8 : ℕ) ≠ 24),
    RAMState.setReg_regs_ne _ (by decide : (8 : ℕ) ≠ 7),
    RAMState.setReg_regs_ne _ (by decide : (8 : ℕ) ≠ 11),
    RAMState.setReg_regs_ne _ (by decide : (8 : ℕ) ≠ 12),
    RAMState.setReg_regs_ne _ (by decide : (8 : ℕ) ≠ 13),
    RAMState.setReg_regs_ne _ (by decide : (9 : ℕ) ≠ 24),
    RAMState.setReg_regs_ne _ (by decide : (9 : ℕ) ≠ 7),
    RAMState.setReg_regs_ne _ (by decide : (9 : ℕ) ≠ 11),
    RAMState.setReg_regs_ne _ (by decide : (9 : ℕ) ≠ 12),
    RAMState.setReg_regs_ne _ (by decide : (9 : ℕ) ≠ 13),
    RAMState.setReg_regs_ne _ (by decide : (17 : ℕ) ≠ 24),
    RAMState.setReg_regs_ne _ (by decide : (17 : ℕ) ≠ 7),
    RAMState.setReg_regs_ne _ (by decide : (17 : ℕ) ≠ 11),
    RAMState.setReg_regs_ne _ (by decide : (17 : ℕ) ≠ 12),
    RAMState.setReg_regs_ne _ (by decide : (17 : ℕ) ≠ 13),
    RAMState.setReg_regs_ne _ (by decide : (6 : ℕ) ≠ 24),
    RAMState.setReg_regs_ne _ (by decide : (6 : ℕ) ≠ 7),
    RAMState.setReg_regs_ne _ (by decide : (6 : ℕ) ≠ 11),
    RAMState.setReg_regs_ne _ (by decide : (6 : ℕ) ≠ 12),
    RAMState.setReg_regs_ne _ (by decide : (6 : ℕ) ≠ 13),
    RAMState.setReg_regs_ne _ (by decide : (6 : ℕ) ≠ 8),
    RAMState.setReg_regs_ne _ (by decide : (6 : ℕ) ≠ 9),
    RAMState.setReg_regs_ne _ (by decide : (6 : ℕ) ≠ 10),
    RAMState.setReg_regs_ne _ (by decide : (14 : ℕ) ≠ 24),
    RAMState.setReg_regs_ne _ (by decide : (14 : ℕ) ≠ 7),
    RAMState.setReg_regs_ne _ (by decide : (14 : ℕ) ≠ 11),
    RAMState.setReg_regs_ne _ (by decide : (24 : ℕ) ≠ 7),
    RAMState.setReg_regs_ne _ (by decide : (24 : ℕ) ≠ 11),
    RAMState.setReg_regs_ne _ (by decide : (24 : ℕ) ≠ 12), hS6]
  by_cases h9lt : stS.regs 9 <
      st.mem 22 (st.mem 26 (st.regs 6) + 1) - st.mem 22 (st.mem 26 (st.regs 6))
  · simp only [h9lt, show ((1 : ℕ) ≠ 0) = True by decide, ↓reduceIte]
    refine ⟨_, _, rfl, by omega, ?_⟩; repeat' first | apply max_le | exact hmS | omega
  · by_cases h78lt : st.regs 7 + 1 < stS.regs 8
    · simp only [h9lt, h78lt, show ((1 : ℕ) ≠ 0) = True by decide,
        show ((0 : ℕ) ≠ 0) = False by decide, ↓reduceIte]
      refine ⟨_, _, rfl, by omega, ?_⟩; repeat' first | apply max_le | exact hmS | omega
    · simp only [h9lt, h78lt, show ((0 : ℕ) ≠ 0) = False by decide, ↓reduceIte]
      refine ⟨_, _, rfl, by omega, ?_⟩; repeat' first | apply max_le | exact hmS | omega

-- Verifies the `forRange Δ_eff` scan loop and 3-case pacing invariant of `srpqNext1Prog`.
theorem srpqNext1_step {Sym : Type*} [Fintype Sym] [DecidableEq Sym]
    (D : AdjGraphDB Sym) (r₁ r₂ : RE Sym) (h₁ : IsSymAlt r₁) (h₂ : IsSymAlt r₂)
    (st : RAMState) (hinv : SRPQInv1 D r₁ r₂ st) :
    let q := RE.concat r₁ r₂; let inp := encodeDBQuery (D, q)
    let N := D.numVerts; let E := D.toGraphDB.edges.card
    let (st', s, m) := srpqNextProg.exec inp st
    s ≤ 27 * st.regs 4 + 35 ∧ m ≤ max N (max E (max (st.regs 4) 30)) ∧
    (st.regs 6 = st.regs 5 → st'.regs 11 = 0 ∧
      ∀ p ∈ D.rpqEvalNat q, srpqEmitted1 D r₁ r₂ st p) ∧
    (st.regs 6 < st.regs 5 →
      ∃ u w, st'.regs 11 = 1 ∧ st'.regs 12 = u ∧ st'.regs 13 = w ∧
        u = st.mem 26 (st.regs 6) ∧
        (u, w) ∈ D.rpqEvalNat q ∧ ¬ srpqEmitted1 D r₁ r₂ st (u, w) ∧
        SRPQInv1 D r₁ r₂ st' ∧ st'.regs 4 = st.regs 4 ∧
        (∀ p, srpqEmitted1 D r₁ r₂ st' p ↔ p = (u, w) ∨ srpqEmitted1 D r₁ r₂ st p) ∧
        (∀ p, p ∈ D.rpqEvalNat q → ¬ srpqEmitted1 D r₁ r₂ st' p → u ≤ p.1)) := by
  dsimp only
  set q := RE.concat r₁ r₂; set inp := encodeDBQuery (D, q)
  set N := D.numVerts; set E := D.toGraphDB.edges.card
  set B := max N (max E (max (st.regs 4) 30))
  have hinv_orig := hinv
  rcases hinv with ⟨hr0, hr2, hr3, h4ge, h4le, h5le, h6le, h22N, h24N, hpw, hact, hv_spec, hu_spec,
    hcur, hfin⟩
  by_cases hdone : st.regs 6 = st.regs 5
  · have hlt_f : ¬ st.regs 6 < st.regs 5 := by omega
    have hexec : srpqNextProg.exec inp st =
        (st.setReg 11 0, 4, max 1 (max (st.regs 5) (st.regs 6))) := by
      dsimp [-ne_eq, srpqNextProg, srpqNext1Prog, RAMProg.exec_ite, RAMProg.exec_forRange,
        RAMProg.exec_whileFuel]
      simp only [hr3, hlt_f, show ((1 : ℕ) ≠ 0) = True by decide,
        show ((0 : ℕ) ≠ 0) = False by decide, ↓reduceIte]
      refine Prod.ext rfl (Prod.ext rfl (by simp [max_comm]))
    rw [hexec]; dsimp only
    refine ⟨by omega, max_le (by omega) (max_le (by omega) (by omega)),
      fun _ ↦ ⟨by simp, fun p hp ↦ ?_⟩, fun h ↦ by omega⟩
    rw [rpqEvalNat_concat_isSymAlt D h₁ h₂] at hp
    rcases hp with ⟨v, hv1, hv2⟩
    have hu_lt : p.1 < N := hv1.1
    have hv_mem := (hu_spec p.1 hu_lt).2.2.2.2 v |>.mpr ⟨hv1, p.2, hv2⟩
    rcases (mem_bankSlice_iff ..).mp hv_mem with ⟨k, hk, _⟩
    have hu_act : p.1 ∈ bankSlice st 26 0 (st.regs 5) := (hact p.1).mpr ⟨hu_lt, by omega⟩
    rcases (mem_bankSlice_iff ..).mp hu_act with ⟨t, ht, htu⟩
    simp only [Nat.zero_add] at htu
    exact Or.inl ⟨t, by omega, htu.symm, (rpqEvalNat_concat_isSymAlt D h₁ h₂ ..).mpr ⟨v, hv1, hv2⟩⟩
  · have h6lt : st.regs 6 < st.regs 5 := by omega
    set u := st.mem 26 (st.regs 6)
    have hu_act : u ∈ bankSlice st 26 0 (st.regs 5) := active_mem_of_lt st h6lt
    obtain ⟨hu_lt, hu_pos⟩ := (hact u).mp hu_act
    obtain ⟨h22u_le, h22u1_le, hdeg_le, hnd_u, hv_iff⟩ := hu_spec u hu_lt
    set s1 := st.mem 22 u; set e1 := st.mem 22 (u + 1); set h := e1 - s1
    have hh_pos : 1 ≤ h := by omega
    have hh_le4 : h ≤ st.regs 4 := hdeg_le
    obtain ⟨h78, h8N, h9h, hk_lt, h9eq, hpace0, hQnd0, hQiff0, h29_0⟩ := hcur h6lt
    have hscan_sub_eval : ∀ j k w, j ≤ h → w ∈ scannedList st u j k → (u, w) ∈ D.rpqEvalNat q := by
      intro j k w hj hw
      dsimp only [scannedList] at hw
      rw [List.mem_append] at hw
      rcases hw with hw1 | hw2
      · rcases List.mem_flatMap.mp hw1 with ⟨t, ht, hwt⟩
        rw [List.mem_range] at ht
        set v := st.mem 23 (s1 + t)
        have hv_in : v ∈ bankSlice st 23 s1 e1 := (mem_bankSlice_iff ..).mpr ⟨t, by omega, rfl⟩
        obtain ⟨huv, _⟩ := (hv_iff v).mp hv_in
        have hv_lt : v < N := huv.2.1
        have hvw : D.hasSymEdge r₂.symSet v w := (hv_spec v hv_lt).2.2.2 w |>.mp hwt
        exact (rpqEvalNat_concat_isSymAlt D h₁ h₂ u w).mpr ⟨v, huv, hvw⟩
      · split_ifs at hw2 with hjlt
        · set v := st.mem 23 (s1 + j)
          have hv_in : v ∈ bankSlice st 23 s1 e1 := (mem_bankSlice_iff ..).mpr ⟨j, hjlt, rfl⟩
          obtain ⟨huv, _⟩ := (hv_iff v).mp hv_in
          have hv_lt : v < N := huv.2.1
          have hwt := List.mem_of_mem_take hw2
          have hvw : D.hasSymEdge r₂.symSet v w := (hv_spec v hv_lt).2.2.2 w |>.mp hwt
          exact (rpqEvalNat_concat_isSymAlt D h₁ h₂ u w).mpr ⟨v, huv, hvw⟩
        · simp at hw2
    have hscan_full : ∀ w, (u, w) ∈ D.rpqEvalNat q → w ∈ scannedList st u h 0 := by
      intro w hw
      rw [rpqEvalNat_concat_isSymAlt D h₁ h₂] at hw
      rcases hw with ⟨v, huv, hvw⟩
      have hv_lt : v < N := huv.2.1
      have hv_in : v ∈ bankSlice st 23 s1 e1 := (hv_iff v).mpr ⟨huv, w, hvw⟩
      rcases (mem_bankSlice_iff ..).mp hv_in with ⟨t, ht, htv⟩
      have hw_in : w ∈ bankSlice st 25 (st.mem 24 v) (st.mem 24 (v + 1)) :=
        (hv_spec v hv_lt).2.2.2 w |>.mpr hvw
      dsimp only [scannedList]
      exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨t, List.mem_range.mpr ht, by rwa [htv]⟩)
    set stS0 := (((st.setReg 14 u).setReg 15 s1).setReg 16 e1).setReg 17 h
    have hScan := srpqScan_loop_spec D r₁ r₂ h₁ h₂ st hinv_orig h6lt
    clear hinv_orig
    rcases hpScan : RAMProg.execFor 18 (srpqScanStepProg.exec inp) (st.regs 4) 0 stS0
      with ⟨stS, sS, mS⟩
    dsimp only at hScan; rw [hpScan] at hScan; dsimp only at hScan
    rcases hScan with ⟨⟨hS0, hS2, hS3, hS4, hS5, hS6, hS7, hS14, hS15, hS16, hS17, hSmo, hSm30,
      hS8ge, hS8N, hS9le, hSklt, hS9eq, hSQnd, hSQiff, hS29, hSlen_lt, hSlen_gt, hS_stay⟩,
      hsS, hmS⟩
    rw [show st.mem 26 (st.regs 6) = u from rfl] at hS9le hSklt hS9eq hSQiff
    rw [show st.mem 26 (st.regs 6) = u from rfl] at hSlen_lt hSlen_gt hS_stay
    rw [show st.mem 22 (u + 1) - st.mem 22 u = h from rfl] at hS9le hSklt hS9eq hS_stay
    have hmS_B : mS ≤ B := hmS.trans (max_le le_rfl (le_trans (le_max_left _ _)
      (le_trans (le_max_right _ _) (le_max_right _ _))))
    have hcount : (scannedList st u (stS.regs 9) (stS.regs 10)).length ≤
        st.regs 4 * stS.regs 8 := by
      have h1 := scannedList_length_le st u (stS.regs 9) (stS.regs 10) h22u_le hS9le
        (fun t ht ↦ by
          have hv_in : st.mem 23 (s1 + t) ∈ bankSlice st 23 s1 e1 :=
            (mem_bankSlice_iff ..).mpr ⟨t, ht, rfl⟩
          exact (hv_spec _ ((hv_iff _).mp hv_in).1.2.1).2.2.1)
        (bankSlice stS 30 0 (stS.regs 8)) (fun w hw ↦ (hSQiff w).mpr hw)
      rw [bankSlice_length, Nat.sub_zero] at h1
      exact h1.trans (Nat.mul_le_mul_right _ hh_le4)
    have h7_lt_S8 : st.regs 7 < stS.regs 8 := by
      by_cases h9_0 : st.regs 9 < h
      · by_cases h9_S : stS.regs 9 < h
        · have hmul : (st.regs 7 + 1) * st.regs 4 ≤ stS.regs 8 * st.regs 4 := by
            calc (st.regs 7 + 1) * st.regs 4 = st.regs 7 * st.regs 4 + st.regs 4 := by ring
              _ ≤ (scannedList st u (st.regs 9) (st.regs 10)).length + st.regs 4 :=
                Nat.add_le_add_right (hpace0 h9_0) _
              _ = (scannedList st u (stS.regs 9) (stS.regs 10)).length := (hSlen_lt h9_S).symm
              _ ≤ st.regs 4 * stS.regs 8 := hcount
              _ = stS.regs 8 * st.regs 4 := Nat.mul_comm _ _
          exact Nat.lt_of_succ_le (Nat.le_of_mul_le_mul_right hmul h4ge)
        · have hlt_mul : st.regs 7 * st.regs 4 < stS.regs 8 * st.regs 4 := by
            calc st.regs 7 * st.regs 4
                < (scannedList st u (st.regs 9) (st.regs 10)).length + 1 :=
                  Nat.lt_succ_of_le (hpace0 h9_0)
              _ ≤ (scannedList st u (stS.regs 9) (stS.regs 10)).length := hSlen_gt h9_0 h4ge
              _ ≤ st.regs 4 * stS.regs 8 := hcount
              _ = stS.regs 8 * st.regs 4 := Nat.mul_comm _ _
          exact Nat.lt_of_mul_lt_mul_right hlt_mul
      · exact Nat.lt_of_lt_of_le (h9eq (Nat.le_antisymm h9h (Nat.not_lt.mp h9_0))).2 hS8ge
    have hpace_next : stS.regs 9 < h →
        (st.regs 7 + 1) * st.regs 4 ≤ (scannedList st u (stS.regs 9) (stS.regs 10)).length := by
      intro h9_S
      have h9_0 : st.regs 9 < h := Nat.lt_of_le_of_ne h9h fun heq ↦
        Nat.ne_of_lt h9_S (hS_stay heq)
      calc (st.regs 7 + 1) * st.regs 4 = st.regs 7 * st.regs 4 + st.regs 4 := by ring
        _ ≤ (scannedList st u (st.regs 9) (st.regs 10)).length + st.regs 4 :=
          Nat.add_le_add_right (hpace0 h9_0) _
        _ = (scannedList st u (stS.regs 9) (stS.regs 10)).length := (hSlen_lt h9_S).symm
    -- Emit `w := stS.mem 30 (st.regs 7)` and conditionally reset/advance `idxU`
    set w := stS.mem 30 (st.regs 7)
    have hw_inQ : w ∈ bankSlice stS 30 0 (stS.regs 8) :=
      (mem_bankSlice_iff ..).mpr ⟨st.regs 7, by omega, by simp [w]⟩
    have huw_in : (u, w) ∈ D.rpqEvalNat q :=
      hscan_sub_eval (stS.regs 9) (stS.regs 10) w hS9le ((hSQiff w).mp hw_inQ)
    have hw_ltN : w < N := ((AdjGraphDB.mem_rpqEvalNat_iff D q u w).mp huw_in).2.1
    have hnot_em : ¬ srpqEmitted1 D r₁ r₂ st (u, w) := by
      rintro (⟨t, ht, htu, _⟩ | ⟨_, _, hwm⟩)
      · have hlt := active_lt_of_lt hpw (by omega : t < st.regs 5) h6lt ht
        dsimp only [u] at htu; omega
      · rcases (mem_bankSlice_iff ..).mp hwm with ⟨k, hk, hkw⟩
        simp only [Nat.zero_add] at hkw
        have hkwS : stS.mem 30 k = w := by rw [hSm30 k (by omega), hkw]
        have h1 : k < (bankSlice stS 30 0 (stS.regs 8)).length := by rw [bankSlice_length]; omega
        have h2 : st.regs 7 < (bankSlice stS 30 0 (stS.regs 8)).length := by
          rw [bankSlice_length]; omega
        have heq_g : (bankSlice stS 30 0 (stS.regs 8))[k]'h1 =
            (bankSlice stS 30 0 (stS.regs 8))[st.regs 7]'h2 := by
          simpa [bankSlice_eq, w] using hkwS
        have hidx := (List.Nodup.getElem_inj_iff hSQnd).mp heq_g
        omega
    set stE := ((((stS.setReg 24 w).setReg 7 (st.regs 7 + 1)).setReg 11 1).setReg 12 u).setReg 13 w
    set st' := if stS.regs 9 < h ∨ st.regs 7 + 1 < stS.regs 8 then stE
      else ((((stE.setReg 7 0).setReg 8 0).setReg 9 0).setReg 10 0).setReg 6 (st.regs 6 + 1)
    have hst'_mem : ∀ b a, st'.mem b a = stS.mem b a := fun b a ↦ by
      dsimp only [st']; split_ifs <;> rfl
    have hrun_full := srpqNext1_exec_run inp st stS sS mS B hr3 h6lt hS6 hS7 hS14 hS17 hpScan hsS
      hmS_B (by omega) (by omega) (by omega) (by change u + 1 ≤ B; omega)
      (by change s1 ≤ B; omega) (by change e1 ≤ B; omega) h7_lt_S8 (by omega) (by omega)
      (by change w ≤ B; omega)
    rcases hrun_full with ⟨sF, mF, hrun_full, hsF_le, hmF_le⟩
    rw [hrun_full]; dsimp only
    have hr_pres : st'.regs 0 = N ∧ st'.regs 2 = E ∧ st'.regs 3 = 1 ∧
        st'.regs 4 = st.regs 4 ∧ st'.regs 5 = st.regs 5 ∧
        st'.regs 11 = 1 ∧ st'.regs 12 = u ∧ st'.regs 13 = w := by
      dsimp only [st']; split_ifs <;> simp [stE, hS0, hS2, hS3, hS4, hS5, N, E]
    have hmo' : ∀ b, b ≠ 29 → b ≠ 30 → ∀ a, st'.mem b a = st.mem b a :=
      fun b hb29 hb30 a ↦ by rw [hst'_mem, hSmo b hb29 hb30 a]
    have hinv' : SRPQInv1 D r₁ r₂ st' := by
      have hact_eq : bankSlice st' 26 0 (st'.regs 5) = bankSlice st 26 0 (st.regs 5) := by
        rw [hr_pres.2.2.2.2.1]; exact bankSlice_eq_of_agree fun _ _ ↦ hmo' 26 (by decide)
          (by decide) _
      refine ⟨hr_pres.1, hr_pres.2.1, hr_pres.2.2.1, by omega, by omega, by omega,
        by dsimp only [st']; split_ifs <;> simp [stE, hS6] <;> omega,
        by rw [hmo' 22 (by decide) (by decide)]; exact h22N,
        by rw [hmo' 24 (by decide) (by decide)]; exact h24N,
        by rw [hact_eq]; exact hpw,
        fun u' ↦ by
          rw [hact_eq, hmo' 22 (by decide) (by decide), hmo' 22 (by decide) (by decide)]
          exact hact u',
        fun v hv ↦ by
          have hsl : bankSlice st' 25 (st'.mem 24 v) (st'.mem 24 (v + 1)) =
              bankSlice st 25 (st.mem 24 v) (st.mem 24 (v + 1)) := by
            rw [hmo' 24 (by decide) (by decide), hmo' 24 (by decide) (by decide)]
            exact bankSlice_eq_of_agree fun _ _ ↦ hmo' 25 (by decide) (by decide) _
          rw [hsl]; simpa [hmo' 24 (by decide) (by decide)] using hv_spec v hv,
        fun u' hu' ↦ by
          have hsl : bankSlice st' 23 (st'.mem 22 u') (st'.mem 22 (u' + 1)) =
              bankSlice st 23 (st.mem 22 u') (st.mem 22 (u' + 1)) := by
            rw [hmo' 22 (by decide) (by decide), hmo' 22 (by decide) (by decide)]
            exact bankSlice_eq_of_agree fun _ _ ↦ hmo' 23 (by decide) (by decide) _
          rw [hsl]; simpa [hmo' 22 (by decide) (by decide), hr_pres.2.2.2.1] using hu_spec u' hu',
        ?_, ?_⟩
      · intro h6'
        dsimp only [st'] at h6' ⊢
        split_ifs at h6' ⊢ with hstay
        · have hr6' : stE.regs 6 = st.regs 6 := by simp [stE, hS6]
          have hr7' : stE.regs 7 = st.regs 7 + 1 := by simp [stE]
          have hr8' : stE.regs 8 = stS.regs 8 := by simp [stE]
          have hr9' : stE.regs 9 = stS.regs 9 := by simp [stE]
          have hr10' : stE.regs 10 = stS.regs 10 := by simp [stE]
          have hr4' : stE.regs 4 = st.regs 4 := by simp [stE, hS4]
          have hmemE : ∀ b a, stE.mem b a = stS.mem b a := fun _ _ ↦ rfl
          have hscE : scannedList stE u (stS.regs 9) (stS.regs 10) =
              scannedList st u (stS.regs 9) (stS.regs 10) := by
            dsimp only [scannedList]
            simp only [hmemE, hSmo 22 (by decide) (by decide), hSmo 23 (by decide) (by decide),
              hSmo 24 (by decide) (by decide)]
            congr 1
            · refine List.flatMap_congr fun t _ ↦
                bankSlice_eq_of_agree fun _ _ ↦ hSmo 25 (by decide) (by decide) _
            · split_ifs
              · exact congrArg (List.take _)
                  (bankSlice_eq_of_agree fun _ _ ↦ hSmo 25 (by decide) (by decide) _)
              · rfl
          have huE' : stE.mem 26 (st.regs 6) = u := by
            rw [hmemE, hSmo 26 (by decide) (by decide)]
          have hhE : stE.mem 22 (u + 1) - stE.mem 22 u = h := by
            simp [hmemE, hSmo 22 (by decide) (by decide), h, s1, e1]
          have hQeq : bankSlice stE 30 0 (stS.regs 8) = bankSlice stS 30 0 (stS.regs 8) :=
            bankSlice_eq_of_agree fun _ _ ↦ rfl
          rw [hr6', hr7', hr8', hr9', hr10', hr4', huE', hhE, hscE, hQeq]
          refine ⟨by omega, hS8N, hS9le,
            fun h9lt ↦ by
              simp only [hmemE, hSmo 22 (by decide) (by decide), hSmo 23 (by decide) (by decide),
                hSmo 24 (by decide) (by decide)]
              exact hSklt h9lt,
            fun h9eq'' ↦ ⟨hS9eq h9eq'', by omega⟩,
            fun h9lt ↦ hpace_next h9lt, hSQnd, hSQiff, fun x ↦ by simpa [hmemE] using hS29 x⟩
        · -- Advanced to `st.regs 6 + 1`, all cursors reset to `0`
          set stR := ((((stE.setReg 7 0).setReg 8 0).setReg 9 0).setReg 10 0).setReg 6 (st.regs 6 +
            1)
          have hr6' : stR.regs 6 = st.regs 6 + 1 := by simp [stR]
          have hr7' : stR.regs 7 = 0 := by simp [stR]
          have hr8' : stR.regs 8 = 0 := by simp [stR]
          have hr9' : stR.regs 9 = 0 := by simp [stR]
          have hr10' : stR.regs 10 = 0 := by simp [stR]
          have hmemR : ∀ b a, stR.mem b a = stS.mem b a := fun _ _ ↦ rfl
          have h6'lt : st.regs 6 + 1 < st.regs 5 := by simpa [stR, stE, hS5] using h6'
          set uNext := st.mem 26 (st.regs 6 + 1)
          have huNext_eq : stR.mem 26 (st.regs 6 + 1) = uNext := by
            rw [hmemR, hSmo 26 (by decide) (by decide)]
          obtain ⟨huN_lt, huN_pos⟩ := (hact uNext).mp (active_mem_of_lt st h6'lt)
          rw [hr6', hr7', hr8', hr9', hr10', huNext_eq]
          refine ⟨le_rfl, Nat.zero_le _, Nat.zero_le _,
            fun _ ↦ by
              simp only [hmemR, hSmo 22 (by decide) (by decide), hSmo 23 (by decide) (by decide),
                hSmo 24 (by decide) (by decide), Nat.add_zero]
              have hv_in : st.mem 23 (st.mem 22 uNext) ∈
                  bankSlice st 23 (st.mem 22 uNext) (st.mem 22 (uNext + 1)) :=
                (mem_bankSlice_iff ..).mpr ⟨0, by omega, by simp⟩
              obtain ⟨huv', w', hw'⟩ := (hu_spec uNext huN_lt).2.2.2.2 _ |>.mp hv_in
              rcases (mem_bankSlice_iff ..).mp ((hv_spec _ huv'.2.1).2.2.2 w' |>.mpr hw') with
                ⟨p, hp, _⟩
              exact Nat.zero_lt_of_lt hp,
            fun h0 ↦ by simp only [hmemR, hSmo 22 (by decide) (by decide)] at h0; omega,
            fun _ ↦ by simp,
            by simp [bankSlice_eq],
            fun x ↦ by
              simp only [bankSlice_eq, Nat.sub_zero, List.range_zero, List.map_nil,
                List.not_mem_nil, false_iff, scannedList, List.flatMap_nil, List.nil_append]
              split_ifs <;> simp,
            fun x ↦ ⟨(hS29 x).1.trans (by omega), by
              simp only [bankSlice_eq, Nat.sub_zero, List.range_zero, List.map_nil,
                List.not_mem_nil, iff_false, hmemR]
              have := (hS29 x).1; omega⟩⟩
      · intro h6'
        dsimp only [st'] at h6' ⊢
        split_ifs at h6' ⊢ with hstay
        · have : stE.regs 6 = st.regs 6 := by simp [stE, hS6]
          have : stE.regs 5 = st.regs 5 := by simp [stE, hS5]
          omega
        · refine ⟨by simp [stE], by simp [stE], by simp [stE], by simp [stE], fun x ↦ ?_⟩
          simp only [stE, RAMState.setReg_regs_self, RAMState.setReg_mem]
          exact (hS29 x).1
    refine ⟨hsF_le, hmF_le, fun h ↦ by omega, fun _ ↦
      ⟨u, w, hr_pres.2.2.2.2.2.1, hr_pres.2.2.2.2.2.2.1, hr_pres.2.2.2.2.2.2.2, rfl,
        huw_in, hnot_em, hinv', hr_pres.2.2.2.1, fun p ↦ ?_, fun p hp hne ↦ ?_⟩⟩
    · -- `srpqEmitted1 D r₁ r₂ st' p ↔ p = (u, w) ∨ srpqEmitted1 D r₁ r₂ st p`
      have hQ_pref : bankSlice stS 30 0 (st.regs 7 + 1) = bankSlice st 30 0 (st.regs 7) ++ [w] := by
        rw [bankSlice_succ_right stS 30 0 (st.regs 7) (Nat.zero_le _)]
        congr 1
        exact bankSlice_eq_of_agree fun a ha ↦ by simp only [Nat.zero_add]; exact hSm30 a (by omega)
      dsimp only [srpqEmitted1]
      rw [hr_pres.2.2.2.2.1]
      split_ifs with hstay
      · have hr6' : stE.regs 6 = st.regs 6 := by simp [stE, hS6]
        have hr7' : stE.regs 7 = st.regs 7 + 1 := by simp [stE]
        have hmemE : ∀ b a, stE.mem b a = stS.mem b a := fun _ _ ↦ rfl
        have hQ_eq : bankSlice stE 30 0 (st.regs 7 + 1) = bankSlice st 30 0 (st.regs 7) ++ [w] :=
          (bankSlice_eq_of_agree (s₁ := stE) (s₂ := stS) fun _ _ ↦ rfl).trans hQ_pref
        change (∃ t < stE.regs 6, p.1 = stE.mem 26 t ∧ p ∈ D.rpqEvalNat q) ∨
          (stE.regs 6 < st.regs 5 ∧ p.1 = stE.mem 26 (stE.regs 6) ∧
            p.2 ∈ bankSlice stE 30 0 (stE.regs 7)) ↔ p = (u, w) ∨ _
        simp only [hr6', hr7', hmemE, hSmo 26 (by decide) (by decide)]
        change (∃ t < st.regs 6, p.1 = st.mem 26 t ∧ p ∈ D.rpqEvalNat q) ∨
          (st.regs 6 < st.regs 5 ∧ p.1 = u ∧ p.2 ∈ bankSlice stE 30 0 (st.regs 7 + 1)) ↔
          p = (u, w) ∨ _
        rw [hQ_eq, List.mem_append, List.mem_singleton]
        constructor
        · rintro (h | ⟨_, hp1, hp2 | hp2⟩)
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr ⟨h6lt, hp1, hp2⟩)
          · exact Or.inl (Prod.ext hp1 hp2)
        · rintro (rfl | h | ⟨_, hp1, hp2⟩)
          · exact Or.inr ⟨h6lt, rfl, Or.inr rfl⟩
          · exact Or.inl h
          · exact Or.inr ⟨h6lt, hp1, Or.inl hp2⟩
      · have h9eqh : stS.regs 9 = h := by change ¬ (stS.regs 9 < h ∨ _) at hstay; omega
        have h7eq8 : st.regs 7 + 1 = stS.regs 8 := by
          change ¬ (stS.regs 9 < h ∨ _) at hstay; omega
        set stR := ((((stE.setReg 7 0).setReg 8 0).setReg 9 0).setReg 10 0).setReg 6 (st.regs 6 + 1)
        have hr6' : stR.regs 6 = st.regs 6 + 1 := by simp [stR]
        have hr7' : stR.regs 7 = 0 := by simp [stR]
        have hmemR : ∀ b a, stR.mem b a = stS.mem b a := fun _ _ ↦ rfl
        change (∃ t < stR.regs 6, p.1 = stR.mem 26 t ∧ p ∈ D.rpqEvalNat q) ∨
          (stR.regs 6 < st.regs 5 ∧ p.1 = stR.mem 26 (stR.regs 6) ∧
            p.2 ∈ bankSlice stR 30 0 (stR.regs 7)) ↔ p = (u, w) ∨ _
        simp only [hr6', hr7', hmemR, hSmo 26 (by decide) (by decide), bankSlice_eq,
          Nat.sub_zero, List.range_zero, List.map_nil, List.not_mem_nil, and_false, or_false]
        constructor
        · rintro ⟨t, ht, hpt, hp⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp ht with hlt | rfl
          · exact Or.inr (Or.inl ⟨t, hlt, hpt, hp⟩)
          · have hw_sc : p.2 ∈ scannedList st u (stS.regs 9) (stS.regs 10) := by
              rw [h9eqh, hS9eq h9eqh]
              exact hscan_full p.2 ((show (u, p.2) = p from Prod.ext hpt.symm rfl) ▸ hp)
            have hw_in : p.2 ∈ bankSlice stS 30 0 (st.regs 7 + 1) := by
              rw [h7eq8]; exact (hSQiff p.2).mpr hw_sc
            rw [hQ_pref, List.mem_append, List.mem_singleton] at hw_in
            rcases hw_in with h1 | h2
            · exact Or.inr (Or.inr ⟨h6lt, hpt, h1⟩)
            · exact Or.inl (Prod.ext hpt h2)
        · rintro (rfl | ⟨t, ht, hpt, hp⟩ | ⟨_, hp1, hp2⟩)
          · exact ⟨st.regs 6, by omega, rfl, huw_in⟩
          · exact ⟨t, by omega, hpt, hp⟩
          · have hp2' : p.2 ∈ bankSlice stS 30 0 (stS.regs 8) := by
              rw [← h7eq8, hQ_pref]; exact List.mem_append_left _ hp2
            have hp_in := hscan_sub_eval (stS.regs 9) (stS.regs 10) p.2 hS9le
              ((hSQiff p.2).mp hp2')
            exact ⟨st.regs 6, by omega, hp1, (show p = (u, p.2) from Prod.ext hp1 rfl) ▸ hp_in⟩
    · -- Semi-sorted: `p ∈ target → ¬ srpqEmitted1 D r₁ r₂ st' p → u ≤ p.1`
      rw [rpqEvalNat_concat_isSymAlt D h₁ h₂] at hp
      rcases hp with ⟨v, huv, hvw⟩
      have hu_lt' : p.1 < N := huv.1
      rcases (mem_bankSlice_iff ..).mp ((hu_spec p.1 hu_lt').2.2.2.2 v |>.mpr ⟨huv, p.2, hvw⟩) with
        ⟨k, hk, _⟩
      rcases (mem_bankSlice_iff ..).mp ((hact p.1).mpr ⟨hu_lt', by omega⟩) with ⟨t, ht, htu⟩
      simp only [Nat.zero_add] at htu
      by_cases ht_lt : t < st.regs 6
      · exfalso; apply hne
        left
        refine ⟨t, ?_, ?_, (rpqEvalNat_concat_isSymAlt D h₁ h₂ ..).mpr ⟨v, huv, hvw⟩⟩
        · split_ifs <;> simp [hS6] <;> omega
        · rw [hmo' 26 (by decide) (by decide)]; exact htu.symm
      · by_cases ht_eq : t = st.regs 6
        · subst ht_eq; omega
        · have hlt' := active_lt_of_lt hpw h6lt (by omega : t < st.regs 5) (by omega)
          dsimp only [u]; omega


end

end Papers.arxiv_2101_01945
