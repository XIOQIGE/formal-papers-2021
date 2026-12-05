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


public import Papers.arxiv_2101_01945.EnumUpperDynamicNext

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

/-- Specification of `dynEnumInitFast`: handles `N = 0` in `O(1)` and `N > 0` via
`dynEnumInit_spec`. -/
theorem dynEnumInitFast_spec {Sym : Type*} [Fintype Sym] [DecidableEq Sym]
    (D₀ : AdjGraphDB Sym) (D' : DynGraphDB Sym) (q : RE Sym) (st : RAMState)
    (hinv : DynStateInv D' st) (hzero6 : ∀ b ≥ 6, ∀ a, st.mem b a = 0) :
    let inp := encodeDBQuery (D₀, q)
    let N := D'.vList.length
    let M := D'.edges.card
    let K := Fintype.card Sym + 1
    let Q := 2 * q.nodeCount
    let B := max inp.baseBound (max (D'.vList.foldr max 0) (max (N + M) K))
    ∃ (st' : RAMState) (steps maxW : ℕ),
      dynEnumInitFast.exec inp st = (st', steps, maxW) ∧
      (N = 0 →
        (∀ (u v : ℕ), (u, v) ∉ rpqEval D'.toGraphDB q) ∧
        (dynEnumNext.exec inp st').1.regs 26 = 0 ∧
        (dynEnumNext.exec inp st').2.1 ≤ 15 ∧
        (dynEnumNext.exec inp st').2.2 ≤ 2 ∧
        steps ≤ 20 ∧ maxW ≤ 2) ∧
      (0 < N →
        DynEnumCursorInv D' q st' ∧
        st'.regs 21 = 0 ∧ st'.regs 23 = 0 ∧ st'.regs 24 = 0 ∧
        steps ≤ 900 * Q * (N * K + M + 1) + 310 ∧
        maxW ≤ (B + Q + 200) ^ 8) := by
  set inp := encodeDBQuery (D₀, q)
  set N := D'.vList.length
  set M := D'.edges.card
  set K := Fintype.card Sym + 1
  set Q := 2 * q.nodeCount
  set B := max inp.baseBound (max (D'.vList.foldr max 0) (max (N + M) K))
  have hr3 : st.regs 3 = N := hinv.2.1
  by_cases hN0 : N = 0
  · have hnil : D'.vList = [] := List.eq_nil_of_length_eq_zero hN0
    have hnoEval : ∀ u v, (u, v) ∉ rpqEval D'.toGraphDB q := by
      rintro u v ⟨hu, _, _, _⟩
      simp [
        DynGraphDB.toGraphDB_graph_verts, GraphDB.verts_eq,
        hnil] at hu
    set stZ :=
      (((((((((st.setReg 16 0).setReg 17 0).setReg 18 0).setReg 19 0).setReg 20 0).setReg
        21 0).setReg 22 0).setReg 23 0).setReg 24 0).setReg 25 0
    have hrunZ : dynEnumInitFast.exec inp st = (stZ, 11, 0) := by
      have hite : dynEnumInitFast.exec inp st =
          let r := (RAMProg.seqList
            [ .assign 16 (.lit 0), .assign 17 (.lit 0), .assign 18 (.lit 0), .assign 19 (.lit 0)
            , .assign 20 (.lit 0), .assign 21 (.lit 0), .assign 22 (.lit 0), .assign 23 (.lit 0)
            , .assign 24 (.lit 0), .assign 25 (.lit 0) ]).exec inp st
          (r.1, 1 + r.2.1, max 0 r.2.2) := by
        dsimp [-ne_eq, dynEnumInitFast_eq, RAMProg.exec_ite, RAMProg.exec_forRange,
          RAMProg.exec_whileFuel]
        simp only [hr3, hN0, ne_eq, not_true_eq_false, ↓reduceIte]
      rw [hite]
      dsimp [-ne_eq, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
      rfl
    have hnextZ : dynEnumNext.exec inp stZ = (stZ.setReg 26 0, 5, 0) := by
      dsimp [-ne_eq, dynEnumNext_eq, RAMProg.exec_ite, RAMProg.exec_forRange,
        RAMProg.exec_whileFuel]
      simp [stZ]
    refine ⟨stZ, 11, 0, hrunZ, fun _ ↦ ?_, fun h ↦ by omega⟩
    rw [hnextZ]; dsimp only
    exact ⟨hnoEval, by simp, by omega, by omega, by omega, by omega⟩
  · obtain ⟨stI, sI, mI, hp, hcur, h21, h23, h24, hsI, hmI⟩ :=
      dynEnumInit_spec D₀ D' q st hinv hzero6
    have hrunP : dynEnumInitFast.exec inp st = (stI, 1 + sI, max N mI) := by
      dsimp [-ne_eq, dynEnumInitFast_eq, RAMProg.exec_ite, RAMProg.exec_forRange,
        RAMProg.exec_whileFuel]
      simp only [hr3, ne_eq, hN0, not_false_eq_true, ↓reduceIte]
      dsimp only [inp]; rw [hp]
    refine ⟨stI, 1 + sI, max N mI, hrunP, fun h ↦ by omega, fun _ ↦
      ⟨hcur, h21, h23, h24, by dsimp only [N, M, K, Q]; omega, max_le ?_ hmI⟩⟩
    have hN_B : N ≤ B := (by omega : N ≤ N + M).trans
      ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
    exact (by omega : N ≤ B + Q + 200).trans (Nat.le_self_pow (by decide : 8 ≠ 0) _)

/-- Helper: `foldr max 0` after a single `DBUpdateOp`. -/
theorem foldr_max_apply_le {Sym : Type*} [Fintype Sym] [DecidableEq Sym]
    (D : DynGraphDB Sym) (op : DBUpdateOp) :
    (op.apply D).vList.foldr max 0 ≤ max (D.vList.foldr max 0) op.maxArg := by
  have hfold_mem : ∀ (L : List ℕ) (B : ℕ), (∀ x ∈ L, x ≤ B) → L.foldr max 0 ≤ B := by
    intro L B hB
    induction L with
    | nil => exact Nat.zero_le _
    | cons a tl ih =>
      exact max_le (hB a List.mem_cons_self) (ih fun x hx ↦ hB x (List.mem_cons_of_mem _ hx))
  have hmem_fold : ∀ (L : List ℕ) (x : ℕ), x ∈ L → x ≤ L.foldr max 0 := by
    intro L x hx
    induction L with
    | nil => simp at hx
    | cons a tl ih =>
      rcases List.mem_cons.mp hx with rfl | htl
      · exact le_max_left _ _
      · exact (ih htl).trans (le_max_right _ _)
  cases op with
  | addEdge u l v =>
    dsimp only [DBUpdateOp.apply_addEdge, DBUpdateOp.apply_delEdge, DBUpdateOp.apply_addVert,
      DBUpdateOp.apply_delVert]; split_ifs <;> exact le_max_left _ _
  | delEdge u l v =>
    dsimp only [DBUpdateOp.apply_addEdge, DBUpdateOp.apply_delEdge, DBUpdateOp.apply_addVert,
      DBUpdateOp.apply_delVert]; split_ifs <;> exact le_max_left _ _
  | addVert u =>
    dsimp [-ne_eq, DBUpdateOp.apply_addEdge, DBUpdateOp.apply_delEdge, DBUpdateOp.apply_addVert,
      DBUpdateOp.apply_delVert]
    split_ifs
    · exact le_max_left _ _
    · apply hfold_mem
      intro x hx
      rcases List.mem_append.mp hx with h1 | h2
      · exact (hmem_fold D.vList x h1).trans (le_max_left _ _)
      · simp only [List.mem_singleton] at h2; subst h2; exact le_max_right _ _
  | delVert u =>
    dsimp only [DBUpdateOp.apply_addEdge, DBUpdateOp.apply_delEdge, DBUpdateOp.apply_addVert,
      DBUpdateOp.apply_delVert]
    split_ifs
    · apply hfold_mem
      intro x hx
      exact (hmem_fold D.vList x (List.mem_of_mem_erase hx)).trans (le_max_left _ _)
    · exact le_max_left _ _

/-- Helper: vertex/edge counts grow by at most 1 per `DBUpdateOp`. -/
theorem size_apply_le {Sym : Type*} [Fintype Sym] [DecidableEq Sym]
    (D : DynGraphDB Sym) (op : DBUpdateOp) :
    (op.apply D).vList.length + (op.apply D).edges.card ≤ D.vList.length + D.edges.card + 1 := by
  cases op with
  | addEdge u l v =>
    dsimp only [DBUpdateOp.apply_addEdge, DBUpdateOp.apply_delEdge, DBUpdateOp.apply_addVert,
      DBUpdateOp.apply_delVert]
    split_ifs
    · dsimp only
      have := Finset.card_insert_le (u, (Fintype.equivFin Sym).symm ⟨l, by omega⟩, v) D.edges
      omega
    · omega
  | delEdge u l v =>
    dsimp only [DBUpdateOp.apply_addEdge, DBUpdateOp.apply_delEdge, DBUpdateOp.apply_addVert,
      DBUpdateOp.apply_delVert]
    split_ifs
    · dsimp only
      have := Finset.card_erase_le (s := D.edges)
        (a := (u, (Fintype.equivFin Sym).symm ⟨l, by omega⟩, v))
      omega
    · omega
  | addVert u =>
    dsimp only [DBUpdateOp.apply_addEdge, DBUpdateOp.apply_delEdge, DBUpdateOp.apply_addVert,
      DBUpdateOp.apply_delVert]
    split_ifs
    · omega
    · simp; omega
  | delVert u =>
    dsimp only [DBUpdateOp.apply_addEdge, DBUpdateOp.apply_delEdge, DBUpdateOp.apply_addVert,
      DBUpdateOp.apply_delVert]
    split_ifs
    · dsimp only
      have := List.length_erase_le (l := D.vList) (a := u)
      omega
    · omega

/-- Helper: `opsMaxArg` distributes over list append. -/
theorem opsMaxArg_append (ops₁ ops₂ : List DBUpdateOp) :
    opsMaxArg (ops₁ ++ ops₂) = max (opsMaxArg ops₁) (opsMaxArg ops₂) := by
  induction ops₁ with
  | nil => simp
  | cons op tl ih => simp [ih, max_assoc]

/-- Helper: `ValidUpdateSeq` splits across list append. -/
theorem validUpdateSeq_append {Sym : Type*} [Fintype Sym] [DecidableEq Sym]
    (D : DynGraphDB Sym) (ops₁ ops₂ : List DBUpdateOp) :
    ValidUpdateSeq D (ops₁ ++ ops₂) ↔
      ValidUpdateSeq D ops₁ ∧ ValidUpdateSeq (applyUpdateSeq D ops₁) ops₂ := by
  induction ops₁ generalizing D with
  | nil => simp
  | cons op tl ih =>
    simp only [List.cons_append, ValidUpdateSeq_cons,
      applyUpdateSeq_cons, ih, and_assoc]

/-- Inductive invariant across an arbitrary valid sequence of `DBUpdateOp`s. -/
theorem applyUpdates_inv {Sym : Type*} [Fintype Sym] [DecidableEq Sym]
    (D₀ : AdjGraphDB Sym) (q : RE Sym) :
    ∀ (ops : List DBUpdateOp) (D : DynGraphDB Sym) (st : RAMState) (B t0 : ℕ),
      ValidUpdateSeq D ops →
      DynStateInv D st →
      (∀ b ≥ 6, ∀ a, st.mem b a = 0) →
      3 ≤ B →
      1 ≤ t0 →
      Fintype.card Sym + 1 ≤ B →
      D.vList.foldr max 0 ≤ B →
      D.vList.length + D.edges.card ≤ 2 * B + t0 →
      let inp := encodeDBQuery (D₀, q)
      let D' := applyUpdateSeq D ops
      let (stU, maxTU, _) := crossProductDynEnum.applyUpdates inp ops st
      let tU := t0 + crossProductDynEnum.updatesTotalTime inp ops st
      let B' := max B (opsMaxArg ops)
      DynStateInv D' stU ∧
      (∀ b ≥ 6, ∀ a, stU.mem b a = 0) ∧
      D'.vList.foldr max 0 ≤ B' ∧
      D'.vList.length + D'.edges.card ≤ 2 * B' + tU ∧
      maxTU ≤ 46 ∧
      crossProductDynEnum.UpdatesWordBounded inp B t0 ops st := by
  intro ops
  induction ops with
  | nil =>
    intro D st B t0 _ hinv hz6 _ _ _ hfold hsz
    exact ⟨hinv, hz6, by simpa using hfold,
      by simpa [RAMDynamicEnumerator.updatesTotalTime_nil,
        RAMDynamicEnumerator.updatesTotalTime_cons] using hsz,
      by omega, trivial⟩
  | cons op rest ih =>
    intro D st B t0 ⟨hval, hvalRest⟩ hinv hz6 hB3 ht0 hK_B hfold hsz
    set inp := encodeDBQuery (D₀, q)
    have hupd := dynEnumUpdate_spec D op hval inp st hinv
    simp only [RAMDynamicEnumerator.applyUpdateStep_eq,
      RAMDynamicEnumerator.applyUpdates_cons,
      RAMDynamicEnumerator.updatesTotalTime_cons,
      RAMDynamicEnumerator.UpdatesWordBounded_cons]
    rw [show crossProductDynEnum.updTagReg = 6 from rfl,
      show crossProductDynEnum.updArg1Reg = 7 from rfl,
      show crossProductDynEnum.updArg2Reg = 8 from rfl,
      show crossProductDynEnum.updArg3Reg = 9 from rfl,
      show crossProductDynEnum.update = dynEnumUpdate from rfl,
      show crossProductDynEnum.wExp = 32 from rfl]
    rcases henc : op.encode with ⟨t, a1, a2, a3⟩
    rw [henc] at hupd; dsimp only at hupd
    set stIn := (((st.setReg 6 t).setReg 7 a1).setReg 8 a2).setReg 9 a3
    rcases hpU : dynEnumUpdate.exec inp stIn with ⟨st1, s1, m1⟩
    rw [hpU] at hupd; dsimp only at hupd
    rcases hupd with ⟨hinv1, hs1, hm1⟩
    have hz6_1 : ∀ b ≥ 6, ∀ a, st1.mem b a = 0 := fun b hb a ↦ by
      have hmem := RAMProg.exec_mem_of_onlyStoresBelow dynEnumUpdate_onlyStoresBelow6 inp stIn hb a
      rw [hpU] at hmem; dsimp only at hmem
      exact hmem.trans (by simp [stIn, hz6 b hb a])
    have hfold1 : (op.apply D).vList.foldr max 0 ≤ max B op.maxArg :=
      (foldr_max_apply_le D op).trans (max_le_max_right _ hfold)
    have hsz1 : (op.apply D).vList.length + (op.apply D).edges.card ≤
        2 * max B op.maxArg + (t0 + (1 + s1)) := by
      have := size_apply_le D op
      have hB_le : B ≤ max B op.maxArg := le_max_left _ _
      omega
    have hm1_bd : max m1 (max t (max a1 (max a2 a3))) ≤
        (max B op.maxArg + (t0 + (1 + s1)) + 2) ^ 32 := by
      set B1 := max B op.maxArg
      set W1 := B1 + (t0 + (1 + s1)) + 2
      have hW6 : 6 ≤ W1 := by omega
      have harg_le : max t (max a1 (max a2 a3)) ≤ W1 := by
        cases op <;> simp only [DBUpdateOp.encode_addEdge, DBUpdateOp.encode_delEdge,
          DBUpdateOp.encode_addVert, DBUpdateOp.encode_delVert, Prod.mk.injEq] at henc <;>
          rcases henc with ⟨rfl, rfl, rfl, rfl⟩ <;>
          dsimp [-ne_eq, W1, B1] <;> omega
      have hbase_le : max (max (D.vList.length + D.edges.card) op.maxArg)
          (max (Fintype.card Sym) (D.vList.foldr max 0)) + 3 ≤ 3 * W1 := by omega
      have h3W : 3 * W1 ≤ W1 ^ 2 := by nlinarith
      have hm1' : m1 ≤ W1 ^ 8 :=
        hm1.trans ((Nat.pow_le_pow_left (hbase_le.trans h3W) 4).trans
          (by rw [← Nat.pow_mul]))
      exact max_le (hm1'.trans (Nat.pow_le_pow_right (by omega) (by decide)))
        (harg_le.trans (Nat.le_self_pow (by decide : 32 ≠ 0) _))
    have hrest := ih (op.apply D) st1 (max B op.maxArg) (t0 + (1 + s1)) hvalRest hinv1 hz6_1
      (by omega) (by omega) (hK_B.trans (le_max_left _ _)) hfold1 hsz1
    rcases hpRest : crossProductDynEnum.applyUpdates inp rest st1 with ⟨stU, maxTU2, _⟩
    dsimp -iota only at hrest
    rw [hpRest] at hrest; dsimp only at hrest ⊢
    rcases hrest with ⟨hinvU, hz6U, hfoldU, hszU, hmax2, hwb2⟩
    refine ⟨hinvU, hz6U, by simpa [max_assoc] using hfoldU,
      by simpa [max_assoc, Nat.add_assoc] using hszU, max_le (by omega) hmax2,
      ⟨hm1_bd, hwb2⟩⟩

/-! ### 5. Full Enumeration Trace & Theorem 6.1 (`crossProductEnumTheorem`) -/

/-- Exact trace specification of `crossProductDynEnum.runEnumFrom.go` under `DynEnumCursorInv`. -/
theorem runEnumFrom_go_spec {Sym : Type*} [Fintype Sym] [DecidableEq Sym]
    (D' : DynGraphDB Sym) (q : RE Sym) (inp : RAMInput) (B_glob tMin : ℕ)
    (hB_ge : max (D'.vList.foldr max 0) (max (D'.vList.length + D'.edges.card)
      (Fintype.card Sym + 1)) + 2 * q.nodeCount + 200 ≤ (B_glob + tMin + 2) ^ 4) :
    ∀ (fuel : ℕ) (t0 : ℕ) (st : RAMState),
      DynEnumCursorInv D' q st →
      st.regs 23 ≤ D'.vList.length →
      (cursorRemaining D' q st).length < fuel →
      tMin ≤ t0 →
      let (items, dTrace, _, done) :=
        RAMDynamicEnumerator.runEnumFrom.go crossProductDynEnum inp fuel st
      items = cursorRemaining D' q st ∧
      done = true ∧
      dTrace ≤ 60 * (2 * q.nodeCount) * (D'.vList.length + D'.edges.card + 1) + 121 ∧
      crossProductDynEnum.EnumTraceWordBounded inp B_glob fuel t0 st := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ hlt _; omega
  | succ k ih =>
    intro t0 st hinv hr23 hlt ht0
    have hstep := dynEnumNext_spec D' q inp st hinv hr23
    rcases hp : dynEnumNext.exec inp st with ⟨st1, s1, m1⟩
    rw [hp] at hstep; dsimp only at hstep
    have hm1_to_w : ∀ m, m ≤ (max (D'.vList.foldr max 0)
        (max (D'.vList.length + D'.edges.card) (Fintype.card Sym + 1)) +
        2 * q.nodeCount + 200) ^ 4 →
        m ≤ (B_glob + (t0 + 1 + s1) + 2) ^ 32 := fun m hm ↦ by
      have h1 : m ≤ ((B_glob + tMin + 2) ^ 4) ^ 4 := hm.trans (Nat.pow_le_pow_left hB_ge 4)
      have h2 : ((B_glob + tMin + 2) ^ 4) ^ 4 = (B_glob + tMin + 2) ^ 16 := by rw [← Nat.pow_mul]
      have h3 : (B_glob + tMin + 2) ^ 16 ≤ (B_glob + (t0 + 1 + s1) + 2) ^ 16 :=
        Nat.pow_le_pow_left (by omega) 16
      have h4 : (B_glob + (t0 + 1 + s1) + 2) ^ 16 ≤ (B_glob + (t0 + 1 + s1) + 2) ^ 32 :=
        Nat.pow_le_pow_right (by omega) (by decide)
      omega
    cases hrem : cursorRemaining D' q st with
    | nil =>
      obtain ⟨h26, hs1, hm1⟩ := hstep.1 hrem
      simp only [
        RAMDynamicEnumerator.runEnumFrom_go_succ,
        RAMDynamicEnumerator.EnumTraceWordBounded_succ]
      rw [show crossProductDynEnum.enumNext = dynEnumNext from rfl,
        show crossProductDynEnum.hasItemReg = 26 from rfl,
        show crossProductDynEnum.wExp = 32 from rfl, hp]
      dsimp only
      simp only [h26, ↓reduceIte]
      exact ⟨trivial, trivial, by omega, ⟨hm1_to_w m1 hm1, Or.inl trivial⟩⟩
    | cons p rest =>
      obtain ⟨hinv1, hr23_1, h26, hpair, hrem1, hs1, hm1⟩ := hstep.2 p rest hrem
      have hlt_rest : (cursorRemaining D' q st1).length < k := by
        rw [hrem] at hlt; rw [hrem1]; simp at hlt; omega
      have hrec := ih (t0 + 1 + s1) st1 hinv1 hr23_1 hlt_rest (by omega)
      simp only [
        RAMDynamicEnumerator.runEnumFrom_go_succ,
        RAMDynamicEnumerator.EnumTraceWordBounded_succ]
      rw [show crossProductDynEnum.enumNext = dynEnumNext from rfl,
        show crossProductDynEnum.hasItemReg = 26 from rfl,
        show crossProductDynEnum.outFstReg = 27 from rfl,
        show crossProductDynEnum.outSndReg = 28 from rfl,
        show crossProductDynEnum.wExp = 32 from rfl, hp]
      dsimp only
      simp only [h26, one_ne_zero, ↓reduceIte]
      rcases hpGo : RAMDynamicEnumerator.runEnumFrom.go crossProductDynEnum inp k st1 with
        ⟨itemsR, dR, mR, doneR⟩
      rw [hpGo] at hrec; dsimp only at hrec
      rcases hrec with ⟨hitemsR, hdoneR, hdR, hwbR⟩
      exact ⟨by rw [hpair, hitemsR, hrem1], hdoneR, max_le (by omega) hdR,
        ⟨hm1_to_w m1 hm1, Or.inr hwbR⟩⟩

/-- Helper: `baseBound` of `encodeDBQuery (D₀, q)` dominates `N`, `K`, `M`, `q.nodeCount`, and
`3`. -/
theorem encodeDBQuery_baseBound_ge {Sym : Type*} [Fintype Sym] [DecidableEq Sym]
    (D₀ : AdjGraphDB Sym) (q : RE Sym) :
    let inp := encodeDBQuery (D₀, q)
    3 ≤ inp.baseBound ∧
    D₀.numVerts ≤ inp.baseBound ∧
    Fintype.card Sym + 1 ≤ inp.baseBound ∧
    D₀.toGraphDB.edges.card ≤ inp.baseBound ∧
    q.nodeCount ≤ inp.baseBound := by
  set inp := encodeDBQuery (D₀, q)
  have hAdj := encodeAdjGraph_spec D₀.toAdjSigmaGraph
  have hread0 : ∀ i, inp.read 0 i = (encodeAdjGraph D₀.toAdjSigmaGraph).read 0 i := fun i ↦ by
    simp [inp, encodeDBQuery_eq, RAMInput.read_eq, encodeAdjGraph_eq]
  have hbl0 : inp.bankLen 0 = 3 := by
    have : inp.bankLen 0 = (encodeAdjGraph D₀.toAdjSigmaGraph).bankLen 0 := by
      simp [inp, encodeDBQuery_eq, encodeAdjGraph_eq]
    rw [this]; exact hAdj.1
  have hbl3 : inp.bankLen 3 = q.nodeCount := by
    simp [inp, encodeDBQuery_eq, RE.length_toPrefixTokens]
  refine ⟨hbl0 ▸ inp.bankLen_le_baseBound 0,
    (hread0 0 ▸ hAdj.2.2.2.1) ▸ inp.read_le_baseBound 0 0,
    (hread0 1 ▸ hAdj.2.2.2.2.1) ▸ inp.read_le_baseBound 0 1,
    (hread0 2 ▸ hAdj.2.2.2.2.2.1) ▸ inp.read_le_baseBound 0 2,
    hbl3 ▸ inp.bankLen_le_baseBound 3⟩

private theorem foldr_max_toDynGraphDB_le {Sym : Type*} [Fintype Sym] [DecidableEq Sym]
    (D₀ : AdjGraphDB Sym) : D₀.toDynGraphDB.vList.foldr max 0 ≤ D₀.numVerts := by
  suffices ∀ (L : List ℕ), (∀ x ∈ L, x ≤ D₀.numVerts) → L.foldr max 0 ≤ D₀.numVerts from
    this D₀.toDynGraphDB.vList
      (fun x hx ↦ by simp [AdjGraphDB.toDynGraphDB_vList] at hx; omega)
  intro L hL
  induction L with
  | nil => exact Nat.zero_le _
  | cons a tl ih =>
    exact max_le (hL a List.mem_cons_self) (ih fun x hx ↦ hL x (List.mem_cons_of_mem _ hx))

private theorem prep_and_updates_spec {Sym : Type*} [Fintype Sym] [DecidableEq Sym]
    (D₀ : AdjGraphDB Sym) (q : RE Sym) (ops : List DBUpdateOp)
    (hval : ValidUpdateSeq D₀.toDynGraphDB ops) :
    let inp := encodeDBQuery (D₀, q)
    let D' := applyUpdateSeq D₀.toDynGraphDB ops
    ∃ (st0 stU : RAMState) (sp mp maxTU mU : ℕ),
      dynEnumPrep.exec inp .init = (st0, sp, mp) ∧
      crossProductDynEnum.applyUpdates inp ops st0 = (stU, maxTU, mU) ∧
      mp ≤ (inp.baseBound + (1 + sp) + 2) ^ 32 ∧
      DynStateInv D' stU ∧ (∀ b ≥ 6, ∀ a, stU.mem b a = 0) ∧
      D'.vList.foldr max 0 ≤ max inp.baseBound (opsMaxArg ops) ∧
      D'.vList.length + D'.edges.card ≤ 2 * max inp.baseBound (opsMaxArg ops) +
        ((1 + sp) + crossProductDynEnum.updatesTotalTime inp ops st0) ∧
      crossProductDynEnum.UpdatesWordBounded inp inp.baseBound (1 + sp) ops st0 := by
  set inp := encodeDBQuery (D₀, q)
  obtain ⟨h3_B, hN0_B, hK_B, hM0_B, _⟩ := encodeDBQuery_baseBound_ge D₀ q
  have hprep := dynEnumPrep_spec D₀ q
  rcases hpP : dynEnumPrep.exec inp .init with ⟨st0, sp, mp⟩
  dsimp -iota only at hprep
  rw [hpP] at hprep; dsimp only at hprep
  rcases hprep with ⟨hinv0, hsp, hmp⟩
  have hz6_0 : ∀ b ≥ 6, ∀ a, st0.mem b a = 0 := fun b hb a ↦ by
    have hm := RAMProg.exec_mem_of_onlyStoresBelow dynEnumPrep_onlyStoresBelow6 inp .init hb a
    rw [hpP] at hm; dsimp only at hm; exact hm
  have hfold0 : D₀.toDynGraphDB.vList.foldr max 0 ≤ inp.baseBound :=
    (foldr_max_toDynGraphDB_le D₀).trans hN0_B
  have hsz0 : D₀.toDynGraphDB.vList.length + D₀.toDynGraphDB.edges.card ≤
      2 * inp.baseBound + (1 + sp) := by
    have hv : D₀.toDynGraphDB.vList.length = D₀.numVerts := by simp [AdjGraphDB.toDynGraphDB_vList]
    have he : D₀.toDynGraphDB.edges.card = D₀.toGraphDB.edges.card := D₀.toDynGraphDB_edges_card
    dsimp only [inp]; omega
  have hupd := applyUpdates_inv D₀ q ops D₀.toDynGraphDB st0 inp.baseBound (1 + sp)
    hval hinv0 hz6_0 h3_B (by omega) hK_B hfold0 hsz0
  rcases hpU : crossProductDynEnum.applyUpdates inp ops st0 with ⟨stU, maxTU, mU⟩
  dsimp -iota only at hupd
  rw [hpU] at hupd; dsimp only at hupd
  rcases hupd with ⟨hinvU, hz6U, hfoldU, hszU, _, huwb⟩
  have hmp_bd : mp ≤ (inp.baseBound + (1 + sp) + 2) ^ 32 :=
    hmp.trans ((Nat.pow_le_pow_left (by dsimp only [inp]; omega) 4).trans
      (Nat.pow_le_pow_right (by dsimp only [inp]; omega) (by decide)))
  exact ⟨st0, stU, sp, mp, maxTU, mU, hpP, hpU, hmp_bd, hinvU, hz6U, hfoldU, hszU, huwb⟩

/-- `crossProductDynEnum` dynamically enumerates `rpqEval D' q` in strict lexicographical order
`D'.PairLt` for every initial `(D₀, q)` and every valid update sequence `ops`. -/
theorem crossProductDynEnum_enumeratesSorted {Sym : Type*} [Fintype Sym] [DecidableEq Sym] :
    crossProductDynEnum.EnumeratesSortedDynamic (Sym := Sym) := by
  have hmain : ∀ (D₀ : AdjGraphDB Sym) (q : RE Sym) (ops : List DBUpdateOp),
      ValidUpdateSeq D₀.toDynGraphDB ops →
      let inp := encodeDBQuery (D₀, q)
      let D' := applyUpdateSeq D₀.toDynGraphDB ops
      let target := rpqEvalFinset D'.toGraphDB q
      let (st0, sp, mp) := crossProductDynEnum.prep.exec inp .init
      let (stU, _, _) := crossProductDynEnum.applyUpdates inp ops st0
      let tU := (1 + sp) + crossProductDynEnum.updatesTotalTime inp ops st0
      let B := max inp.baseBound (opsMaxArg ops)
      let (stI, si, mi) := crossProductDynEnum.enumInit.exec inp stU
      let (items, _, _, done) := crossProductDynEnum.runEnumFrom inp (target.card + 1) stU
      done = true ∧
      items = allSortedPairs D' q ∧
      mp ≤ (inp.baseBound + (1 + sp) + 2) ^ crossProductDynEnum.wExp ∧
      crossProductDynEnum.UpdatesWordBounded inp inp.baseBound (1 + sp) ops st0 ∧
      mi ≤ (B + (tU + si) + 2) ^ crossProductDynEnum.wExp ∧
      crossProductDynEnum.EnumTraceWordBounded inp B (target.card + 1) (tU + si) stI := by
    intro D₀ q ops hval
    set inp := encodeDBQuery (D₀, q)
    set D' := applyUpdateSeq D₀.toDynGraphDB ops
    set target := rpqEvalFinset D'.toGraphDB q
    obtain ⟨h3_B, _, hK_B, _, hL_B⟩ := encodeDBQuery_baseBound_ge D₀ q
    obtain ⟨st0, stU, sp, mp, _, _, hpP, hpU, hmp_bd, hinvU, hz6U, hfoldU, hszU, huwb⟩ :=
      prep_and_updates_spec D₀ q ops hval
    set tU := (1 + sp) + crossProductDynEnum.updatesTotalTime inp ops st0
    set B := max inp.baseBound (opsMaxArg ops)
    have hB3 : 3 ≤ B := h3_B.trans (le_max_left _ _)
    have htU1 : 1 ≤ tU := by omega
    obtain ⟨stI, si, mi, hpI, hinit0, hinitPos⟩ := dynEnumInitFast_spec D₀ D' q stU hinvU hz6U
    by_cases hN0 : D'.vList.length = 0
    · obtain ⟨hnoEval, h26, hsN, hmN, hsI, hmI⟩ := hinit0 hN0
      have hall_nil : allSortedPairs D' q = [] := by
        cases hall : allSortedPairs D' q with
        | nil => rfl
        | cons p _ =>
          have := (mem_allSortedPairs_iff D' q p).mp (by rw [hall]; exact List.mem_cons_self)
          exact False.elim (hnoEval p.1 p.2 this)
      dsimp only [RAMDynamicEnumerator.runEnumFrom_eq]
      rw [show crossProductDynEnum.prep = dynEnumPrep from rfl,
        show crossProductDynEnum.enumInit = dynEnumInitFast from rfl,
        show crossProductDynEnum.wExp = 32 from rfl, hpP, hpU, hpI]
      simp only [
        RAMDynamicEnumerator.runEnumFrom_go_succ,
        RAMDynamicEnumerator.EnumTraceWordBounded_succ]
      rw [show crossProductDynEnum.enumNext = dynEnumNext from rfl,
        show crossProductDynEnum.hasItemReg = 26 from rfl,
        show crossProductDynEnum.wExp = 32 from rfl]
      dsimp only [inp]; simp only [h26, ↓reduceIte]
      have h2_bd : ∀ t, 2 ≤ (B + t + 2) ^ 32 := fun t ↦
        (by omega : 2 ≤ B + t + 2).trans (Nat.le_self_pow (by decide : 32 ≠ 0) _)
      refine ⟨trivial, hall_nil.symm, hmp_bd, huwb, hmI.trans (h2_bd _),
        ⟨hmN.trans (h2_bd _), Or.inl trivial⟩⟩
    · obtain ⟨hcurI, h21, h23, h24, hsI, hmI⟩ := hinitPos (by omega)
      have hB_init_le : max inp.baseBound (max (D'.vList.foldr max 0)
          (max (D'.vList.length + D'.edges.card) (Fintype.card Sym + 1))) +
          2 * q.nodeCount + 200 ≤ (B + (tU + si) + 2) ^ 4 := by
        set W := B + (tU + si) + 2
        have hW6 : 6 ≤ W := by omega
        have hlin : max inp.baseBound (max (D'.vList.foldr max 0)
            (max (D'.vList.length + D'.edges.card) (Fintype.card Sym + 1))) +
            2 * q.nodeCount + 200 ≤ 40 * W := by
          have : inp.baseBound ≤ B := le_max_left _ _
          have : Fintype.card Sym + 1 ≤ B := hK_B.trans (le_max_left _ _)
          have : q.nodeCount ≤ B := hL_B.trans (le_max_left _ _)
          dsimp only [W, B, tU, D', inp] at *; omega
        have h40 : 40 * W ≤ W ^ 4 := by
          calc 40 * W ≤ W ^ 3 * W :=
                Nat.mul_le_mul_right W ((by decide : 40 ≤ 6 ^ 3).trans (Nat.pow_le_pow_left hW6 3))
            _ = W ^ 4 := by ring
        exact hlin.trans h40
      have hmi_bd : mi ≤ (B + (tU + si) + 2) ^ 32 :=
        hmI.trans ((Nat.pow_le_pow_left hB_init_le 8).trans (by rw [← Nat.pow_mul]))
      have hB_glob : max (D'.vList.foldr max 0)
          (max (D'.vList.length + D'.edges.card) (Fintype.card Sym + 1)) +
          2 * q.nodeCount + 200 ≤ (B + (tU + si) + 2) ^ 4 :=
        (by omega : max (D'.vList.foldr max 0)
          (max (D'.vList.length + D'.edges.card) (Fintype.card Sym + 1)) +
          2 * q.nodeCount + 200 ≤
          max inp.baseBound (max (D'.vList.foldr max 0)
            (max (D'.vList.length + D'.edges.card) (Fintype.card Sym + 1))) +
            2 * q.nodeCount + 200).trans hB_init_le
      have hrem_init : cursorRemaining D' q stI = allSortedPairs D' q := by
        simp [cursorRemaining_eq, allSortedPairs_eq, h21, h23, h24]
      have hgo := runEnumFrom_go_spec D' q inp B (tU + si) hB_glob (target.card + 1)
        (tU + si) stI hcurI (by omega)
        (by rw [hrem_init, length_allSortedPairs]; dsimp only [target]; omega) le_rfl
      dsimp only [RAMDynamicEnumerator.runEnumFrom_eq]
      rw [show crossProductDynEnum.prep = dynEnumPrep from rfl,
        show crossProductDynEnum.enumInit = dynEnumInitFast from rfl,
        show crossProductDynEnum.wExp = 32 from rfl, hpP, hpU, hpI]
      dsimp only
      rcases hpGo : RAMDynamicEnumerator.runEnumFrom.go crossProductDynEnum inp
          (target.card + 1) stI with ⟨items, dTrace, mTrace, done⟩
      rw [hpGo] at hgo; dsimp only at hgo
      rcases hgo with ⟨hitems, hdone, _, htwb⟩
      exact ⟨hdone, hitems.trans hrem_init, hmp_bd, huwb, hmi_bd, htwb⟩
  refine ⟨fun D₀ q ops hval ↦ ?_, fun D₀ q ops hval ↦ ?_⟩
  · have h := hmain D₀ q ops hval
    dsimp only at h ⊢
    rcases h with ⟨hd, hit, hmp, huwb, hmi, htwb⟩
    exact ⟨hd, hit ▸ nodup_allSortedPairs _ _,
      fun p ↦ by rw [hit]; exact mem_allSortedPairs_iff _ _ p, hmp, huwb, hmi, htwb⟩
  · have h := hmain D₀ q ops hval
    dsimp only at h ⊢
    rw [h.2.1]
    exact pairwise_allSortedPairs _ _

/-- `crossProductDynEnum` achieves `O(|D₀|)` preprocessing, `O(1)` update time, and `O(|D'| |q|)`
worst-case delay for every fixed alphabet `Sym`. -/
theorem crossProductDynEnum_hasBounds {Sym : Type*} [Fintype Sym] [DecidableEq Sym] :
    crossProductDynEnum.HasDynamicBounds
      (fun (D₀ : AdjGraphDB Sym) (_ : RE Sym) ↦ (D₀.toGraphDB.graph.size : ℝ))
      (fun (_ : DynGraphDB Sym) (_ : RE Sym) ↦ (1 : ℝ))
      (fun (D' : DynGraphDB Sym) (q : RE Sym) ↦ (D'.size : ℝ) * (q.size : ℝ)) := by
  set K := Fintype.card Sym + 1
  refine ⟨⟨(20 * K + 48 : ℕ), by positivity, fun D₀ q ↦ ?_⟩,
          ⟨46, by norm_num, fun D₀ q ops op hval ↦ ?_⟩,
          ⟨(2000 * K + 5000 : ℕ), by positivity, fun D₀ q ops hval ↦ ?_⟩⟩
  · -- Preprocessing bound: `O(|D₀|)`
    have hprep := dynEnumPrep_spec D₀ q
    rcases hpP : dynEnumPrep.exec (encodeDBQuery (D₀, q)) .init with ⟨st0, sp, mp⟩
    dsimp -iota only at hprep
    rw [hpP] at hprep; dsimp only at hprep
    have hN_sz : D₀.numVerts ≤ D₀.toGraphDB.graph.size := by
      simpa [AdjGraphDB.toGraphDB_eq, AdjSigmaGraph.toSigmaGraph_eq] using
        D₀.toGraphDB.graph.card_verts_le_size
    have hM_sz : D₀.toGraphDB.edges.card ≤ D₀.toGraphDB.graph.size :=
      D₀.toGraphDB.graph.card_edges_le_size
    have hsp_le : 1 + sp ≤ (20 * K + 48) * max 1 D₀.toGraphDB.graph.size := by
      have h1 : D₀.numVerts ≤ max 1 D₀.toGraphDB.graph.size := hN_sz.trans (le_max_right _ _)
      have h2 : D₀.toGraphDB.edges.card ≤ max 1 D₀.toGraphDB.graph.size :=
        hM_sz.trans (le_max_right _ _)
      have h3 : 1 ≤ max 1 D₀.toGraphDB.graph.size := le_max_left _ _
      have h4 : D₀.numVerts * K ≤ max 1 D₀.toGraphDB.graph.size * K := Nat.mul_le_mul_right K h1
      dsimp only [K] at h4 ⊢
      nlinarith [hprep.2.1]
    have hcast : ((1 + sp : ℕ) : ℝ) ≤
        (((20 * K + 48 : ℕ) : ℝ) * (max 1 D₀.toGraphDB.graph.size : ℕ)) := by
      exact_mod_cast hsp_le
    simpa [crossProductDynEnum_wExp, crossProductDynEnum_hasItemReg,
      crossProductDynEnum_outFstReg, crossProductDynEnum_outSndReg,
      crossProductDynEnum_updTagReg, crossProductDynEnum_updArg1Reg,
      crossProductDynEnum_updArg2Reg, crossProductDynEnum_updArg3Reg, crossProductDynEnum_prep,
      crossProductDynEnum_update, crossProductDynEnum_enumInit, crossProductDynEnum_enumNext,
      hpP, Nat.cast_max] using hcast
  · -- Update bound: `O(1)` (`≤ 46`)
    rw [validUpdateSeq_append] at hval
    rcases hval with ⟨hval1, hvalOp, _⟩
    set inp := encodeDBQuery (D₀, q)
    obtain ⟨st0, stU, sp, mp, _, _, hpP, hpU, _, hinvU, _, _, _, _⟩ :=
      prep_and_updates_spec D₀ q ops hval1
    have hstep := dynEnumUpdate_spec (applyUpdateSeq D₀.toDynGraphDB ops) op hvalOp inp stU hinvU
    dsimp only [RAMDynamicEnumerator.applyUpdateStep_eq]
    rw [show crossProductDynEnum.prep = dynEnumPrep from rfl,
      show crossProductDynEnum.updTagReg = 6 from rfl,
      show crossProductDynEnum.updArg1Reg = 7 from rfl,
      show crossProductDynEnum.updArg2Reg = 8 from rfl,
      show crossProductDynEnum.updArg3Reg = 9 from rfl,
      show crossProductDynEnum.update = dynEnumUpdate from rfl, hpP, hpU]
    dsimp only
    rcases henc : op.encode with ⟨t, a1, a2, a3⟩
    rw [henc] at hstep; dsimp only at hstep
    rcases hpUpd : dynEnumUpdate.exec inp
        ((((stU.setReg 6 t).setReg 7 a1).setReg 8 a2).setReg 9 a3) with ⟨_, sU, _⟩
    rw [hpUpd] at hstep; dsimp only at hstep ⊢
    have hcast : ((1 + sU : ℕ) : ℝ) ≤ 46 := by exact_mod_cast (by omega : 1 + sU ≤ 46)
    simpa using hcast
  · -- Delay bound: `O(|D'| |q|)`
    set inp := encodeDBQuery (D₀, q)
    set D' := applyUpdateSeq D₀.toDynGraphDB ops
    obtain ⟨h3_B, _, hK_B, _, hL_B⟩ := encodeDBQuery_baseBound_ge D₀ q
    obtain ⟨st0, stU, sp, mp, _, _, hpP, hpU, _, hinvU, hz6U, hfoldU, hszU, _⟩ :=
      prep_and_updates_spec D₀ q ops hval
    obtain ⟨stI, si, mi, hpI, hinit0, hinitPos⟩ := dynEnumInitFast_spec D₀ D' q stU hinvU hz6U
    dsimp only [RAMDynamicEnumerator.runEnumFrom_eq]
    rw [show crossProductDynEnum.prep = dynEnumPrep from rfl,
      show crossProductDynEnum.enumInit = dynEnumInitFast from rfl, hpP, hpU, hpI]
    dsimp only
    by_cases hN0 : D'.vList.length = 0
    · obtain ⟨_, h26, hsN, _, hsI, _⟩ := hinit0 hN0
      dsimp only [RAMDynamicEnumerator.runEnumFrom_go_zero,
        RAMDynamicEnumerator.runEnumFrom_go_succ]
      rw [show crossProductDynEnum.enumNext = dynEnumNext from rfl,
        show crossProductDynEnum.hasItemReg = 26 from rfl]
      dsimp only [inp]; simp only [h26, ↓reduceIte]
      have hle : si + (1 + (dynEnumNext.exec (encodeDBQuery (D₀, q)) stI).2.1) ≤
          (2000 * K + 5000) * 1 := by omega
      have h1 : (1 : ℝ) ≤ max 1 ((D'.size : ℝ) * (q.size : ℝ)) := le_max_left _ _
      have hcast : ((si + (1 + (dynEnumNext.exec (encodeDBQuery (D₀, q)) stI).2.1) : ℕ) : ℝ) ≤
          ((2000 * K + 5000 : ℕ) : ℝ) * 1 := by exact_mod_cast hle
      exact hcast.trans (mul_le_mul_of_nonneg_left h1 (by positivity))
    · obtain ⟨hcurI, h21, h23, h24, hsI, _⟩ := hinitPos (by omega)
      set B := max inp.baseBound (opsMaxArg ops)
      set tU := (1 + sp) + crossProductDynEnum.updatesTotalTime inp ops st0
      have hB_glob : max (D'.vList.foldr max 0)
          (max (D'.vList.length + D'.edges.card) (Fintype.card Sym + 1)) +
          2 * q.nodeCount + 200 ≤ (B + (tU + si) + 2) ^ 4 := by
        set W := B + (tU + si) + 2
        have hW6 : 6 ≤ W := by
          have : 3 ≤ B := h3_B.trans (le_max_left _ _)
          dsimp only [W, tU]; omega
        have hlin : max (D'.vList.foldr max 0)
            (max (D'.vList.length + D'.edges.card) (Fintype.card Sym + 1)) +
            2 * q.nodeCount + 200 ≤ 40 * W := by
          have : Fintype.card Sym + 1 ≤ B := hK_B.trans (le_max_left _ _)
          have : q.nodeCount ≤ B := hL_B.trans (le_max_left _ _)
          dsimp only [W, B, tU, D', inp] at *; omega
        have h40 : 40 * W ≤ W ^ 4 := by
          calc 40 * W ≤ W ^ 3 * W :=
                Nat.mul_le_mul_right W ((by decide : 40 ≤ 6 ^ 3).trans (Nat.pow_le_pow_left hW6 3))
            _ = W ^ 4 := by ring
        exact hlin.trans h40
      have hrem_init : cursorRemaining D' q stI = allSortedPairs D' q := by
        simp [cursorRemaining_eq, allSortedPairs_eq, h21, h23, h24]
      have hgo := runEnumFrom_go_spec D' q inp B (tU + si) hB_glob
        ((rpqEvalFinset D'.toGraphDB q).card + 1) (tU + si) stI hcurI (by omega)
        (by rw [hrem_init, length_allSortedPairs]; omega) le_rfl
      rcases hpGo : RAMDynamicEnumerator.runEnumFrom.go crossProductDynEnum inp
          ((rpqEvalFinset D'.toGraphDB q).card + 1) stI with ⟨items, dTrace, mTrace, done⟩
      rw [hpGo] at hgo; dsimp only at hgo ⊢
      have hN_sz : D'.vList.length ≤ D'.size := le_max_left _ _
      have hM_sz : D'.edges.card ≤ D'.size := le_max_right _ _
      have hsz_pos : 1 ≤ D'.size := by omega
      have hq_le : q.nodeCount ≤ q.size := q.nodeCount_le_size
      have hq_pos : 1 ≤ q.size := (q.one_le_nodeCount).trans hq_le
      have hprod_pos : 1 ≤ D'.size * q.size := Nat.one_le_iff_ne_zero.mpr (by positivity)
      have hdel_le : si + dTrace ≤ (2000 * K + 5000) * (D'.size * q.size) := by
        have h1 : 2 * q.nodeCount ≤ 2 * q.size := by omega
        have h2 : D'.vList.length * K + D'.edges.card + 1 ≤ (K + 2) * D'.size := by
          have hNK : D'.vList.length * K ≤ D'.size * K := Nat.mul_le_mul_right K hN_sz
          have : (K + 2) * D'.size = D'.size * K + 2 * D'.size := by ring
          omega
        have h3 : D'.vList.length + D'.edges.card + 1 ≤ 3 * D'.size := by omega
        have h4 : 900 * (2 * q.nodeCount) * (D'.vList.length * K + D'.edges.card + 1) ≤
            (1800 * K + 3600) * (D'.size * q.size) := by
          calc 900 * (2 * q.nodeCount) * (D'.vList.length * K + D'.edges.card + 1)
              ≤ 900 * (2 * q.size) * ((K + 2) * D'.size) :=
                Nat.mul_le_mul (Nat.mul_le_mul_left 900 h1) h2
            _ = (1800 * K + 3600) * (D'.size * q.size) := by ring
        have h5 : 60 * (2 * q.nodeCount) * (D'.vList.length + D'.edges.card + 1) ≤
            360 * (D'.size * q.size) := by
          calc 60 * (2 * q.nodeCount) * (D'.vList.length + D'.edges.card + 1)
              ≤ 60 * (2 * q.size) * (3 * D'.size) :=
                Nat.mul_le_mul (Nat.mul_le_mul_left 60 h1) h3
            _ = 360 * (D'.size * q.size) := by ring
        have h6 : 431 ≤ (200 * K + 1040) * (D'.size * q.size) :=
          (Nat.le_mul_of_pos_right 431 hprod_pos).trans (Nat.mul_le_mul_right _ (by omega))
        have h7 : (2000 * K + 5000) * (D'.size * q.size) =
            (1800 * K + 3600) * (D'.size * q.size) + 360 * (D'.size * q.size) +
              (200 * K + 1040) * (D'.size * q.size) := by ring
        have hsI' := hsI
        have hd' := hgo.2.2.1
        dsimp only [K] at h4 h6 h7 ⊢; omega
      have hcast : ((si + dTrace : ℕ) : ℝ) ≤
          ((2000 * K + 5000 : ℕ) : ℝ) * ((D'.size : ℝ) * (q.size : ℝ)) := by
        exact_mod_cast hdel_le
      exact hcast.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity))

/-- **Theorem 6.1** (Casel & Schmid, Section 6.1):
`RPQ-Enum` can be solved dynamically in lexicographical order on the Word-RAM with
preprocessing time `O(|D₀|)`, single-update time `O(1)`, and worst-case delay `O(|D'| |q|)`. -/
theorem crossProductEnumTheorem {Sym : Type*} [Fintype Sym] [DecidableEq Sym] :
    ∃ E : RAMDynamicEnumerator,
      E.EnumeratesSortedDynamic (Sym := Sym) ∧
      E.HasDynamicBounds
        (fun (D₀ : AdjGraphDB Sym) (_ : RE Sym) ↦ (D₀.toGraphDB.graph.size : ℝ))
        (fun (_ : DynGraphDB Sym) (_ : RE Sym) ↦ (1 : ℝ))
        (fun (D' : DynGraphDB Sym) (q : RE Sym) ↦ (D'.size : ℝ) * (q.size : ℝ)) :=
  ⟨crossProductDynEnum, crossProductDynEnum_enumeratesSorted, crossProductDynEnum_hasBounds⟩

end

end Papers.arxiv_2101_01945
