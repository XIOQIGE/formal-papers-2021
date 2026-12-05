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

public import Papers.arxiv_2101_01945.NonEnumCheckUpper
public import Papers.arxiv_2101_01945.RAMEnum

import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 5.2 (Full Evaluation & Counting Upper Bound — Theorem 5.7)

Defines the Word-RAM output predicates `IsRPQEvalOutput` (`RPQ-Eval`) and `IsRPQCountOutput`
(`RPQ-Count`), provides the `O(1)`-overhead wrapper `countOfEvalWrap` transferring any upper bound
from `RPQ-Eval` to `RPQ-Count`, and proves **Theorem 5.7** (`crossProductUpperBoundEvalTheorem`):
`RPQ-Eval` and `RPQ-Count` are solvable in time `O(|V_D| |D| |q|)` on the Word-RAM.
-/

namespace Papers.arxiv_2101_01945

public section

/-! ### 1. Output Predicates for `RPQ-Eval` and `RPQ-Count` -/

/-- Output predicate for `RPQ-Eval`: banks `0` and `1` contain a duplicate-free list of all
`(u, v) ∈ D.rpqEvalNat q`. -/
@[expose] def IsRPQEvalOutput {Sym : Type*} [Fintype Sym] [DecidableEq Sym]
    (p : AdjGraphDB Sym × RE Sym) (out : RAMInput) : Prop :=
  RAMEnumerator.IsPairListOutput (p.1.rpqEvalNat p.2) out

/-- Output predicate for `RPQ-Count`: bank `0` has length `1` and entry `0` equals
`(D.rpqEvalNat q).card`. -/
@[expose] def IsRPQCountOutput {Sym : Type*} [Fintype Sym] [DecidableEq Sym]
    (p : AdjGraphDB Sym × RE Sym) (out : RAMInput) : Prop :=
  out.bankLen 0 = 1 ∧ out.read 0 0 = (p.1.rpqEvalNat p.2).card

/-- Turns any `RPQ-Eval` Word-RAM machine `M` into an `RPQ-Count` machine with `+2` extra steps. -/
@[expose] def countOfEvalWrap (M : WordRAM) : WordRAM where
  wExp := M.wExp + 2
  hwExp := by omega
  outBanks := 1
  outLenReg := fun _ ↦ M.prog.regBound + M.outLenReg 0 + 1
  outBank := fun _ ↦ 0
  prog :=
    .seq M.prog
      (.seq (.store (.lit 0) (.lit 0) (if 0 < M.outBanks then .reg (M.outLenReg 0) else .lit 0))
        (.assign (M.prog.regBound + M.outLenReg 0 + 1) (.lit 1)))

theorem countOfEvalWrap_spec {Sym : Type*} [Fintype Sym] [DecidableEq Sym] (M : WordRAM)
    (hM : M.Computes (encodeDBQuery (Sym := Sym)) IsRPQEvalOutput) :
    (countOfEvalWrap M).Computes (encodeDBQuery (Sym := Sym)) IsRPQCountOutput ∧
    ∀ p : AdjGraphDB Sym × RE Sym,
      (countOfEvalWrap M).time (encodeDBQuery p) = M.time (encodeDBQuery p) + 2 := by
  have hrun : ∀ (D : AdjGraphDB Sym) (q : RE Sym),
      let inp := encodeDBQuery (D, q)
      let r := M.runInit inp
      let cnt := if 0 < M.outBanks then r.1.regs (M.outLenReg 0) else 0
      (countOfEvalWrap M).runInit inp =
        ((r.1.setMem 0 0 cnt).setReg (M.prog.regBound + M.outLenReg 0 + 1) 1,
          r.2.1 + 2, max r.2.2 (max (max 0 (max 0 cnt)) 1)) := by
    intro D q
    set inp := encodeDBQuery (D, q)
    dsimp [-ne_eq, WordRAM.runInit_eq, countOfEvalWrap, RAMProg.exec_ite,
      RAMProg.exec_forRange, RAMProg.exec_whileFuel]
    rcases hp : M.prog.exec inp .init with ⟨stM, sM, mM⟩
    dsimp only
    by_cases h0 : 0 < M.outBanks <;>
      simp [h0]
  refine ⟨fun ⟨D, q⟩ ↦ ?_, fun ⟨D, q⟩ ↦ ?_⟩
  · set inp := encodeDBQuery (D, q)
    obtain ⟨hwb, hev⟩ := hM (D, q)
    have hcnt : (if 0 < M.outBanks then (M.runInit inp).1.regs (M.outLenReg 0) else 0) =
        (D.rpqEvalNat q).card := by
      have hlen0 := hev.1
      rw [WordRAM.evalRaw_eq, RAMInput.bankLen_eq] at hlen0
      exact hlen0
    have hcard_le : (D.rpqEvalNat q).card ≤ D.numVerts * D.numVerts := by
      have hsub : D.rpqEvalNat q ⊆
          (Finset.range D.numVerts) ×ˢ (Finset.range D.numVerts) := by
        intro ⟨u, v⟩ hmem
        rw [AdjGraphDB.mem_rpqEvalNat_iff] at hmem
        simp [Finset.mem_product, Finset.mem_range, hmem.1, hmem.2.1]
      exact (Finset.card_le_card hsub).trans (by simp)
    have hN_bd : D.numVerts ≤ inp.baseBound := by
      have hr00 : inp.read 0 0 = D.numVerts := by
        have hlt : inp.read 0 0 = (encodeAdjGraph D.toAdjSigmaGraph).read 0 0 := by
          simp [inp, encodeDBQuery_eq, encodeAdjGraph_eq]
        rw [hlt]
        exact (encodeAdjGraph_spec D.toAdjSigmaGraph).2.2.2.1
      rw [← hr00]; exact inp.read_le_baseBound 0 0
    have hr := hrun D q; dsimp only at hr
    change (countOfEvalWrap M).WordBounded inp ∧
      ((countOfEvalWrap M).evalRaw inp).bankLen 0 = 1 ∧
      ((countOfEvalWrap M).evalRaw inp).read 0 0 = (D.rpqEvalNat q).card
    change M.WordBounded inp at hwb
    refine ⟨?_, ?_, ?_⟩
    · rw [WordRAM.wordBounded_iff, WordRAM.maxWord_eq, WordRAM.time_eq, hr]; dsimp only
      rw [WordRAM.wordBounded_iff, WordRAM.maxWord_eq, WordRAM.time_eq] at hwb
      set Z' := inp.baseBound + (1 + ((M.runInit inp).2.1 + 2)) + 2
      have hZ4 : 4 ≤ Z' := by omega
      have hwb' : (M.runInit inp).2.2 ≤ Z' ^ (M.wExp + 2) :=
        hwb.trans ((Nat.pow_le_pow_left (by omega) M.wExp).trans
          (Nat.pow_le_pow_right (by omega) (by omega)))
      have hcnt_le : (if 0 < M.outBanks then (M.runInit inp).1.regs (M.outLenReg 0) else 0) ≤
          Z' ^ (M.wExp + 2) := by
        rw [hcnt]
        have hsq : D.numVerts * D.numVerts ≤ Z' ^ 2 := by
          calc D.numVerts * D.numVerts ≤ Z' * Z' := Nat.mul_le_mul (by omega) (by omega)
            _ = Z' ^ 2 := by ring
        exact hcard_le.trans (hsq.trans (Nat.pow_le_pow_right (by omega) (by omega)))
      have h1_le : 1 ≤ Z' ^ (M.wExp + 2) := Nat.one_le_pow _ _ (by omega)
      exact max_le hwb' (max_le (max_le (Nat.zero_le _) (max_le (Nat.zero_le _) hcnt_le)) h1_le)
    · rw [WordRAM.evalRaw_eq, hr]; simp [countOfEvalWrap]
    · rw [WordRAM.evalRaw_eq, hr]
      simp only [countOfEvalWrap, RAMInput.read_eq, RAMState.setReg_regs_self,
        RAMState.setReg_mem, RAMState.setMem_eq, Nat.zero_lt_one, and_self, ↓reduceIte]
      exact hcnt
  · rw [WordRAM.time_eq, WordRAM.time_eq, hrun D q]; dsimp only; omega

/-! ### 2. Product-Graph BFS Full Evaluation Algorithm (`rpqEvalProg`) -/

/-- Word-RAM program computing `RPQ-Eval` by building the product graph CSR `D × q` (banks `1, 2`)
and running `N` single-source BFS passes (one from each `(u, 0)`), emitting all reachable pairs
`(u, v)` in lexicographical order into output banks `12` and `13` (length in register `11`). -/
@[expose] def rpqEvalProg : RAMProg :=
  RAMProg.seqList
    [ buildProductCSRProg 0 1 2 3 4 5 10 3 4 5 6 7 8 1 2
    , .assign 11 (.lit 0)
    , .forRange 6 (.reg 0)
        (RAMProg.seqList
          [ .forRange 14 (.reg 4) (.store (.lit 9) (.reg 14) (.lit 0))
          , .assign 15 (.binOp .mul (.reg 6) (.reg 3))
          , .store (.lit 9) (.reg 15) (.lit 1)
          , .store (.lit 10) (.lit 0) (.reg 15)
          , .assign 7 (.lit 0)
          , .assign 8 (.lit 1)
          , bfsTagProg 4 7 8 20 1 2 9 10
          , .forRange 14 (.reg 0)
              (RAMProg.seqList
                [ .load 15 (.lit 9) (.binOp .add (.binOp .mul (.reg 14) (.reg 3)) (.lit 1))
                , .ite (.reg 15)
                    (RAMProg.seqList
                      [ .store (.lit 12) (.reg 11) (.reg 6)
                      , .store (.lit 13) (.reg 11) (.reg 14)
                      , .assign 11 (.binOp .add (.reg 11) (.lit 1))
                      ])
                    .skip
                ])
          ])
    ]

/-- Complete `WordRAM` machine for `RPQ-Eval` in `O(|V_D| |D| |q|)` time. -/
@[expose] def rpqEvalRAM : WordRAM where
  wExp := 3
  hwExp := by omega
  outBanks := 2
  outLenReg := fun _ ↦ 11
  outBank := fun b ↦ if b = 0 then 12 else 13
  prog := rpqEvalProg

theorem rpqEvalProg_spec {Sym : Type*} [Fintype Sym] [DecidableEq Sym]
    (D : AdjGraphDB Sym) (q : RE Sym) :
    let inp := encodeDBQuery (D, q)
    let (stF, steps, maxW) := rpqEvalProg.exec inp .init
    stF.regs 11 = (D.rpqEvalNat q).card ∧
    (∀ i < (D.rpqEvalNat q).card, ∀ j < (D.rpqEvalNat q).card, i < j →
      stF.mem 12 i < stF.mem 12 j ∨
        (stF.mem 12 i = stF.mem 12 j ∧ stF.mem 13 i < stF.mem 13 j)) ∧
    (∀ p : ℕ × ℕ, p ∈ D.rpqEvalNat q ↔
      ∃ i < (D.rpqEvalNat q).card, (stF.mem 12 i, stF.mem 13 i) = p) ∧
    steps ≤ 350 * (D.numVerts + 1) * (2 * q.nodeCount) *
      (D.numVerts + D.toGraphDB.edges.card) + 120 ∧
    maxW ≤ (inp.baseBound + (1 + steps) + 2) ^ 3 := by
  set inp := encodeDBQuery (D, q)
  set N := D.numVerts
  set K := Fintype.card Sym + 1
  set L := q.nodeCount
  set Q := 2 * L
  set E := D.toGraphDB.edges.card
  have hL_pos : 1 ≤ L := q.one_le_nodeCount
  have hQ_ge2 : 2 ≤ Q := by omega
  have hQ_pos : 0 < Q := by omega
  have hK_pos : 1 ≤ K := by omega
  -- Phase 1: build product graph CSR
  let bp := buildProductCSRProg 0 1 2 3 4 5 10 3 4 5 6 7 8 1 2
  have hbp := buildProductCSRProg_spec 0 1 2 3 4 5 10 3 4 5 6 7 8 1 2
    (by decide) (by omega) (by decide) D q .init
  rcases hpB : bp.exec inp .init with ⟨stB, sB, mB⟩
  dsimp only at hbp
  rw [show (buildProductCSRProg 0 1 2 3 4 5 10 3 4 5 6 7 8 1 2).exec inp .init =
    (stB, sB, mB) from hpB] at hbp
  dsimp only at hbp
  rcases hbp with ⟨hB_rN, hB_rK, hB_rL, hB_rQ, hB_rNQ, hB_Mprod, hB_off0, hB_offEnd, hB_mono,
    hB_dstLt, hB_edge, _, _, hsB, hmB⟩
  set Mprod := stB.regs 5
  let G : CSRGraph :=
    { numVerts := N * Q
      off := fun i ↦ stB.mem 1 i
      dst := fun k ↦ stB.mem 2 k
      hoff0 := hB_off0
      hmono := fun i hi ↦ hB_mono i hi
      hdst := fun k hk ↦ hB_dstLt k (hB_offEnd ▸ hk) }
  have hG_reaches : ∀ u v : Fin N,
      G.reaches (u.val * Q + 0) (v.val * Q + 1) ↔ (u, v) ∈ rpqEval D.toGraphDB q := fun u v ↦
    productCSR_reaches_iff_rpqEval D q G rfl (fun u₁ v₁ p₁ p₂ ↦ hB_edge u₁ v₁ p₁ p₂) u v
  -- Phase 2: outer loop over `u = 0 .. N - 1`
  let zeroBody : RAMProg := .store (.lit 9) (.reg 14) (.lit 0)
  let scanBody : RAMProg := RAMProg.seqList
    [ .load 15 (.lit 9) (.binOp .add (.binOp .mul (.reg 14) (.reg 3)) (.lit 1))
    , .ite (.reg 15)
        (RAMProg.seqList
          [ .store (.lit 12) (.reg 11) (.reg 6)
          , .store (.lit 13) (.reg 11) (.reg 14)
          , .assign 11 (.binOp .add (.reg 11) (.lit 1))
          ])
        .skip
    ]
  let uBody : RAMProg := RAMProg.seqList
    [ .forRange 14 (.reg 4) zeroBody
    , .assign 15 (.binOp .mul (.reg 6) (.reg 3))
    , .store (.lit 9) (.reg 15) (.lit 1)
    , .store (.lit 10) (.lit 0) (.reg 15)
    , .assign 7 (.lit 0)
    , .assign 8 (.lit 1)
    , bfsTagProg 4 7 8 20 1 2 9 10
    , .forRange 14 (.reg 0) scanBody
    ]
  set Btot := max (N * Q + Mprod + 20) (max (N * N + 20) 20)
  have hB_NQ : N * Q + Mprod + 20 ≤ Btot := le_max_left _ _
  have hB_NN : N * N + 20 ≤ Btot := (le_max_left _ _).trans (le_max_right _ _)
  have hB_20 : 20 ≤ Btot := (le_max_right _ _).trans (le_max_right _ _)
  let prefixSet (uLim vLim : ℕ) : Finset (ℕ × ℕ) :=
    (D.rpqEvalNat q).filter fun p ↦ p.1 < uLim ∨ (p.1 = uLim ∧ p.2 < vLim)
  have hpref_card_le : ∀ uLim vLim, (prefixSet uLim vLim).card ≤ N * N := fun uLim vLim ↦ by
    have hsub : prefixSet uLim vLim ⊆ (Finset.range N) ×ˢ (Finset.range N) := by
      intro ⟨a, b⟩ hm
      have h1 := (Finset.mem_filter.mp hm).1
      rw [AdjGraphDB.mem_rpqEvalNat_iff] at h1
      rcases h1 with ⟨ha, hb, _⟩
      exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr ha, Finset.mem_range.mpr hb⟩
    exact (Finset.card_le_card hsub).trans (by simp [Finset.card_product, Finset.card_range])
  let OuterInv (uLim : ℕ) (s : RAMState) : Prop :=
    s.regs 0 = N ∧ s.regs 3 = Q ∧ s.regs 4 = N * Q ∧ s.regs 5 = Mprod ∧
    (∀ a, s.mem 1 a = stB.mem 1 a) ∧
    (∀ a, s.mem 2 a = stB.mem 2 a) ∧
    s.regs 11 = (prefixSet uLim 0).card ∧
    (∀ i < s.regs 11, ∀ j < s.regs 11, i < j →
      s.mem 12 i < s.mem 12 j ∨ (s.mem 12 i = s.mem 12 j ∧ s.mem 13 i < s.mem 13 j)) ∧
    (∀ p : ℕ × ℕ, p ∈ prefixSet uLim 0 ↔ ∃ i < s.regs 11, (s.mem 12 i, s.mem 13 i) = p)
  have huLoop := RAMProg.execFor_inv 6 (uBody.exec inp) N OuterInv
    (fun _ ↦ 34 * (N * Q) + 19 * Mprod + 14 * N + 30) Btot
    (fun u hu s0 hs0 ↦ by
      rcases hs0 with ⟨hr0, hr3, hr4, hr5, hm1, hm2, hr11, hord, hmemP⟩
      have hN_pos : 0 < N := by omega
      have hQ_B : Q ≤ Btot := by
        have : Q ≤ N * Q := Nat.le_mul_of_pos_left Q hN_pos; omega
      have hN_B : N ≤ Btot := by
        have : N ≤ N * Q := Nat.le_mul_of_pos_right N hQ_pos; omega
      have huQ_lt : u * Q < N * Q := Nat.mul_lt_mul_of_pos_right hu hQ_pos
      -- Step A: zero bank 9 on `0 .. N * Q - 1`
      let ZInv (k : ℕ) (s : RAMState) : Prop :=
        s.regs 0 = N ∧ s.regs 3 = Q ∧ s.regs 4 = N * Q ∧ s.regs 5 = Mprod ∧
        s.regs 6 = u ∧ s.regs 11 = s0.regs 11 ∧
        (∀ a, s.mem 1 a = stB.mem 1 a) ∧ (∀ a, s.mem 2 a = stB.mem 2 a) ∧
        (∀ a, s.mem 12 a = s0.mem 12 a) ∧ (∀ a, s.mem 13 a = s0.mem 13 a) ∧
        (∀ a < k, s.mem 9 a = 0)
      have hz := RAMProg.execFor_inv 14 (zeroBody.exec inp) (N * Q) ZInv (fun _ ↦ 2) Btot
        (fun k hk s hs ↦ by
          rcases hs with ⟨h0, h3, h4, h5, h6, h11, m1, m2, m12, m13, m9⟩
          dsimp [-ne_eq, zeroBody, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
          simp only [RAMState.setReg_regs_self]
          refine ⟨⟨by simp [RAMState.setMem_regs, h0], by simp [RAMState.setMem_regs, h3],
            by simp [RAMState.setMem_regs, h4], by simp [RAMState.setMem_regs, h5],
            by simp [RAMState.setMem_regs, h6], by simp [RAMState.setMem_regs, h11],
            fun a ↦ by simp [RAMState.setMem_eq, m1 a], fun a ↦ by simp [RAMState.setMem_eq, m2 a],
            fun a ↦ by simp [RAMState.setMem_eq, m12 a], fun a ↦ by simp [RAMState.setMem_eq,
              m13 a],
            fun a ha ↦ ?_⟩, by omega, by repeat first | apply max_le | omega⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp ha with hlt | rfl
          · simp [RAMState.setMem_eq, show a ≠ k by omega, m9 a hlt]
          · simp [RAMState.setMem_eq])
        (s0.setReg 6 u)
        ⟨by simp [hr0], by simp [hr3], by simp [hr4], by simp [hr5], by simp, by simp,
          fun a ↦ by simp [hm1 a], fun a ↦ by simp [hm2 a], fun _ ↦ rfl, fun _ ↦ rfl,
          fun _ h ↦ by omega⟩
      rcases hpZ : RAMProg.execFor 14 (zeroBody.exec inp) (N * Q) 0 (s0.setReg 6 u) with
        ⟨stZ, sZ, mZ⟩
      rw [hpZ] at hz; dsimp only at hz
      rcases hz with ⟨⟨hZ0, hZ3, hZ4, hZ5, hZ6, hZ11, hZm1, hZm2, hZm12, hZm13, hZm9⟩, hsZ, hmZ⟩
      simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at hsZ
      have hmZ' : mZ ≤ Btot := hmZ.trans (max_le (by omega) le_rfl)
      -- Step B: seed single source `u * Q` and run `bfsTagProg`
      set stBfs0 : RAMState :=
        ((((stZ.setReg 15 (u * Q)).setMem 9 (u * Q) 1).setMem 10 0 (u * Q)).setReg 7 0).setReg 8 1
      have hBfs := bfsTagProg_spec 4 7 8 20 1 2 9 10 (by omega) (by omega) (by omega)
        (by decide) (by decide) (by decide) (by decide) G inp stBfs0 1
        (by simp [stBfs0, RAMState.setMem_regs, hZ4, G])
        (by simp [stBfs0])
        (by simp only [stBfs0, RAMState.setReg_regs_self, G]; omega)
        (fun i _ ↦ by simp [stBfs0, RAMState.setMem_eq, hZm1 i, G])
        (fun p _ ↦ by simp [stBfs0, RAMState.setMem_eq, hZm2 p, G])
        (fun x hx ↦ by
          simp only [stBfs0, RAMState.setReg_mem, RAMState.setMem_eq,
            show (9 : ℕ) ≠ 10 by decide, false_and, ↓reduceIte, true_and]
          split_ifs
          · exact le_rfl
          · rw [hZm9 x hx]; exact Nat.zero_le _)
        (fun i hi ↦ by
          simp only [stBfs0, RAMState.setReg_regs_self] at hi
          have hi0 : i = 0 := by omega
          subst hi0
          simp [stBfs0, RAMState.setMem_eq, G, huQ_lt])
        (fun i hi j hj hij ↦ by
          simp only [stBfs0, RAMState.setReg_regs_self] at hi hj; omega)
        (fun x hx hnz ↦ by
          simp only [stBfs0, RAMState.setReg_mem, RAMState.setMem_eq,
            show (9 : ℕ) ≠ 10 by decide, false_and, ↓reduceIte, true_and] at hnz
          split_ifs at hnz with hxeq
          · exact ⟨0, by simp [stBfs0], by simp [stBfs0, RAMState.setMem_eq, hxeq]⟩
          · rw [hZm9 x hx] at hnz; exact False.elim (hnz rfl))
      rcases hpT : (bfsTagProg 4 7 8 20 1 2 9 10).exec inp stBfs0 with ⟨stT, sT, mT⟩
      rw [hpT] at hBfs; dsimp only at hBfs
      rcases hBfs with ⟨hT_tag, hT_othB, hT_othR, hsT, hmT⟩
      have hmT' : mT ≤ Btot := hmT.trans (by
        have : G.numVerts = N * Q := rfl
        have : G.numEdges = Mprod := hB_offEnd
        repeat first | apply max_le | omega)
      have hT_r0 : stT.regs 0 = N :=
        (hT_othR 0 (by omega) (by decide) (by decide)).trans
          (by simp [stBfs0, RAMState.setMem_regs, hZ0])
      have hT_r3 : stT.regs 3 = Q :=
        (hT_othR 3 (by omega) (by decide) (by decide)).trans
          (by simp [stBfs0, RAMState.setMem_regs, hZ3])
      have hT_r4 : stT.regs 4 = N * Q :=
        (hT_othR 4 (by omega) (by decide) (by decide)).trans
          (by simp [stBfs0, RAMState.setMem_regs, hZ4])
      have hT_r5 : stT.regs 5 = Mprod :=
        (hT_othR 5 (by omega) (by decide) (by decide)).trans
          (by simp [stBfs0, RAMState.setMem_regs, hZ5])
      have hT_r6 : stT.regs 6 = u :=
        (hT_othR 6 (by omega) (by decide) (by decide)).trans
          (by simp [stBfs0, RAMState.setMem_regs, hZ6])
      have hT_r11 : stT.regs 11 = s0.regs 11 :=
        (hT_othR 11 (by omega) (by decide) (by decide)).trans
          (by simp [stBfs0, RAMState.setMem_regs, hZ11])
      have hT_m1 : ∀ a, stT.mem 1 a = stB.mem 1 a := fun a ↦
        (hT_othB 1 (by decide) (by decide) a).trans (by simp [stBfs0, RAMState.setMem_eq, hZm1 a])
      have hT_m2 : ∀ a, stT.mem 2 a = stB.mem 2 a := fun a ↦
        (hT_othB 2 (by decide) (by decide) a).trans (by simp [stBfs0, RAMState.setMem_eq, hZm2 a])
      have hT_m12 : ∀ a, stT.mem 12 a = s0.mem 12 a := fun a ↦
        (hT_othB 12 (by decide) (by decide) a).trans (by simp [stBfs0, RAMState.setMem_eq, hZm12 a])
      have hT_m13 : ∀ a, stT.mem 13 a = s0.mem 13 a := fun a ↦
        (hT_othB 13 (by decide) (by decide) a).trans (by simp [stBfs0, RAMState.setMem_eq, hZm13 a])
      have hT_reach : ∀ v : Fin N,
          stT.mem 9 (v.val * Q + 1) ≠ 0 ↔ (⟨u, hu⟩, v) ∈ rpqEval D.toGraphDB q := by
        intro v
        have hvQ1 : v.val * Q + 1 < G.numVerts := by
          dsimp only [G]
          calc v.val * Q + 1 < v.val * Q + Q := by omega
            _ = (v.val + 1) * Q := by ring
            _ ≤ N * Q := Nat.mul_le_mul_right Q v.isLt
        rw [(hT_tag (v.val * Q + 1) hvQ1).1, ← hG_reaches ⟨u, hu⟩ v]
        constructor
        · rintro ⟨src, hsrc, hnz, hreach⟩
          simp only [stBfs0, RAMState.setReg_mem, RAMState.setMem_eq,
            show (9 : ℕ) ≠ 10 by decide, false_and, ↓reduceIte, true_and] at hnz
          split_ifs at hnz with hseq
          · subst hseq; simpa using hreach
          · rw [hZm9 src hsrc] at hnz; exact False.elim (hnz rfl)
        · intro hreach
          exact ⟨u * Q, huQ_lt, by simp [stBfs0, RAMState.setMem_eq], by simpa using hreach⟩
      have hT_val_le : ∀ v : Fin N, stT.mem 9 (v.val * Q + 1) ≤ 1 := by
        intro v
        have hvQ1 : v.val * Q + 1 < G.numVerts := by
          dsimp only [G]
          calc v.val * Q + 1 < v.val * Q + Q := by omega
            _ = (v.val + 1) * Q := by ring
            _ ≤ N * Q := Nat.mul_le_mul_right Q v.isLt
        by_cases h0 : stT.mem 9 (v.val * Q + 1) = 0
        · omega
        · obtain ⟨src, hsrc, hseq, _⟩ := (hT_tag (v.val * Q + 1) hvQ1).2 h0
          rw [← hseq]
          simp only [stBfs0, RAMState.setReg_mem, RAMState.setMem_eq,
            show (9 : ℕ) ≠ 10 by decide, false_and, ↓reduceIte, true_and]
          split_ifs
          · exact le_rfl
          · rw [hZm9 src hsrc]; exact Nat.zero_le _
      -- Step C: scan `v = 0 .. N - 1` and emit `(u, v)` into banks `12, 13`
      let ScInv (vLim : ℕ) (s : RAMState) : Prop :=
        s.regs 0 = N ∧ s.regs 3 = Q ∧ s.regs 4 = N * Q ∧ s.regs 5 = Mprod ∧ s.regs 6 = u ∧
        (∀ a, s.mem 1 a = stB.mem 1 a) ∧ (∀ a, s.mem 2 a = stB.mem 2 a) ∧
        (∀ a, s.mem 9 a = stT.mem 9 a) ∧
        s.regs 11 = (prefixSet u vLim).card ∧
        (∀ i < s.regs 11, ∀ j < s.regs 11, i < j →
          s.mem 12 i < s.mem 12 j ∨ (s.mem 12 i = s.mem 12 j ∧ s.mem 13 i < s.mem 13 j)) ∧
        (∀ p : ℕ × ℕ, p ∈ prefixSet u vLim ↔ ∃ i < s.regs 11, (s.mem 12 i, s.mem 13 i) = p)
      have hScan := RAMProg.execFor_inv 14 (scanBody.exec inp) N ScInv (fun _ ↦ 12) Btot
        (fun v hv s hs ↦ by
          rcases hs with ⟨h0, h3, h4, h5, h6, m1, m2, m9, h11, hscOrd, hscMem⟩
          have hvQ1_lt : v * Q + 1 < N * Q := by
            calc v * Q + 1 < v * Q + Q := by omega
              _ = (v + 1) * Q := by ring
              _ ≤ N * Q := Nat.mul_le_mul_right Q hv
          have h11_le : s.regs 11 ≤ N * N := h11 ▸ hpref_card_le u v
          have htv_le : stT.mem 9 (v * Q + 1) ≤ 1 := hT_val_le ⟨v, hv⟩
          dsimp [-ne_eq, scanBody, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
          simp only [RAMState.setReg_regs_self,
            RAMState.setReg_regs_ne _ (by decide : (3 : ℕ) ≠ 14), h3, m9]
          by_cases htv0 : stT.mem 9 (v * Q + 1) = 0
          · simp only [htv0, ne_eq, not_true_eq_false, ↓reduceIte]
            have hset_eq : prefixSet u (v + 1) = prefixSet u v := by
              ext ⟨a, b⟩
              simp only [prefixSet, Finset.mem_filter]
              constructor
              · rintro ⟨hm, hcond⟩
                refine ⟨hm, ?_⟩
                rcases hcond with ha | ⟨rfl, hb⟩
                · exact Or.inl ha
                · by_cases hbv : b = v
                  · subst b
                    rw [AdjGraphDB.mem_rpqEvalNat_iff] at hm
                    obtain ⟨_, _, hmem_ev⟩ := hm
                    exact False.elim (((hT_reach ⟨v, hv⟩).mpr hmem_ev) htv0)
                  · exact Or.inr ⟨rfl, by omega⟩
              · rintro ⟨hm, hcond⟩
                refine ⟨hm, ?_⟩
                rcases hcond with ha | ⟨rfl, hb⟩
                · exact Or.inl ha
                · exact Or.inr ⟨rfl, by omega⟩
            refine ⟨⟨by simp [h0], by simp [h3], by simp [h4], by simp [h5], by simp [h6],
              fun a ↦ by simp [m1 a], fun a ↦ by simp [m2 a], fun a ↦ by simp [m9 a],
              by simp [h11, hset_eq],
              fun i hi j hj hij ↦ by
                simp only [RAMState.setReg_mem] at hi hj ⊢; exact hscOrd i hi j hj hij,
              fun p ↦ by rw [hset_eq, hscMem p]; simp⟩,
              by omega, by repeat first | apply max_le | omega⟩
          · simp only [htv0, ne_eq, not_false_eq_true, ↓reduceIte, RAMState.setReg_regs_self,
              RAMState.setReg_regs_ne _ (by decide : (11 : ℕ) ≠ 15),
              RAMState.setReg_regs_ne _ (by decide : (11 : ℕ) ≠ 14),
              RAMState.setReg_regs_ne _ (by decide : (6 : ℕ) ≠ 15),
              RAMState.setReg_regs_ne _ (by decide : (6 : ℕ) ≠ 14),
              RAMState.setReg_regs_ne _ (by decide : (14 : ℕ) ≠ 15), h6]
            have huv_mem : (u, v) ∈ D.rpqEvalNat q := by
              rw [AdjGraphDB.mem_rpqEvalNat_iff]
              exact ⟨hu, hv, (hT_reach ⟨v, hv⟩).mp htv0⟩
            have hnotin : (u, v) ∉ prefixSet u v := by
              simp [prefixSet]
            have hset_eq : prefixSet u (v + 1) = insert (u, v) (prefixSet u v) := by
              ext ⟨a, b⟩
              simp only [prefixSet, Finset.mem_insert, Finset.mem_filter, Prod.mk.injEq]
              constructor
              · rintro ⟨hm, ha | ⟨rfl, hb⟩⟩
                · exact Or.inr ⟨hm, Or.inl ha⟩
                · by_cases hbv : b = v
                  · exact Or.inl ⟨rfl, hbv⟩
                  · exact Or.inr ⟨hm, Or.inr ⟨rfl, by omega⟩⟩
              · rintro (⟨rfl, rfl⟩ | ⟨hm, ha | ⟨rfl, hb⟩⟩)
                · exact ⟨huv_mem, Or.inr ⟨rfl, by omega⟩⟩
                · exact ⟨hm, Or.inl ha⟩
                · exact ⟨hm, Or.inr ⟨rfl, by omega⟩⟩
            have hcard_succ : (prefixSet u (v + 1)).card = (prefixSet u v).card + 1 := by
              rw [hset_eq, Finset.card_insert_of_notMem hnotin]
            set c := s.regs 11
            refine ⟨⟨by simp [h0], by simp [h3], by simp [h4], by simp [h5], by simp [h6],
              fun a ↦ by simp [RAMState.setMem_eq, m1 a], fun a ↦ by simp [RAMState.setMem_eq,
                m2 a],
              fun a ↦ by simp [RAMState.setMem_eq, m9 a],
              by simp [c, h11, hcard_succ], ?_, ?_⟩, by omega,
              by repeat first | apply max_le | omega⟩
            · intro i hi j hj hij
              simp only [RAMState.setReg_regs_self] at hi hj
              by_cases hjc : j = c
              · subst hjc
                have hic : i < c := by omega
                have hpi : (s.mem 12 i, s.mem 13 i) ∈ prefixSet u v :=
                  (hscMem _).mpr ⟨i, hic, rfl⟩
                have hcond := (Finset.mem_filter.mp hpi).2
                simp only [RAMState.setReg_mem, RAMState.setMem_eq, show i ≠ c by omega,
                  and_false, ↓reduceIte, show (12 : ℕ) ≠ 13 by decide, false_and, true_and]
                exact hcond
              · have hjc' : j < c := by omega
                have hic' : i < c := by omega
                simp only [RAMState.setReg_mem, RAMState.setMem_eq, show i ≠ c by omega,
                  show j ≠ c by omega, and_false, ↓reduceIte, show (12 : ℕ) ≠ 13 by decide]
                exact hscOrd i hic' j hjc' hij
            · intro p
              rw [hset_eq, Finset.mem_insert, hscMem p]
              constructor
              · rintro (rfl | ⟨i, hi, hp⟩)
                · exact ⟨c, by simp, by simp [RAMState.setMem_eq]⟩
                · exact ⟨i, by simp; omega, by
                    simp [RAMState.setMem_eq, show i ≠ c by omega, hp]⟩
              · rintro ⟨i, hi, hp⟩
                simp only [RAMState.setReg_regs_self] at hi
                by_cases hic : i = c
                · subst hic; simp [RAMState.setMem_eq] at hp; exact Or.inl hp.symm
                · simp only [RAMState.setReg_mem, RAMState.setMem_eq, hic, and_false,
                  ↓reduceIte] at hp
                  exact Or.inr ⟨i, by omega, hp⟩)
        stT
        ⟨hT_r0, hT_r3, hT_r4, hT_r5, hT_r6, hT_m1, hT_m2, fun _ ↦ rfl,
          hT_r11.trans hr11,
          fun i hi j hj hij ↦ by
            rw [hT_r11] at hi hj; simp only [hT_m12, hT_m13]; exact hord i hi j hj hij,
          fun p ↦ by rw [hT_r11, hmemP p]; simp [hT_m12, hT_m13]⟩
      rcases hpSc : RAMProg.execFor 14 (scanBody.exec inp) N 0 stT with ⟨stSc, sSc, mSc⟩
      rw [hpSc] at hScan; dsimp only at hScan
      rcases hScan with ⟨⟨hSc0, hSc3, hSc4, hSc5, _, hScm1, hScm2, _, hSc11, hScOrd, hScMem⟩,
        hsSc, hmSc⟩
      simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at hsSc
      have hmSc' : mSc ≤ Btot := hmSc.trans (max_le (by omega) le_rfl)
      have hpref_next : prefixSet (u + 1) 0 = prefixSet u N := by
        ext ⟨a, b⟩
        simp only [prefixSet, Finset.mem_filter]
        constructor
        · rintro ⟨hm, ha | ⟨_, hb⟩⟩
          · by_cases hau : a = u
            · subst hau
              have hm' := (AdjGraphDB.mem_rpqEvalNat_iff D q a b).mp hm
              exact ⟨hm, Or.inr ⟨rfl, hm'.2.1⟩⟩
            · exact ⟨hm, Or.inl (by omega)⟩
          · omega
        · rintro ⟨hm, ha | ⟨rfl, hb⟩⟩
          · exact ⟨hm, Or.inl (by omega)⟩
          · exact ⟨hm, Or.inl (by omega)⟩
      -- Stitch the execution of `uBody`
      have huRun : uBody.exec inp (s0.setReg 6 u) =
          (stSc, sZ + sT + sSc + 8,
            max (max (N * Q) mZ)
              (max (max (u * Q) (max u Q))
                (max (max 9 (max (u * Q) 1))
                  (max (max 10 (max 0 (u * Q)))
                    (max 0 (max 1 (max mT (max N mSc)))))))) := by
        change (RAMProg.seq (.forRange 14 (.reg 4) zeroBody)
          (RAMProg.seq (.assign 15 (.binOp .mul (.reg 6) (.reg 3)))
            (RAMProg.seq (.store (.lit 9) (.reg 15) (.lit 1))
              (RAMProg.seq (.store (.lit 10) (.lit 0) (.reg 15))
                (RAMProg.seq (.assign 7 (.lit 0))
                  (RAMProg.seq (.assign 8 (.lit 1))
                    (RAMProg.seq (bfsTagProg 4 7 8 20 1 2 9 10)
                      (.forRange 14 (.reg 0) scanBody)))))))).exec inp (s0.setReg 6 u) = _
        dsimp [-ne_eq, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
        rw [RAMState.setReg_regs_ne _ (by decide : (4 : ℕ) ≠ 6), hr4, hpZ]
        dsimp only
        rw [hZ6, hZ3]
        simp only [RAMState.setReg_regs_self]
        rw [show ((((stZ.setReg 15 (u * Q)).setMem 9 (u * Q) 1).setMem 10 0 (u * Q)).setReg 7
            0).setReg 8 1 = stBfs0 from rfl, hpT]
        dsimp only
        rw [hT_r0, hpSc]
        exact Prod.ext rfl (Prod.ext (by dsimp only; omega) rfl)
      rw [huRun]; dsimp only
      have hTsteps : sT ≤ 30 * (N * Q) + 19 * Mprod + 15 := by
        have h1 : G.numVerts = N * Q := rfl
        have h2 : G.numEdges = Mprod := hB_offEnd
        omega
      refine ⟨⟨hSc0, hSc3, hSc4, hSc5, hScm1, hScm2, by rw [hpref_next]; exact hSc11,
        hScOrd, fun p ↦ by rw [hpref_next]; exact hScMem p⟩, by omega,
        by repeat first | apply max_le | exact hmZ' | exact hmT' | exact hmSc' | omega⟩)
    (stB.setReg 11 0)
    ⟨by rw [RAMState.setReg_regs_ne _ (by decide : (0 : ℕ) ≠ 11)]; exact hB_rN,
      by rw [RAMState.setReg_regs_ne _ (by decide : (3 : ℕ) ≠ 11)]; exact hB_rQ,
      by rw [RAMState.setReg_regs_ne _ (by decide : (4 : ℕ) ≠ 11)]; exact hB_rNQ,
      by rw [RAMState.setReg_regs_ne _ (by decide : (5 : ℕ) ≠ 11)],
      fun _ ↦ rfl, fun _ ↦ rfl,
      by
        have hempty : prefixSet 0 0 = ∅ := by ext ⟨a, b⟩; simp [prefixSet]
        simp [hempty],
      fun _ h ↦ by simp at h,
      fun ⟨a, b⟩ ↦ by simp [prefixSet]⟩
  rcases hpU : RAMProg.execFor 6 (uBody.exec inp) N 0 (stB.setReg 11 0) with ⟨stF, sU, mU⟩
  rw [hpU] at huLoop; dsimp only at huLoop
  rcases huLoop with ⟨⟨_, _, _, _, _, _, hF11, hFOrd, hFMem⟩, hsU, hmU⟩
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at hsU
  have hpref_all : prefixSet N 0 = D.rpqEvalNat q := by
    ext ⟨a, b⟩
    simp only [prefixSet, Finset.mem_filter]
    constructor
    · exact fun h ↦ h.1
    · intro hm
      have hm' := (AdjGraphDB.mem_rpqEvalNat_iff D q a b).mp hm
      exact ⟨hm, Or.inl hm'.1⟩
  have hrun : rpqEvalProg.exec inp .init =
      (stF, sB + 2 + sU, max mB (max 0 (max N mU))) := by
    change (RAMProg.seq (buildProductCSRProg 0 1 2 3 4 5 10 3 4 5 6 7 8 1 2)
      (RAMProg.seq (.assign 11 (.lit 0))
        (.forRange 6 (.reg 0) uBody))).exec inp .init = _
    dsimp [-ne_eq, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
    rw [show (buildProductCSRProg 0 1 2 3 4 5 10 3 4 5 6 7 8 1 2).exec inp .init =
      (stB, sB, mB) from hpB]
    dsimp only
    rw [RAMState.setReg_regs_ne _ (by decide : (0 : ℕ) ≠ 11), hB_rN, hpU]
    exact Prod.ext rfl (Prod.ext (by dsimp only; omega) rfl)
  dsimp only; rw [hrun]; dsimp only
  have hMprod_le : Mprod ≤ 2 * Q * (N + E) := by
    have := hB_Mprod; dsimp only [Mprod]; omega
  have hN_le_NQ : N ≤ N * Q := Nat.le_mul_of_pos_right N hQ_pos
  have hsteps_le : sB + 2 + sU ≤ 350 * (N + 1) * Q * (N + E) + 120 := by
    have hsU_le : sU ≤ N * (34 * (N * Q) + 19 * Mprod + 14 * N + 31) := by
      have : N + N * (34 * (N * Q) + 19 * Mprod + 14 * N + 30) =
          N * (34 * (N * Q) + 19 * Mprod + 14 * N + 31) := by ring
      omega
    have h31N : 31 * N ≤ 31 * (N + 1) * Q * (N + E) := by
      have h1 : N ≤ (N + 1) * Q * (N + E) := by
        have hb : 1 ≤ (N + 1) * Q := Nat.mul_pos (Nat.succ_pos N) hQ_pos
        calc N ≤ 1 * (N + E) := by omega
          _ ≤ (N + 1) * Q * (N + E) := Nat.mul_le_mul_right (N + E) hb
      have h2 := Nat.mul_le_mul_left 31 h1
      have h3 : 31 * ((N + 1) * Q * (N + E)) = 31 * (N + 1) * Q * (N + E) := by ring
      omega
    have hsB_le : sB ≤ 210 * (N + 1) * Q * (N + E) + 55 := by
      have h1 : Q * (N + E) ≤ (N + 1) * Q * (N + E) := by
        have : 1 * (Q * (N + E)) ≤ (N + 1) * (Q * (N + E)) :=
          Nat.mul_le_mul_right _ (Nat.succ_pos N)
        have h2 : (N + 1) * (Q * (N + E)) = (N + 1) * Q * (N + E) := by ring
        omega
      have h3 := Nat.mul_le_mul_left 210 h1
      have h4 : 210 * (Q * (N + E)) = 210 * Q * (N + E) := by ring
      have h5 : 210 * ((N + 1) * Q * (N + E)) = 210 * (N + 1) * Q * (N + E) := by ring
      have hsB' : sB ≤ 210 * Q * (N + E) + 55 := hsB
      omega
    have hinner90 : 34 * (N * Q) + 19 * Mprod + 14 * N + 31 ≤ 90 * Q * (N + E) + 31 := by
      have h1 : 19 * Mprod ≤ 38 * (Q * (N + E)) := by
        have hM' : Mprod ≤ 2 * (Q * (N + E)) := by
          have : 2 * Q * (N + E) = 2 * (Q * (N + E)) := by ring
          omega
        have := Nat.mul_le_mul_left 19 hM'
        omega
      have h2 : N * Q ≤ Q * (N + E) := by
        have : N * Q = Q * N := by ring
        rw [this]; exact Nat.mul_le_mul_left Q (by omega)
      have h3 : N ≤ Q * (N + E) := le_trans hN_le_NQ h2
      have h90 : 90 * Q * (N + E) = 90 * (Q * (N + E)) := by ring
      omega
    have hprod90 : N * (34 * (N * Q) + 19 * Mprod + 14 * N + 31) ≤
        N * (90 * Q * (N + E) + 31) := Nat.mul_le_mul_left N hinner90
    have h90_eq : N * (90 * Q * (N + E) + 31) = 90 * N * Q * (N + E) + 31 * N := by ring
    have h90_le : 90 * N * Q * (N + E) ≤ 90 * (N + 1) * Q * (N + E) := by
      have h1 : N * Q * (N + E) ≤ (N + 1) * Q * (N + E) :=
        Nat.mul_le_mul_right (N + E) (Nat.mul_le_mul_right Q (Nat.le_succ N))
      have h2 := Nat.mul_le_mul_left 90 h1
      have h3 : 90 * (N * Q * (N + E)) = 90 * N * Q * (N + E) := by ring
      have h4 : 90 * ((N + 1) * Q * (N + E)) = 90 * (N + 1) * Q * (N + E) := by ring
      omega
    have h350 : 210 * (N + 1) * Q * (N + E) + 90 * (N + 1) * Q * (N + E) +
        31 * (N + 1) * Q * (N + E) ≤ 350 * (N + 1) * Q * (N + E) := by
      have h1 : 210 * (N + 1) * Q * (N + E) + 90 * (N + 1) * Q * (N + E) +
          31 * (N + 1) * Q * (N + E) = 331 * ((N + 1) * Q * (N + E)) := by ring
      have h2 : 350 * (N + 1) * Q * (N + E) = 350 * ((N + 1) * Q * (N + E)) := by ring
      omega
    omega
  refine ⟨by rw [hF11, hpref_all],
    fun i hi j hj hij ↦ hFOrd i (by rw [hF11, hpref_all]; exact hi)
      j (by rw [hF11, hpref_all]; exact hj) hij,
    fun p ↦ by rw [← hpref_all, hFMem p, hF11, hpref_all],
    hsteps_le, ?_⟩
  -- Word-boundedness
  set Z := inp.baseBound + (1 + (sB + 2 + sU)) + 2
  have hAdj := encodeAdjGraph_spec D.toAdjSigmaGraph
  have hread0 : ∀ i, inp.read 0 i = (encodeAdjGraph D.toAdjSigmaGraph).read 0 i := fun i ↦ by
    simp [inp, encodeDBQuery_eq, RAMInput.read_eq, encodeAdjGraph_eq]
  have hNK_b : N * K + 1 ≤ inp.baseBound := by
    have hlen1 : inp.bankLen 1 = N * K + 1 := by
      have : inp.bankLen 1 = (encodeAdjGraph D.toAdjSigmaGraph).bankLen 1 := by
        simp [inp, encodeDBQuery_eq, encodeAdjGraph_eq]
      rw [this]; exact hAdj.2.1
    rw [← hlen1]; exact inp.bankLen_le_baseBound 1
  have hE_b : E ≤ inp.baseBound := by
    have hr02 : inp.read 0 2 = E := (hread0 2).trans hAdj.2.2.2.2.2.1
    rw [← hr02]; exact inp.read_le_baseBound 0 2
  have hK_b : K ≤ inp.baseBound := by
    have hr01 : inp.read 0 1 = K := (hread0 1).trans hAdj.2.2.2.2.1
    rw [← hr01]; exact inp.read_le_baseBound 0 1
  have hL_b : L ≤ inp.baseBound := by
    have hlen3 : inp.bankLen 3 = L := by
      simp [inp, encodeDBQuery_eq, RE.length_toPrefixTokens, L]
    rw [← hlen3]; exact inp.bankLen_le_baseBound 3
  have hN_b : N ≤ inp.baseBound := by
    have hr00 : inp.read 0 0 = N := (hread0 0).trans hAdj.2.2.2.1
    rw [← hr00]; exact inp.read_le_baseBound 0 0
  have hZ5 : 5 ≤ Z := by have := inp.two_le_baseBound; omega
  have hZ2_ge : 5 * Z ≤ Z ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right Z hZ5
  have hZ3_ge : 5 * Z ^ 2 ≤ Z ^ 3 := by
    rw [show Z ^ 3 = Z * Z ^ 2 by ring]; exact Nat.mul_le_mul_right (Z ^ 2) hZ5
  have hZ_le_Z3 : Z ≤ Z ^ 3 := by omega
  have hNK_Z : N * K + 1 ≤ Z := by omega
  have hK3_Z : K + 3 ≤ Z := by omega
  have hQ_Z : Q ≤ 2 * (Z - 5) := by omega
  have hNE_Z : N + E ≤ 2 * (Z - 5) := by omega
  have h2QNE : 2 * Q * (N + E) + Q + 2 ≤ Z ^ 3 := by
    by_cases hZ11 : 11 ≤ Z
    · have h1 : 2 * Q * (N + E) ≤ 8 * Z ^ 2 := by
        have hq : 2 * Q ≤ 4 * Z := by omega
        have hne : N + E ≤ 2 * Z := by omega
        have hm := Nat.mul_le_mul hq hne
        have heq : 4 * Z * (2 * Z) = 8 * Z ^ 2 := by ring
        omega
      have h11 : 11 * Z ^ 2 ≤ Z ^ 3 := by
        rw [show Z ^ 3 = Z * Z ^ 2 by ring]; exact Nat.mul_le_mul_right (Z ^ 2) hZ11
      omega
    · have hm : 2 * Q * (N + E) ≤ 4 * (Z - 5) * (2 * (Z - 5)) :=
        Nat.mul_le_mul (by omega : 2 * Q ≤ 4 * (Z - 5)) hNE_Z
      have heq : 4 * (Z - 5) * (2 * (Z - 5)) = 8 * ((Z - 5) * (Z - 5)) := by ring
      have hcube : 8 * ((Z - 5) * (Z - 5)) + 2 * (Z - 5) + 2 ≤ Z ^ 3 := by
        have : Z ≤ 10 := by omega
        interval_cases Z <;> decide
      omega
  have hmB_Z : mB ≤ Z ^ 3 := hmB.trans (by
    repeat' first | apply max_le | exact h2QNE | exact hNK_Z.trans hZ_le_Z3 |
      exact hK3_Z.trans hZ_le_Z3 | omega)
  have hBtot_Z : Btot ≤ Z ^ 3 := by
    have hNQ_le : N * Q ≤ 2 * Q * (N + E) := by
      have h1 : N * Q = Q * N := by ring
      rw [h1]; exact Nat.mul_le_mul (by omega : Q ≤ 2 * Q) (by omega : N ≤ N + E)
    have hNQ_Mp : N * Q + Mprod + 20 ≤ Z ^ 3 := by
      by_cases hZ25 : 25 ≤ Z
      · have h1 : 2 * Q * (N + E) ≤ 8 * Z ^ 2 := by
          have hm := Nat.mul_le_mul (by omega : 2 * Q ≤ 4 * Z) (by omega : N + E ≤ 2 * Z)
          have heq : 4 * Z * (2 * Z) = 8 * Z ^ 2 := by ring
          omega
        have h25 : 25 * Z ^ 2 ≤ Z ^ 3 := by
          rw [show Z ^ 3 = Z * Z ^ 2 by ring]; exact Nat.mul_le_mul_right (Z ^ 2) hZ25
        omega
      · have hm : 2 * Q * (N + E) ≤ 4 * (Z - 5) * (2 * (Z - 5)) :=
          Nat.mul_le_mul (by omega : 2 * Q ≤ 4 * (Z - 5)) hNE_Z
        have heq : 4 * (Z - 5) * (2 * (Z - 5)) = 8 * ((Z - 5) * (Z - 5)) := by ring
        have hcube : 16 * ((Z - 5) * (Z - 5)) + 20 ≤ Z ^ 3 := by
          have : Z ≤ 24 := by omega
          interval_cases Z <;> decide
        omega
    have hNN : N * N + 20 ≤ Z ^ 3 := by
      have h1 : N * N ≤ Z ^ 2 := by
        rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
      omega
    exact max_le hNQ_Mp (max_le hNN (by omega))
  have hmU_Z : mU ≤ Z ^ 3 := hmU.trans (max_le ((by omega : N ≤ Z).trans hZ_le_Z3) hBtot_Z)
  exact max_le hmB_Z (max_le (Nat.zero_le _) (max_le ((by omega : N ≤ Z).trans hZ_le_Z3) hmU_Z))

/-- `rpqEvalRAM` computes `IsRPQEvalOutput` in `O(|V_D| |D| |q|)` time (Theorem 5.7, Eval). -/
theorem rpqEvalRAM_spec (Sym : Type*) [Fintype Sym] [DecidableEq Sym] :
    rpqEvalRAM.Computes (encodeDBQuery (Sym := Sym)) IsRPQEvalOutput ∧
    rpqEvalRAM.RunsInTime (encodeDBQuery (Sym := Sym))
      (fun p ↦ (p.1.numVerts : ℝ) * (p.1.toGraphDB.graph.size : ℝ) * (p.2.size : ℝ)) := by
  refine ⟨fun ⟨D, q⟩ ↦ ?_, ?_⟩
  · have h := rpqEvalProg_spec D q
    rcases hp : rpqEvalProg.exec (encodeDBQuery (D, q)) .init with ⟨stF, sF, mF⟩
    dsimp only at h; rw [hp] at h; dsimp only at h
    rcases h with ⟨hcard, hord, hmem, _, hmW⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [WordRAM.wordBounded_iff, WordRAM.maxWord_eq, WordRAM.time_eq, WordRAM.runInit_eq,
        show rpqEvalRAM.prog = rpqEvalProg from rfl, hp]
      exact hmW
    · rw [WordRAM.evalRaw_eq, WordRAM.runInit_eq, show rpqEvalRAM.prog = rpqEvalProg from rfl, hp]
      simp [rpqEvalRAM, hcard]
    · rw [WordRAM.evalRaw_eq, WordRAM.runInit_eq, show rpqEvalRAM.prog = rpqEvalProg from rfl, hp]
      simp [rpqEvalRAM, hcard]
    · intro i hi j hj hij heq
      rw [WordRAM.evalRaw_eq, WordRAM.runInit_eq, show rpqEvalRAM.prog = rpqEvalProg from rfl, hp]
        at heq
      simp only [rpqEvalRAM, RAMInput.read_eq, hcard, hi, hj, show (0 : ℕ) < 2 by decide,
        show (1 : ℕ) < 2 by decide, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte, and_self,
        Prod.mk.injEq] at heq
      rcases Nat.lt_or_gt_of_ne hij with hlt | hgt
      · rcases hord i hi j hj hlt with h1 | ⟨_, h2⟩ <;> omega
      · rcases hord j hj i hi hgt with h1 | ⟨_, h2⟩ <;> omega
    · intro p
      rw [WordRAM.evalRaw_eq, WordRAM.runInit_eq, show rpqEvalRAM.prog = rpqEvalProg from rfl, hp]
      rw [hmem p]
      constructor
      · rintro ⟨i, hi, heq⟩
        exact ⟨i, hi, by
          simpa [rpqEvalRAM, RAMInput.read_eq, hcard, hi, show (0 : ℕ) < 2 by decide,
            show (1 : ℕ) < 2 by decide] using heq⟩
      · rintro ⟨i, hi, heq⟩
        exact ⟨i, hi, by
          simpa [rpqEvalRAM, RAMInput.read_eq, hcard, hi, show (0 : ℕ) < 2 by decide,
            show (1 : ℕ) < 2 by decide] using heq⟩
  · refine ⟨5721, by norm_num, fun ⟨D, q⟩ ↦ ?_⟩
    have h := rpqEvalProg_spec D q
    rcases hp : rpqEvalProg.exec (encodeDBQuery (D, q)) .init with ⟨stF, sF, mF⟩
    dsimp only at h; rw [hp] at h; dsimp only at h
    have htime : rpqEvalRAM.time (encodeDBQuery (D, q)) ≤
        350 * (D.numVerts + 1) * (2 * q.nodeCount) *
          (D.numVerts + D.toGraphDB.edges.card) + 121 := by
      rw [WordRAM.time_eq, WordRAM.runInit_eq, show rpqEvalRAM.prog = rpqEvalProg from rfl, hp]
      dsimp only; omega
    have hnc : q.nodeCount ≤ q.size := RE.nodeCount_le_size q
    have hszD : D.numVerts + D.toGraphDB.edges.card ≤ 2 * D.toGraphDB.graph.size := by
      have hv : D.numVerts ≤ D.toGraphDB.graph.size := by
        simpa [AdjGraphDB.toGraphDB_eq, AdjSigmaGraph.toSigmaGraph_eq] using
          D.toGraphDB.graph.card_verts_le_size
      have he : D.toGraphDB.edges.card ≤ D.toGraphDB.graph.size :=
        D.toGraphDB.graph.card_edges_le_size
      omega
    by_cases hN0 : D.numVerts = 0
    · -- When `N = 0`, `D` has 0 edges too, so `sF ≤ 120` and `time ≤ 121`!
      have hE0 : D.toGraphDB.edges.card = 0 := by
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro e _
        exact Fin.elim0 (hN0 ▸ e.1)
      have hnat : rpqEvalRAM.time (encodeDBQuery (D, q)) ≤ 121 := by
        have h1 : D.numVerts + D.toGraphDB.edges.card = 0 := by omega
        rw [h1] at htime; omega
      have hR : (rpqEvalRAM.time (encodeDBQuery (D, q)) : ℝ) ≤ 121 := by exact_mod_cast hnat
      have hge1 : (1 : ℝ) ≤ max 1 ((D.numVerts : ℝ) * (D.toGraphDB.graph.size : ℝ) *
          (q.size : ℝ)) := le_max_left _ _
      linarith
    · have hN1 : 1 ≤ D.numVerts := by omega
      have hNplus : D.numVerts + 1 ≤ 2 * D.numVerts := by omega
      have hprod : 350 * (D.numVerts + 1) * (2 * q.nodeCount) *
          (D.numVerts + D.toGraphDB.edges.card) ≤
          5600 * (D.numVerts * D.toGraphDB.graph.size * q.size) := by
        have h1 : 350 * (D.numVerts + 1) * (2 * q.nodeCount) ≤
            1400 * D.numVerts * q.size := by
          calc 350 * (D.numVerts + 1) * (2 * q.nodeCount)
              ≤ 350 * (2 * D.numVerts) * (2 * q.size) := by
                exact Nat.mul_le_mul (Nat.mul_le_mul_left 350 hNplus)
                  (Nat.mul_le_mul_left 2 hnc)
            _ = 1400 * D.numVerts * q.size := by ring
        calc 350 * (D.numVerts + 1) * (2 * q.nodeCount) *
              (D.numVerts + D.toGraphDB.edges.card)
            ≤ (1400 * D.numVerts * q.size) * (2 * D.toGraphDB.graph.size) :=
              Nat.mul_le_mul h1 hszD
          _ = 2800 * (D.numVerts * D.toGraphDB.graph.size * q.size) := by ring
          _ ≤ 5600 * (D.numVerts * D.toGraphDB.graph.size * q.size) := by omega
      have hnat : rpqEvalRAM.time (encodeDBQuery (D, q)) ≤
          5600 * (D.numVerts * D.toGraphDB.graph.size * q.size) + 121 := by omega
      have hR : (rpqEvalRAM.time (encodeDBQuery (D, q)) : ℝ) ≤
          5600 * ((D.numVerts : ℝ) * (D.toGraphDB.graph.size : ℝ) * (q.size : ℝ)) + 121 := by
        exact_mod_cast hnat
      have hge1 : (1 : ℝ) ≤ max 1 ((D.numVerts : ℝ) * (D.toGraphDB.graph.size : ℝ) *
          (q.size : ℝ)) := le_max_left _ _
      have hgeP : (D.numVerts : ℝ) * (D.toGraphDB.graph.size : ℝ) * (q.size : ℝ) ≤
          max 1 ((D.numVerts : ℝ) * (D.toGraphDB.graph.size : ℝ) * (q.size : ℝ)) :=
        le_max_right _ _
      linarith

/-- **Theorem 5.7** (Casel–Schmid, *crossProductUpperBoundEvalTheorem*):
Both `RPQ-Eval` and `RPQ-Count` can be solved in time `O(|V_D| |D| |q|)` on the Word-RAM. -/
theorem crossProductUpperBoundEvalTheorem (Sym : Type*) [Fintype Sym] [DecidableEq Sym] :
    (∃ M : WordRAM,
      M.Computes (encodeDBQuery (Sym := Sym)) IsRPQEvalOutput ∧
      M.RunsInTime (encodeDBQuery (Sym := Sym))
        (fun p ↦ (p.1.numVerts : ℝ) * (p.1.toGraphDB.graph.size : ℝ) * (p.2.size : ℝ))) ∧
    (∃ M : WordRAM,
      M.Computes (encodeDBQuery (Sym := Sym)) IsRPQCountOutput ∧
      M.RunsInTime (encodeDBQuery (Sym := Sym))
        (fun p ↦ (p.1.numVerts : ℝ) * (p.1.toGraphDB.graph.size : ℝ) * (p.2.size : ℝ))) := by
  have ⟨hEvalC, hEvalT⟩ := rpqEvalRAM_spec Sym
  refine ⟨⟨rpqEvalRAM, hEvalC, hEvalT⟩, ⟨countOfEvalWrap rpqEvalRAM, ?_, ?_⟩⟩
  · exact (countOfEvalWrap_spec rpqEvalRAM hEvalC).1
  · obtain ⟨C, hC, hb⟩ := hEvalT
    refine ⟨C + 2, by linarith, fun ⟨D, q⟩ ↦ ?_⟩
    have ht := (countOfEvalWrap_spec rpqEvalRAM hEvalC).2 (D, q)
    have hbd := hb (D, q)
    have hge1 : (1 : ℝ) ≤ max 1 ((D.numVerts : ℝ) * (D.toGraphDB.graph.size : ℝ) *
        (q.size : ℝ)) := le_max_left _ _
    have hR : ((countOfEvalWrap rpqEvalRAM).time (encodeDBQuery (D, q)) : ℝ) =
        (rpqEvalRAM.time (encodeDBQuery (D, q)) : ℝ) + 2 := by exact_mod_cast ht
    linarith

end

end Papers.arxiv_2101_01945
