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

public import Papers.arxiv_2101_01945.GraphKernels

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Lemma 2.2 (`reversalLemma`) and Multi-Source Tag-Propagating BFS (`bfsTagProg`)

This module builds on `GraphKernels` to provide:

1. **Lemma 2.2 (`reversalLemma`)**: `reverseGraphRAM` reversing any `AdjSigmaGraph` in `O(|G|)`.
2. Verified multi-source tag-propagating BFS `bfsTagProg` running in `O(N + M)` on any `CSRGraph`.
-/

public section

namespace Papers.arxiv_2101_01945

/-- Concrete `WordRAM` implementing Lemma 2.2 (`reversalLemma`): reverses any `AdjSigmaGraph`
given in canonical CSR format `encodeAdjGraph G` in time `O(|G|)` by bucket-encoding each
labeled arc `(u, c, v)` as `(u*K + c) → (v*K + c)`, invoking `reverseCSRProg`, and decoding
the reversed vertex index via integer division by `K`. -/
@[expose] def reverseGraphRAM : WordRAM :=
  { wExp := 3
    hwExp := by omega
    outBanks := 3
    outLenReg := fun b ↦ if b = 0 then 4 else if b = 1 then 5 else 2
    outBank := fun b ↦ if b = 0 then 0 else if b = 1 then 12 else 16
    prog := RAMProg.seqList
      [ .readIn 0 0 (.lit 0)  -- r0 = N
      , .readIn 1 0 (.lit 1)  -- r1 = K
      , .readIn 2 0 (.lit 2)  -- r2 = M
      , .assign 3 (.binOp .mul (.reg 0) (.reg 1)) -- r3 = N * K
      , .assign 4 (.lit 3)
      , .assign 5 (.binOp .add (.reg 3) (.lit 1))
      , .store (.lit 0) (.lit 0) (.reg 0)
      , .store (.lit 0) (.lit 1) (.reg 1)
      , .store (.lit 0) (.lit 2) (.reg 2)
      , -- Copy off[0..N*K] into bank 10
        .forRange 6 (.reg 5)
          (RAMProg.seqList
            [ .readIn 7 1 (.reg 6)
            , .store (.lit 10) (.reg 6) (.reg 7)
            ])
      , -- Copy dst as bucket-encoded target `v * K + c` into bank 11
        .forRange 6 (.reg 3)
          (RAMProg.seqList
            [ .assign 9 (.binOp .mod (.reg 6) (.reg 1))
            , .load 7 (.lit 10) (.reg 6)
            , .load 8 (.lit 10) (.binOp .add (.reg 6) (.lit 1))
            , .forRange 10 (.binOp .sub (.reg 8) (.reg 7))
                (RAMProg.seqList
                  [ .readIn 11 2 (.binOp .add (.reg 7) (.reg 10))
                  , .store (.lit 11) (.binOp .add (.reg 7) (.reg 10))
                      (.binOp .add (.binOp .mul (.reg 11) (.reg 1)) (.reg 9))
                  ])
            ])
      , -- Run verified 3-pass `reverseCSRProg` on banks 10, 11 → 12, 13 (scratch 14, 15)
        reverseCSRProg 3 20 10 11 12 13 14 15
      , -- Decode reversed vertex index `u = (u*K + c) / K` from bank 13 into bank 16
        .forRange 6 (.reg 2)
          (RAMProg.seqList
            [ .load 7 (.lit 13) (.reg 6)
            , .store (.lit 16) (.reg 6) (.binOp .div (.reg 7) (.reg 1))
            ])
      ] }

/-- Output predicate stating that `out : RAMInput` is a valid CSR representation of `G.reverse`. -/
@[expose] def IsReversedCSROutput {Sym : Type*} [Fintype Sym] [DecidableEq Sym]
    (G : AdjSigmaGraph Sym) (out : RAMInput) : Prop :=
  let K := Fintype.card Sym + 1
  let M := G.toSigmaGraph.edges.card
  out.bankLen 0 = 3 ∧ out.bankLen 1 = G.numVerts * K + 1 ∧ out.bankLen 2 = M ∧
  out.read 0 0 = G.numVerts ∧ out.read 0 1 = K ∧ out.read 0 2 = M ∧
  out.read 1 0 = 0 ∧ out.read 1 (G.numVerts * K) = M ∧
  (∀ idx < G.numVerts * K, out.read 1 idx ≤ out.read 1 (idx + 1)) ∧
  (∀ (v : Fin G.numVerts) (c : Fin K) (u : Fin G.numVerts),
    (v, optionCode.symm c, u) ∈ G.toSigmaGraph.reverse.edges ↔
      ∃ p, out.read 1 (v.val * K + c.val) ≤ p ∧
           p < out.read 1 (v.val * K + c.val + 1) ∧
           out.read 2 p = u.val)

/-- Execution summary for `reverseGraphRAM` (split out to keep kernel checking fast). -/
private theorem reverseGraphRAM_run_spec {Sym : Type*} [Fintype Sym] [DecidableEq Sym]
    (G : AdjSigmaGraph Sym) :
    let inp := encodeAdjGraph G
    let K := Fintype.card Sym + 1
    let N := G.numVerts
    let E := G.toSigmaGraph.edges.card
    ∃ (stE : RAMState) (GB GR : CSRGraph),
      reverseGraphRAM.WordBounded inp ∧
      reverseGraphRAM.time inp ≤ 45 * (N * K) + 50 * E + 80 ∧
      (reverseGraphRAM.runInit inp).1 = stE ∧
      stE.regs 4 = 3 ∧ stE.regs 5 = N * K + 1 ∧ stE.regs 2 = E ∧
      stE.mem 0 0 = N ∧ stE.mem 0 1 = K ∧ stE.mem 0 2 = E ∧
      (∀ i ≤ N * K, stE.mem 12 i = GR.off i) ∧
      (∀ p < E, stE.mem 16 p = GR.dst p / K) ∧
      GB.numVerts = N * K ∧ GB.numEdges = E ∧
      (∀ i ≤ N * K, GB.off i = inp.read 1 i) ∧
      (∀ idx < N * K, ∀ p, inp.read 1 idx ≤ p → p < inp.read 1 (idx + 1) →
        GB.dst p = inp.read 2 p * K + idx % K) ∧
      GR.numVerts = N * K ∧ GR.numEdges = E ∧
      (∀ u v, GR.hasEdge u v ↔ GB.hasEdge v u) := by
  have hspec := encodeAdjGraph_spec G
  rcases hspec with ⟨_, _, _, hN, hK, hM, hoff0, hoffEnd, hmono, hdst_lt, _, _,
    hbase_N, hbase_E, hbase_K⟩
  set inp := encodeAdjGraph G
  set K := Fintype.card Sym + 1
  set N := G.numVerts
  set E := G.toSigmaGraph.edges.card
  have hK_pos : 0 < K := Nat.succ_pos _
  set B := max (N * K + 1) (max E (max K 20))
  have hNK1_le : N * K + 1 ≤ B := le_max_left _ _
  have hE_le : E ≤ B := (le_max_left _ _).trans (le_max_right _ _)
  have hK_le : K ≤ B := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have h20_le : 20 ≤ B := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  -- Helper monotonicity lemma for `inp.read 1`
  have hmon_le : ∀ a b, a ≤ b → b ≤ N * K → inp.read 1 a ≤ inp.read 1 b := by
    intro a b hab hb
    have hgen : ∀ d, a + d ≤ N * K → inp.read 1 a ≤ inp.read 1 (a + d) := by
      intro d
      induction d with
      | zero => intro _; exact le_rfl
      | succ d ih => intro h; exact (ih (by omega)).trans (hmono (a + d) (by omega))
    have h1 := hgen (b - a) (by omega)
    have heq : a + (b - a) = b := by omega
    rw [heq] at h1
    exact h1
  -- Construct the (N*K)-vertex bucket CSRGraph `GB`
  let bucketSet : ℕ → Finset ℕ := fun p ↦
    (Finset.range (N * K)).filter (fun idx ↦ inp.read 1 idx ≤ p ∧ p < inp.read 1 (idx + 1))
  let GB : CSRGraph :=
    { numVerts := N * K
      off := fun i ↦ inp.read 1 i
      dst := fun p ↦
        if hne : (bucketSet p).Nonempty then inp.read 2 p * K + (bucketSet p).min' hne % K else 0
      hoff0 := hoff0
      hmono := hmono
      hdst := fun p hp ↦ by
        split_ifs with hne
        · have hlt := hdst_lt p (by rwa [hoffEnd] at hp)
          have hmod : (bucketSet p).min' hne % K < K := Nat.mod_lt _ hK_pos
          calc inp.read 2 p * K + (bucketSet p).min' hne % K
              < inp.read 2 p * K + K := by omega
            _ = (inp.read 2 p + 1) * K := by ring
            _ ≤ N * K := Nat.mul_le_mul_right K hlt
        · by_contra h0
          have h0' : N * K = 0 := by omega
          rw [h0', hoff0] at hp; omega }
  have hGB_edges : GB.numEdges = E := hoffEnd
  have hGB_dst_eq : ∀ idx < N * K, ∀ p, inp.read 1 idx ≤ p → p < inp.read 1 (idx + 1) →
      GB.dst p = inp.read 2 p * K + idx % K := by
    intro idx hidx p hp1 hp2
    have huniq : ∀ j < N * K, inp.read 1 j ≤ p → p < inp.read 1 (j + 1) → j = idx := by
      intro j hj h1 h2
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · have := hmon_le (j + 1) idx hlt (Nat.le_of_lt hidx); omega
      · have := hmon_le (idx + 1) j hgt (Nat.le_of_lt hj); omega
    dsimp only [GB]
    have hmem : idx ∈ bucketSet p := by
      simp only [bucketSet, Finset.mem_filter, Finset.mem_range]
      exact ⟨hidx, hp1, hp2⟩
    have hne : (bucketSet p).Nonempty := ⟨idx, hmem⟩
    simp only [hne, ↓reduceDIte]
    have hmin_mem := Finset.min'_mem (bucketSet p) hne
    simp only [bucketSet, Finset.mem_filter, Finset.mem_range] at hmin_mem
    rw [huniq _ hmin_mem.1 hmin_mem.2.1 hmin_mem.2.2]
  -- Initial header state after first 9 instructions
  set stA := (((((((((RAMState.init.setReg 0 N).setReg 1 K).setReg 2 E).setReg 3 (N * K)).setReg
    4 3).setReg 5 (N * K + 1)).setMem 0 0 N).setMem 0 1 K).setMem 0 2 E)
  -- Stage 1: Copy off[0..N*K] into bank 10
  let copyOffBody : RAMProg := RAMProg.seqList
    [ .readIn 7 1 (.reg 6), .store (.lit 10) (.reg 6) (.reg 7) ]
  rcases hpB : RAMProg.execFor 6 (copyOffBody.exec inp) (N * K + 1) 0 stA with ⟨stB, sB, mB⟩
  have hCopyOff :
      (∀ i < N * K + 1, stB.mem 10 i = inp.read 1 i) ∧
      (∀ b, b ≠ 10 → ∀ a, stB.mem b a = stA.mem b a) ∧
      (∀ r < 6, stB.regs r = stA.regs r) ∧
      sB ≤ 4 * (N * K + 1) ∧ mB ≤ B := by
    have h := RAMProg.execFor_inv 6 (copyOffBody.exec inp) (N * K + 1)
      (fun k s ↦ (∀ i < k, s.mem 10 i = inp.read 1 i) ∧
        (∀ b, b ≠ 10 → ∀ a, s.mem b a = stA.mem b a) ∧
        (∀ r < 6, s.regs r = stA.regs r))
      (fun _ ↦ 3) B (by
        intro i hi s ⟨h10, hoth, hreg⟩
        have hri_le : inp.read 1 i ≤ E := by
          rw [← hoffEnd]; exact hmon_le i (N * K) (by omega) le_rfl
        dsimp [-ne_eq, copyOffBody, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
        simp only [RAMState.setReg_regs_self,
          RAMState.setReg_regs_ne _ (by omega : (6 : ℕ) ≠ 7)]
        refine ⟨⟨fun j hj ↦ ?_, fun b hb a ↦ ?_, fun r hr ↦ ?_⟩, by omega, ?_⟩
        · simp only [RAMState.setMem_eq, RAMState.setReg_mem, true_and]
          split_ifs with heq
          · subst heq; rfl
          · exact h10 j (by omega)
        · simp only [RAMState.setMem_eq, RAMState.setReg_mem, hb, false_and, ↓reduceIte]
          exact hoth b hb a
        · simp only [RAMState.setReg_regs_ne _ (by omega : r ≠ 7),
            RAMState.setReg_regs_ne _ (by omega : r ≠ 6), hreg r hr]
        · repeat first
            | apply max_le
            | exact (by omega : _ ≤ N * K + 1).trans hNK1_le
            | exact (by omega : _ ≤ E).trans hE_le
            | exact (by omega : _ ≤ 20).trans h20_le)
      stA ⟨fun _ h ↦ by omega, fun _ _ _ ↦ rfl, fun _ _ ↦ rfl⟩
    rw [hpB] at h
    rcases h with ⟨⟨h1, h2, h3⟩, hs, hm⟩
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at hs
    exact ⟨h1, h2, h3, hs.trans (by omega), hm.trans (max_le hNK1_le le_rfl)⟩
  rcases hCopyOff with ⟨hB10, hBoth, hBreg, hsB, hmB⟩
  -- Stage 2: Copy dst as bucket-encoded target `v * K + c` into bank 11
  let inDstBody : RAMProg := RAMProg.seqList
    [ .readIn 11 2 (.binOp .add (.reg 7) (.reg 10))
    , .store (.lit 11) (.binOp .add (.reg 7) (.reg 10))
        (.binOp .add (.binOp .mul (.reg 11) (.reg 1)) (.reg 9))
    ]
  let copyDstBody : RAMProg := RAMProg.seqList
    [ .assign 9 (.binOp .mod (.reg 6) (.reg 1))
    , .load 7 (.lit 10) (.reg 6)
    , .load 8 (.lit 10) (.binOp .add (.reg 6) (.lit 1))
    , .forRange 10 (.binOp .sub (.reg 8) (.reg 7)) inDstBody
    ]
  rcases hpC : RAMProg.execFor 6 (copyDstBody.exec inp) (N * K) 0 stB with ⟨stC, sC, mC⟩
  have hCopyDst :
      (∀ p < E, stC.mem 11 p = GB.dst p) ∧
      (∀ b, b ≠ 11 → ∀ a, stC.mem b a = stB.mem b a) ∧
      (∀ r < 6, stC.regs r = stA.regs r) ∧
      sC ≤ 11 * (N * K) + 9 * E ∧ mC ≤ B := by
    have h := RAMProg.execFor_inv 6 (copyDstBody.exec inp) (N * K)
      (fun idx s ↦ (∀ p < inp.read 1 idx, s.mem 11 p = GB.dst p) ∧
        (∀ b, b ≠ 11 → ∀ a, s.mem b a = stB.mem b a) ∧
        (∀ r < 6, s.regs r = stA.regs r))
      (fun idx ↦ 10 + 9 * (inp.read 1 (idx + 1) - inp.read 1 idx)) B (by
        intro idx hidx s ⟨h11, hoth, hreg⟩
        have hr1 : s.regs 1 = K := by rw [hreg 1 (by omega)]; rfl
        have h10s : s.mem 10 idx = inp.read 1 idx := by
          rw [hoth 10 (by omega), hB10 idx (by omega)]
        have h10e : s.mem 10 (idx + 1) = inp.read 1 (idx + 1) := by
          rw [hoth 10 (by omega), hB10 (idx + 1) (by omega)]
        have hmonU := hmono idx hidx
        have he_le : inp.read 1 (idx + 1) ≤ E := by
          rw [← hGB_edges]; exact GB.off_le_numEdges (idx + 1) hidx
        set sa := (((s.setReg 6 idx).setReg 9 (idx % K)).setReg 7 (inp.read 1 idx)).setReg 8
          (inp.read 1 (idx + 1))
        have hIn := RAMProg.execFor_inv 10 (inDstBody.exec inp)
          (inp.read 1 (idx + 1) - inp.read 1 idx)
          (fun k t ↦ t.regs 1 = K ∧ t.regs 7 = inp.read 1 idx ∧ t.regs 9 = idx % K ∧
            (∀ p < inp.read 1 idx + k, t.mem 11 p = GB.dst p) ∧
            (∀ b, b ≠ 11 → ∀ a, t.mem b a = stB.mem b a) ∧
            (∀ r < 6, t.regs r = stA.regs r))
          (fun _ ↦ 7) B (by
            intro k hk t ⟨ht1, ht7, ht9, ht11, htoth, htreg⟩
            have hp_lt : inp.read 1 idx + k < E := by omega
            have hdv_lt : inp.read 2 (inp.read 1 idx + k) < N := hdst_lt _ hp_lt
            have hmod_lt : idx % K < K := Nat.mod_lt _ hK_pos
            have hval_lt : inp.read 2 (inp.read 1 idx + k) * K + idx % K < N * K := by
              calc inp.read 2 (inp.read 1 idx + k) * K + idx % K
                  < inp.read 2 (inp.read 1 idx + k) * K + K := by omega
                _ = (inp.read 2 (inp.read 1 idx + k) + 1) * K := by ring
                _ ≤ N * K := Nat.mul_le_mul_right K hdv_lt
            dsimp [-ne_eq, inDstBody, RAMProg.exec_ite, RAMProg.exec_forRange,
              RAMProg.exec_whileFuel]
            simp only [RAMState.setReg_regs_self,
              RAMState.setReg_regs_ne _ (by omega : (7 : ℕ) ≠ 10),
              RAMState.setReg_regs_ne _ (by omega : (7 : ℕ) ≠ 11),
              RAMState.setReg_regs_ne _ (by omega : (1 : ℕ) ≠ 10),
              RAMState.setReg_regs_ne _ (by omega : (1 : ℕ) ≠ 11),
              RAMState.setReg_regs_ne _ (by omega : (9 : ℕ) ≠ 10),
              RAMState.setReg_regs_ne _ (by omega : (9 : ℕ) ≠ 11),
              RAMState.setReg_regs_ne _ (by omega : (10 : ℕ) ≠ 11),
              ht1, ht7, ht9]
            refine ⟨⟨?_, ?_, ?_, fun p hp ↦ ?_, fun b hb a ↦ ?_, fun r hr ↦ ?_⟩,
              by omega, ?_⟩
            · simp
            · simp
            · simp
            · simp only [RAMState.setMem_eq, RAMState.setReg_mem, true_and]
              split_ifs with heq
              · subst heq
                exact (hGB_dst_eq idx hidx _ (by omega) (by omega)).symm
              · exact ht11 p (by omega)
            · simp only [RAMState.setMem_eq, RAMState.setReg_mem, hb, false_and, ↓reduceIte]
              exact htoth b hb a
            · simp only [RAMState.setReg_regs_ne _ (by omega : r ≠ 11),
                RAMState.setReg_regs_ne _ (by omega : r ≠ 10), htreg r hr]
            · have hdv_le : inp.read 2 (inp.read 1 idx + k) * K ≤ N * K := by omega
              have hdv_leN : inp.read 2 (inp.read 1 idx + k) ≤ N * K := by
                have : 1 ≤ K := hK_pos
                nlinarith
              repeat first
                | apply max_le
                | exact (by omega : _ ≤ N * K + 1).trans hNK1_le
                | exact (by omega : _ ≤ E).trans hE_le
                | exact (by omega : _ ≤ K).trans hK_le
                | exact (by omega : _ ≤ 20).trans h20_le)
          sa ⟨by simp only [sa, RAMState.setReg_regs_ne _ (by omega : (1 : ℕ) ≠ 8),
                RAMState.setReg_regs_ne _ (by omega : (1 : ℕ) ≠ 7),
                RAMState.setReg_regs_ne _ (by omega : (1 : ℕ) ≠ 9),
                RAMState.setReg_regs_ne _ (by omega : (1 : ℕ) ≠ 6), hr1],
            by simp only [sa, RAMState.setReg_regs_ne _ (by omega : (7 : ℕ) ≠ 8),
                RAMState.setReg_regs_self],
            by simp only [sa, RAMState.setReg_regs_ne _ (by omega : (9 : ℕ) ≠ 8),
                RAMState.setReg_regs_ne _ (by omega : (9 : ℕ) ≠ 7), RAMState.setReg_regs_self],
            fun p hp ↦ by simpa [sa] using h11 p (by omega),
            fun b hb a ↦ by simpa [sa] using hoth b hb a,
            fun r hr ↦ by
              simp only [sa, RAMState.setReg_regs_ne _ (by omega : r ≠ 8),
                RAMState.setReg_regs_ne _ (by omega : r ≠ 7),
                RAMState.setReg_regs_ne _ (by omega : r ≠ 9),
                RAMState.setReg_regs_ne _ (by omega : r ≠ 6), hreg r hr]⟩
        have hbodyC : copyDstBody.exec inp (s.setReg 6 idx) =
            let (stF, sF, mF) := RAMProg.execFor 10 (inDstBody.exec inp)
              (inp.read 1 (idx + 1) - inp.read 1 idx) 0 sa
            (stF, 2 + (1 + (2 + (2 + sF))),
              max (max (idx % K) (max idx K))
                (max (max (max 10 idx) (inp.read 1 idx))
                  (max (max (max 10 (max (idx + 1) (max idx 1))) (inp.read 1 (idx + 1)))
                    (max (max (inp.read 1 (idx + 1) - inp.read 1 idx)
                      (max (inp.read 1 (idx + 1)) (inp.read 1 idx))) mF)))) := by
          change (RAMProg.seq (.assign 9 (.binOp .mod (.reg 6) (.reg 1)))
            (RAMProg.seq (.load 7 (.lit 10) (.reg 6))
              (RAMProg.seq (.load 8 (.lit 10) (.binOp .add (.reg 6) (.lit 1)))
                (.forRange 10 (.binOp .sub (.reg 8) (.reg 7)) inDstBody)))).exec
            inp (s.setReg 6 idx) = _
          simp only [RAMProg.exec_assign,
            RAMProg.exec_load, RAMProg.exec_seq,
            RAMProg.exec_forRange, RAMExpr.eval_lit, RAMExpr.eval_reg,
            RAMExpr.eval_binOp, RAMExpr.ops_lit, RAMExpr.ops_reg,
            RAMExpr.ops_binOp, RAMExpr.maxVal_lit, RAMExpr.maxVal_reg,
            RAMExpr.maxVal_binOp, RAMBinOp.eval_def,
            RAMState.setReg_regs_self, RAMState.setReg_regs_ne _ (by omega : (1 : ℕ) ≠ 6),
            RAMState.setReg_regs_ne _ (by omega : (6 : ℕ) ≠ 9),
            RAMState.setReg_regs_ne _ (by omega : (6 : ℕ) ≠ 7),
            RAMState.setReg_regs_ne _ (by omega : (7 : ℕ) ≠ 8), RAMState.setReg_mem, hr1, h10s,
            h10e, Nat.add_zero, sa]
        rw [hbodyC]
        rcases hIn with ⟨⟨_, _, _, ht11', htoth', htreg'⟩, hs', hm'⟩
        refine ⟨⟨fun p hp ↦ ht11' p (by omega), htoth', htreg'⟩, ?_, ?_⟩
        · simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at hs'
          omega
        · have hmod_le : idx % K ≤ K := (Nat.mod_lt _ hK_pos).le
          have hm'' : (RAMProg.execFor 10 (inDstBody.exec inp)
              (inp.read 1 (idx + 1) - inp.read 1 idx) 0 sa).2.2 ≤ B :=
            hm'.trans (max_le ((by omega : _ ≤ E).trans hE_le) le_rfl)
          repeat first
            | apply max_le | exact hm''
            | exact (by omega : _ ≤ N * K + 1).trans hNK1_le
            | exact (by omega : _ ≤ E).trans hE_le
            | exact (by omega : _ ≤ K).trans hK_le
            | exact (by omega : _ ≤ 20).trans h20_le)
      stB ⟨fun p hp ↦ by rw [hoff0] at hp; omega, fun _ _ _ ↦ rfl, hBreg⟩
    rw [hpC] at h
    rcases h with ⟨⟨h1, h2, h3⟩, hs, hm⟩
    have hsumC : ∑ idx ∈ Finset.range (N * K),
        (10 + 9 * (inp.read 1 (idx + 1) - inp.read 1 idx)) = 10 * (N * K) + 9 * E := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul,
        ← Finset.mul_sum, mul_comm (N * K) 10]
      have hdeg := GB.sum_outDeg
      rw [hGB_edges] at hdeg
      simpa [GB] using congrArg (fun x ↦ 10 * (N * K) + 9 * x) hdeg
    rw [hsumC] at hs
    rw [hoffEnd] at h1
    exact ⟨h1, h2, h3, hs.trans (by omega), hm.trans (max_le ((by omega : N * K ≤ N * K + 1).trans
      hNK1_le) le_rfl)⟩
  rcases hCopyDst with ⟨hC11, hCoth, hCreg, hsC, hmC⟩
  -- Stage 3: Apply reverseCSRProg_spec on stC
  let revP := reverseCSRProg 3 20 10 11 12 13 14 15
  rcases hpD : revP.exec inp stC with ⟨stD, sD, mD⟩
  have hRev :
      (∃ GR : CSRGraph,
        GR.numVerts = GB.numVerts ∧
        GR.numEdges = GB.numEdges ∧
        (∀ i ≤ GB.numVerts, stD.mem 12 i = GR.off i) ∧
        (∀ p < GB.numEdges, stD.mem 13 p = GR.dst p) ∧
        (∀ u v, GR.hasEdge u v ↔ GB.hasEdge v u)) ∧
      (∀ b, b ≠ 12 → b ≠ 13 → b ≠ 14 → b ≠ 15 → ∀ a, stD.mem b a = stC.mem b a) ∧
      (∀ r < 20, stD.regs r = stC.regs r) ∧
      sD ≤ 30 * GB.numVerts + 30 * GB.numEdges + 30 ∧
      mD ≤ max (max GB.numVerts GB.numEdges)
        (max 10 (max 11 (max 12 (max 13 (max 14 (max 15 1)))))) := by
    have h := reverseCSRProg_spec 3 20 10 11 12 13 14 15 (by omega)
      (by decide) GB inp stC
      (by rw [hCreg 3 (by omega)]; rfl)
      (fun i hi ↦ by dsimp only [GB] at hi; rw [hCoth 10 (by omega), hB10 i (by omega)])
      (fun p hp ↦ hC11 p (by rwa [← hGB_edges]))
      (fun v _ ↦ by
        rw [hCoth 14 (by omega), hBoth 14 (by omega)]
        simp [stA, RAMState.setMem_eq, RAMState.init_eq])
    have hpD' : (reverseCSRProg 3 20 10 11 12 13 14 15).exec inp stC = (stD, sD, mD) := hpD
    rw [hpD'] at h
    exact h
  rcases hRev with ⟨⟨GR, hGR_V, hGR_E, hD12, hD13, hGR_edge⟩, hDoth, hDreg, hsD, hmD⟩
  -- Stage 4: Decode reversed vertex index `u = (u*K + c) / K` into bank 16
  let decBody : RAMProg := RAMProg.seqList
    [ .load 7 (.lit 13) (.reg 6)
    , .store (.lit 16) (.reg 6) (.binOp .div (.reg 7) (.reg 1))
    ]
  rcases hpE : RAMProg.execFor 6 (decBody.exec inp) E 0 stD with ⟨stE, sE, mE⟩
  have hDec :
      (∀ p < E, stE.mem 16 p = GR.dst p / K) ∧
      (∀ b, b ≠ 16 → ∀ a, stE.mem b a = stD.mem b a) ∧
      (∀ r < 6, stE.regs r = stA.regs r) ∧
      sE ≤ 5 * E ∧ mE ≤ B := by
    have h := RAMProg.execFor_inv 6 (decBody.exec inp) E
      (fun k s ↦ (∀ p < k, s.mem 16 p = GR.dst p / K) ∧
        (∀ b, b ≠ 16 → ∀ a, s.mem b a = stD.mem b a) ∧
        (∀ r < 6, s.regs r = stA.regs r))
      (fun _ ↦ 4) B (by
        intro p hp s ⟨h16, hoth, hreg⟩
        have hr1 : s.regs 1 = K := by rw [hreg 1 (by omega)]; rfl
        have h13p : s.mem 13 p = GR.dst p := by
          rw [hoth 13 (by omega), hD13 p (by rwa [hGB_edges])]
        have hdst_lt_p : GR.dst p < N * K := by
          change GR.dst p < GB.numVerts
          rw [← hGR_V]; exact GR.hdst p (by change p < GR.numEdges; rwa [hGR_E, hGB_edges])
        dsimp [-ne_eq, decBody, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
        simp only [RAMState.setReg_regs_self,
          RAMState.setReg_regs_ne _ (by omega : (1 : ℕ) ≠ 6),
          RAMState.setReg_regs_ne _ (by omega : (1 : ℕ) ≠ 7),
          RAMState.setReg_regs_ne _ (by omega : (6 : ℕ) ≠ 7),
          hr1, h13p]
        refine ⟨⟨fun q hq ↦ ?_, fun b hb a ↦ ?_, fun r hr ↦ ?_⟩, by omega, ?_⟩
        · simp only [RAMState.setMem_eq, true_and]
          split_ifs with heq
          · subst heq; rfl
          · exact h16 q (by omega)
        · simp only [RAMState.setMem_eq, hb, false_and, ↓reduceIte]
          exact hoth b hb a
        · simp only [RAMState.setReg_regs_ne _ (by omega : r ≠ 7),
            RAMState.setReg_regs_ne _ (by omega : r ≠ 6), hreg r hr]
        · have hdiv_le : GR.dst p / K ≤ GR.dst p := Nat.div_le_self _ _
          repeat first
            | apply max_le
            | exact (by omega : _ ≤ N * K + 1).trans hNK1_le
            | exact (by omega : _ ≤ E).trans hE_le
            | exact (by omega : _ ≤ K).trans hK_le
            | exact (by omega : _ ≤ 20).trans h20_le)
      stD ⟨fun _ h ↦ by omega, fun _ _ _ ↦ rfl,
        fun r hr ↦ (hDreg r (by omega)).trans (hCreg r hr)⟩
    rw [hpE] at h
    rcases h with ⟨⟨h1, h2, h3⟩, hs, hm⟩
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at hs
    exact ⟨h1, h2, h3, hs.trans (by omega), hm.trans (max_le hE_le le_rfl)⟩
  rcases hDec with ⟨hE16, hEoth, hEreg, hsE, hmE⟩
  -- Connect reverseGraphRAM.runInit inp to (stE, steps, maxW)
  have hBreg3 : stB.regs 3 = N * K := by rw [hBreg 3 (by omega)]; rfl
  have hDreg2 : stD.regs 2 = E := by rw [hDreg 2 (by omega), hCreg 2 (by omega)]; rfl
  have hrun : reverseGraphRAM.runInit inp =
      (stE, 11 + ((1 + sB) + ((1 + sC) + (sD + (1 + sE)))),
        max (max N (max (max 1 K) (max (max 2 E) (max (max (N * K) (max N K))
          (max 3 (max (max (N * K + 1) (max (N * K) 1))
            (max N (max (max 1 K) (max 2 E)))))))))
          (max (max (N * K + 1) mB) (max (max (N * K) mC) (max mD (max E mE))))) := by
    change (RAMProg.seq (.readIn 0 0 (.lit 0))
      (RAMProg.seq (.readIn 1 0 (.lit 1))
        (RAMProg.seq (.readIn 2 0 (.lit 2))
          (RAMProg.seq (.assign 3 (.binOp .mul (.reg 0) (.reg 1)))
            (RAMProg.seq (.assign 4 (.lit 3))
              (RAMProg.seq (.assign 5 (.binOp .add (.reg 3) (.lit 1)))
                (RAMProg.seq (.store (.lit 0) (.lit 0) (.reg 0))
                  (RAMProg.seq (.store (.lit 0) (.lit 1) (.reg 1))
                    (RAMProg.seq (.store (.lit 0) (.lit 2) (.reg 2))
                      (RAMProg.seq (.forRange 6 (.reg 5) copyOffBody)
                        (RAMProg.seq (.forRange 6 (.reg 3) copyDstBody)
                          (RAMProg.seq revP
                            (.forRange 6 (.reg 2) decBody))))))))))))).exec inp .init = _
    simp only [RAMProg.exec_assign, RAMProg.exec_readIn,
      RAMProg.exec_store, RAMProg.exec_seq, RAMProg.exec_forRange,
      RAMExpr.eval_lit, RAMExpr.eval_reg,
      RAMExpr.eval_binOp, RAMExpr.ops_lit, RAMExpr.ops_reg,
      RAMExpr.ops_binOp, RAMExpr.maxVal_lit, RAMExpr.maxVal_reg,
      RAMExpr.maxVal_binOp, RAMBinOp.eval_def, RAMState.setMem_regs, RAMState.setReg_regs_self,
      RAMState.setReg_regs_ne _ (by omega : (0 : ℕ) ≠ 1),
      RAMState.setReg_regs_ne _ (by omega : (0 : ℕ) ≠ 2),
      RAMState.setReg_regs_ne _ (by omega : (0 : ℕ) ≠ 3),
      RAMState.setReg_regs_ne _ (by omega : (0 : ℕ) ≠ 4),
      RAMState.setReg_regs_ne _ (by omega : (0 : ℕ) ≠ 5),
      RAMState.setReg_regs_ne _ (by omega : (1 : ℕ) ≠ 2),
      RAMState.setReg_regs_ne _ (by omega : (1 : ℕ) ≠ 3),
      RAMState.setReg_regs_ne _ (by omega : (1 : ℕ) ≠ 4),
      RAMState.setReg_regs_ne _ (by omega : (1 : ℕ) ≠ 5),
      RAMState.setReg_regs_ne _ (by omega : (2 : ℕ) ≠ 3),
      RAMState.setReg_regs_ne _ (by omega : (2 : ℕ) ≠ 4),
      RAMState.setReg_regs_ne _ (by omega : (2 : ℕ) ≠ 5),
      RAMState.setReg_regs_ne _ (by omega : (3 : ℕ) ≠ 4), hN, hK, hM]
    rw [show (((((((((RAMState.init.setReg 0 N).setReg 1 K).setReg 2 E).setReg 3 (N * K)).setReg
      4 3).setReg 5 (N * K + 1)).setMem 0 0 N).setMem 0 1 K).setMem 0 2 E) = stA from rfl]
    rw [hpB]; dsimp only; rw [hBreg3, hpC]; dsimp only; rw [hpD]; dsimp only
    rw [hDreg2, hpE]; dsimp only
    simp only [Nat.add_zero, Nat.zero_max]
    refine Prod.ext rfl (Prod.ext (by ring) ?_)
    simp only [max_assoc]
  -- Extract step bound first
  have htime_nat : reverseGraphRAM.time inp ≤ 45 * (N * K) + 50 * E + 80 := by
    rw [WordRAM.time_eq, hrun]
    dsimp only
    rw [hGB_edges] at hsD
    have hsD' : sD ≤ 30 * (N * K) + 30 * E + 30 := hsD
    omega
  have hwb : reverseGraphRAM.WordBounded inp := by
    have hNK_le : N * K ≤ B := (Nat.le_succ _).trans hNK1_le
    have h1_le : 1 ≤ B := (by decide : 1 ≤ 20).trans h20_le
    have h2_le : 2 ≤ B := (by decide : 2 ≤ 20).trans h20_le
    have h3_le : 3 ≤ B := (by decide : 3 ≤ 20).trans h20_le
    have hmD' : mD ≤ B := hmD.trans (by
      rw [hGB_edges]
      exact max_le (max_le hNK_le hE_le)
        ((by decide : max 10 (max 11 (max 12 (max 13 (max 14 (max 15 1))))) ≤ 20).trans h20_le))
    have hN_le : N ≤ B := by
      have hN_le_NK : N ≤ N * K := by
        calc N = N * 1 := (Nat.mul_one N).symm
          _ ≤ N * K := Nat.mul_le_mul_left N hK_pos
      exact hN_le_NK.trans hNK_le
    have hmw_le : reverseGraphRAM.maxWord inp ≤ B := by
      rw [WordRAM.maxWord_eq, hrun]
      dsimp only
      repeat first
        | apply max_le | exact hmB | exact hmC | exact hmD' | exact hmE
        | exact hNK1_le | exact hNK_le | exact hN_le | exact hE_le | exact hK_le
        | exact h1_le | exact h2_le | exact h3_le
    have h20 : 20 ≤ (inp.baseBound + reverseGraphRAM.time inp + 2) ^ 3 := by
      have hge3 : 3 ≤ inp.baseBound + reverseGraphRAM.time inp + 2 := by
        have := reverseGraphRAM.one_le_time inp; omega
      calc 20 ≤ 3 ^ 3 := by decide
        _ ≤ (inp.baseBound + reverseGraphRAM.time inp + 2) ^ 3 := Nat.pow_le_pow_left hge3 3
    have hlin : ∀ z, z ≤ inp.baseBound →
        z ≤ (inp.baseBound + reverseGraphRAM.time inp + 2) ^ 3 := fun z hz ↦
      hz.trans ((by omega : inp.baseBound ≤ inp.baseBound + reverseGraphRAM.time inp + 2).trans
        (Nat.le_self_pow (by decide) _))
    exact hmw_le.trans (max_le (hlin _ hbase_N) (max_le (hlin _ hbase_E)
      (max_le (hlin _ hbase_K) h20)))
  have hrun_st : (reverseGraphRAM.runInit inp).1 = stE := by rw [hrun]
  have hr0 : stE.regs 4 = 3 := by rw [hEreg 4 (by omega)]; rfl
  have hr1 : stE.regs 5 = N * K + 1 := by rw [hEreg 5 (by omega)]; rfl
  have hr2 : stE.regs 2 = E := by rw [hEreg 2 (by omega)]; rfl
  have hmem0 : ∀ i, stE.mem 0 i = stA.mem 0 i := fun i ↦ by
    rw [hEoth 0 (by omega), hDoth 0 (by omega) (by omega) (by omega) (by omega),
      hCoth 0 (by omega), hBoth 0 (by omega)]
  have hmem12 : ∀ i ≤ N * K, stE.mem 12 i = GR.off i := fun i hi ↦ by
    rw [hEoth 12 (by omega), hD12 i hi]
  exact ⟨stE, GB, GR, hwb, htime_nat, hrun_st, hr0, hr1, hr2,
    by simp [hmem0, stA, RAMState.setMem_eq]; rfl,
    by simp [hmem0, stA, RAMState.setMem_eq],
    by simp [hmem0, stA, RAMState.setMem_eq],
    hmem12, hE16, rfl, hGB_edges, fun _ _ ↦ rfl, hGB_dst_eq, hGR_V, hGR_E.trans hGB_edges, hGR_edge⟩

/-- Combined correctness, word-boundedness, and linear time bound for `reverseGraphRAM`. -/
theorem reverseGraphRAM_spec {Sym : Type*} [Fintype Sym] [DecidableEq Sym]
    (G : AdjSigmaGraph Sym) :
    let inp := encodeAdjGraph G
    let K := Fintype.card Sym + 1
    reverseGraphRAM.WordBounded inp ∧
    IsReversedCSROutput G (reverseGraphRAM.evalRaw inp) ∧
    reverseGraphRAM.time inp ≤
      45 * (G.numVerts * K) + 50 * G.toSigmaGraph.edges.card + 80 := by
  have hmem_iff := (encodeAdjGraph_spec G).2.2.2.2.2.2.2.2.2.2.2.1
  rcases reverseGraphRAM_run_spec G with
    ⟨stE, GB, GR, hwb, htime_nat, hrun_st, hr0, hr1, hr2, hm00, hm01, hm02,
     hmem12, hE16, hGB_V, _, hGB_off, hGB_dst_eq, hGR_V, hGR_E, hGR_edge⟩
  set inp := encodeAdjGraph G
  set K := Fintype.card Sym + 1
  set N := G.numVerts
  set E := G.toSigmaGraph.edges.card
  have hK_pos : 0 < K := Nat.succ_pos _
  refine ⟨hwb, ?_, htime_nat⟩
  have heval_eq : reverseGraphRAM.evalRaw inp =
      { numBanks := 3
        len := fun b ↦ if b = 0 then 3 else if b = 1 then N * K + 1 else E
        data := fun b i ↦ stE.mem (if b = 0 then 0 else if b = 1 then 12 else 16) i } := by
    rw [WordRAM.evalRaw_eq, hrun_st]
    refine congrArg₂ (RAMInput.mk 3) ?_ rfl
    funext b
    dsimp only [reverseGraphRAM]
    split_ifs <;> simp only [hr0, hr1, hr2]
  dsimp only [IsReversedCSROutput]
  rw [heval_eq]
  change (3 = 3 ∧ N * K + 1 = N * K + 1 ∧ E = E ∧
    _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _)
  refine ⟨rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [hm00]; rfl
  · simp [hm01]; rfl
  · simp [hm02]; rfl
  · simp [hmem12 0 (Nat.zero_le _), GR.hoff0]
  · simp only [RAMInput.read_eq, show (1 : ℕ) < 3 by omega,
      show G.numVerts * (Fintype.card Sym + 1) < N * K + 1 from Nat.lt_succ_self (N * K),
      true_and, ↓reduceIte, one_ne_zero]
    change stE.mem 12 (N * K) = E
    rw [hmem12 (N * K) le_rfl, ← hGR_V]
    exact hGR_E
  · intro idx hidx
    change idx < N * K at hidx
    simp only [RAMInput.read_eq, show (1 : ℕ) < 3 by omega, show idx < N * K + 1 by omega,
      show idx + 1 < N * K + 1 by omega, true_and, ↓reduceIte, one_ne_zero]
    rw [hmem12 idx (by omega), hmem12 (idx + 1) (by omega)]
    exact GR.hmono idx (by rw [hGR_V]; exact hidx)
  · intro v c u
    rw [SigmaGraph.mem_reverse_edges, hmem_iff u c v]
    have hvc : v.val * K + c.val < N * K := by
      calc v.val * K + c.val < v.val * K + K := by omega
        _ = (v.val + 1) * K := by ring
        _ ≤ N * K := Nat.mul_le_mul_right K v.isLt
    have huc : u.val * K + c.val < N * K := by
      calc u.val * K + c.val < u.val * K + K := by omega
        _ = (u.val + 1) * K := by ring
        _ ≤ N * K := Nat.mul_le_mul_right K u.isLt
    have hedge_iff : GR.hasEdge (v.val * K + c.val) (u.val * K + c.val) ↔
        GB.hasEdge (u.val * K + c.val) (v.val * K + c.val) := hGR_edge _ _
    have hGB_iff : GB.hasEdge (u.val * K + c.val) (v.val * K + c.val) ↔
        ∃ p, inp.read 1 (u.val * K + c.val) ≤ p ∧
             p < inp.read 1 (u.val * K + c.val + 1) ∧ inp.read 2 p = v.val := by
      constructor
      · rintro ⟨_, p, hp1, hp2, hdp⟩
        rw [hGB_off _ (by omega)] at hp1
        rw [hGB_off _ (by omega)] at hp2
        rw [hGB_dst_eq (u.val * K + c.val) huc p hp1 hp2] at hdp
        have hmod : (u.val * K + c.val) % K = c.val := by
          rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt c.isLt]
        rw [hmod] at hdp
        have hveq : inp.read 2 p = v.val := by
          have := congrArg (· / K) hdp
          rw [mul_comm (inp.read 2 p) K, mul_comm v.val K,
            Nat.mul_add_div hK_pos, Nat.mul_add_div hK_pos,
            Nat.div_eq_of_lt c.isLt, Nat.add_zero, Nat.add_zero] at this
          exact this
        exact ⟨p, hp1, hp2, hveq⟩
      · rintro ⟨p, hp1, hp2, hvp⟩
        refine ⟨by rw [hGB_V]; exact huc, p, by rwa [hGB_off _ (by omega)],
          by rwa [hGB_off _ (by omega)], ?_⟩
        rw [hGB_dst_eq (u.val * K + c.val) huc p hp1 hp2, hvp,
          Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt c.isLt]
    rw [← hGB_iff, ← hedge_iff]
    change GR.hasEdge (v.val * K + c.val) (u.val * K + c.val) ↔
      ∃ p, ({ numBanks := 3
              len := fun b ↦ if b = 0 then 3 else if b = 1 then N * K + 1 else E
              data := fun b i ↦ stE.mem (if b = 0 then 0 else if b = 1 then 12 else 16) i } :
            RAMInput).read 1 (v.val * K + c.val) ≤ p ∧
           p < ({ numBanks := 3
                  len := fun b ↦ if b = 0 then 3 else if b = 1 then N * K + 1 else E
                  data := fun b i ↦ stE.mem (if b = 0 then 0 else if b = 1 then 12 else 16) i } :
                RAMInput).read 1 (v.val * K + c.val + 1) ∧
           ({ numBanks := 3
              len := fun b ↦ if b = 0 then 3 else if b = 1 then N * K + 1 else E
              data := fun b i ↦ stE.mem (if b = 0 then 0 else if b = 1 then 12 else 16) i } :
            RAMInput).read 2 p = u.val
    simp only [RAMInput.read_eq, show (1 : ℕ) < 3 by omega, show (2 : ℕ) < 3 by omega,
      show v.val * K + c.val < N * K + 1 by omega,
      show v.val * K + c.val + 1 < N * K + 1 by omega, true_and, ↓reduceIte, one_ne_zero,
      OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one]
    rw [hmem12 (v.val * K + c.val) (by omega), hmem12 (v.val * K + c.val + 1) (by omega)]
    constructor
    · rintro ⟨_, p, hp1, hp2, hdp⟩
      have hpE : p < E :=
        hp2.trans_le ((GR.off_le_numEdges _ (by rw [hGR_V]; exact hvc)).trans (by rw [hGR_E]))
      refine ⟨p, hp1, hp2, ?_⟩
      simp only [hpE, ↓reduceIte, hE16 p hpE, hdp]
      rw [mul_comm u.val K, Nat.mul_add_div hK_pos, Nat.div_eq_of_lt c.isLt, Nat.add_zero]
    · rintro ⟨p, hp1, hp2, hdp⟩
      have hpE : p < E :=
        hp2.trans_le ((GR.off_le_numEdges _ (by rw [hGR_V]; exact hvc)).trans (by rw [hGR_E]))
      simp only [hpE, ↓reduceIte, hE16 p hpE] at hdp
      have hGB_e : GB.hasEdge (GR.dst p) (v.val * K + c.val) :=
        (hGR_edge _ _).mp ⟨by rw [hGR_V]; exact hvc, p, hp1, hp2, rfl⟩
      obtain ⟨hsrc_lt, q, hq1, hq2, hqdst⟩ := hGB_e
      rw [hGB_V] at hsrc_lt
      rw [hGB_off _ (by omega)] at hq1
      rw [hGB_off _ (by omega)] at hq2
      rw [hGB_dst_eq _ hsrc_lt q hq1 hq2] at hqdst
      have hmod_eq : GR.dst p % K = c.val := by
        have := congrArg (· % K) hqdst
        rw [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right,
          Nat.mod_eq_of_lt (Nat.mod_lt _ hK_pos), Nat.mod_eq_of_lt c.isLt] at this
        exact this
      have hdst_eq : GR.dst p = u.val * K + c.val := by
        have hdiv := Nat.div_add_mod (GR.dst p) K
        rw [hdp, hmod_eq, mul_comm K u.val] at hdiv
        exact hdiv.symm
      exact ⟨by rw [hGR_V]; exact hvc, p, hp1, hp2, hdst_eq⟩

/-- **Lemma 2.2 (`reversalLemma`)**: For any finite alphabet `Σ`, there is a Word-RAM algorithm
computing a valid CSR representation of the reversed `Σ`-graph `G^R` from `encodeAdjGraph G` in
time `O(|G|)`. -/
theorem reversalLemma (Sym : Type*) [Fintype Sym] [DecidableEq Sym] :
    ∃ M : WordRAM,
      M.Computes (encodeAdjGraph (Sym := Sym)) IsReversedCSROutput ∧
      M.RunsInTime (encodeAdjGraph (Sym := Sym)) (fun G ↦ (G.toSigmaGraph.size : ℝ)) := by
  let K := Fintype.card Sym + 1
  have hK_pos : 0 < K := Nat.succ_pos _
  refine ⟨reverseGraphRAM, fun G ↦ ?_, (95 * K + 80 : ℝ), by positivity, fun G ↦ ?_⟩
  · have h := reverseGraphRAM_spec G
    exact ⟨h.1, h.2.1⟩
  · have htime_nat := (reverseGraphRAM_spec G).2.2
    have hN_sz : G.numVerts ≤ G.toSigmaGraph.size := by
      simp [SigmaGraph.size_eq, AdjSigmaGraph.toSigmaGraph_eq]
    have hE_sz : G.toSigmaGraph.edges.card ≤ G.toSigmaGraph.size := le_max_right _ _
    set S : ℝ := max 1 (G.toSigmaGraph.size : ℝ)
    have hsz_le : (G.toSigmaGraph.size : ℝ) ≤ S := le_max_right _ _
    have h1_le : (1 : ℝ) ≤ S := le_max_left _ _
    have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK_pos
    have hNr : (G.numVerts : ℝ) ≤ S := (Nat.cast_le.mpr hN_sz).trans hsz_le
    have hEr : (G.toSigmaGraph.edges.card : ℝ) ≤ S := (Nat.cast_le.mpr hE_sz).trans hsz_le
    have hS0 : (0 : ℝ) ≤ S := by linarith
    have hmul1 : 45 * (K : ℝ) * (G.numVerts : ℝ) ≤ 45 * (K : ℝ) * S :=
      mul_le_mul_of_nonneg_left hNr (by positivity)
    have hmul2 : 50 * S ≤ 50 * (K : ℝ) * S := by
      have : (50 : ℝ) ≤ 50 * (K : ℝ) := by linarith
      exact mul_le_mul_of_nonneg_right this hS0
    calc (reverseGraphRAM.time (encodeAdjGraph G) : ℝ)
        ≤ (45 * (G.numVerts * K) + 50 * G.toSigmaGraph.edges.card + 80 : ℕ) :=
          Nat.cast_le.mpr htime_nat
      _ = 45 * (K : ℝ) * (G.numVerts : ℝ) +
          50 * (G.toSigmaGraph.edges.card : ℝ) + 80 := by push_cast; ring
      _ ≤ 45 * (K : ℝ) * S + 50 * S + 80 * S := by linarith
      _ ≤ (95 * (K : ℝ) + 80) * S := by linarith

/-! ### Multi-Source Tag-Propagating BFS Kernel (`O(N + M)`) -/

/-- Multi-source tag-propagating BFS kernel on an unlabeled `CSRGraph` stored in banks
`(offB, dstB)` with vertex count in `rN`:
- `tagB[x]` initially stores a nonzero tag for every seed vertex `x` and `0` for all non-seeds;
- `qB[0..rTail-1]` initially contains all seed vertices (no duplicates, `< N`), with `rHead = 0`.
Propagates tags along all reachable paths in `O(N + M)` steps. Uses scratch registers
`rOff..rOff+6`. -/
@[expose] def bfsTagProg (rN rHead rTail rOff offB dstB tagB qB : ℕ) : RAMProg :=
  let rX := rOff
  let rT := rOff + 1
  let rS := rOff + 2
  let rE := rOff + 3
  let rK := rOff + 4
  let rY := rOff + 5
  let rTY := rOff + 6
  .whileFuel (.binOp .add (.reg rN) (.lit 1)) (.binOp .lt (.reg rHead) (.reg rTail))
    (RAMProg.seqList
      [ .load rX (.lit qB) (.reg rHead)
      , .assign rHead (.binOp .add (.reg rHead) (.lit 1))
      , .load rT (.lit tagB) (.reg rX)
      , .load rS (.lit offB) (.reg rX)
      , .load rE (.lit offB) (.binOp .add (.reg rX) (.lit 1))
      , .forRange rK (.binOp .sub (.reg rE) (.reg rS))
          (RAMProg.seqList
            [ .load rY (.lit dstB) (.binOp .add (.reg rS) (.reg rK))
            , .load rTY (.lit tagB) (.reg rY)
            , .ite (.binOp .eq (.reg rTY) (.lit 0))
                (RAMProg.seqList
                  [ .store (.lit tagB) (.reg rY) (.reg rT)
                  , .store (.lit qB) (.reg rTail) (.reg rY)
                  , .assign rTail (.binOp .add (.reg rTail) (.lit 1))
                  ])
                .skip
            ])
      ])

/-- Full soundness, completeness, `O(N + M)` step bound, and word bound for `bfsTagProg`. -/
theorem bfsTagProg_spec (rN rHead rTail rOff offB dstB tagB qB : ℕ)
    (hrN : rN < rOff) (hrH : rHead < rOff) (hrT : rTail < rOff)
    (hHT : rHead ≠ rTail) (hNH : rN ≠ rHead) (hNT : rN ≠ rTail)
    (hb_disj : [offB, dstB, tagB, qB].Nodup)
    (G : CSRGraph) (inp : RAMInput) (st : RAMState) (TMax : ℕ)
    (hN : st.regs rN = G.numVerts)
    (hH0 : st.regs rHead = 0)
    (hT0_le : st.regs rTail ≤ G.numVerts)
    (hOff : ∀ i ≤ G.numVerts, st.mem offB i = G.off i)
    (hDst : ∀ p < G.numEdges, st.mem dstB p = G.dst p)
    (hSeedBound : ∀ x < G.numVerts, st.mem tagB x ≤ TMax)
    (hQueueSeed : ∀ i < st.regs rTail, st.mem qB i < G.numVerts ∧
      st.mem tagB (st.mem qB i) ≠ 0)
    (hQueueNodup : ∀ i < st.regs rTail, ∀ j < st.regs rTail, i ≠ j →
      st.mem qB i ≠ st.mem qB j)
    (hTagInQueue : ∀ x < G.numVerts, st.mem tagB x ≠ 0 →
      ∃ i < st.regs rTail, st.mem qB i = x) :
    let (st', steps, maxW) := (bfsTagProg rN rHead rTail rOff offB dstB tagB qB).exec inp st
    (∀ y < G.numVerts,
      (st'.mem tagB y ≠ 0 ↔ ∃ s < G.numVerts, st.mem tagB s ≠ 0 ∧ G.reaches s y) ∧
      (st'.mem tagB y ≠ 0 →
        ∃ s < G.numVerts, st.mem tagB s = st'.mem tagB y ∧ G.reaches s y)) ∧
    (∀ b, b ≠ tagB → b ≠ qB → ∀ a, st'.mem b a = st.mem b a) ∧
    (∀ r < rOff, r ≠ rHead → r ≠ rTail → st'.regs r = st.regs r) ∧
    steps ≤ 20 * G.numVerts + 14 * G.numEdges + 15 ∧
    maxW ≤ max (max (G.numVerts + 1) (max G.numEdges TMax))
      (max offB (max dstB (max tagB (max qB 1)))) := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, ← ne_eq,
    List.nodup_nil, not_false_eq_true, and_true] at hb_disj
  rcases hb_disj with ⟨⟨_, h_o_t, h_o_q⟩, ⟨h_d_t, h_d_q⟩, h_t_q⟩
  set BMax := max (max (G.numVerts + 1) (max G.numEdges TMax))
    (max offB (max dstB (max tagB (max qB 1))))
  have hN1_le : G.numVerts + 1 ≤ BMax := (le_max_left _ _).trans (le_max_left _ _)
  have hE_le : G.numEdges ≤ BMax :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)
  have hT_le : TMax ≤ BMax :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)
  have ho_le : offB ≤ BMax := (le_max_left _ _).trans (le_max_right _ _)
  have hd_le : dstB ≤ BMax :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have ht_le : tagB ≤ BMax :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans
      (le_max_right _ _)
  have hq_le : qB ≤ BMax :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _)))).trans (le_max_right _ _)
  have h1_le : 1 ≤ BMax :=
    ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _)))).trans (le_max_right _ _)
  let Inv : RAMState → Prop := fun s ↦
    s.regs rN = G.numVerts ∧
    s.regs rHead ≤ s.regs rTail ∧ s.regs rTail ≤ G.numVerts ∧
    (∀ i < s.regs rTail, s.mem qB i < G.numVerts ∧ s.mem tagB (s.mem qB i) ≠ 0) ∧
    (∀ i < s.regs rTail, ∀ j < s.regs rTail, i ≠ j → s.mem qB i ≠ s.mem qB j) ∧
    (∀ x < G.numVerts, s.mem tagB x ≠ 0 ↔ ∃ i < s.regs rTail, s.mem qB i = x) ∧
    (∀ x < G.numVerts, s.mem tagB x ≤ TMax) ∧
    (∀ x < G.numVerts, s.mem tagB x ≠ 0 →
      ∃ src < G.numVerts, st.mem tagB src = s.mem tagB x ∧ G.reaches src x) ∧
    (∀ src < G.numVerts, st.mem tagB src ≠ 0 → s.mem tagB src ≠ 0) ∧
    (∀ i < s.regs rHead, ∀ y, G.hasEdge (s.mem qB i) y → s.mem tagB y ≠ 0) ∧
    (∀ b, b ≠ tagB → b ≠ qB → ∀ a, s.mem b a = st.mem b a) ∧
    (∀ r < rOff, r ≠ rHead → r ≠ rTail → s.regs r = st.regs r)
  let inBFS : RAMProg := RAMProg.seqList
    [ .load (rOff + 5) (.lit dstB) (.binOp .add (.reg (rOff + 2)) (.reg (rOff + 4)))
    , .load (rOff + 6) (.lit tagB) (.reg (rOff + 5))
    , .ite (.binOp .eq (.reg (rOff + 6)) (.lit 0))
        (RAMProg.seqList
          [ .store (.lit tagB) (.reg (rOff + 5)) (.reg (rOff + 1))
          , .store (.lit qB) (.reg rTail) (.reg (rOff + 5))
          , .assign rTail (.binOp .add (.reg rTail) (.lit 1))
          ])
        .skip
    ]
  let body : RAMProg := RAMProg.seqList
    [ .load rOff (.lit qB) (.reg rHead)
    , .assign rHead (.binOp .add (.reg rHead) (.lit 1))
    , .load (rOff + 1) (.lit tagB) (.reg rOff)
    , .load (rOff + 2) (.lit offB) (.reg rOff)
    , .load (rOff + 3) (.lit offB) (.binOp .add (.reg rOff) (.lit 1))
    , .forRange (rOff + 4) (.binOp .sub (.reg (rOff + 3)) (.reg (rOff + 2))) inBFS
    ]
  have hbody_step : ∀ s, Inv s → s.regs rHead < s.regs rTail →
      let x := s.mem qB (s.regs rHead)
      let (s', stp, mw) := body.exec inp s
      Inv s' ∧ s'.regs rHead = s.regs rHead + 1 ∧
      (∀ i < s.regs rTail, s'.mem qB i = s.mem qB i) ∧
      stp ≤ 15 + 14 * (G.off (x + 1) - G.off x) ∧ mw ≤ BMax := by
    intro s ⟨hsN, hsHT, hsTN, hsQ, hsNodup, hsTagQ, hsTMax, hsSnd, hsSeed, hsExp, hsMem, hsReg⟩ hlt
    set h0 := s.regs rHead
    set x := s.mem qB h0
    have hx_lt : x < G.numVerts := (hsQ h0 hlt).1
    have hx_tag_ne : s.mem tagB x ≠ 0 := (hsQ h0 hlt).2
    have hx_tag_le : s.mem tagB x ≤ TMax := hsTMax x hx_lt
    have hOffS : s.mem offB x = G.off x := (hsMem offB h_o_t h_o_q x).trans (hOff x (by omega))
    have hOffE : s.mem offB (x + 1) = G.off (x + 1) :=
      (hsMem offB h_o_t h_o_q (x + 1)).trans (hOff (x + 1) hx_lt)
    have hmonX := G.hmono x hx_lt
    have he_le : G.off (x + 1) ≤ G.numEdges := G.off_le_numEdges (x + 1) hx_lt
    set sa := ((((s.setReg rOff x).setReg rHead (h0 + 1)).setReg (rOff + 1) (s.mem tagB x)).setReg
      (rOff + 2) (G.off x)).setReg (rOff + 3) (G.off (x + 1))
    have hsa_tail : sa.regs rTail = s.regs rTail := by
      simp only [sa, RAMState.setReg_regs_ne _ (by omega : rTail ≠ rOff + 3),
        RAMState.setReg_regs_ne _ (by omega : rTail ≠ rOff + 2),
        RAMState.setReg_regs_ne _ (by omega : rTail ≠ rOff + 1),
        RAMState.setReg_regs_ne _ hHT.symm,
        RAMState.setReg_regs_ne _ (by omega : rTail ≠ rOff)]
    let InvIn : ℕ → RAMState → Prop := fun k t ↦
      t.regs rN = G.numVerts ∧ t.regs rHead = h0 + 1 ∧
      t.regs (rOff + 1) = s.mem tagB x ∧ t.regs (rOff + 2) = G.off x ∧
      s.regs rTail ≤ t.regs rTail ∧ t.regs rTail ≤ G.numVerts ∧
      (∀ i < s.regs rTail, t.mem qB i = s.mem qB i) ∧
      (∀ i < t.regs rTail, t.mem qB i < G.numVerts ∧ t.mem tagB (t.mem qB i) ≠ 0) ∧
      (∀ i < t.regs rTail, ∀ j < t.regs rTail, i ≠ j → t.mem qB i ≠ t.mem qB j) ∧
      (∀ z < G.numVerts, t.mem tagB z ≠ 0 ↔ ∃ i < t.regs rTail, t.mem qB i = z) ∧
      (∀ z < G.numVerts, t.mem tagB z ≤ TMax) ∧
      (∀ z < G.numVerts, t.mem tagB z ≠ 0 →
        ∃ src < G.numVerts, st.mem tagB src = t.mem tagB z ∧ G.reaches src z) ∧
      (∀ z < G.numVerts, s.mem tagB z ≠ 0 → t.mem tagB z ≠ 0) ∧
      (∀ j < k, t.mem tagB (G.dst (G.off x + j)) ≠ 0) ∧
      (∀ b, b ≠ tagB → b ≠ qB → ∀ a, t.mem b a = st.mem b a) ∧
      (∀ r < rOff, r ≠ rHead → r ≠ rTail → t.regs r = st.regs r)
    have hIn := RAMProg.execFor_inv (rOff + 4) (inBFS.exec inp) (G.off (x + 1) - G.off x)
      InvIn (fun _ ↦ 12) BMax (by
        intro k hk t ⟨htN, htH, htT, htS, htTge, htTN, htQold, htQ, htNod, htTQ, htTM, htSnd,
          htMono, htNbr, htMem, htReg⟩
        have hp_lt : G.off x + k < G.numEdges := by omega
        set y := G.dst (G.off x + k)
        have hy_lt : y < G.numVerts := G.hdst _ hp_lt
        have hdstP : t.mem dstB (G.off x + k) = y :=
          (htMem dstB h_d_t h_d_q _).trans (hDst _ hp_lt)
        have hy_le : t.mem tagB y ≤ TMax := htTM y hy_lt
        dsimp [-ne_eq, inBFS, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
        simp only [RAMState.setReg_regs_self,
          RAMState.setReg_regs_ne _ (by omega : rOff + 2 ≠ rOff + 4),
          RAMState.setReg_regs_ne _ (by omega : rOff + 1 ≠ rOff + 4),
          RAMState.setReg_regs_ne _ (by omega : rOff + 1 ≠ rOff + 5),
          RAMState.setReg_regs_ne _ (by omega : rOff + 1 ≠ rOff + 6),
          RAMState.setReg_regs_ne _ (by omega : rOff + 5 ≠ rOff + 6),
          RAMState.setReg_regs_ne _ (by omega : rTail ≠ rOff + 4),
          RAMState.setReg_regs_ne _ (by omega : rTail ≠ rOff + 5),
          RAMState.setReg_regs_ne _ (by omega : rTail ≠ rOff + 6),
          htS, htT, hdstP]
        by_cases hy0 : t.mem tagB y = 0
        · have hT_lt : t.regs rTail < G.numVerts := by
            by_contra hge
            let f : Fin G.numVerts → Fin G.numVerts := fun i ↦
              ⟨t.mem qB i.val, (htQ i.val (by omega)).1⟩
            have hfinj : Function.Injective f := fun a b hab ↦
              Fin.ext (by
                by_contra hne
                exact htNod a.val (by omega) b.val (by omega) hne (congrArg Fin.val hab))
            obtain ⟨i, hi⟩ := Finite.injective_iff_surjective.mp hfinj ⟨y, hy_lt⟩
            have hyeq : t.mem qB i.val = y := congrArg Fin.val hi
            exact (htQ i.val (by omega)).2 (hyeq ▸ hy0)
          simp only [hy0, ↓reduceIte, ne_eq, one_ne_zero, not_false_eq_true]
          refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
            by omega, ?_⟩
          · simp only [RAMState.setReg_regs_ne _ hNT, RAMState.setMem_regs,
              RAMState.setReg_regs_ne _ (by omega : rN ≠ rOff + 6),
              RAMState.setReg_regs_ne _ (by omega : rN ≠ rOff + 5),
              RAMState.setReg_regs_ne _ (by omega : rN ≠ rOff + 4), htN]
          · simp only [RAMState.setReg_regs_ne _ hHT, RAMState.setMem_regs,
              RAMState.setReg_regs_ne _ (by omega : rHead ≠ rOff + 6),
              RAMState.setReg_regs_ne _ (by omega : rHead ≠ rOff + 5),
              RAMState.setReg_regs_ne _ (by omega : rHead ≠ rOff + 4), htH]
          · simp only [RAMState.setReg_regs_ne _ (by omega : rOff + 1 ≠ rTail),
              RAMState.setMem_regs,
              RAMState.setReg_regs_ne _ (by omega : rOff + 1 ≠ rOff + 6),
              RAMState.setReg_regs_ne _ (by omega : rOff + 1 ≠ rOff + 5),
              RAMState.setReg_regs_ne _ (by omega : rOff + 1 ≠ rOff + 4), htT]
          · simp only [RAMState.setReg_regs_ne _ (by omega : rOff + 2 ≠ rTail),
              RAMState.setMem_regs,
              RAMState.setReg_regs_ne _ (by omega : rOff + 2 ≠ rOff + 6),
              RAMState.setReg_regs_ne _ (by omega : rOff + 2 ≠ rOff + 5),
              RAMState.setReg_regs_ne _ (by omega : rOff + 2 ≠ rOff + 4), htS]
          · simp only [RAMState.setReg_regs_self]; omega
          · simp only [RAMState.setReg_regs_self]; omega
          · intro i hi
            simp only [RAMState.setReg_mem, RAMState.setMem_eq, true_and, h_t_q.symm,
              false_and, ↓reduceIte]
            split_ifs with heq
            · omega
            · exact htQold i hi
          · intro i hi
            simp only [RAMState.setReg_regs_self] at hi
            simp only [RAMState.setReg_mem, RAMState.setMem_eq, true_and, h_t_q, h_t_q.symm,
              false_and, ↓reduceIte]
            by_cases heq : i = t.regs rTail
            · simp only [heq, ↓reduceIte, hy_lt, hx_tag_ne, ne_eq, not_false_eq_true, and_self]
            · simp only [heq, ↓reduceIte]
              split_ifs
              · exact ⟨(htQ i (by omega)).1, hx_tag_ne⟩
              · exact htQ i (by omega)
          · intro i hi j hj hij
            simp only [RAMState.setReg_regs_self] at hi hj
            simp only [RAMState.setReg_mem, RAMState.setMem_eq, true_and, h_t_q.symm,
              false_and, ↓reduceIte]
            split_ifs with h1 h2
            · omega
            · intro heq; exact (htQ j (by omega)).2 (heq ▸ hy0)
            · intro heq; exact (htQ i (by omega)).2 (heq.symm ▸ hy0)
            · exact htNod i (by omega) j (by omega) hij
          · intro z hz
            simp only [RAMState.setReg_regs_self, RAMState.setReg_mem, RAMState.setMem_eq,
              h_t_q, h_t_q.symm, false_and, ↓reduceIte, true_and]
            by_cases hzy : z = y
            · subst hzy
              simp only [↓reduceIte, hx_tag_ne, ne_eq, not_false_eq_true, true_iff]
              exact ⟨t.regs rTail, by omega, by simp⟩
            · simp only [hzy, ↓reduceIte, htTQ z hz]
              constructor
              · rintro ⟨i, hi, hqi⟩
                exact ⟨i, by omega, by simp [show i ≠ t.regs rTail by omega, hqi]⟩
              · rintro ⟨i, hi, hqi⟩
                split_ifs at hqi with heq
                · exact absurd hqi.symm hzy
                · exact ⟨i, by omega, hqi⟩
          · intro z hz
            simp only [RAMState.setReg_mem, RAMState.setMem_eq, h_t_q, false_and, ↓reduceIte,
              true_and]
            split_ifs
            · exact hx_tag_le
            · exact htTM z hz
          · intro z hz hne
            simp only [RAMState.setReg_mem, RAMState.setMem_eq, h_t_q, false_and, ↓reduceIte,
              true_and] at hne ⊢
            split_ifs at hne ⊢ with hzy
            · subst hzy
              obtain ⟨src, hsrc, hsrct, hreach⟩ := hsSnd x hx_lt hx_tag_ne
              exact ⟨src, hsrc, hsrct, ⟨hreach.1, hy_lt,
                Relation.ReflTransGen.tail hreach.2.2
                  ⟨hx_lt, G.off x + k, by omega, by omega, rfl⟩⟩⟩
            · exact htSnd z hz hne
          · intro z hz hsz
            simp only [RAMState.setReg_mem, RAMState.setMem_eq, h_t_q, false_and, ↓reduceIte,
              true_and]
            split_ifs
            · exact hx_tag_ne
            · exact htMono z hz hsz
          · intro j hj
            simp only [RAMState.setReg_mem, RAMState.setMem_eq, h_t_q, false_and, ↓reduceIte,
              true_and]
            by_cases hjk : j = k
            · subst hjk; simp only [y, ↓reduceIte, hx_tag_ne, ne_eq, not_false_eq_true]
            · split_ifs
              · exact hx_tag_ne
              · exact htNbr j (by omega)
          · intro b hbt hbq a
            simp only [RAMState.setReg_mem, RAMState.setMem_eq, hbt, hbq, false_and, ↓reduceIte]
            exact htMem b hbt hbq a
          · intro r hr hr1 hr2
            simp only [RAMState.setReg_regs_ne _ hr2, RAMState.setMem_regs,
              RAMState.setReg_regs_ne _ (by omega : r ≠ rOff + 6),
              RAMState.setReg_regs_ne _ (by omega : r ≠ rOff + 5),
              RAMState.setReg_regs_ne _ (by omega : r ≠ rOff + 4), htReg r hr hr1 hr2]
          · repeat first
              | apply max_le | exact hd_le | exact ht_le | exact hq_le | exact h1_le
              | exact Nat.zero_le _
              | exact (by omega : _ ≤ G.numVerts + 1).trans hN1_le
              | exact (by omega : _ ≤ G.numEdges).trans hE_le
              | exact (by omega : _ ≤ TMax).trans hT_le
        · simp only [hy0, ↓reduceIte, ne_eq, not_true_eq_false]
          refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun j hj ↦ ?_, ?_, ?_⟩,
            by omega, ?_⟩
          · simp only [RAMState.setReg_regs_ne _ (by omega : rN ≠ rOff + 6),
              RAMState.setReg_regs_ne _ (by omega : rN ≠ rOff + 5),
              RAMState.setReg_regs_ne _ (by omega : rN ≠ rOff + 4), htN]
          · simp only [RAMState.setReg_regs_ne _ (by omega : rHead ≠ rOff + 6),
              RAMState.setReg_regs_ne _ (by omega : rHead ≠ rOff + 5),
              RAMState.setReg_regs_ne _ (by omega : rHead ≠ rOff + 4), htH]
          · simp only [RAMState.setReg_regs_ne _ (by omega : rOff + 1 ≠ rOff + 6),
              RAMState.setReg_regs_ne _ (by omega : rOff + 1 ≠ rOff + 5),
              RAMState.setReg_regs_ne _ (by omega : rOff + 1 ≠ rOff + 4), htT]
          · simp only [RAMState.setReg_regs_ne _ (by omega : rOff + 2 ≠ rOff + 6),
              RAMState.setReg_regs_ne _ (by omega : rOff + 2 ≠ rOff + 5),
              RAMState.setReg_regs_ne _ (by omega : rOff + 2 ≠ rOff + 4), htS]
          · simp only [RAMState.setReg_regs_ne _ (by omega : rTail ≠ rOff + 6),
              RAMState.setReg_regs_ne _ (by omega : rTail ≠ rOff + 5),
              RAMState.setReg_regs_ne _ (by omega : rTail ≠ rOff + 4), htTge]
          · simp only [RAMState.setReg_regs_ne _ (by omega : rTail ≠ rOff + 6),
              RAMState.setReg_regs_ne _ (by omega : rTail ≠ rOff + 5),
              RAMState.setReg_regs_ne _ (by omega : rTail ≠ rOff + 4), htTN]
          · simpa only [RAMState.setReg_mem] using htQold
          · simpa only [RAMState.setReg_mem,
              RAMState.setReg_regs_ne _ (by omega : rTail ≠ rOff + 6),
              RAMState.setReg_regs_ne _ (by omega : rTail ≠ rOff + 5),
              RAMState.setReg_regs_ne _ (by omega : rTail ≠ rOff + 4)] using htQ
          · simpa only [RAMState.setReg_mem,
              RAMState.setReg_regs_ne _ (by omega : rTail ≠ rOff + 6),
              RAMState.setReg_regs_ne _ (by omega : rTail ≠ rOff + 5),
              RAMState.setReg_regs_ne _ (by omega : rTail ≠ rOff + 4)] using htNod
          · simpa only [RAMState.setReg_mem,
              RAMState.setReg_regs_ne _ (by omega : rTail ≠ rOff + 6),
              RAMState.setReg_regs_ne _ (by omega : rTail ≠ rOff + 5),
              RAMState.setReg_regs_ne _ (by omega : rTail ≠ rOff + 4)] using htTQ
          · simpa only [RAMState.setReg_mem] using htTM
          · simpa only [RAMState.setReg_mem] using htSnd
          · simpa only [RAMState.setReg_mem] using htMono
          · simp only [RAMState.setReg_mem]
            by_cases hjk : j = k
            · subst hjk; exact hy0
            · exact htNbr j (by omega)
          · simpa only [RAMState.setReg_mem] using htMem
          · intro r hr hr1 hr2
            simp only [RAMState.setReg_regs_ne _ (by omega : r ≠ rOff + 6),
              RAMState.setReg_regs_ne _ (by omega : r ≠ rOff + 5),
              RAMState.setReg_regs_ne _ (by omega : r ≠ rOff + 4), htReg r hr hr1 hr2]
          · repeat first
              | apply max_le | exact hd_le | exact ht_le | exact Nat.zero_le _
              | exact (by omega : _ ≤ G.numVerts + 1).trans hN1_le
              | exact (by omega : _ ≤ G.numEdges).trans hE_le
              | exact (by omega : _ ≤ TMax).trans hT_le)
      sa ⟨by simp only [sa, RAMState.setReg_regs_ne _ (by omega : rN ≠ rOff + 3),
            RAMState.setReg_regs_ne _ (by omega : rN ≠ rOff + 2),
            RAMState.setReg_regs_ne _ (by omega : rN ≠ rOff + 1),
            RAMState.setReg_regs_ne _ hNH,
            RAMState.setReg_regs_ne _ (by omega : rN ≠ rOff), hsN],
        by simp only [sa, RAMState.setReg_regs_ne _ (by omega : rHead ≠ rOff + 3),
            RAMState.setReg_regs_ne _ (by omega : rHead ≠ rOff + 2),
            RAMState.setReg_regs_ne _ (by omega : rHead ≠ rOff + 1), RAMState.setReg_regs_self],
        by simp only [sa, RAMState.setReg_regs_ne _ (by omega : rOff + 1 ≠ rOff + 3),
            RAMState.setReg_regs_ne _ (by omega : rOff + 1 ≠ rOff + 2), RAMState.setReg_regs_self],
        by simp only [sa, RAMState.setReg_regs_ne _ (by omega : rOff + 2 ≠ rOff + 3),
            RAMState.setReg_regs_self],
        by rw [hsa_tail],
        by rw [hsa_tail]; exact hsTN,
        fun _ _ ↦ rfl,
        fun i hi ↦ by rw [hsa_tail] at hi; exact hsQ i hi,
        fun i hi j hj hij ↦ by rw [hsa_tail] at hi hj; exact hsNodup i hi j hj hij,
        fun z hz ↦ by rw [hsa_tail]; exact hsTagQ z hz,
        hsTMax, hsSnd, fun _ _ h ↦ h,
        fun _ h ↦ by omega, hsMem, fun r hr hr1 hr2 ↦ by
          simp only [sa, RAMState.setReg_regs_ne _ (by omega : r ≠ rOff + 3),
            RAMState.setReg_regs_ne _ (by omega : r ≠ rOff + 2),
            RAMState.setReg_regs_ne _ (by omega : r ≠ rOff + 1),
            RAMState.setReg_regs_ne _ hr1,
            RAMState.setReg_regs_ne _ (by omega : r ≠ rOff), hsReg r hr hr1 hr2]⟩
    have hbody_eq : body.exec inp s =
        let (stF, sF, mF) := RAMProg.execFor (rOff + 4) (inBFS.exec inp)
          (G.off (x + 1) - G.off x) 0 sa
        (stF, 1 + (2 + (1 + (1 + (2 + (2 + sF))))),
          max (max (max qB h0) x)
            (max (max (h0 + 1) (max h0 1))
              (max (max (max tagB x) (s.mem tagB x))
                (max (max (max offB x) (G.off x))
                  (max (max (max offB (max (x + 1) (max x 1))) (G.off (x + 1)))
                    (max (max (G.off (x + 1) - G.off x) (max (G.off (x + 1)) (G.off x)))
                      mF)))))) := by
      change (RAMProg.seq (.load rOff (.lit qB) (.reg rHead))
        (RAMProg.seq (.assign rHead (.binOp .add (.reg rHead) (.lit 1)))
          (RAMProg.seq (.load (rOff + 1) (.lit tagB) (.reg rOff))
            (RAMProg.seq (.load (rOff + 2) (.lit offB) (.reg rOff))
              (RAMProg.seq (.load (rOff + 3) (.lit offB) (.binOp .add (.reg rOff) (.lit 1)))
                (.forRange (rOff + 4) (.binOp .sub (.reg (rOff + 3)) (.reg (rOff + 2)))
                  inBFS)))))).exec inp s = _
      simp only [RAMProg.exec_assign, RAMProg.exec_load,
        RAMProg.exec_seq, RAMProg.exec_forRange,
        RAMExpr.eval_lit, RAMExpr.eval_reg,
        RAMExpr.eval_binOp, RAMExpr.ops_lit, RAMExpr.ops_reg,
        RAMExpr.ops_binOp, RAMExpr.maxVal_lit, RAMExpr.maxVal_reg,
        RAMExpr.maxVal_binOp, RAMBinOp.eval_def, RAMState.setReg_regs_self,
        RAMState.setReg_regs_ne _ (by omega : rHead ≠ rOff),
        RAMState.setReg_regs_ne _ (by omega : rOff ≠ rHead),
        RAMState.setReg_regs_ne _ (by omega : rOff ≠ rOff + 1),
        RAMState.setReg_regs_ne _ (by omega : rOff ≠ rOff + 2),
        RAMState.setReg_regs_ne _ (by omega : rOff + 2 ≠ rOff + 3), RAMState.setReg_mem,
        Nat.add_zero]
      rw [show s.regs rHead = h0 from rfl, show s.mem qB h0 = x from rfl, hOffS, hOffE]
    rw [hbody_eq]
    rcases hIn with ⟨⟨htN, htH, _, _, htTge, htTN, htQold, htQ, htNod, htTQ, htTM, htSnd,
      htMono, htNbr, htMem, htReg⟩, hsIn, hmIn⟩
    refine ⟨⟨htN, by omega, htTN, htQ, htNod, htTQ, htTM, htSnd,
      fun src hsrc hst ↦ htMono src hsrc (hsSeed src hsrc hst),
      fun i hi y hy ↦ ?_, htMem, htReg⟩, htH, htQold, ?_, ?_⟩
    · rw [htH] at hi
      by_cases hieq : i = h0
      · subst hieq
        rw [htQold h0 hlt] at hy
        change G.hasEdge x y at hy
        obtain ⟨_, p, hp1, hp2, rfl⟩ := hy
        have hnb := htNbr (p - G.off x) (by omega)
        have heq : G.off x + (p - G.off x) = p := by omega
        rw [heq] at hnb
        exact hnb
      · rw [htQold i (by omega)] at hy
        exact htMono y (G.hasEdge_snd_lt hy) (hsExp i (by omega) y hy)
    · simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at hsIn
      omega
    · have hm'' : (RAMProg.execFor (rOff + 4) (inBFS.exec inp)
          (G.off (x + 1) - G.off x) 0 sa).2.2 ≤ BMax :=
        hmIn.trans (max_le ((by omega : _ ≤ G.numEdges).trans hE_le) le_rfl)
      repeat first
        | apply max_le | exact hm'' | exact ho_le | exact ht_le | exact hq_le | exact h1_le
        | exact (by omega : _ ≤ G.numVerts + 1).trans hN1_le
        | exact (by omega : _ ≤ G.numEdges).trans hE_le
        | exact (by omega : _ ≤ TMax).trans hT_le
  -- Induct on fuel to track exact cumulative edge steps
  have hwhile : ∀ fuel s, Inv s → G.numVerts - s.regs rHead < fuel →
      let (s', stp, mw) := RAMProg.execWhile (.binOp .lt (.reg rHead) (.reg rTail)) inp
        (body.exec inp) fuel s
      Inv s' ∧ s'.regs rHead = s'.regs rTail ∧
      stp ≤ 4 + 20 * (G.numVerts - s.regs rHead) +
        14 * ∑ x ∈ (Finset.range G.numVerts).filter
          (fun x ↦ ∀ i < s.regs rHead, s.mem qB i ≠ x), (G.off (x + 1) - G.off x) ∧
      mw ≤ BMax := by
    intro fuel
    induction fuel with
    | zero => intro _ _ h; omega
    | succ fuel ih =>
      intro s hinv hfuel
      dsimp [-ne_eq, RAMProg.execWhile_zero, RAMProg.execWhile_succ]
      have ⟨hsN, hsHT, hsTN, hsQ, hsNod, _, _, _, _, _, _, _⟩ := hinv
      by_cases hlt : s.regs rHead < s.regs rTail
      · simp only [hlt, ↓reduceIte, ne_eq, one_ne_zero]
        have hstep := hbody_step s hinv hlt
        rcases hp : body.exec inp s with ⟨s1, stp1, mw1⟩
        rw [hp] at hstep
        rcases hstep with ⟨hinv1, hH1, hQold, hs1, hm1⟩
        have hrec := ih s1 hinv1 (by omega)
        rcases hq : RAMProg.execWhile (.binOp .lt (.reg rHead) (.reg rTail)) inp
            (body.exec inp) fuel s1 with ⟨s2, stp2, mw2⟩
        rw [hq] at hrec
        rcases hrec with ⟨hinv2, hdone, hs2, hm2⟩
        set x := s.mem qB (s.regs rHead)
        have hx_lt : x < G.numVerts := (hsQ (s.regs rHead) hlt).1
        set S0 := (Finset.range G.numVerts).filter
          (fun z ↦ ∀ i < s.regs rHead, s.mem qB i ≠ z)
        set S1 := (Finset.range G.numVerts).filter
          (fun z ↦ ∀ i < s1.regs rHead, s1.mem qB i ≠ z)
        have hx_in_S0 : x ∈ S0 := by
          simp only [S0, Finset.mem_filter, Finset.mem_range]
          exact ⟨hx_lt, fun i hi ↦ hsNod i (by omega) (s.regs rHead) hlt (by omega)⟩
        have hS1_sub : S1 ⊆ S0.erase x := by
          intro z hz
          simp only [S1, Finset.mem_filter, Finset.mem_range] at hz
          simp only [Finset.mem_erase, S0, Finset.mem_filter, Finset.mem_range]
          refine ⟨?_, hz.1, fun i hi ↦ ?_⟩
          · intro hzx; subst hzx
            have hz' := hz.2 (s.regs rHead) (by omega)
            rw [hQold (s.regs rHead) hlt] at hz'
            exact hz' rfl
          · have hz' := hz.2 i (by omega)
            rwa [hQold i (by omega)] at hz'
        have hsum_split : (G.off (x + 1) - G.off x) +
            ∑ z ∈ S1, (G.off (z + 1) - G.off z) ≤ ∑ z ∈ S0, (G.off (z + 1) - G.off z) := by
          calc (G.off (x + 1) - G.off x) + ∑ z ∈ S1, (G.off (z + 1) - G.off z)
              ≤ (G.off (x + 1) - G.off x) + ∑ z ∈ S0.erase x, (G.off (z + 1) - G.off z) :=
                Nat.add_le_add_left (Finset.sum_le_sum_of_subset hS1_sub) _
            _ = ∑ z ∈ S0, (G.off (z + 1) - G.off z) :=
                Finset.add_sum_erase S0 (fun z ↦ G.off (z + 1) - G.off z) hx_in_S0
        refine ⟨hinv2, hdone, ?_, ?_⟩
        · dsimp only; omega
        · dsimp only
          repeat first
            | apply max_le | exact hm1 | exact hm2 | exact h1_le
            | exact (by omega : _ ≤ G.numVerts + 1).trans hN1_le
      · simp only [hlt, ↓reduceIte, ne_eq]
        refine ⟨hinv, by omega, by omega, ?_⟩
        repeat first
          | apply max_le | exact Nat.zero_le _
          | exact (by omega : _ ≤ G.numVerts + 1).trans hN1_le
  -- Apply hwhile to initial state st
  have hInv0 : Inv st :=
    ⟨hN, by omega, hT0_le, hQueueSeed, hQueueNodup,
      fun x hx ↦ ⟨hTagInQueue x hx, by rintro ⟨i, hi, rfl⟩; exact (hQueueSeed i hi).2⟩,
      hSeedBound,
      fun x hx hne ↦ ⟨x, hx, rfl, ⟨hx, hx, .refl⟩⟩,
      fun _ _ h ↦ h,
      fun _ h ↦ by omega,
      fun _ _ _ _ ↦ rfl,
      fun _ _ _ _ ↦ rfl⟩
  have hbfs_eq : (bfsTagProg rN rHead rTail rOff offB dstB tagB qB).exec inp st =
      let (stF, sF, mF) := RAMProg.execWhile (.binOp .lt (.reg rHead) (.reg rTail)) inp
        (body.exec inp) (G.numVerts + 1) st
      (stF, 2 + sF, max (max (G.numVerts + 1) (max G.numVerts 1)) mF) := by
    change (RAMProg.whileFuel (.binOp .add (.reg rN) (.lit 1))
      (.binOp .lt (.reg rHead) (.reg rTail)) body).exec inp st = _
    simp only [
      RAMProg.exec_whileFuel, RAMExpr.eval_lit, RAMExpr.eval_reg,
      RAMExpr.eval_binOp, RAMExpr.ops_lit, RAMExpr.ops_reg,
      RAMExpr.ops_binOp, RAMExpr.maxVal_lit, RAMExpr.maxVal_reg,
      RAMExpr.maxVal_binOp, RAMBinOp.eval_def, hN, Nat.add_zero]
  rw [hbfs_eq]
  obtain ⟨hInvF, hDone, hsF, hmF⟩ := hwhile (G.numVerts + 1) st hInv0 (by omega)
  rcases hInvF with ⟨_, _, _, _, _, hTQ, _, hSnd, hSeed, hExp, hMemF, hRegF⟩
  have hsum_all : ∑ x ∈ (Finset.range G.numVerts).filter
      (fun x ↦ ∀ i < st.regs rHead, st.mem qB i ≠ x), (G.off (x + 1) - G.off x) ≤ G.numEdges := by
    rw [← G.sum_outDeg]
    exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  refine ⟨fun y hy ↦ ⟨⟨fun hne ↦ ?_, ?_⟩, hSnd y hy⟩, hMemF, hRegF, ?_, ?_⟩
  · obtain ⟨s, hs, hst, hreach⟩ := hSnd y hy hne
    exact ⟨s, hs, by omega, hreach⟩
  · rintro ⟨s, hs, hst, hreach⟩
    have htag_s : (RAMProg.execWhile (.binOp .lt (.reg rHead) (.reg rTail)) inp
        (body.exec inp) (G.numVerts + 1) st).1.mem tagB s ≠ 0 :=
      hSeed s hs hst
    have hgen : ∀ a b, Relation.ReflTransGen G.hasEdge a b → a < G.numVerts →
        (RAMProg.execWhile (.binOp .lt (.reg rHead) (.reg rTail)) inp
          (body.exec inp) (G.numVerts + 1) st).1.mem tagB a ≠ 0 →
        (RAMProg.execWhile (.binOp .lt (.reg rHead) (.reg rTail)) inp
          (body.exec inp) (G.numVerts + 1) st).1.mem tagB b ≠ 0 := by
      intro a b hrel
      induction hrel with
      | refl => intro _ h; exact h
      | @tail b c h_ab h_bc ih =>
        intro ha hta
        have htb := ih ha hta
        have hb_lt : b < G.numVerts := h_bc.1
        obtain ⟨i, hi, hqi⟩ := (hTQ b hb_lt).mp htb
        rw [← hDone] at hi
        exact hExp i hi c (hqi.symm ▸ h_bc)
    exact hgen s y hreach.2.2 hs htag_s
  · omega
  · repeat first
      | apply max_le | exact hmF | exact hN1_le | exact h1_le
      | exact (by omega : _ ≤ G.numVerts + 1).trans hN1_le

end Papers.arxiv_2101_01945
