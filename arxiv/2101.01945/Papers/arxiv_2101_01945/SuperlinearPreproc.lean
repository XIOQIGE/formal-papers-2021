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

public import Papers.arxiv_2101_01945.SuperlinearPreprocPaced
public import Papers.arxiv_2101_01945.ProductGraphRAMSpec

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 7.1: Superlinear Preprocessing with `O(|V_D|)` Delay (Theorem 7.1 & Corollary 7.3)

Assembles the full Section 7.1 enumeration pipeline on a Word-RAM:
1. `buildProductCSRProg`: constructs the unlabeled CSR cross-product graph `G` in `O(|D| |q|)` time.
2. `reverseCSRProg` + `kosarajuSCCProg`: computes the reverse-topological SCC DAG of `G` in
   `O(|V_⊠| + |E_⊠|)` time.
3. Sets pace unit `r8 = max 1 N` and prefix cap `r6 = K = (2V + M + 1) / max 1 N + 1`.
4. Runs `sccDPSortedProg` (for **Theorem 7.1**, sorted) or `sccDPUnsortedProg` (for
   **Corollary 7.3**, unsorted) to precompute prefix lists `Z[c]` of size `min K |sccTargets c|`.
5. Enumerates via `pacedBFSNext` in worst-case `O(|V_D|)` delay.

## Main results

- `crossProductEnumSuperlinearPreprocTheorem` (**Theorem 7.1**): sorted enumeration with
  `O(|q|² · log(max 1 d̄ · |q|) · max 1 d̄ · |D|)` preprocessing and `O(|V_D|)` delay.
- `crossProductEnumSuperlinearPreprocCorollary` (**Corollary 7.3**): unsorted enumeration with
  `O(|q|² · max 1 d̄ · |D|)` preprocessing and `O(|V_D|)` delay.
-/

namespace Papers.arxiv_2101_01945

public section

/-! ### 1. Preprocessing Program & Enumerator Definitions -/

/-- Pace-setup subprogram: sets `r8 = max 1 N` and `r6 = K = (2V + M + 1) / max 1 N + 1`. -/
@[expose] def superlinearPaceSetupProg : RAMProg :=
  RAMProg.seqList
    [ .assign 8 (.binOp .max (.lit 1) (.reg 0))
    , .assign 6 (.binOp .add
        (.binOp .div
          (.binOp .add (.binOp .add (.binOp .mul (.lit 2) (.reg 4)) (.reg 5)) (.lit 1))
          (.reg 8))
        (.lit 1)) ]

/-- Complete preprocessing program for Section 7.1 (`sorted = true` for Theorem 7.1,
`sorted = false` for Corollary 7.3). -/
@[expose] def superlinearPrepProg (sorted : Bool) : RAMProg :=
  RAMProg.seqList
    [ buildProductCSRProg 0 1 2 3 4 5 30 3 4 5 6 7 8 1 2
    , reverseCSRProg 4 30 1 2 11 12 13 14
    , kosarajuSCCProg
    , superlinearPaceSetupProg
    , if sorted then sccDPSortedProg else sccDPUnsortedProg ]

/-- Complete Word-RAM enumerator for Section 7.1 (`sorted = true` for Theorem 7.1,
`sorted = false` for Corollary 7.3). -/
@[expose] def superlinearEnum (sorted : Bool) : RAMEnumerator where
  wExp := 6
  hwExp := by decide
  hasItemReg := 20
  outFstReg := 21
  outSndReg := 22
  prep := superlinearPrepProg sorted
  next := pacedBFSNext

/-! ### 2. Word-Bound & Real-Asymptotic Helper Lemmas -/

private theorem baseBound_encodeDBQuery {Sym : Type*} [Fintype Sym] [DecidableEq Sym]
    (D : AdjGraphDB Sym) (q : RE Sym) :
    let inp := encodeDBQuery (D, q)
    D.numVerts ≤ inp.baseBound ∧
    Fintype.card Sym + 1 ≤ inp.baseBound ∧
    D.numVerts * (Fintype.card Sym + 1) + 1 ≤ inp.baseBound ∧
    D.toGraphDB.edges.card ≤ inp.baseBound ∧
    q.nodeCount ≤ inp.baseBound := by
  set inp := encodeDBQuery (D, q)
  have hadj := encodeAdjGraph_spec D.toAdjSigmaGraph
  dsimp only at hadj
  have hread0 : ∀ idx, inp.read 0 idx = (encodeAdjGraph D.toAdjSigmaGraph).read 0 idx := by
    intro idx; simp [inp, encodeDBQuery_eq, RAMInput.read_eq, encodeAdjGraph_eq]
  have hN : D.numVerts ≤ inp.baseBound := by
    have h1 : inp.read 0 0 = D.numVerts := (hread0 0).trans hadj.2.2.2.1
    rw [← h1]; exact inp.read_le_baseBound 0 0
  have hK : Fintype.card Sym + 1 ≤ inp.baseBound := by
    have h1 : inp.read 0 1 = Fintype.card Sym + 1 := (hread0 1).trans hadj.2.2.2.2.1
    rw [← h1]; exact inp.read_le_baseBound 0 1
  have hnb : (encodeAdjGraph D.toAdjSigmaGraph).numBanks = 3 := rfl
  have hNK : D.numVerts * (Fintype.card Sym + 1) + 1 ≤ inp.baseBound := by
    have h1 : inp.bankLen 1 = D.numVerts * (Fintype.card Sym + 1) + 1 :=
      (show inp.bankLen 1 = (encodeAdjGraph D.toAdjSigmaGraph).bankLen 1 by
        simp [inp, encodeDBQuery_eq, hnb]).trans hadj.2.1
    rw [← h1]; exact inp.bankLen_le_baseBound 1
  have hM : D.toGraphDB.edges.card ≤ inp.baseBound := by
    have h1 : inp.bankLen 2 = D.toGraphDB.edges.card :=
      (show inp.bankLen 2 = (encodeAdjGraph D.toAdjSigmaGraph).bankLen 2 by
        simp [inp, encodeDBQuery_eq, hnb]).trans hadj.2.2.1
    rw [← h1]; exact inp.bankLen_le_baseBound 2
  have hL : q.nodeCount ≤ inp.baseBound := by
    have h1 : inp.bankLen 3 = q.nodeCount := by
      simp [inp, encodeDBQuery_eq, RE.length_toPrefixTokens]
    rw [← h1]; exact inp.bankLen_le_baseBound 3
  exact ⟨hN, hK, hNK, hM, hL⟩

private theorem pow6_bounds (B0 : ℕ) :
    60 ≤ (B0 + 2) ^ 6 ∧
    24 * B0 ^ 4 + 4 * B0 ^ 2 + 1 ≤ (B0 + 2) ^ 6 ∧
    24 * B0 ^ 2 + 20 ≤ (B0 + 2) ^ 6 ∧
    B0 + 3 ≤ (B0 + 2) ^ 6 := by
  have h6 : (B0 + 2) ^ 6 =
      B0 ^ 6 + 12 * B0 ^ 5 + 60 * B0 ^ 4 + 160 * B0 ^ 3 + 240 * B0 ^ 2 + 192 * B0 + 64 := by
    ring
  refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith [Nat.zero_le (B0 ^ 6), Nat.zero_le (B0 ^ 5),
    Nat.zero_le (B0 ^ 4), Nat.zero_le (B0 ^ 3), Nat.zero_le (B0 ^ 2)]

private theorem nat_log2_le_posLog2 (K : ℕ) : (Nat.log 2 K : ℝ) ≤ posLog2 (K : ℝ) := by
  by_cases hK : K = 0
  · subst hK; simp only [Nat.log_zero_right, Nat.cast_zero]; exact posLog2_nonneg _
  · have hpow : (2 : ℝ) ^ Nat.log 2 K ≤ (K : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 hK
    have hlog : (Nat.log 2 K : ℝ) ≤ Real.logb 2 (K : ℝ) := by
      rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity)]
      rwa [Real.rpow_natCast]
    exact hlog.trans (logb_two_le_posLog2 _)

private theorem pace_K_real_bound {Sym : Type*} [Fintype Sym] [DecidableEq Sym]
    (D : AdjGraphDB Sym) (q : RE Sym) (Mprod : ℕ)
    (hMprod : Mprod ≤ 2 * (2 * q.nodeCount) * (D.numVerts + D.toGraphDB.edges.card)) :
    let N := D.numVerts
    let Q := 2 * q.nodeCount
    let V := N * Q
    let K := (2 * V + Mprod + 1) / max 1 N + 1
    (K : ℝ) ≤ (4 * (Fintype.card Sym : ℝ) + 18) *
      max 1 D.toGraphDB.avgDegree * (q.size : ℝ) := by
  intro N Q V K
  have hQ_le : (Q : ℝ) ≤ 2 * (q.size : ℝ) := by
    have h1 : q.nodeCount ≤ q.size := q.nodeCount_le_size
    have h2 : (q.nodeCount : ℝ) ≤ (q.size : ℝ) := by exact_mod_cast h1
    dsimp only [Q]; push_cast; linarith
  have hq1 : (1 : ℝ) ≤ (q.size : ℝ) := by
    have : 1 ≤ q.size := le_trans q.one_le_nodeCount q.nodeCount_le_size
    exact_mod_cast this
  have havg1 : (1 : ℝ) ≤ max 1 D.toGraphDB.avgDegree := le_max_left _ _
  have hS0 : (0 : ℝ) ≤ (Fintype.card Sym : ℝ) := Nat.cast_nonneg _
  by_cases hN0 : N = 0
  · have hM0 : D.toGraphDB.edges.card = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro ⟨u, _, _⟩ _
      exact absurd u.isLt (by omega)
    have hMp0 : Mprod = 0 := by
      rw [hM0] at hMprod; dsimp only [N] at hN0; rw [hN0] at hMprod
      simp only [add_zero, mul_zero, Nat.le_zero] at hMprod; exact hMprod
    have hK2 : K = 2 := by dsimp only [K, V]; rw [hN0, hMp0]; simp
    rw [hK2]; norm_num
    nlinarith [mul_le_mul havg1 hq1 (by norm_num) (by linarith)]
  · have hNpos : 0 < N := Nat.pos_of_ne_zero hN0
    have hmaxN : max 1 N = N := max_eq_right hNpos
    have hNreal : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNpos
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hNpos
    have hE_le : (D.toGraphDB.edges.card : ℝ) ≤
        ((Fintype.card Sym : ℝ) + 1) * (N : ℝ) * max 1 D.toGraphDB.avgDegree := by
      have h1 := D.toGraphDB.graph.card_edges_le_mul_avgDegree
      have hv : (D.toGraphDB.graph.verts.card : ℝ) = (N : ℝ) := by
        simp [AdjGraphDB.toGraphDB_eq, AdjSigmaGraph.toSigmaGraph_eq, N]
      rw [hv] at h1
      calc (D.toGraphDB.edges.card : ℝ)
          ≤ ((Fintype.card Sym : ℝ) + 1) * (N : ℝ) * D.toGraphDB.avgDegree := h1
        _ ≤ ((Fintype.card Sym : ℝ) + 1) * (N : ℝ) * max 1 D.toGraphDB.avgDegree :=
            mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)
    have hMprod_r : (Mprod : ℝ) ≤ 2 * (Q : ℝ) * ((N : ℝ) + (D.toGraphDB.edges.card : ℝ)) := by
      exact_mod_cast hMprod
    have hdiv : (((2 * V + Mprod + 1) / N : ℕ) : ℝ) ≤ (2 * V + Mprod + 1 : ℝ) / (N : ℝ) := by
      rw [le_div_iff₀ hNreal]
      exact_mod_cast Nat.div_mul_le_self (2 * V + Mprod + 1) N
    have hnum : (2 * (V : ℝ) + (Mprod : ℝ) + 1) ≤
        (N : ℝ) * ((2 * (Fintype.card Sym : ℝ) + 7) * max 1 D.toGraphDB.avgDegree * (Q : ℝ)) := by
      have hV_r : (V : ℝ) = (N : ℝ) * (Q : ℝ) := by dsimp only [V]; push_cast; rfl
      have hQ1 : (1 : ℝ) ≤ (Q : ℝ) := by
        have := q.one_le_nodeCount; dsimp only [Q]; exact_mod_cast (by omega : 1 ≤ 2 * q.nodeCount)
      have h2Q : 0 ≤ 2 * (Q : ℝ) := by positivity
      have hmulE : 2 * (Q : ℝ) * (D.toGraphDB.edges.card : ℝ) ≤
          2 * (Q : ℝ) * (((Fintype.card Sym : ℝ) + 1) * (N : ℝ) * max 1 D.toGraphDB.avgDegree) :=
        mul_le_mul_of_nonneg_left hE_le h2Q
      have hNQ_le : (N : ℝ) * (Q : ℝ) ≤ (N : ℝ) * (max 1 D.toGraphDB.avgDegree * (Q : ℝ)) :=
        mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity) havg1) (by positivity)
      have hN_le : (N : ℝ) ≤ (N : ℝ) * (max 1 D.toGraphDB.avgDegree * (Q : ℝ)) :=
        le_mul_of_one_le_right (by positivity) (by nlinarith)
      nlinarith
    have hdiv2 : (2 * (V : ℝ) + (Mprod : ℝ) + 1) / (N : ℝ) ≤
        (2 * (Fintype.card Sym : ℝ) + 7) * max 1 D.toGraphDB.avgDegree * (Q : ℝ) := by
      rw [div_le_iff₀ hNreal]; linarith
    have hK_eq : (K : ℝ) = (((2 * V + Mprod + 1) / N : ℕ) : ℝ) + 1 := by
      dsimp only [K]; rw [hmaxN]; push_cast; rfl
    have hQmul : (2 * (Fintype.card Sym : ℝ) + 7) * max 1 D.toGraphDB.avgDegree * (Q : ℝ) ≤
        (2 * (Fintype.card Sym : ℝ) + 7) * max 1 D.toGraphDB.avgDegree * (2 * (q.size : ℝ)) :=
      mul_le_mul_of_nonneg_left hQ_le (by positivity)
    have h1_le : (1 : ℝ) ≤ max 1 D.toGraphDB.avgDegree * (q.size : ℝ) := by nlinarith
    rw [hK_eq]
    have hcast : (2 * V + Mprod + 1 : ℝ) = 2 * (V : ℝ) + (Mprod : ℝ) + 1 := by ring
    linarith [hdiv, hdiv2, hQmul, h1_le, hcast]

/-! ### 3. Unified Preprocessing & Enumeration Specification -/

private theorem superlinearPrepProg_spec {Sym : Type*} [Fintype Sym] [DecidableEq Sym]
    (sorted : Bool) (D : AdjGraphDB Sym) (q : RE Sym)
    (st0 : RAMState) (sp mp : ℕ)
    (hres : (superlinearPrepProg sorted).exec (encodeDBQuery (D, q)) .init = (st0, sp, mp)) :
    let inp := encodeDBQuery (D, q)
    let N := D.numVerts
    let Q := 2 * q.nodeCount
    ∃ (G : CSRGraph) (K ℓ : ℕ),
      G.numVerts = N * Q ∧
      G.numEdges ≤ 2 * Q * (N + D.toGraphDB.edges.card) ∧
      K = (2 * G.numVerts + G.numEdges + 1) / max 1 N + 1 ∧
      ValidPacedData G N Q K ℓ sorted st0 ∧
      PacedEnumInv G N Q K ℓ sorted st0 st0 ∧
      st0.regs 9 = 0 ∧
      st0.regs 10 = 0 ∧
      (∀ p, p ∈ allPairsFrom G N Q st0 0 ↔ p ∈ D.rpqEvalNat q) ∧
      mp ≤ (inp.baseBound + 2) ^ 6 ∧
      max (G.numVerts * K + 1)
        (max (G.numVerts + 1) (max (G.numEdges + 1) (max (N + 1) (max Q (max K 35))))) ≤
        (inp.baseBound + 2) ^ 6 ∧
      (if sorted then
        sp ≤ (G.numVerts + G.numEdges) *
            (K * (26 * Nat.log 2 K + 65) + 26 * Nat.log 2 K + 310) +
          210 * Q * (N + D.toGraphDB.edges.card) + 250 * G.numVerts + 210
       else
        sp ≤ (G.numVerts + G.numEdges) * (25 * K + 265) +
          210 * Q * (N + D.toGraphDB.edges.card) + 240 * G.numVerts + 210) := by
  let inp := encodeDBQuery (D, q)
  set N := D.numVerts
  set L := q.nodeCount
  set Q := 2 * L
  set M_D := D.toGraphDB.edges.card
  set B0 := inp.baseBound
  have hQ2 : 2 ≤ Q := by have := q.one_le_nodeCount; omega
  obtain ⟨hN_B0, hSig_B0, hNSig_B0, hMD_B0, hL_B0⟩ := baseBound_encodeDBQuery D q
  have hseq : ∀ a b s, (RAMProg.seq a b).exec inp s =
      let r1 := a.exec inp s; let r2 := b.exec inp r1.1
      (r2.1, r1.2.1 + r2.2.1, max r1.2.2 r2.2.2) := fun _ _ _ ↦ rfl
  -- Stage 1: buildProductCSRProg
  have h1 := buildProductCSRProg_spec 0 1 2 3 4 5 30 3 4 5 6 7 8 1 2
    (by decide) (by decide) (by decide) D q .init
  rcases hr1 : (buildProductCSRProg 0 1 2 3 4 5 30 3 4 5 6 7 8 1 2).exec inp .init with
    ⟨st1, s1, m1⟩
  dsimp only at h1; rw [hr1] at h1; dsimp only at h1
  obtain ⟨h1r0, _, _, h1r3, h1r4, h1Mle, h1off0, h1offE, h1mono, h1dstLt, h1edge,
    h1mOth, h1rOth, hs1, hm1⟩ := h1
  set Mprod := st1.regs 5
  let G : CSRGraph :=
    { numVerts := N * Q
      off := st1.mem 1
      dst := st1.mem 2
      hoff0 := h1off0
      hmono := h1mono
      hdst := fun p hp ↦ h1dstLt p (h1offE ▸ hp) }
  have hGedges : G.numEdges = Mprod := h1offE
  -- Stage 2: reverseCSRProg
  have h2 := reverseCSRProg_spec 4 30 1 2 11 12 13 14 (by decide) (by decide) G inp st1
    h1r4 (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun v _ ↦ by
      rw [h1mOth 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) v]
      rfl)
  rcases hr2 : (reverseCSRProg 4 30 1 2 11 12 13 14).exec inp st1 with ⟨st2, s2, m2⟩
  rw [hr2] at h2; dsimp only at h2
  obtain ⟨⟨GR, hGRV, hGRM, hGRoff, hGRdst, hrev⟩, h2mOth, h2rOth, hs2, hm2⟩ := h2
  -- Stage 3: kosarajuSCCProg
  have h3 := kosarajuSCCProg_spec G GR inp st2 hGRV hGRM hrev
    ((h2rOth 4 (by decide)).trans h1r4) ((h2rOth 5 (by decide)).trans hGedges.symm)
    (fun i _ ↦ h2mOth 1 (by decide) (by decide) (by decide) (by decide) i)
    (fun p _ ↦ h2mOth 2 (by decide) (by decide) (by decide) (by decide) p)
    hGRoff hGRdst
    (fun u _ ↦ by
      rw [h2mOth 15 (by decide) (by decide) (by decide) (by decide) u,
        h1mOth 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) u]
      rfl)
    (fun u _ ↦ by
      rw [h2mOth 20 (by decide) (by decide) (by decide) (by decide) u,
        h1mOth 20 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) u]
      rfl)
  rcases hr3 : kosarajuSCCProg.exec inp st2 with ⟨st3, s3, m3⟩
  rw [hr3] at h3; dsimp only at h3
  obtain ⟨h3rOth, h3mOth, hℓ, hcomp_lt, htopo, hscc, hsccOff0, hsccOffL, hsccOffMono,
    hsccVertLt, hsccVertInj, hsccVertSurj, hsccVertComp, hs3, hm3⟩ := h3
  set ℓ := st3.regs 7
  -- Stage 4: superlinearPaceSetupProg
  set K := (2 * G.numVerts + G.numEdges + 1) / max 1 N + 1
  set st4 := (st3.setReg 8 (max 1 N)).setReg 6 K
  have h3r0 : st3.regs 0 = N :=
    (h3rOth 0 (by decide) (by decide)).trans ((h2rOth 0 (by decide)).trans h1r0)
  have h3r3 : st3.regs 3 = Q :=
    (h3rOth 3 (by decide) (by decide)).trans ((h2rOth 3 (by decide)).trans h1r3)
  have h3r4 : st3.regs 4 = G.numVerts :=
    (h3rOth 4 (by decide) (by decide)).trans ((h2rOth 4 (by decide)).trans h1r4)
  have h3r5 : st3.regs 5 = G.numEdges :=
    (h3rOth 5 (by decide) (by decide)).trans ((h2rOth 5 (by decide)).trans hGedges.symm)
  have h4_exec : superlinearPaceSetupProg.exec inp st3 =
      (st4, 8, max (max (max 1 N) (max 1 N))
        (max K (max (max ((2 * G.numVerts + G.numEdges + 1) / max 1 N)
          (max (max (2 * G.numVerts + G.numEdges + 1)
            (max (max (2 * G.numVerts + G.numEdges) (max (max (2 * G.numVerts) (max 2 G.numVerts))
              G.numEdges)) 1)) (max 1 N))) 1))) := by
    dsimp [-ne_eq, superlinearPaceSetupProg, RAMProg.exec_ite, RAMProg.exec_forRange,
      RAMProg.exec_whileFuel]
    simp only [RAMState.setReg_regs_self,
      RAMState.setReg_regs_ne _ (by decide : (4 : ℕ) ≠ 8),
      RAMState.setReg_regs_ne _ (by decide : (5 : ℕ) ≠ 8),
      h3r0, h3r4, h3r5]
    rfl
  have hValidSCC : ValidSCCState G N Q K ℓ st4 :=
    { hQ := hQ2, hK := Nat.succ_pos _, hV := rfl, hℓ := hℓ,
      hr0 := by simp [st4, h3r0], hr3 := by simp [st4, h3r3], hr4 := by simp [st4, h3r4],
      hr5 := by simp [st4, h3r5], hr6 := by simp [st4], hr7 := by simp [st4, ℓ],
      hGoff := fun i _ ↦ by
        simp only [st4, RAMState.setReg_mem]
        rw [h3mOth 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) i,
          h2mOth 1 (by decide) (by decide) (by decide) (by decide) i],
      hGdst := fun p _ ↦ by
        simp only [st4, RAMState.setReg_mem]
        rw [h3mOth 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) p,
          h2mOth 2 (by decide) (by decide) (by decide) (by decide) p],
      hcomp_lt := hcomp_lt, htopo := htopo, hscc := hscc,
      hsccOff0 := hsccOff0, hsccOffL := hsccOffL, hsccOffMono := hsccOffMono,
      hsccVertLt := hsccVertLt, hsccVertInj := hsccVertInj, hsccVertSurj := hsccVertSurj,
      hsccVertComp := hsccVertComp }
  have hBank0 : ∀ b, 24 ≤ b → ∀ a, st4.mem b a = 0 := fun b hb a ↦ by
    simp only [st4, RAMState.setReg_mem]
    rw [h3mOth b (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) a,
      h2mOth b (by omega) (by omega) (by omega) (by omega) a,
      h1mOth b (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) a]
    rfl
  have hPace : 2 * G.numVerts + G.numEdges + 1 ≤ K * max 1 N := by
    have hlt := Nat.lt_mul_div_succ (2 * G.numVerts + G.numEdges + 1)
      (by omega : 0 < max 1 N)
    rw [Nat.mul_comm (max 1 N)] at hlt
    exact le_of_lt hlt
  -- Word bound helpers (all values ≤ (B0 + 2)^6)
  change N ≤ B0 at hN_B0
  change Fintype.card Sym + 1 ≤ B0 at hSig_B0
  change D.numVerts * (Fintype.card Sym + 1) + 1 ≤ B0 at hNSig_B0
  change M_D ≤ B0 at hMD_B0
  change L ≤ B0 at hL_B0
  obtain ⟨h60, h24_4, h24_2, hB3⟩ := pow6_bounds B0
  have hB0_sq : B0 ≤ B0 ^ 2 := Nat.le_self_pow (by decide) B0
  have hQ_le : Q ≤ 2 * B0 := by omega
  have hV_le : G.numVerts ≤ 2 * B0 ^ 2 := by
    calc G.numVerts = N * Q := rfl
      _ ≤ B0 * (2 * B0) := Nat.mul_le_mul hN_B0 hQ_le
      _ = 2 * B0 ^ 2 := by ring
  have hM_le : G.numEdges ≤ 8 * B0 ^ 2 := by
    calc G.numEdges ≤ 2 * Q * (N + M_D) := by rw [hGedges]; exact h1Mle
      _ ≤ 2 * (2 * B0) * (B0 + B0) := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hQ_le) (by omega)
      _ = 8 * B0 ^ 2 := by ring
  have hdiv_le : (2 * G.numVerts + G.numEdges + 1) / max 1 N ≤ 2 * G.numVerts + G.numEdges + 1 :=
    Nat.div_le_self _ _
  have hK_le : K ≤ 12 * B0 ^ 2 + 2 := by omega
  have hVK_le : G.numVerts * K + 1 ≤ (B0 + 2) ^ 6 := by
    have h1 : G.numVerts * K ≤ (2 * B0 ^ 2) * (12 * B0 ^ 2 + 2) :=
      Nat.mul_le_mul hV_le hK_le
    have h2 : (2 * B0 ^ 2) * (12 * B0 ^ 2 + 2) = 24 * B0 ^ 4 + 4 * B0 ^ 2 := by ring
    omega
  have hm1_le : m1 ≤ (B0 + 2) ^ 6 := by
    have h2Q_le : 2 * Q * (N + M_D) + Q + 2 ≤ (B0 + 2) ^ 6 := by
      have : 2 * Q * (N + M_D) ≤ 8 * B0 ^ 2 := by
        calc 2 * Q * (N + M_D) ≤ 2 * (2 * B0) * (B0 + B0) :=
              Nat.mul_le_mul (Nat.mul_le_mul_left 2 hQ_le) (by omega)
          _ = 8 * B0 ^ 2 := by ring
      omega
    exact hm1.trans (by repeat' first | apply max_le | omega)
  have hm2_le : m2 ≤ (B0 + 2) ^ 6 := hm2.trans (by repeat' first | apply max_le | omega)
  have hm3_le : m3 ≤ (B0 + 2) ^ 6 := hm3.trans (by repeat' first | apply max_le | omega)
  have hm4_le : max (max (max 1 N) (max 1 N))
      (max K (max (max ((2 * G.numVerts + G.numEdges + 1) / max 1 N)
        (max (max (2 * G.numVerts + G.numEdges + 1)
          (max (max (2 * G.numVerts + G.numEdges)
            (max (max (2 * G.numVerts) (max 2 G.numVerts)) G.numEdges)) 1))
          (max 1 N))) 1)) ≤ (B0 + 2) ^ 6 := by
    have h1 : max 1 N ≤ (B0 + 2) ^ 6 := by omega
    have h2 : K ≤ (B0 + 2) ^ 6 := by omega
    have h3 : (2 * G.numVerts + G.numEdges + 1) / max 1 N ≤ (B0 + 2) ^ 6 := by omega
    have h4 : 2 * G.numVerts + G.numEdges + 1 ≤ (B0 + 2) ^ 6 := by omega
    have h5 : 2 * G.numVerts + G.numEdges ≤ (B0 + 2) ^ 6 := by omega
    have h6 : 2 * G.numVerts ≤ (B0 + 2) ^ 6 := by omega
    have h7 : 2 ≤ (B0 + 2) ^ 6 := by omega
    have h8 : G.numVerts ≤ (B0 + 2) ^ 6 := by omega
    have h9 : G.numEdges ≤ (B0 + 2) ^ 6 := by omega
    have h10 : 1 ≤ (B0 + 2) ^ 6 := by omega
    exact max_le (max_le h1 h1) (max_le h2 (max_le (max_le h3
      (max_le (max_le h4 (max_le (max_le h5 (max_le (max_le h6 (max_le h7 h8)) h9)) h10)) h1))
      h10))
  have hNextW : max (G.numVerts * K + 1)
      (max (G.numVerts + 1) (max (G.numEdges + 1) (max (N + 1) (max Q (max K 35))))) ≤
      (B0 + 2) ^ 6 := by
    repeat' first | apply max_le | exact hVK_le | omega
  -- Exact reachability correspondence for `allPairsFrom G N Q st0 0`
  have hReaches : ∀ u v : Fin N,
      G.reaches (u.val * Q) (v.val * Q + 1) ↔ (u, v) ∈ rpqEval D.toGraphDB q := by
    intro u v
    simpa [Nat.add_zero] using productCSR_reaches_iff_rpqEval D q G rfl h1edge u v
  -- Compose stages 1..5
  have hcomp_run : (superlinearPrepProg sorted).exec inp .init =
      let r5 := (if sorted then sccDPSortedProg else sccDPUnsortedProg).exec inp st4
      (r5.1, s1 + (s2 + (s3 + (8 + r5.2.1))),
        max m1 (max m2 (max m3 (max
          (max (max (max 1 N) (max 1 N))
            (max K (max (max ((2 * G.numVerts + G.numEdges + 1) / max 1 N)
              (max (max (2 * G.numVerts + G.numEdges + 1)
                (max (max (2 * G.numVerts + G.numEdges)
                  (max (max (2 * G.numVerts) (max 2 G.numVerts)) G.numEdges)) 1))
                (max 1 N))) 1)))
          r5.2.2)))) := by
    dsimp only [superlinearPrepProg, RAMProg.seqList_cons_cons, RAMProg.seqList_singleton]
    rw [hseq, hr1]; dsimp only
    rw [hseq, hr2]; dsimp only
    rw [hseq, hr3]; dsimp only
    rw [hseq, h4_exec]
  rw [hcomp_run] at hres
  -- Helper to check `allPairsFrom` membership once `ValidPacedData` holds
  have hall_iff : ∀ st5, ValidPacedData G N Q K ℓ sorted st5 →
      ∀ p, p ∈ allPairsFrom G N Q st5 0 ↔ p ∈ D.rpqEvalNat q := fun st5 hData ⟨u, v⟩ ↦ by
    rw [(allPairsFrom_zero_props hData).2.1 (u, v), AdjGraphDB.mem_rpqEvalNat_iff]
    constructor
    · rintro ⟨hu, hv, hrc⟩; exact ⟨hu, hv, (hReaches ⟨u, hu⟩ ⟨v, hv⟩).mp hrc⟩
    · rintro ⟨hu, hv, hmem⟩; exact ⟨hu, hv, (hReaches ⟨u, hu⟩ ⟨v, hv⟩).mpr hmem⟩
  -- Helper to check `st4.regs 9 = 0` and `st4.regs 10 = 0`
  have h4r9 : st4.regs 9 = 0 := by
    simp only [st4, RAMState.setReg_regs_ne _ (by decide : (9 : ℕ) ≠ 6),
      RAMState.setReg_regs_ne _ (by decide : (9 : ℕ) ≠ 8)]
    rw [h3rOth 9 (by decide) (by decide), h2rOth 9 (by decide),
      h1rOth 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    rfl
  have h4r10 : st4.regs 10 = 0 := by
    simp only [st4, RAMState.setReg_regs_ne _ (by decide : (10 : ℕ) ≠ 6),
      RAMState.setReg_regs_ne _ (by decide : (10 : ℕ) ≠ 8)]
    rw [h3rOth 10 (by decide) (by decide), h2rOth 10 (by decide),
      h1rOth 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide)]
    rfl
  -- Branch on `sorted`
  cases sorted with
  | true =>
    simp only [↓reduceIte] at hres ⊢
    have h5 := sccDPSortedProg_spec G N Q K ℓ inp st4 hValidSCC (fun y _ ↦ hBank0 24 (by omega) y)
    rcases hr5 : sccDPSortedProg.exec inp st4 with ⟨st5, s5, m5⟩
    rw [hr5] at h5 hres; dsimp only at h5 hres
    rcases Prod.mk.inj hres.symm with ⟨hst5, hrest⟩
    rcases Prod.mk.inj hrest with ⟨hsp_eq, hmp_eq⟩
    rw [hst5, hsp_eq, hmp_eq]
    obtain ⟨h5r, h5m, h5z0, h5mono, h5zL, h5top, hs5, hm5⟩ := h5
    have hData : ValidPacedData G N Q K ℓ true st5 :=
      { hQ := hQ2, hK := hValidSCC.hK, hV := rfl, hℓ := hℓ, hPace := hPace,
        hGoff := fun i hi ↦ (h5m 1 (by decide) (by decide) (by decide) (by decide) i).trans
          (hValidSCC.hGoff i hi),
        hGdst := fun p hp ↦ (h5m 2 (by decide) (by decide) (by decide) (by decide) p).trans
          (hValidSCC.hGdst p hp),
        hcomp_lt := fun u hu ↦ by
          rw [h5m 19 (by decide) (by decide) (by decide) (by decide) u]; exact hcomp_lt u hu,
        hscc := fun u hu v hv ↦ by
          rw [h5m 19 (by decide) (by decide) (by decide) (by decide) u,
            h5m 19 (by decide) (by decide) (by decide) (by decide) v]; exact hscc u hu v hv,
        hzOff0 := h5z0, hzOffMono := h5mono, hzOffL := h5zL,
        hZ := fun c hc ↦ by
          obtain ⟨hTop, hPw⟩ := h5top c hc
          have h19 : st5.mem 19 = st4.mem 19 :=
            funext fun a ↦ h5m 19 (by decide) (by decide) (by decide) (by decide) a
          rw [h19]
          exact ⟨hTop.1, hTop.2.2.1, hTop.2.1, fun _ ↦ ⟨hTop, hPw⟩⟩ }
    have hInv : PacedEnumInv G N Q K ℓ true st5 st5 :=
      { hData := hData,
        hr0 := (h5r 0 (by decide)).trans hValidSCC.hr0,
        hr3 := (h5r 3 (by decide)).trans hValidSCC.hr3,
        hr4 := (h5r 4 (by decide)).trans hValidSCC.hr4,
        hr5 := (h5r 5 (by decide)).trans hValidSCC.hr5,
        hr6 := (h5r 6 (by decide)).trans hValidSCC.hr6,
        hr7 := (h5r 7 (by decide)).trans hValidSCC.hr7,
        hr8 := (h5r 8 (by decide)).trans (by simp [st4]),
        hRO := fun _ _ _ _ _ _ ↦ rfl,
        hCurU := by rw [h5r 9 (by decide), h4r9]; exact Nat.zero_le _,
        hMode := by rw [h5r 10 (by decide), h4r10]; exact Nat.zero_le _,
        hStampsLe := fun v _ ↦ by
          rw [h5m 28 (by decide) (by decide) (by decide) (by decide) v, hBank0 28 (by omega) v]
          exact Nat.zero_le _,
        hTLe := fun y _ ↦ by
          rw [h5m 30 (by decide) (by decide) (by decide) (by decide) y, hBank0 30 (by omega) y]
          exact Nat.zero_le _,
        hInZLe := fun y _ ↦ by
          rw [h5m 31 (by decide) (by decide) (by decide) (by decide) y, hBank0 31 (by omega) y]
          exact Nat.zero_le _,
        hMode1 := fun h1 ↦ by rw [h5r 10 (by decide), h4r10] at h1; omega,
        hMode2 := fun h2 ↦ by rw [h5r 10 (by decide), h4r10] at h2; omega,
        hMode3 := fun h3 ↦ by rw [h5r 10 (by decide), h4r10] at h3; omega }
    have hm5_le : m5 ≤ (B0 + 2) ^ 6 :=
      hm5.trans (by repeat' first | apply max_le | exact hVK_le | omega)
    refine ⟨G, K, ℓ, rfl, by rw [hGedges]; exact h1Mle, rfl, hData, hInv,
      (h5r 9 (by decide)).trans h4r9, (h5r 10 (by decide)).trans h4r10,
      hall_iff st5 hData, ?_, hNextW, ?_⟩
    · exact max_le hm1_le (max_le hm2_le (max_le hm3_le (max_le hm4_le hm5_le)))
    · have hVM : (G.numVerts + G.numEdges) *
            (K * (26 * Nat.log 2 K + 65) + 26 * Nat.log 2 K + 115) +
            190 * G.numVerts + 95 * G.numEdges ≤
          (G.numVerts + G.numEdges) *
            (K * (26 * Nat.log 2 K + 65) + 26 * Nat.log 2 K + 310) := by
        calc (G.numVerts + G.numEdges) *
              (K * (26 * Nat.log 2 K + 65) + 26 * Nat.log 2 K + 115) +
              190 * G.numVerts + 95 * G.numEdges
            ≤ (G.numVerts + G.numEdges) *
              (K * (26 * Nat.log 2 K + 65) + 26 * Nat.log 2 K + 115) +
              (G.numVerts + G.numEdges) * 195 := by omega
          _ = (G.numVerts + G.numEdges) *
              (K * (26 * Nat.log 2 K + 65) + 26 * Nat.log 2 K + 310) := by ring
      have hs1' : s1 ≤ 210 * Q * (D.numVerts + M_D) + 55 := hs1
      omega
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hres ⊢
    have h5 := sccDPUnsortedProg_spec G N Q K ℓ inp st4 hValidSCC
      (fun y _ ↦ hBank0 24 (by omega) y)
    rcases hr5 : sccDPUnsortedProg.exec inp st4 with ⟨st5, s5, m5⟩
    rw [hr5] at h5 hres; dsimp only at h5 hres
    rcases Prod.mk.inj hres.symm with ⟨hst5, hrest⟩
    rcases Prod.mk.inj hrest with ⟨hsp_eq, hmp_eq⟩
    rw [hst5, hsp_eq, hmp_eq]
    obtain ⟨h5r, h5m, h5z0, h5mono, h5zL, h5top, hs5, hm5⟩ := h5
    have hData : ValidPacedData G N Q K ℓ false st5 :=
      { hQ := hQ2, hK := hValidSCC.hK, hV := rfl, hℓ := hℓ, hPace := hPace,
        hGoff := fun i hi ↦ (h5m 1 (by decide) (by decide) (by decide) i).trans
          (hValidSCC.hGoff i hi),
        hGdst := fun p hp ↦ (h5m 2 (by decide) (by decide) (by decide) p).trans
          (hValidSCC.hGdst p hp),
        hcomp_lt := fun u hu ↦ by
          rw [h5m 19 (by decide) (by decide) (by decide) u]; exact hcomp_lt u hu,
        hscc := fun u hu v hv ↦ by
          rw [h5m 19 (by decide) (by decide) (by decide) u,
            h5m 19 (by decide) (by decide) (by decide) v]; exact hscc u hu v hv,
        hzOff0 := h5z0, hzOffMono := h5mono, hzOffL := h5zL,
        hZ := fun c hc ↦ by
          obtain ⟨hnd, hsub, hlen⟩ := h5top c hc
          have h19 : st5.mem 19 = st4.mem 19 :=
            funext fun a ↦ h5m 19 (by decide) (by decide) (by decide) a
          rw [h19]
          exact ⟨hnd, hsub, hlen, fun h ↦ absurd h (by decide)⟩ }
    have hInv : PacedEnumInv G N Q K ℓ false st5 st5 :=
      { hData := hData,
        hr0 := (h5r 0 (by decide)).trans hValidSCC.hr0,
        hr3 := (h5r 3 (by decide)).trans hValidSCC.hr3,
        hr4 := (h5r 4 (by decide)).trans hValidSCC.hr4,
        hr5 := (h5r 5 (by decide)).trans hValidSCC.hr5,
        hr6 := (h5r 6 (by decide)).trans hValidSCC.hr6,
        hr7 := (h5r 7 (by decide)).trans hValidSCC.hr7,
        hr8 := (h5r 8 (by decide)).trans (by simp [st4]),
        hRO := fun _ _ _ _ _ _ ↦ rfl,
        hCurU := by rw [h5r 9 (by decide), h4r9]; exact Nat.zero_le _,
        hMode := by rw [h5r 10 (by decide), h4r10]; exact Nat.zero_le _,
        hStampsLe := fun v _ ↦ by
          rw [h5m 28 (by decide) (by decide) (by decide) v, hBank0 28 (by omega) v]
          exact Nat.zero_le _,
        hTLe := fun y _ ↦ by
          rw [h5m 30 (by decide) (by decide) (by decide) y, hBank0 30 (by omega) y]
          exact Nat.zero_le _,
        hInZLe := fun y _ ↦ by
          rw [h5m 31 (by decide) (by decide) (by decide) y, hBank0 31 (by omega) y]
          exact Nat.zero_le _,
        hMode1 := fun h1 ↦ by rw [h5r 10 (by decide), h4r10] at h1; omega,
        hMode2 := fun h2 ↦ by rw [h5r 10 (by decide), h4r10] at h2; omega,
        hMode3 := fun h3 ↦ by rw [h5r 10 (by decide), h4r10] at h3; omega }
    have hm5_le : m5 ≤ (B0 + 2) ^ 6 :=
      hm5.trans (by repeat' first | apply max_le | exact hVK_le | omega)
    refine ⟨G, K, ℓ, rfl, by rw [hGedges]; exact h1Mle, rfl, hData, hInv,
      (h5r 9 (by decide)).trans h4r9, (h5r 10 (by decide)).trans h4r10,
      hall_iff st5 hData, ?_, hNextW, ?_⟩
    · exact max_le hm1_le (max_le hm2_le (max_le hm3_le (max_le hm4_le hm5_le)))
    · have hVM : (G.numVerts + G.numEdges) * (25 * K + 70) +
            190 * G.numVerts + 95 * G.numEdges ≤
          (G.numVerts + G.numEdges) * (25 * K + 265) := by
        calc (G.numVerts + G.numEdges) * (25 * K + 70) + 190 * G.numVerts + 95 * G.numEdges
            ≤ (G.numVerts + G.numEdges) * (25 * K + 70) + (G.numVerts + G.numEdges) * 195 := by
              omega
          _ = (G.numVerts + G.numEdges) * (25 * K + 265) := by ring
      have hs1' : s1 ≤ 210 * Q * (D.numVerts + M_D) + 55 := hs1
      omega

private theorem superlinearEnum_enumerates_gen {Sym : Type*} [Fintype Sym] [DecidableEq Sym]
    (sorted : Bool) (E : RAMEnumerator)
    (hwExp : E.wExp = 6) (hhas : E.hasItemReg = 20) (hfst : E.outFstReg = 21)
    (hsnd : E.outSndReg = 22) (hprep : E.prep = superlinearPrepProg sorted)
    (hnext : E.next = pacedBFSNext) :
    E.Enumerates (encodeDBQuery (Sym := Sym)) (fun p ↦ p.1.rpqEvalNat p.2) ∧
    (sorted = true →
      ∀ p : AdjGraphDB Sym × RE Sym,
        ((E.runAll (encodeDBQuery p)
          ((p.1.rpqEvalNat p.2).card + 1)).1).Pairwise
          (fun a b ↦ a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 < b.2))) ∧
    (∀ p : AdjGraphDB Sym × RE Sym,
      (E.runAll (encodeDBQuery p)
        ((p.1.rpqEvalNat p.2).card + 1)).2.2.1 ≤ 85 * max 1 p.1.numVerts + 101) := by
  have hcore : ∀ (p : AdjGraphDB Sym × RE Sym)
      (st0 : RAMState) (sp mp : ℕ)
      (_ : E.prep.exec (encodeDBQuery p) .init = (st0, sp, mp))
      (items : List (ℕ × ℕ)) (dMax mTrace : ℕ) (done : Bool)
      (_ : E.runTrace (encodeDBQuery p)
        ((p.1.rpqEvalNat p.2).card + 1) st0 = (items, dMax, mTrace, done)),
      done = true ∧
      items.Nodup ∧
      (∀ x, x ∈ items ↔ x ∈ p.1.rpqEvalNat p.2) ∧
      mp ≤ ((encodeDBQuery p).baseBound + (1 + sp) + 2) ^ E.wExp ∧
      E.TraceWordBounded (encodeDBQuery p)
        ((p.1.rpqEvalNat p.2).card + 1) (1 + sp) st0 ∧
      (sorted = true → items.Pairwise (fun a b ↦ a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 < b.2))) ∧
      dMax ≤ 85 * max 1 p.1.numVerts + 101 := by
    rintro ⟨D, q⟩ st0 sp mp hr0 items dMax mTrace done hrt
    let inp := encodeDBQuery (D, q)
    have hr0' : (superlinearPrepProg sorted).exec (encodeDBQuery (D, q)) .init = (st0, sp, mp) := by
      rw [← hprep]; exact hr0
    obtain ⟨G, K, ℓ, _, _, _, hData, hInv, hr9, hr10, hall_iff, hmp, hNextW, _⟩ :=
      superlinearPrepProg_spec sorted D q st0 sp mp hr0'
    obtain ⟨hnd, _, hpw⟩ := allPairsFrom_zero_props hData
    have hcard_eq : (allPairsFrom G D.numVerts (2 * q.nodeCount) st0 0).length =
        (D.rpqEvalNat q).card := by
      have hfin : (allPairsFrom G D.numVerts (2 * q.nodeCount) st0 0).toFinset =
        D.rpqEvalNat q := by
        ext x; simp [hall_iff x]
      rw [← hfin, List.toFinset_card_of_nodup hnd]
    have hrem0 : remPairs G D.numVerts (2 * q.nodeCount) st0 st0 =
        allPairsFrom G D.numVerts (2 * q.nodeCount) st0 0 := by
      simp [remPairs_eq, hr9, hr10]
    have htrace := pacedBFSNext_runTrace E hnext hhas hfst hsnd
      G D.numVerts (2 * q.nodeCount) K ℓ sorted inp st0 ((inp.baseBound + 2) ^ 6) hNextW
      ((D.rpqEvalNat q).card + 1) (1 + sp) st0 hInv
      (by rw [hrem0, hcard_eq]; omega)
      (by rw [hwExp]; exact Nat.pow_le_pow_left (by omega) 6)
    rw [hrt] at htrace; dsimp only at htrace
    obtain ⟨hitems, hdone, hdMax, _, htwb⟩ := htrace
    rw [hrem0] at hitems
    refine ⟨hdone, hitems ▸ hnd, fun x ↦ by rw [hitems]; exact hall_iff x,
      by rw [hwExp]; exact hmp.trans (Nat.pow_le_pow_left (by omega) 6), htwb,
      fun hs ↦ hitems ▸ hpw hs, hdMax⟩
  refine ⟨fun p ↦ ?_, fun hs p ↦ ?_, fun p ↦ ?_⟩
  · dsimp only [RAMEnumerator.Enumerates_iff]
    rcases hr0 : E.prep.exec (encodeDBQuery p) .init with ⟨st0, sp, mp⟩
    rcases hrt : E.runTrace (encodeDBQuery p)
        ((p.1.rpqEvalNat p.2).card + 1) st0 with ⟨items, dMax, mTrace, done⟩
    dsimp only
    obtain ⟨h1, h2, h3, h4, h5, _, _⟩ := hcore p st0 sp mp hr0 items dMax mTrace done hrt
    exact ⟨h1, h2, h3, h4, h5⟩
  · dsimp only [RAMEnumerator.runAll_eq]
    rcases hr0 : E.prep.exec (encodeDBQuery p) .init with ⟨st0, sp, mp⟩
    rcases hrt : E.runTrace (encodeDBQuery p)
        ((p.1.rpqEvalNat p.2).card + 1) st0 with ⟨items, dMax, mTrace, done⟩
    dsimp only
    exact (hcore p st0 sp mp hr0 items dMax mTrace done hrt).2.2.2.2.2.1 hs
  · dsimp only [RAMEnumerator.runAll_eq]
    rcases hr0 : E.prep.exec (encodeDBQuery p) .init with ⟨st0, sp, mp⟩
    rcases hrt : E.runTrace (encodeDBQuery p)
        ((p.1.rpqEvalNat p.2).card + 1) st0 with ⟨items, dMax, mTrace, done⟩
    dsimp only
    exact (hcore p st0 sp mp hr0 items dMax mTrace done hrt).2.2.2.2.2.2

private theorem delay_bound_real_gen {Sym : Type*} [Fintype Sym] [DecidableEq Sym]
    (sorted : Bool) (E : RAMEnumerator)
    (hwExp : E.wExp = 6) (hhas : E.hasItemReg = 20) (hfst : E.outFstReg = 21)
    (hsnd : E.outSndReg = 22) (hprep : E.prep = superlinearPrepProg sorted)
    (hnext : E.next = pacedBFSNext) :
    ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ p : AdjGraphDB Sym × RE Sym,
      ((E.runAll (encodeDBQuery p)
        ((p.1.rpqEvalNat p.2).card + 1)).2.2.1 : ℝ) ≤
        C₂ * max 1 (p.1.numVerts : ℝ) := by
  have hE := superlinearEnum_enumerates_gen (Sym := Sym) sorted E hwExp hhas hfst hsnd hprep hnext
  refine ⟨186, by norm_num, fun p ↦ ?_⟩
  have hd : ((E.runAll (encodeDBQuery p)
      ((p.1.rpqEvalNat p.2).card + 1)).2.2.1 : ℝ) ≤
      (85 * max 1 p.1.numVerts + 101 : ℕ) := by
    exact_mod_cast hE.2.2 p
  have hm1 : (1 : ℝ) ≤ max 1 (p.1.numVerts : ℝ) := le_max_left _ _
  push_cast at hd
  linarith

private theorem superlinearPreproc_thm_gen (Sym : Type*) [Fintype Sym] [DecidableEq Sym]
    (E : RAMEnumerator)
    (hwExp : E.wExp = 6) (hhas : E.hasItemReg = 20) (hfst : E.outFstReg = 21)
    (hsnd : E.outSndReg = 22) (hprep : E.prep = superlinearPrepProg true)
    (hnext : E.next = pacedBFSNext) :
    E.EnumeratesSorted (encodeDBQuery (Sym := Sym)) (fun p ↦ p.1.rpqEvalNat p.2) ∧
    E.HasPrepAndDelay (encodeDBQuery (Sym := Sym)) (fun p ↦ p.1.rpqEvalNat p.2)
      (fun p ↦ (p.2.size : ℝ) ^ 2 *
        posLog2 (max 1 p.1.toGraphDB.avgDegree * (p.2.size : ℝ)) *
        max 1 p.1.toGraphDB.avgDegree * max 1 (p.1.toGraphDB.graph.size : ℝ))
      (fun p ↦ (p.1.numVerts : ℝ)) := by
  have hE := superlinearEnum_enumerates_gen (Sym := Sym) true E hwExp hhas hfst hsnd hprep hnext
  refine ⟨⟨hE.1, hE.2.1 rfl⟩, ?_,
    delay_bound_real_gen (Sym := Sym) true E hwExp hhas hfst hsnd hprep hnext⟩
  set C_K : ℝ := 4 * (Fintype.card Sym : ℝ) + 18
  set C_log : ℝ := posLog2 C_K + 1
  have hCK_pos : 0 < C_K := by positivity
  have hClog_ge1 : 1 ≤ C_log := by have := posLog2_nonneg C_K; linarith
  refine ⟨12 * (C_K * (26 * C_log + 65) + 26 * C_log + 310) + 2100, by positivity, ?_⟩
  rintro ⟨D, q⟩
  dsimp only [RAMEnumerator.runAll_eq]
  rw [hprep]
  rcases hr0 : (superlinearPrepProg true).exec (encodeDBQuery (D, q)) .init with ⟨st0, sp, mp⟩
  dsimp only
  obtain ⟨G, K, ℓ, hV, hMprod, hKdef, _, _, _, _, _, _, _, hsp⟩ :=
    superlinearPrepProg_spec true D q st0 sp mp hr0
  set qSz : ℝ := (q.size : ℝ)
  set avg : ℝ := max 1 D.toGraphDB.avgDegree
  set sD : ℝ := max 1 (D.toGraphDB.graph.size : ℝ)
  set lg : ℝ := posLog2 (avg * qSz)
  set T : ℝ := qSz ^ 2 * lg * avg * sD
  have hq1 : (1 : ℝ) ≤ qSz := by
    dsimp only [qSz]; exact_mod_cast le_trans q.one_le_nodeCount q.nodeCount_le_size
  have havg1 : (1 : ℝ) ≤ avg := le_max_left _ _
  have hsD1 : (1 : ℝ) ≤ sD := le_max_left _ _
  have hlg1 : (1 : ℝ) ≤ lg := one_le_posLog2 _
  have hT1 : (1 : ℝ) ≤ T := by
    have h1 : (1 : ℝ) ≤ qSz ^ 2 := by rw [sq]; exact one_le_mul_of_one_le_of_one_le hq1 hq1
    have h2 : (1 : ℝ) ≤ qSz ^ 2 * lg := one_le_mul_of_one_le_of_one_le h1 hlg1
    have h3 : (1 : ℝ) ≤ qSz ^ 2 * lg * avg := one_le_mul_of_one_le_of_one_le h2 havg1
    exact one_le_mul_of_one_le_of_one_le h3 hsD1
  have hT_le_max : T ≤ max 1 T := le_max_right _ _
  have hQ_le : ((2 * q.nodeCount : ℕ) : ℝ) ≤ 2 * qSz := by
    have h1 : (q.nodeCount : ℝ) ≤ qSz := by dsimp only [qSz]; exact_mod_cast q.nodeCount_le_size
    push_cast; linarith
  have hNM_le : (D.numVerts : ℝ) + (D.toGraphDB.edges.card : ℝ) ≤ 2 * sD := by
    have h1 : (D.numVerts : ℝ) ≤ (D.toGraphDB.graph.size : ℝ) := by
      have hv : D.toGraphDB.graph.verts.card = D.numVerts := by
        simp [AdjGraphDB.toGraphDB_eq, AdjSigmaGraph.toSigmaGraph_eq]
      have hle : D.numVerts ≤ D.toGraphDB.graph.size :=
        (le_of_eq hv.symm).trans D.toGraphDB.graph.card_verts_le_size
      exact_mod_cast hle
    have h2 : (D.toGraphDB.edges.card : ℝ) ≤ (D.toGraphDB.graph.size : ℝ) := by
      exact_mod_cast D.toGraphDB.graph.card_edges_le_size
    have h3 : (D.toGraphDB.graph.size : ℝ) ≤ sD := le_max_right _ _
    linarith
  have hV_le : (G.numVerts : ℝ) ≤ 4 * qSz * sD := by
    have h1 : (G.numVerts : ℝ) = (D.numVerts : ℝ) * ((2 * q.nodeCount : ℕ) : ℝ) := by
      rw [hV]; push_cast; rfl
    have hN_le : (D.numVerts : ℝ) ≤ 2 * sD := by
      linarith [Nat.cast_nonneg (α := ℝ) D.toGraphDB.edges.card]
    rw [h1]
    calc (D.numVerts : ℝ) * ((2 * q.nodeCount : ℕ) : ℝ)
        ≤ (2 * sD) * (2 * qSz) := mul_le_mul hN_le hQ_le (by positivity) (by positivity)
      _ = 4 * qSz * sD := by ring
  have hM_le : (G.numEdges : ℝ) ≤ 8 * qSz * sD := by
    have h1 : (G.numEdges : ℝ) ≤
        2 * ((2 * q.nodeCount : ℕ) : ℝ) * ((D.numVerts : ℝ) + (D.toGraphDB.edges.card : ℝ)) := by
      exact_mod_cast hMprod
    calc (G.numEdges : ℝ)
        ≤ 2 * (2 * qSz) * (2 * sD) := by
          have h2 : 2 * ((2 * q.nodeCount : ℕ) : ℝ) ≤ 2 * (2 * qSz) := by linarith
          exact h1.trans (mul_le_mul h2 hNM_le (by positivity) (by positivity))
      _ = 8 * qSz * sD := by ring
  have hVM_le : (G.numVerts : ℝ) + (G.numEdges : ℝ) ≤ 12 * qSz * sD := by linarith
  have hK_le : (K : ℝ) ≤ C_K * (avg * qSz) := by
    have h1 := pace_K_real_bound D q G.numEdges hMprod
    dsimp only at h1
    rw [← hV, ← hKdef] at h1
    calc (K : ℝ) ≤ C_K * avg * qSz := h1
      _ = C_K * (avg * qSz) := by ring
  have hlogK_le : (Nat.log 2 K : ℝ) ≤ C_log * lg := by
    calc (Nat.log 2 K : ℝ)
        ≤ posLog2 (K : ℝ) := nat_log2_le_posLog2 K
      _ ≤ posLog2 (C_K * (avg * qSz)) := posLog2_mono (Nat.cast_nonneg _) hK_le
      _ ≤ posLog2 C_K + lg := posLog2_mul_le C_K (avg * qSz)
      _ ≤ posLog2 C_K * lg + lg := by
          have : posLog2 C_K ≤ posLog2 C_K * lg :=
            le_mul_of_one_le_right (posLog2_nonneg C_K) hlg1
          linarith
      _ = C_log * lg := by dsimp only [C_log]; ring
  have hsp_r : ((1 + sp : ℕ) : ℝ) ≤
      ((G.numVerts : ℝ) + (G.numEdges : ℝ)) *
        ((K : ℝ) * (26 * (Nat.log 2 K : ℝ) + 65) + 26 * (Nat.log 2 K : ℝ) + 310) +
      210 * ((2 * q.nodeCount : ℕ) : ℝ) * ((D.numVerts : ℝ) + (D.toGraphDB.edges.card : ℝ)) +
      250 * (G.numVerts : ℝ) + 211 := by
    simp only [↓reduceIte] at hsp
    have hsp1 : 1 + sp ≤ (G.numVerts + G.numEdges) *
          (K * (26 * Nat.log 2 K + 65) + 26 * Nat.log 2 K + 310) +
        210 * (2 * q.nodeCount) * (D.numVerts + D.toGraphDB.edges.card) +
        250 * G.numVerts + 211 := by omega
    exact_mod_cast hsp1
  have hfac_le : (K : ℝ) * (26 * (Nat.log 2 K : ℝ) + 65) + 26 * (Nat.log 2 K : ℝ) + 310 ≤
      (C_K * (26 * C_log + 65) + 26 * C_log + 310) * (avg * qSz * lg) := by
    have haq : (1 : ℝ) ≤ avg * qSz := one_le_mul_of_one_le_of_one_le havg1 hq1
    have haql : (1 : ℝ) ≤ avg * qSz * lg := one_le_mul_of_one_le_of_one_le haq hlg1
    have h1 : 26 * (Nat.log 2 K : ℝ) + 65 ≤ (26 * C_log + 65) * lg := by
      linarith [hlogK_le, hlg1]
    have h2 : (K : ℝ) * (26 * (Nat.log 2 K : ℝ) + 65) ≤
        (C_K * (avg * qSz)) * ((26 * C_log + 65) * lg) :=
      mul_le_mul hK_le h1 (by positivity) (by positivity)
    have h3 : 26 * (Nat.log 2 K : ℝ) ≤ 26 * C_log * (avg * qSz * lg) := by
      have hlg_le : lg ≤ avg * qSz * lg := le_mul_of_one_le_left (posLog2_nonneg _) haq
      have hclog_nn : 0 ≤ 26 * C_log := by positivity
      calc 26 * (Nat.log 2 K : ℝ) ≤ 26 * (C_log * lg) := by linarith [hlogK_le]
        _ = (26 * C_log) * lg := by ring
        _ ≤ (26 * C_log) * (avg * qSz * lg) := mul_le_mul_of_nonneg_left hlg_le hclog_nn
    linarith [h2, h3, haql]
  have hmain_term : ((G.numVerts : ℝ) + (G.numEdges : ℝ)) *
      ((K : ℝ) * (26 * (Nat.log 2 K : ℝ) + 65) + 26 * (Nat.log 2 K : ℝ) + 310) ≤
      12 * (C_K * (26 * C_log + 65) + 26 * C_log + 310) * T := by
    calc ((G.numVerts : ℝ) + (G.numEdges : ℝ)) *
          ((K : ℝ) * (26 * (Nat.log 2 K : ℝ) + 65) + 26 * (Nat.log 2 K : ℝ) + 310)
        ≤ (12 * qSz * sD) * ((C_K * (26 * C_log + 65) + 26 * C_log + 310) * (avg * qSz * lg)) :=
          mul_le_mul hVM_le hfac_le (by positivity) (by positivity)
      _ = 12 * (C_K * (26 * C_log + 65) + 26 * C_log + 310) * T := by dsimp only [T]; ring
  have hqs_le_T : qSz * sD ≤ T := by
    have h1 : qSz ≤ qSz ^ 2 := by rw [sq]; exact le_mul_of_one_le_left (by linarith) hq1
    have h2 : qSz * sD ≤ qSz ^ 2 * sD := mul_le_mul_of_nonneg_right h1 (by positivity)
    have h3 : (1 : ℝ) ≤ lg * avg := one_le_mul_of_one_le_of_one_le hlg1 havg1
    have h4 : qSz ^ 2 * sD ≤ (qSz ^ 2 * sD) * (lg * avg) :=
      le_mul_of_one_le_right (by positivity) h3
    calc qSz * sD ≤ (qSz ^ 2 * sD) * (lg * avg) := h2.trans h4
      _ = T := by dsimp only [T]; ring
  have h210 : 210 * ((2 * q.nodeCount : ℕ) : ℝ) *
      ((D.numVerts : ℝ) + (D.toGraphDB.edges.card : ℝ)) ≤ 840 * T := by
    have h1 : 210 * ((2 * q.nodeCount : ℕ) : ℝ) ≤ 210 * (2 * qSz) := by linarith
    calc 210 * ((2 * q.nodeCount : ℕ) : ℝ) * ((D.numVerts : ℝ) + (D.toGraphDB.edges.card : ℝ))
        ≤ (210 * (2 * qSz)) * (2 * sD) := mul_le_mul h1 hNM_le (by positivity) (by positivity)
      _ = 840 * (qSz * sD) := by ring
      _ ≤ 840 * T := by linarith
  have h250 : 250 * (G.numVerts : ℝ) ≤ 1000 * T := by linarith [hV_le, hqs_le_T]
  have htot : ((1 + sp : ℕ) : ℝ) ≤
      (12 * (C_K * (26 * C_log + 65) + 26 * C_log + 310) + 2100) * T := by
    linarith [hsp_r, hmain_term, h210, h250, hT1]
  exact htot.trans (mul_le_mul_of_nonneg_left hT_le_max (by positivity))

private theorem superlinearPreproc_cor_gen (Sym : Type*) [Fintype Sym] [DecidableEq Sym]
    (E : RAMEnumerator)
    (hwExp : E.wExp = 6) (hhas : E.hasItemReg = 20) (hfst : E.outFstReg = 21)
    (hsnd : E.outSndReg = 22) (hprep : E.prep = superlinearPrepProg false)
    (hnext : E.next = pacedBFSNext) :
    E.Enumerates (encodeDBQuery (Sym := Sym)) (fun p ↦ p.1.rpqEvalNat p.2) ∧
    E.HasPrepAndDelay (encodeDBQuery (Sym := Sym)) (fun p ↦ p.1.rpqEvalNat p.2)
      (fun p ↦ (p.2.size : ℝ) ^ 2 *
        max 1 p.1.toGraphDB.avgDegree * max 1 (p.1.toGraphDB.graph.size : ℝ))
      (fun p ↦ (p.1.numVerts : ℝ)) := by
  have hE := superlinearEnum_enumerates_gen (Sym := Sym) false E hwExp hhas hfst hsnd hprep hnext
  refine ⟨hE.1, ?_,
    delay_bound_real_gen (Sym := Sym) false E hwExp hhas hfst hsnd hprep hnext⟩
  set C_K : ℝ := 4 * (Fintype.card Sym : ℝ) + 18
  have hCK_pos : 0 < C_K := by positivity
  refine ⟨12 * (25 * C_K + 265) + 2100, by positivity, ?_⟩
  rintro ⟨D, q⟩
  dsimp only [RAMEnumerator.runAll_eq]
  rw [hprep]
  rcases hr0 : (superlinearPrepProg false).exec (encodeDBQuery (D, q)) .init with ⟨st0, sp, mp⟩
  dsimp only
  obtain ⟨G, K, ℓ, hV, hMprod, hKdef, _, _, _, _, _, _, _, hsp⟩ :=
    superlinearPrepProg_spec false D q st0 sp mp hr0
  set qSz : ℝ := (q.size : ℝ)
  set avg : ℝ := max 1 D.toGraphDB.avgDegree
  set sD : ℝ := max 1 (D.toGraphDB.graph.size : ℝ)
  set T : ℝ := qSz ^ 2 * avg * sD
  have hq1 : (1 : ℝ) ≤ qSz := by
    dsimp only [qSz]; exact_mod_cast le_trans q.one_le_nodeCount q.nodeCount_le_size
  have havg1 : (1 : ℝ) ≤ avg := le_max_left _ _
  have hsD1 : (1 : ℝ) ≤ sD := le_max_left _ _
  have hT1 : (1 : ℝ) ≤ T := by
    have h1 : (1 : ℝ) ≤ qSz ^ 2 := by rw [sq]; exact one_le_mul_of_one_le_of_one_le hq1 hq1
    have h2 : (1 : ℝ) ≤ qSz ^ 2 * avg := one_le_mul_of_one_le_of_one_le h1 havg1
    exact one_le_mul_of_one_le_of_one_le h2 hsD1
  have hT_le_max : T ≤ max 1 T := le_max_right _ _
  have hQ_le : ((2 * q.nodeCount : ℕ) : ℝ) ≤ 2 * qSz := by
    have h1 : (q.nodeCount : ℝ) ≤ qSz := by dsimp only [qSz]; exact_mod_cast q.nodeCount_le_size
    push_cast; linarith
  have hNM_le : (D.numVerts : ℝ) + (D.toGraphDB.edges.card : ℝ) ≤ 2 * sD := by
    have h1 : (D.numVerts : ℝ) ≤ (D.toGraphDB.graph.size : ℝ) := by
      have hv : D.toGraphDB.graph.verts.card = D.numVerts := by
        simp [AdjGraphDB.toGraphDB_eq, AdjSigmaGraph.toSigmaGraph_eq]
      have hle : D.numVerts ≤ D.toGraphDB.graph.size :=
        (le_of_eq hv.symm).trans D.toGraphDB.graph.card_verts_le_size
      exact_mod_cast hle
    have h2 : (D.toGraphDB.edges.card : ℝ) ≤ (D.toGraphDB.graph.size : ℝ) := by
      exact_mod_cast D.toGraphDB.graph.card_edges_le_size
    have h3 : (D.toGraphDB.graph.size : ℝ) ≤ sD := le_max_right _ _
    linarith
  have hV_le : (G.numVerts : ℝ) ≤ 4 * qSz * sD := by
    have h1 : (G.numVerts : ℝ) = (D.numVerts : ℝ) * ((2 * q.nodeCount : ℕ) : ℝ) := by
      rw [hV]; push_cast; rfl
    have hN_le : (D.numVerts : ℝ) ≤ 2 * sD := by
      linarith [Nat.cast_nonneg (α := ℝ) D.toGraphDB.edges.card]
    rw [h1]
    calc (D.numVerts : ℝ) * ((2 * q.nodeCount : ℕ) : ℝ)
        ≤ (2 * sD) * (2 * qSz) := mul_le_mul hN_le hQ_le (by positivity) (by positivity)
      _ = 4 * qSz * sD := by ring
  have hM_le : (G.numEdges : ℝ) ≤ 8 * qSz * sD := by
    have h1 : (G.numEdges : ℝ) ≤
        2 * ((2 * q.nodeCount : ℕ) : ℝ) * ((D.numVerts : ℝ) + (D.toGraphDB.edges.card : ℝ)) := by
      exact_mod_cast hMprod
    calc (G.numEdges : ℝ)
        ≤ 2 * (2 * qSz) * (2 * sD) := by
          have h2 : 2 * ((2 * q.nodeCount : ℕ) : ℝ) ≤ 2 * (2 * qSz) := by linarith
          exact h1.trans (mul_le_mul h2 hNM_le (by positivity) (by positivity))
      _ = 8 * qSz * sD := by ring
  have hVM_le : (G.numVerts : ℝ) + (G.numEdges : ℝ) ≤ 12 * qSz * sD := by linarith
  have hK_le : (K : ℝ) ≤ C_K * (avg * qSz) := by
    have h1 := pace_K_real_bound D q G.numEdges hMprod
    dsimp only at h1
    rw [← hV, ← hKdef] at h1
    calc (K : ℝ) ≤ C_K * avg * qSz := h1
      _ = C_K * (avg * qSz) := by ring
  have hsp_r : ((1 + sp : ℕ) : ℝ) ≤
      ((G.numVerts : ℝ) + (G.numEdges : ℝ)) * (25 * (K : ℝ) + 265) +
      210 * ((2 * q.nodeCount : ℕ) : ℝ) * ((D.numVerts : ℝ) + (D.toGraphDB.edges.card : ℝ)) +
      240 * (G.numVerts : ℝ) + 211 := by
    simp only [Bool.false_eq_true, ↓reduceIte] at hsp
    have hsp1 : 1 + sp ≤ (G.numVerts + G.numEdges) * (25 * K + 265) +
        210 * (2 * q.nodeCount) * (D.numVerts + D.toGraphDB.edges.card) +
        240 * G.numVerts + 211 := by omega
    exact_mod_cast hsp1
  have hfac_le : 25 * (K : ℝ) + 265 ≤ (25 * C_K + 265) * (avg * qSz) := by
    have haq : (1 : ℝ) ≤ avg * qSz := one_le_mul_of_one_le_of_one_le havg1 hq1
    linarith [hK_le, haq]
  have hmain_term : ((G.numVerts : ℝ) + (G.numEdges : ℝ)) * (25 * (K : ℝ) + 265) ≤
      12 * (25 * C_K + 265) * T := by
    calc ((G.numVerts : ℝ) + (G.numEdges : ℝ)) * (25 * (K : ℝ) + 265)
        ≤ (12 * qSz * sD) * ((25 * C_K + 265) * (avg * qSz)) :=
          mul_le_mul hVM_le hfac_le (by positivity) (by positivity)
      _ = 12 * (25 * C_K + 265) * T := by dsimp only [T]; ring
  have hqs_le_T : qSz * sD ≤ T := by
    have h1 : qSz ≤ qSz ^ 2 := by rw [sq]; exact le_mul_of_one_le_left (by linarith) hq1
    have h2 : qSz * sD ≤ qSz ^ 2 * sD := mul_le_mul_of_nonneg_right h1 (by positivity)
    have h4 : qSz ^ 2 * sD ≤ (qSz ^ 2 * sD) * avg :=
      le_mul_of_one_le_right (by positivity) havg1
    calc qSz * sD ≤ (qSz ^ 2 * sD) * avg := h2.trans h4
      _ = T := by dsimp only [T]; ring
  have h210 : 210 * ((2 * q.nodeCount : ℕ) : ℝ) *
      ((D.numVerts : ℝ) + (D.toGraphDB.edges.card : ℝ)) ≤ 840 * T := by
    have h1 : 210 * ((2 * q.nodeCount : ℕ) : ℝ) ≤ 210 * (2 * qSz) := by linarith
    calc 210 * ((2 * q.nodeCount : ℕ) : ℝ) * ((D.numVerts : ℝ) + (D.toGraphDB.edges.card : ℝ))
        ≤ (210 * (2 * qSz)) * (2 * sD) := mul_le_mul h1 hNM_le (by positivity) (by positivity)
      _ = 840 * (qSz * sD) := by ring
      _ ≤ 840 * T := by linarith
  have h240 : 240 * (G.numVerts : ℝ) ≤ 960 * T := by linarith [hV_le, hqs_le_T]
  have htot : ((1 + sp : ℕ) : ℝ) ≤ (12 * (25 * C_K + 265) + 2100) * T := by
    linarith [hsp_r, hmain_term, h210, h240, hT1]
  exact htot.trans (mul_le_mul_of_nonneg_left hT_le_max (by positivity))

/-! ### 4. Headline Results: Theorem 7.1 and Corollary 7.3 -/

/-- **Theorem 7.1** (*Casel–Schmid*): There is a Word-RAM enumerator that enumerates `rpqEval D q`
in strict lexicographical order with preprocessing time
`O(|q|² · log(max 1 d̄ · |q|) · max 1 d̄ · |D|)` and worst-case delay `O(|V_D|)`. -/
theorem crossProductEnumSuperlinearPreprocTheorem (Sym : Type*) [Fintype Sym] [DecidableEq Sym] :
    ∃ E : RAMEnumerator,
      E.EnumeratesSorted (encodeDBQuery (Sym := Sym)) (fun p ↦ p.1.rpqEvalNat p.2) ∧
      E.HasPrepAndDelay (encodeDBQuery (Sym := Sym)) (fun p ↦ p.1.rpqEvalNat p.2)
        (fun p ↦ (p.2.size : ℝ) ^ 2 *
          posLog2 (max 1 p.1.toGraphDB.avgDegree * (p.2.size : ℝ)) *
          max 1 p.1.toGraphDB.avgDegree * max 1 (p.1.toGraphDB.graph.size : ℝ))
        (fun p ↦ (p.1.numVerts : ℝ)) :=
  ⟨superlinearEnum true,
    superlinearPreproc_thm_gen Sym (superlinearEnum true) rfl rfl rfl rfl rfl rfl⟩

/-- **Corollary 7.3** (*Casel–Schmid*): Dropping the sortedness requirement eliminates the
logarithmic factor from preprocessing, achieving unsorted enumeration of `rpqEval D q` with
preprocessing time `O(|q|² · max 1 d̄ · |D|)` and worst-case delay `O(|V_D|)`. -/
theorem crossProductEnumSuperlinearPreprocCorollary (Sym : Type*) [Fintype Sym] [DecidableEq Sym] :
    ∃ E : RAMEnumerator,
      E.Enumerates (encodeDBQuery (Sym := Sym)) (fun p ↦ p.1.rpqEvalNat p.2) ∧
      E.HasPrepAndDelay (encodeDBQuery (Sym := Sym)) (fun p ↦ p.1.rpqEvalNat p.2)
        (fun p ↦ (p.2.size : ℝ) ^ 2 *
          max 1 p.1.toGraphDB.avgDegree * max 1 (p.1.toGraphDB.graph.size : ℝ))
        (fun p ↦ (p.1.numVerts : ℝ)) :=
  ⟨superlinearEnum false,
    superlinearPreproc_cor_gen Sym (superlinearEnum false) rfl rfl rfl rfl rfl rfl⟩

end

end Papers.arxiv_2101_01945
