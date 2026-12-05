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

public import Papers.arxiv_2101_01945.ProductGraphRAM

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lemma 3.2 (`crossProductSizeLemma`): Specification & Reachability Bridge

Packages `buildProductCSRProg` into the standalone Word-RAM machine `productGraphRAM`, proving
Lemma 3.2 (`crossProductSizeLemma`) in `O(|D| |q|)` time and establishing exact reachability
equivalence (`productCSR_reaches_iff_rpqEval`) with `rpqEval` via Lemma 3.3.
-/

namespace Papers.arxiv_2101_01945

public section

/-- Reachability bridge: on any unlabeled CSR `G` matching the edges of
`productSigmaGraph D.toGraphDB (thompsonNFA q)`, `G.reaches (u * Q + 0) (v * Q + 1)` holds if and
only if `(u, v) ∈ rpqEval D.toGraphDB q`. -/
theorem productCSR_reaches_iff_rpqEval {Sym : Type*} [Fintype Sym] [DecidableEq Sym]
    (D : AdjGraphDB Sym) (q : RE Sym) (G : CSRGraph)
    (hN : G.numVerts = D.numVerts * (2 * q.nodeCount))
    (hedge : ∀ (u v : Fin D.numVerts) (p p' : Fin (ThompsonRaw.ofRE q).numStates),
      (∃ k, G.off (u.val * (2 * q.nodeCount) + p.val) ≤ k ∧
            k < G.off (u.val * (2 * q.nodeCount) + p.val + 1) ∧
            G.dst k = v.val * (2 * q.nodeCount) + p'.val) ↔
        ∃ x : Option Sym,
          ((u, p), x, (v, p')) ∈ (productSigmaGraph D.toGraphDB (thompsonNFA q)).edges)
    (u v : Fin D.numVerts) :
    let Q := 2 * q.nodeCount
    G.reaches (u.val * Q + 0) (v.val * Q + 1) ↔ (u, v) ∈ rpqEval D.toGraphDB q := by
  set Q := 2 * q.nodeCount
  have hnum : (ThompsonRaw.ofRE q).numStates = Q := ThompsonRaw.ofRE_numStates q
  have hQ_pos : 0 < Q := by have := q.one_le_nodeCount; omega
  have hQ_ge2 : 2 ≤ Q := by have := q.one_le_nodeCount; omega
  let p0 : Fin (ThompsonRaw.ofRE q).numStates := ⟨0, hnum.symm ▸ hQ_pos⟩
  let pf : Fin (ThompsonRaw.ofRE q).numStates := ⟨1, hnum.symm ▸ (by omega)⟩
  have hreaches_equiv : ∀ (u₁ v₁ : Fin D.numVerts)
      (p₁ p₂ : Fin (ThompsonRaw.ofRE q).numStates),
      G.reaches (u₁.val * Q + p₁.val) (v₁.val * Q + p₂.val) ↔
        (productSigmaGraph D.toGraphDB (thompsonNFA q)).reaches (u₁, p₁) (v₁, p₂) := by
    intro u₁ v₁ p₁ p₂
    have hp1 : p₁.val < Q := hnum ▸ p₁.isLt
    have hp2 : p₂.val < Q := hnum ▸ p₂.isLt
    constructor
    · intro h
      have hgen : ∀ a b, Relation.ReflTransGen G.hasEdge a b →
          ∀ (ha : a < D.numVerts * Q) (hb : b < D.numVerts * Q),
            (productSigmaGraph D.toGraphDB (thompsonNFA q)).reaches
              (⟨a / Q, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact ha)⟩,
                ⟨a % Q, hnum.symm ▸ Nat.mod_lt a hQ_pos⟩)
              (⟨b / Q, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hb)⟩,
                ⟨b % Q, hnum.symm ▸ Nat.mod_lt b hQ_pos⟩) := by
        intro a b hrt
        induction hrt with
        | refl =>
          intro ha _
          exact SigmaGraph.reaches_refl (Finset.mem_univ _)
        | @tail w z _ hstep ih =>
          intro ha hz
          have hw_lt : w < D.numVerts * Q := hN ▸ hstep.1
          have h1 := ih ha hw_lt
          rcases hstep with ⟨_, k, hk1, hk2, hdst⟩
          let uw : Fin D.numVerts :=
            ⟨w / Q, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hw_lt)⟩
          let pw : Fin (ThompsonRaw.ofRE q).numStates := ⟨w % Q, hnum.symm ▸ Nat.mod_lt w hQ_pos⟩
          let uz : Fin D.numVerts :=
            ⟨z / Q, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hz)⟩
          let pz : Fin (ThompsonRaw.ofRE q).numStates := ⟨z % Q, hnum.symm ▸ Nat.mod_lt z hQ_pos⟩
          have hw_eq : uw.val * Q + pw.val = w := by
            dsimp only [uw, pw]; rw [Nat.mul_comm]; exact Nat.div_add_mod w Q
          have hz_eq : uz.val * Q + pz.val = z := by
            dsimp only [uz, pz]; rw [Nat.mul_comm]; exact Nat.div_add_mod z Q
          have ⟨x, hx⟩ := (hedge uw uz pw pz).mp ⟨k, hw_eq.symm ▸ hk1, hw_eq.symm ▸ hk2,
            hdst.trans hz_eq.symm⟩
          by_cases heq : (uw, pw) = (uz, pz)
          · rw [← heq]; exact h1
          · exact ⟨Finset.mem_univ _, Finset.mem_univ _,
              Relation.ReflTransGen.tail h1.2.2 ⟨heq, x, hx⟩⟩
      have ha : u₁.val * Q + p₁.val < D.numVerts * Q := by
        calc u₁.val * Q + p₁.val < u₁.val * Q + Q := by omega
          _ = (u₁.val + 1) * Q := by ring
          _ ≤ D.numVerts * Q := Nat.mul_le_mul_right Q u₁.isLt
      have hb : v₁.val * Q + p₂.val < D.numVerts * Q := by
        calc v₁.val * Q + p₂.val < v₁.val * Q + Q := by omega
          _ = (v₁.val + 1) * Q := by ring
          _ ≤ D.numVerts * Q := Nat.mul_le_mul_right Q v₁.isLt
      have hres := hgen _ _ h.2.2 ha hb
      have hdiv1 : (u₁.val * Q + p₁.val) / Q = u₁.val := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hQ_pos, Nat.div_eq_of_lt hp1, Nat.zero_add]
      have hmod1 : (u₁.val * Q + p₁.val) % Q = p₁.val := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hp1]
      have hdiv2 : (v₁.val * Q + p₂.val) / Q = v₁.val := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hQ_pos, Nat.div_eq_of_lt hp2, Nat.zero_add]
      have hmod2 : (v₁.val * Q + p₂.val) % Q = p₂.val := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hp2]
      simpa [Fin.ext_iff, hdiv1, hmod1, hdiv2, hmod2] using hres
    · intro h
      have hgen : ∀ x y : Fin D.numVerts × Fin (ThompsonRaw.ofRE q).numStates,
          Relation.ReflTransGen (productSigmaGraph D.toGraphDB (thompsonNFA q)).underlyingRel x y →
            G.reaches (x.1.val * Q + x.2.val) (y.1.val * Q + y.2.val) := by
        intro x y hrt
        induction hrt with
        | refl =>
          have hx2 : x.2.val < Q := hnum ▸ x.2.isLt
          have hx : x.1.val * Q + x.2.val < G.numVerts := by
            rw [hN]
            calc x.1.val * Q + x.2.val < x.1.val * Q + Q := by omega
              _ = (x.1.val + 1) * Q := by ring
              _ ≤ D.numVerts * Q := Nat.mul_le_mul_right Q x.1.isLt
          exact ⟨hx, hx, .refl⟩
        | @tail w z _ hstep ih =>
          rcases hstep with ⟨_, c, hc⟩
          obtain ⟨k, hk1, hk2, hdst⟩ := (hedge w.1 z.1 w.2 z.2).mpr ⟨c, hc⟩
          have hw2 : w.2.val < Q := hnum ▸ w.2.isLt
          have hw : w.1.val * Q + w.2.val < G.numVerts := by
            rw [hN]
            calc w.1.val * Q + w.2.val < w.1.val * Q + Q := by omega
              _ = (w.1.val + 1) * Q := by ring
              _ ≤ D.numVerts * Q := Nat.mul_le_mul_right Q w.1.isLt
          have hz2 : z.2.val < Q := hnum ▸ z.2.isLt
          have hz : z.1.val * Q + z.2.val < G.numVerts := by
            rw [hN]
            calc z.1.val * Q + z.2.val < z.1.val * Q + Q := by omega
              _ = (z.1.val + 1) * Q := by ring
              _ ≤ D.numVerts * Q := Nat.mul_le_mul_right Q z.1.isLt
          exact ⟨ih.1, hz, Relation.ReflTransGen.tail ih.2.2 ⟨hw, k, hk1, hk2, hdst⟩⟩
      exact hgen (u₁, p₁) (v₁, p₂) h.2.2
  dsimp only
  rw [show (0 : ℕ) = p0.val from rfl, show (1 : ℕ) = pf.val from rfl, hreaches_equiv u v p0 pf]
  have hp0_eq : (⟨(ThompsonRaw.ofRE q).start, (ThompsonRaw.ofRE q).hstart⟩ :
      Fin (ThompsonRaw.ofRE q).numStates) = p0 := Fin.ext (ThompsonRaw.ofRE_start q)
  have hpf_eq : (⟨(ThompsonRaw.ofRE q).final, (ThompsonRaw.ofRE q).hfinal⟩ :
      Fin (ThompsonRaw.ofRE q).numStates) = pf := Fin.ext (ThompsonRaw.ofRE_final q)
  have hnfa_eq : SigmaNFA.single (thompsonNFA q).graph (Finset.mem_univ p0) (Finset.mem_univ pf) =
      thompsonNFA q := by
    simp only [thompsonNFA_eq, ThompsonRaw.toNFA_eq, SigmaNFA.single_eq, hp0_eq, hpf_eq]
  have hlang : (SigmaNFA.single (thompsonNFA q).graph (Finset.mem_univ p0)
      (Finset.mem_univ pf)).lang = q.lang := by
    rw [hnfa_eq]; exact thompsonNFA_lang q
  have hred := reduceEvalToSTTCLemma D.toGraphDB q (thompsonNFA q).graph p0 pf
    (Finset.mem_univ p0) (Finset.mem_univ pf) hlang u v
  rw [hnfa_eq] at hred
  exact hred.symm

/-- Output predicate for Lemma 3.2: `out` represents the exact unlabeled CSR of the product graph
`G_⊠(D, thompsonNFA q)` with `|V_⊠| = |V_D| · (2 · q.nodeCount)` vertices. -/
@[expose] def IsProductCSROutput {Sym : Type*} [Fintype Sym] [DecidableEq Sym]
    (p : AdjGraphDB Sym × RE Sym) (out : RAMInput) : Prop :=
  let D := p.1
  let q := p.2
  let N := D.numVerts
  let Q := 2 * q.nodeCount
  ∃ Mprod : ℕ,
    Mprod ≤ 2 * Q * (N + D.toGraphDB.edges.card) ∧
    out.bankLen 0 = 3 ∧
    out.bankLen 1 = N * Q + 1 ∧
    out.bankLen 2 = Mprod ∧
    out.read 0 0 = N ∧
    out.read 0 1 = Q ∧
    out.read 0 2 = Mprod ∧
    out.read 1 0 = 0 ∧
    out.read 1 (N * Q) = Mprod ∧
    (∀ w < N * Q, out.read 1 w ≤ out.read 1 (w + 1)) ∧
    (∀ k < Mprod, out.read 2 k < N * Q) ∧
    (∀ (u v : Fin N) (p₁ p₂ : Fin (ThompsonRaw.ofRE q).numStates),
      (∃ k, out.read 1 (u.val * Q + p₁.val) ≤ k ∧
            k < out.read 1 (u.val * Q + p₁.val + 1) ∧
            out.read 2 k = v.val * Q + p₂.val) ↔
        ∃ x : Option Sym,
          ((u, p₁), x, (v, p₂)) ∈ (productSigmaGraph D.toGraphDB (thompsonNFA q)).edges)

/-- Word-RAM machine for Lemma 3.2 (`crossProductSizeLemma`). -/
@[expose] def productGraphRAM : WordRAM where
  wExp := 3
  hwExp := by omega
  outBanks := 3
  outLenReg := fun b ↦ if b = 0 then 6 else if b = 1 then 7 else 5
  outBank := fun b ↦ b
  prog := RAMProg.seqList
    [ buildProductCSRProg 0 1 2 3 4 5 10 3 4 5 6 7 8 1 2
    , .assign 6 (.lit 3)
    , .assign 7 (.binOp .add (.reg 4) (.lit 1))
    , .store (.lit 0) (.lit 0) (.reg 0)
    , .store (.lit 0) (.lit 1) (.reg 3)
    , .store (.lit 0) (.lit 2) (.reg 5)
    ]

private theorem productGraphRAM_spec_main (Sym : Type*) [Fintype Sym] [DecidableEq Sym]
    (p : AdjGraphDB Sym × RE Sym) :
    productGraphRAM.WordBounded (encodeDBQuery p) ∧
    IsProductCSROutput p (productGraphRAM.evalRaw (encodeDBQuery p)) ∧
    productGraphRAM.time (encodeDBQuery p) ≤
      210 * (2 * p.2.nodeCount) * (p.1.numVerts + p.1.toGraphDB.edges.card) + 62 := by
  rcases p with ⟨D, q⟩
  set inp := encodeDBQuery (D, q)
  set N := D.numVerts
  set K := Fintype.card Sym + 1
  set L := q.nodeCount
  set Q := 2 * L
  set E := D.toGraphDB.edges.card
  let bp := buildProductCSRProg 0 1 2 3 4 5 10 3 4 5 6 7 8 1 2
  have hbp := buildProductCSRProg_spec 0 1 2 3 4 5 10 3 4 5 6 7 8 1 2
    (by decide) (by omega) (by decide) D q .init
  dsimp only at hbp
  rcases hpB : bp.exec inp .init with ⟨stB, sB, mB⟩
  rw [show (buildProductCSRProg 0 1 2 3 4 5 10 3 4 5 6 7 8 1 2).exec inp .init =
    (stB, sB, mB) from hpB] at hbp
  dsimp only at hbp
  rcases hbp with ⟨hB_rN, hB_rK, hB_rL, hB_rQ, hB_rNQ, hB_Mprod, hB_off0, hB_offEnd, hB_mono,
    hB_dstLt, hB_edge, _, _, hsB, hmB⟩
  set Mprod := stB.regs 5
  set stF := (((((stB.setReg 6 3).setReg 7 (N * Q + 1)).setMem 0 0 N).setMem 0 1 Q).setMem
    0 2 Mprod)
  have hrun : productGraphRAM.runInit inp =
      (stF, sB + 6,
        max mB (max 3 (max (max (N * Q + 1) (max (N * Q) 1))
          (max N (max (max 1 Q) (max 2 Mprod)))))) := by
    change (RAMProg.seq bp
      (RAMProg.seq (.assign 6 (.lit 3))
        (RAMProg.seq (.assign 7 (.binOp .add (.reg 4) (.lit 1)))
          (RAMProg.seq (.store (.lit 0) (.lit 0) (.reg 0))
            (RAMProg.seq (.store (.lit 0) (.lit 1) (.reg 3))
              (.store (.lit 0) (.lit 2) (.reg 5))))))).exec inp .init = _
    dsimp [-ne_eq, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
    rw [hpB]; dsimp only
    simp only [
      RAMState.setReg_regs_ne _ (by omega : (4 : ℕ) ≠ 6),
      RAMState.setReg_regs_ne _ (by omega : (0 : ℕ) ≠ 7),
      RAMState.setReg_regs_ne _ (by omega : (0 : ℕ) ≠ 6),
      RAMState.setReg_regs_ne _ (by omega : (3 : ℕ) ≠ 7),
      RAMState.setReg_regs_ne _ (by omega : (3 : ℕ) ≠ 6),
      RAMState.setReg_regs_ne _ (by omega : (5 : ℕ) ≠ 7),
      RAMState.setReg_regs_ne _ (by omega : (5 : ℕ) ≠ 6),
      hB_rNQ, hB_rN, hB_rQ, Nat.zero_max, stF]
    rfl
  have htime_le : productGraphRAM.time inp ≤ 210 * Q * (N + E) + 62 := by
    rw [WordRAM.time_eq, hrun]; dsimp only [Q, L, N, E] at *; omega
  refine ⟨?_, ?_, htime_le⟩
  · -- WordBounded
    set Z := inp.baseBound + productGraphRAM.time inp + 2
    have hZ_ge3 : 3 ≤ Z := by have := productGraphRAM.one_le_time inp; omega
    have hadj := encodeAdjGraph_spec D.toAdjSigmaGraph
    dsimp only at hadj
    have hread0 : ∀ idx, inp.read 0 idx = (encodeAdjGraph D.toAdjSigmaGraph).read 0 idx := by
      intro idx; simp [inp, encodeDBQuery_eq, RAMInput.read_eq, encodeAdjGraph_eq]
    have hN_base : N ≤ inp.baseBound := by
      have h1 : inp.read 0 0 = N := (hread0 0).trans hadj.2.2.2.1
      rw [← h1]; exact inp.read_le_baseBound 0 0
    have hK_base : K ≤ inp.baseBound := by
      have h1 : inp.read 0 1 = K := (hread0 1).trans hadj.2.2.2.2.1
      rw [← h1]; exact inp.read_le_baseBound 0 1
    have hE_base : E ≤ inp.baseBound := by
      have h1 : inp.read 0 2 = E := (hread0 2).trans hadj.2.2.2.2.2.1
      rw [← h1]; exact inp.read_le_baseBound 0 2
    have hNK1_base : N * K + 1 ≤ inp.baseBound := by
      have hlen1 : inp.bankLen 1 = N * K + 1 := by
        have := hadj.2.1
        simpa [inp, encodeDBQuery_eq, RAMInput.bankLen_eq, encodeAdjGraph_eq, N, K] using this
      rw [← hlen1]; exact inp.bankLen_le_baseBound 1
    have hL_base : L ≤ inp.baseBound := by
      have hlen3 : inp.bankLen 3 = L := by
        simp [inp, encodeDBQuery_eq, RE.length_toPrefixTokens, L]
      rw [← hlen3]; exact inp.bankLen_le_baseBound 3
    have hsq : ∀ x, x ≤ 4 * Z * Z → x ≤ Z ^ 3 := fun x hx ↦ by
      rcases le_or_gt 4 Z with h4 | h4
      · calc x ≤ 4 * Z * Z := hx
          _ ≤ Z * Z * Z := by clear * - h4; nlinarith
          _ = Z ^ 3 := by ring
      · have h2b := inp.two_le_baseBound
        have h1t := productGraphRAM.one_le_time inp
        omega
    have hlin : ∀ x, x ≤ 4 * Z → x ≤ Z ^ 3 := fun x hx ↦ hsq x (by clear * - hZ_ge3 hx; nlinarith)
    have h10_Z : 10 ≤ Z ^ 3 := (by decide : 10 ≤ 3 ^ 3).trans (Nat.pow_le_pow_left hZ_ge3 3)
    have hprod_Z : 2 * Q * (N + E) + Q + 2 ≤ Z ^ 3 := by
      have h2b := inp.two_le_baseBound
      have h1t := productGraphRAM.one_le_time inp
      have hZ5 : 5 ≤ Z := by omega
      have htot : N + E + L ≤ inp.baseBound := by
        have h1 : inp.bankLen 1 + inp.bankLen 2 + inp.bankLen 3 ≤ inp.totalWords := by
          simp [RAMInput.totalWords_eq, inp, encodeDBQuery_eq,
            Finset.sum_range_succ]
        have hlen1 : inp.bankLen 1 = N * K + 1 := by
          have := hadj.2.1
          simpa [inp, encodeDBQuery_eq, RAMInput.bankLen_eq, encodeAdjGraph_eq, N, K] using this
        have hlen2 : inp.bankLen 2 = E := by
          have := hadj.2.2.1
          simpa [inp, encodeDBQuery_eq, RAMInput.bankLen_eq, encodeAdjGraph_eq, E,
            AdjGraphDB.toGraphDB_eq, GraphDB.edges_eq] using this
        have hlen3 : inp.bankLen 3 = L := by
          simp [inp, encodeDBQuery_eq, RE.length_toPrefixTokens, L]
        have hN_le_NK : N ≤ N * K := by
          calc N = N * 1 := (Nat.mul_one N).symm
            _ ≤ N * K := Nat.mul_le_mul_left N (Nat.succ_pos _)
        have htw_le : inp.totalWords ≤ inp.baseBound :=
          (Nat.le_add_right _ _).trans (le_max_right 2 _)
        clear * - h1 hlen1 hlen2 hlen3 hN_le_NK htw_le; omega
      have h4prod : 4 * L * (N + E) ≤ (N + E + L) ^ 2 := by
        have hsq0 : 0 ≤ ((N + E : ℤ) - L) ^ 2 := sq_nonneg _
        clear * - hsq0; zify; nlinarith
      have h2Q_le : 2 * Q * (N + E) + Q + 2 ≤ Z ^ 2 + 2 * Z + 2 := by
        have h1 : (N + E + L) ^ 2 ≤ Z ^ 2 := Nat.pow_le_pow_left (by omega) 2
        have h2 : 2 * Q * (N + E) = 4 * L * (N + E) := by ring
        clear * - h1 h2 h4prod htot hZ5; omega
      clear * - hZ5 h2Q_le; nlinarith
    have hNK1_Z : D.numVerts * (Fintype.card Sym + 1) + 1 ≤ Z ^ 3 :=
      hlin _ (by dsimp only [N, K] at hNK1_base; omega)
    have hK3_Z : Fintype.card Sym + 1 + 3 ≤ Z ^ 3 :=
      hlin _ (by dsimp only [K] at hK_base; omega)
    have hmB_Z : mB ≤ Z ^ 3 := hmB.trans (max_le hprod_Z
      (max_le hNK1_Z (max_le hK3_Z
        ((by decide : max 3 (max 4 (max 5 (max 6 (max 7 (max 8 (max 1 (max 2 2))))))) ≤ 10).trans
          h10_Z))))
    have hNQ1_Z : N * Q + 1 ≤ Z ^ 3 :=
      (by clear * - hZ_ge3; nlinarith : N * Q + 1 ≤ 2 * Q * (N + E) + Q + 2).trans hprod_Z
    have hMprod_Z : Mprod ≤ Z ^ 3 :=
      (by dsimp only [N, Q, L, E] at hB_Mprod ⊢; omega : Mprod ≤ 2 * Q * (N + E) + Q + 2).trans
        hprod_Z
    rw [WordRAM.wordBounded_iff, WordRAM.maxWord_eq, hrun]; dsimp only [productGraphRAM]
    clear * - hmB_Z hNQ1_Z hMprod_Z h10_Z hlin hN_base hE_base hL_base hprod_Z
    repeat first
      | apply max_le | exact hmB_Z | exact hNQ1_Z | exact hMprod_Z
      | exact hlin _ (by omega) | exact (by omega : N * Q ≤ N * Q + 1).trans hNQ1_Z
  · -- IsProductCSROutput
    have hrun_st : (productGraphRAM.runInit inp).1 = stF := by rw [hrun]
    have hr5 : stF.regs 5 = Mprod := by simp [stF, RAMState.setMem_regs, Mprod]
    have hr6 : stF.regs 6 = 3 := by simp [stF, RAMState.setMem_regs]
    have hr7 : stF.regs 7 = N * Q + 1 := by simp [stF, RAMState.setMem_regs]
    have heval_eq : productGraphRAM.evalRaw inp =
        { numBanks := 3
          len := fun b ↦ if b = 0 then 3 else if b = 1 then N * Q + 1 else Mprod
          data := fun b i ↦ stF.mem b i } := by
      rw [WordRAM.evalRaw_eq, hrun_st]
      refine congrArg₂ (RAMInput.mk 3) ?_ rfl
      funext b; dsimp only [productGraphRAM]
      split_ifs <;> simp only [hr5, hr6, hr7]
    have hm1 : ∀ a, stF.mem 1 a = stB.mem 1 a := fun a ↦ by simp [stF, RAMState.setMem_eq]
    have hm2 : ∀ a, stF.mem 2 a = stB.mem 2 a := fun a ↦ by simp [stF, RAMState.setMem_eq]
    dsimp only [IsProductCSROutput]
    refine ⟨Mprod, hB_Mprod, ?_⟩
    rw [heval_eq]
    refine ⟨rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [stF, RAMState.setMem_eq, N]
    · simp [stF, RAMState.setMem_eq, Q, L]
    · simp [stF, RAMState.setMem_eq]
    · simp [hm1, hB_off0]
    · simp [hm1, hB_offEnd, N, Q, L]
    · intro w hw
      have hw' : w < N * Q := hw
      simpa [RAMInput.read_eq, hm1, show w < N * Q + 1 by omega, show w + 1 < N * Q + 1 by omega]
        using hB_mono w hw
    · intro k hk
      simpa [RAMInput.read_eq, hm2, hk] using hB_dstLt k hk
    · intro u v p₁ p₂
      have hp1 : p₁.val < Q :=
        lt_of_lt_of_eq p₁.isLt (ThompsonRaw.ofRE_numStates q)
      have hlt1 : u.val * (2 * q.nodeCount) + p₁.val < N * Q + 1 := by
        have : u.val * Q + p₁.val < N * Q + 1 := by
          calc u.val * Q + p₁.val < u.val * Q + Q := by omega
            _ = (u.val + 1) * Q := by ring
            _ ≤ N * Q := Nat.mul_le_mul_right Q u.isLt
            _ < N * Q + 1 := by omega
        exact this
      have hlt2 : u.val * (2 * q.nodeCount) + p₁.val + 1 < N * Q + 1 := by
        have : u.val * Q + p₁.val + 1 < N * Q + 1 := by
          calc u.val * Q + p₁.val + 1 ≤ u.val * Q + Q := by omega
            _ = (u.val + 1) * Q := by ring
            _ ≤ N * Q := Nat.mul_le_mul_right Q u.isLt
            _ < N * Q + 1 := by omega
        exact this
      simp only [RAMInput.read_eq, show (1 : ℕ) < 3 by omega, show (1 : ℕ) ≠ 0 by omega,
        show (2 : ℕ) < 3 by omega, show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega,
        ↓reduceIte, hlt1, hlt2, true_and, hm1, hm2]
      rw [← hB_edge u v p₁ p₂]
      have hwalk : ∀ d, u.val * (2 * q.nodeCount) + p₁.val + 1 + d ≤
        D.numVerts * (2 * q.nodeCount) →
          stB.mem 1 (u.val * (2 * q.nodeCount) + p₁.val + 1) ≤
            stB.mem 1 (u.val * (2 * q.nodeCount) + p₁.val + 1 + d) := by
        intro d
        induction d with
        | zero => intro _; exact le_rfl
        | succ d ih => intro hd; exact (ih (by omega)).trans (hB_mono _ (by omega))
      have hle_end : stB.mem 1 (u.val * (2 * q.nodeCount) + p₁.val + 1) ≤ Mprod := by
        have hle := hwalk (D.numVerts * (2 * q.nodeCount) - (u.val * (2 * q.nodeCount) + p₁.val +
          1))
          (by dsimp only [N, Q, L] at hlt2; omega)
        rwa [show u.val * (2 * q.nodeCount) + p₁.val + 1 +
            (D.numVerts * (2 * q.nodeCount) - (u.val * (2 * q.nodeCount) + p₁.val + 1)) =
            D.numVerts * (2 * q.nodeCount) by dsimp only [N, Q, L] at hlt2; omega,
          hB_offEnd] at hle
      constructor
      · rintro ⟨k, hk1, hk2, hmk⟩
        have hkM : k < Mprod := by omega
        simp only [hkM, ↓reduceIte] at hmk
        exact ⟨k, hk1, hk2, hmk⟩
      · rintro ⟨k, hk1, hk2, hmk⟩
        have hkM : k < Mprod := by omega
        exact ⟨k, hk1, hk2, by simpa [hkM] using hmk⟩

/-- **Lemma 3.2 (`crossProductSizeLemma`)**: For any graph database `D` and regular expression `q`,
the cross-product graph `G_⊠(D, thompsonNFA q)` has `|V_⊠| = |V_D| · |V_M| = O(|V_D| |q|)` vertices
and `|E_⊠| ≤ (|E_D| + |V_D|) · |E_M| = O(|D| |q|)` edges, and can be constructed on a Word-RAM from
`encodeDBQuery (D, q)` in `O(|D| |q|)` time. -/
theorem crossProductSizeLemma (Sym : Type*) [Fintype Sym] [DecidableEq Sym] :
    ∃ M : WordRAM,
      M.Computes (encodeDBQuery (Sym := Sym)) IsProductCSROutput ∧
      M.RunsInTime (encodeDBQuery (Sym := Sym))
        (fun p ↦ (p.1.toGraphDB.graph.size : ℝ) * (p.2.size : ℝ)) ∧
      (∀ (D : AdjGraphDB Sym) (q : RE Sym),
        (productSigmaGraph D.toGraphDB (thompsonNFA q)).verts.card =
          D.numVerts * (2 * q.nodeCount) ∧
        (productSigmaGraph D.toGraphDB (thompsonNFA q)).edges.card ≤
          (D.toGraphDB.edges.card + D.numVerts) * (thompsonNFA q).graph.edges.card) := by
  have hmain := productGraphRAM_spec_main Sym
  refine ⟨productGraphRAM, fun p ↦ ⟨(hmain p).1, (hmain p).2.1⟩,
    ⟨(1000 : ℝ), by positivity, fun ⟨D, q⟩ ↦ ?_⟩, fun D q ↦ ?_⟩
  · have hnc : q.nodeCount ≤ q.size := q.nodeCount_le_size
    have hDsz : D.numVerts + D.toGraphDB.edges.card ≤ 2 * D.toGraphDB.graph.size := by
      have hv : D.numVerts ≤ D.toGraphDB.graph.size := by
        simpa [AdjGraphDB.toGraphDB_eq, AdjSigmaGraph.toSigmaGraph_eq] using
          D.toGraphDB.graph.card_verts_le_size
      have he : D.toGraphDB.edges.card ≤ D.toGraphDB.graph.size :=
        D.toGraphDB.graph.card_edges_le_size
      omega
    have ht : productGraphRAM.time (encodeDBQuery (D, q)) ≤
        840 * (D.toGraphDB.graph.size * q.size) + 62 := by
      have h1 := (hmain (D, q)).2.2
      dsimp only at h1
      have h2 : 210 * (2 * q.nodeCount) * (D.numVerts + D.toGraphDB.edges.card) ≤
          840 * (D.toGraphDB.graph.size * q.size) := by
        have hq : 210 * (2 * q.nodeCount) ≤ 420 * q.size := by omega
        calc 210 * (2 * q.nodeCount) * (D.numVerts + D.toGraphDB.edges.card)
            ≤ (420 * q.size) * (2 * D.toGraphDB.graph.size) := Nat.mul_le_mul hq hDsz
          _ = 840 * (D.toGraphDB.graph.size * q.size) := by ring
      omega
    have htR : (productGraphRAM.time (encodeDBQuery (D, q)) : ℝ) ≤
        840 * ((D.toGraphDB.graph.size : ℝ) * (q.size : ℝ)) + 62 := by exact_mod_cast ht
    set S := max 1 ((D.toGraphDB.graph.size : ℝ) * (q.size : ℝ))
    have h1S : (1 : ℝ) ≤ S := le_max_left _ _
    have hDqS : (D.toGraphDB.graph.size : ℝ) * (q.size : ℝ) ≤ S := le_max_right _ _
    linarith
  · have hv : D.toGraphDB.verts.card = D.numVerts := by
      simp [AdjGraphDB.toGraphDB_eq, AdjSigmaGraph.toSigmaGraph_eq, GraphDB.verts_eq]
    refine ⟨?_, ?_⟩
    · rw [card_productSigmaGraph_verts, hv]
      simp [thompsonNFA_eq, ThompsonRaw.toNFA_eq, SigmaNFA.single_eq,
        ThompsonRaw.toSigmaGraph_eq, ThompsonRaw.ofRE_numStates]
    · have h := card_productSigmaGraph_edges_le D.toGraphDB (thompsonNFA q)
      rw [hv] at h
      linarith

end

end Papers.arxiv_2101_01945
