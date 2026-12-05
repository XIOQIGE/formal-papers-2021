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

public import Papers.arxiv_2101_01945.ProductGraphRAMSpec
public import Papers.arxiv_2101_01945.GraphTraversal

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 5.1 (Upper Bounds): `RPQ-Witness` & `RPQ-Boole` in `O(|D||q|)`

Defines the three Section 5.1 RPQ problem specifications (`rpqTestPred`, `rpqBoolePred`,
`IsRPQWitnessOutput`) and constructs the `O(|D||q|)` Word-RAM algorithm `rpqWitnessRAM` via
`buildProductCSRProg` + multi-source tagged BFS (`bfsTagProg`), establishing the upper-bound core
of Theorem 5.4 (`ccCheckUpperBoundsTheorem`).
-/

namespace Papers.arxiv_2101_01945

public section

/-! ### Problem Specifications for `RPQ-Test`, `RPQ-Boole`, and `RPQ-Witness` -/

/-- Decision predicate for `RPQ-Test` (Check): whether `(u, v) ∈ q(D)`. -/
@[expose] def rpqTestPred {Sym : Type*} [Fintype Sym] [DecidableEq Sym]
    (inst : AdjGraphDB Sym × RE Sym × ℕ × ℕ) : Prop :=
  (inst.2.2.1, inst.2.2.2) ∈ inst.1.rpqEvalNat inst.2.1

theorem rpqTestPred_iff {Sym : Type*} [Fintype Sym] [DecidableEq Sym]
    (inst : AdjGraphDB Sym × RE Sym × ℕ × ℕ) :
    rpqTestPred inst ↔ (inst.2.2.1, inst.2.2.2) ∈ inst.1.rpqEvalNat inst.2.1 := Iff.rfl

/-- Decision predicate for `RPQ-Boole`: whether `q(D) ≠ ∅`. -/
@[expose] def rpqBoolePred {Sym : Type*} [Fintype Sym] [DecidableEq Sym]
    (p : AdjGraphDB Sym × RE Sym) : Prop :=
  rpqBoole p.1.toGraphDB p.2

theorem rpqBoolePred_iff {Sym : Type*} [Fintype Sym] [DecidableEq Sym]
    (p : AdjGraphDB Sym × RE Sym) :
    rpqBoolePred p ↔ rpqBoole p.1.toGraphDB p.2 := Iff.rfl

/-- Relational output specification for `RPQ-Witness`: bank `0` has length `3`, cell `0` is `1` iff
`q(D) ≠ ∅`, and whenever cell `0` is `1`, `(cell 1, cell 2) ∈ q(D)`. -/
@[expose] def IsRPQWitnessOutput {Sym : Type*} [Fintype Sym] [DecidableEq Sym]
    (p : AdjGraphDB Sym × RE Sym) (out : RAMInput) : Prop :=
  out.bankLen 0 = 3 ∧
  (out.read 0 0 = 1 ↔ rpqBoole p.1.toGraphDB p.2) ∧
  (out.read 0 0 = 1 → (out.read 0 1, out.read 0 2) ∈ p.1.rpqEvalNat p.2)

/-! ### `O(|D||q|)` Word-RAM Algorithm for `RPQ-Witness` (and `RPQ-Boole`) -/

/-- Core Word-RAM program solving `RPQ-Witness` on `encodeDBQuery (D, q)`:
1. Build the CSR of `G_⊠(D, thompsonNFA q)` in banks `1` (`off`) and `2` (`dst`).
2. Seed `tagB := 9` with `tagB[u * Q] := u + 1` and queue `qB := 10` with `qB[u] := u * Q`.
3. Run `bfsTagProg` to propagate source vertex tags across all reachable product vertices.
4. Scan `v = 0 .. N - 1` for any `tagB[v * Q + 1] ≠ 0`, recording `(1, tag - 1, v)`.
5. Store `[found, witU, witV]` in bank `0`. -/
@[expose] def rpqWitnessProg : RAMProg :=
  RAMProg.seqList
    [ buildProductCSRProg 0 1 2 3 4 5 10 3 4 5 6 7 8 1 2
    , .forRange 6 (.reg 0)
        (RAMProg.seqList
          [ .assign 7 (.binOp .mul (.reg 6) (.reg 3))
          , .store (.lit 9) (.reg 7) (.binOp .add (.reg 6) (.lit 1))
          , .store (.lit 10) (.reg 6) (.reg 7)
          ])
    , .assign 7 (.lit 0)
    , .assign 8 (.reg 0)
    , bfsTagProg 4 7 8 20 1 2 9 10
    , .assign 9 (.lit 0)
    , .assign 10 (.lit 0)
    , .assign 11 (.lit 0)
    , .forRange 6 (.reg 0)
        (RAMProg.seqList
          [ .load 13 (.lit 9) (.binOp .add (.binOp .mul (.reg 6) (.reg 3)) (.lit 1))
          , .ite (.reg 13)
              (RAMProg.seqList
                [ .assign 9 (.lit 1)
                , .assign 10 (.binOp .sub (.reg 13) (.lit 1))
                , .assign 11 (.reg 6)
                ])
              .skip
          ])
    , .store (.lit 0) (.lit 0) (.reg 9)
    , .store (.lit 0) (.lit 1) (.reg 10)
    , .store (.lit 0) (.lit 2) (.reg 11)
    , .assign 12 (.lit 3)
    , .assign 14 (.lit 1)
    ]

/-- `O(|D||q|)` Word-RAM solving `RPQ-Witness`. -/
@[expose] def rpqWitnessRAM : WordRAM where
  wExp := 3
  hwExp := by omega
  outBanks := 1
  outLenReg := fun _ ↦ 12
  outBank := fun _ ↦ 0
  prog := rpqWitnessProg

/-- `O(|D||q|)` Word-RAM deciding `RPQ-Boole` (reusing `rpqWitnessProg`, exposing cell `0` only). -/
@[expose] def rpqBooleRAM : WordRAM where
  wExp := 3
  hwExp := by omega
  outBanks := 1
  outLenReg := fun _ ↦ 14
  outBank := fun _ ↦ 0
  prog := rpqWitnessProg

private def rpqWitnessSeedBody : RAMProg := RAMProg.seqList
  [ .assign 7 (.binOp .mul (.reg 6) (.reg 3))
  , .store (.lit 9) (.reg 7) (.binOp .add (.reg 6) (.lit 1))
  , .store (.lit 10) (.reg 6) (.reg 7)
  ]

private def rpqWitnessScanBody : RAMProg := RAMProg.seqList
  [ .load 13 (.lit 9) (.binOp .add (.binOp .mul (.reg 6) (.reg 3)) (.lit 1))
  , .ite (.reg 13)
      (RAMProg.seqList
        [ .assign 9 (.lit 1)
        , .assign 10 (.binOp .sub (.reg 13) (.lit 1))
        , .assign 11 (.reg 6)
        ])
      .skip
  ]

private theorem rpqWitness_phase2_seed (inp : RAMInput) (N Q Mprod : ℕ) (hQ_pos : 0 < Q)
    (stB : RAMState)
    (hB_rN : stB.regs 0 = N) (hB_rQ : stB.regs 3 = Q) (hB_rNQ : stB.regs 4 = N * Q)
    (hB_rM : stB.regs 5 = Mprod) (hB_m0 : ∀ a, stB.mem 0 a = 0)
    (hB_m9 : ∀ a, stB.mem 9 a = 0) :
    let (stS, sS, mS) := RAMProg.execFor 6 (rpqWitnessSeedBody.exec inp) N 0 stB
    stS.regs 0 = N ∧ stS.regs 3 = Q ∧ stS.regs 4 = N * Q ∧ stS.regs 5 = Mprod ∧
    (∀ a, stS.mem 1 a = stB.mem 1 a) ∧ (∀ a, stS.mem 2 a = stB.mem 2 a) ∧
    (∀ a, stS.mem 0 a = 0) ∧
    (∀ x, stS.mem 9 x = if ∃ u < N, x = u * Q then x / Q + 1 else 0) ∧
    (∀ i < N, stS.mem 10 i = i * Q) ∧
    sS ≤ 6 * N ∧ mS ≤ max N (max (N * Q + 1) (max (N + 1) 10)) := by
  set Bseed := max (N * Q + 1) (max (N + 1) 10)
  let SeedInv (k : ℕ) (s : RAMState) : Prop :=
    s.regs 0 = N ∧ s.regs 3 = Q ∧ s.regs 4 = N * Q ∧ s.regs 5 = Mprod ∧
    (∀ a, s.mem 1 a = stB.mem 1 a) ∧ (∀ a, s.mem 2 a = stB.mem 2 a) ∧
    (∀ a, s.mem 0 a = 0) ∧
    (∀ x, s.mem 9 x = if ∃ u < k, x = u * Q then x / Q + 1 else 0) ∧
    (∀ i < k, s.mem 10 i = i * Q)
  have hSeed := RAMProg.execFor_inv 6 (rpqWitnessSeedBody.exec inp) N SeedInv (fun _ ↦ 5) Bseed
    (fun u hu s hInv ↦ by
      rcases hInv with ⟨hr0, hr3, hr4, hr5, hm1, hm2, hm0, hm9, hm10⟩
      dsimp [-ne_eq, rpqWitnessSeedBody, RAMProg.exec_ite, RAMProg.exec_forRange,
        RAMProg.exec_whileFuel]
      simp only [RAMState.setReg_regs_self,
        RAMState.setReg_regs_ne _ (by decide : (3 : ℕ) ≠ 6),
        RAMState.setReg_regs_ne _ (by decide : (6 : ℕ) ≠ 7), hr3]
      have huQ_lt : u * Q < N * Q := Nat.mul_lt_mul_of_pos_right hu hQ_pos
      refine ⟨⟨by simp [RAMState.setMem_regs, hr0], by simp [RAMState.setMem_regs, hr3],
        by simp [RAMState.setMem_regs, hr4], by simp [RAMState.setMem_regs, hr5],
        fun a ↦ by simp [RAMState.setMem_eq, hm1 a],
        fun a ↦ by simp [RAMState.setMem_eq, hm2 a], fun a ↦ by simp [RAMState.setMem_eq, hm0 a],
        ?_, ?_⟩, by omega, ?_⟩
      · intro x
        by_cases hx : x = u * Q
        · subst hx
          have hex : ∃ u' < u + 1, u * Q = u' * Q := ⟨u, by omega, rfl⟩
          simp only [RAMState.setMem_eq, show ¬((9 : ℕ) = 10 ∧ u * Q = u) by omega, and_self,
            ↓reduceIte, hex, Nat.mul_div_cancel _ hQ_pos]
        · simp only [RAMState.setMem_eq, show ¬((9 : ℕ) = 10 ∧ x = u) by omega, hx, and_false,
            ↓reduceIte, RAMState.setReg_mem]
          rw [hm9 x]
          have hiff : (∃ u' < u, x = u' * Q) ↔ (∃ u' < u + 1, x = u' * Q) := by
            constructor
            · rintro ⟨u', hu', h⟩; exact ⟨u', by omega, h⟩
            · rintro ⟨u', hu', h⟩
              by_cases he : u' = u
              · subst he; exact False.elim (hx h)
              · exact ⟨u', by omega, h⟩
          simp only [hiff]
      · intro i hi
        by_cases hiu : i = u
        · subst hiu; simp [RAMState.setMem_eq]
        · simp only [RAMState.setMem_eq, hiu, and_false,
            show ¬((10 : ℕ) = 9 ∧ i = u * Q) by omega, ↓reduceIte, RAMState.setReg_mem]
          exact hm10 i (by omega)
      · have hQ_B : Q ≤ Bseed := by
          have : Q ≤ N * Q := Nat.le_mul_of_pos_left Q (by omega)
          have : N * Q + 1 ≤ Bseed := le_max_left _ _
          omega
        have huQ_B : u * Q ≤ Bseed := by have : N * Q + 1 ≤ Bseed := le_max_left _ _; omega
        have hu1_B : u + 1 ≤ Bseed := by
          have : N + 1 ≤ Bseed := (le_max_left _ _).trans (le_max_right _ _)
          omega
        have h10_B : 10 ≤ Bseed := (le_max_right _ _).trans (le_max_right _ _)
        repeat first | apply max_le | exact huQ_B | exact hQ_B | exact hu1_B | exact h10_B | omega)
    stB ⟨hB_rN, hB_rQ, hB_rNQ, hB_rM, fun _ ↦ rfl, fun _ ↦ rfl, hB_m0,
      fun x ↦ by simp [hB_m9 x], fun _ hi ↦ by omega⟩
  rcases hpS : RAMProg.execFor 6 (rpqWitnessSeedBody.exec inp) N 0 stB with ⟨stS, sS, mS⟩
  rw [hpS] at hSeed; dsimp only at hSeed
  rcases hSeed with ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩, hsS, hmS⟩
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at hsS
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, by omega, hmS⟩

private theorem rpqWitness_phase4_scan {Sym : Type*} [Fintype Sym] [DecidableEq Sym]
    (D : AdjGraphDB Sym) (q : RE Sym) (inp : RAMInput) (Q : ℕ) (hQ_ge2 : 2 ≤ Q)
    (stT : RAMState)
    (hT_r0 : stT.regs 0 = D.numVerts) (hT_r3 : stT.regs 3 = Q)
    (hT_tag_spec : ∀ v : Fin D.numVerts,
      (stT.mem 9 (v.val * Q + 1) ≠ 0 ↔ ∃ u : Fin D.numVerts, (u, v) ∈ rpqEval D.toGraphDB q) ∧
      (stT.mem 9 (v.val * Q + 1) ≠ 0 →
        ∃ u : Fin D.numVerts, stT.mem 9 (v.val * Q + 1) = u.val + 1 ∧
          (u, v) ∈ rpqEval D.toGraphDB q)) :
    let N := D.numVerts
    let stSc0 := ((stT.setReg 9 0).setReg 10 0).setReg 11 0
    let (stSc, sSc, mSc) := RAMProg.execFor 6 (rpqWitnessScanBody.exec inp) N 0 stSc0
    stSc.regs 0 = N ∧ stSc.regs 3 = Q ∧ stSc.mem = stT.mem ∧
    (stSc.regs 9 = 0 ∨ stSc.regs 9 = 1) ∧
    (stSc.regs 9 = 1 ↔ ∃ (u v : Fin N), (u, v) ∈ rpqEval D.toGraphDB q) ∧
    (stSc.regs 9 = 1 → (stSc.regs 10, stSc.regs 11) ∈ D.rpqEvalNat q) ∧
    stSc.regs 10 ≤ N ∧ stSc.regs 11 ≤ N ∧
    sSc ≤ 13 * N ∧ mSc ≤ max N (max (N * Q + 1) (max (N + 1) 10)) := by
  set N := D.numVerts
  set stSc0 := ((stT.setReg 9 0).setReg 10 0).setReg 11 0
  set Bscan := max (N * Q + 1) (max (N + 1) 10)
  let ScanInv (k : ℕ) (s : RAMState) : Prop :=
    s.regs 0 = N ∧ s.regs 3 = Q ∧ s.mem = stT.mem ∧
    (s.regs 9 = 0 ∨ s.regs 9 = 1) ∧
    (s.regs 9 = 1 ↔ ∃ (u : Fin N) (v : Fin N), v.val < k ∧ (u, v) ∈ rpqEval D.toGraphDB q) ∧
    (s.regs 9 = 1 → (s.regs 10, s.regs 11) ∈ D.rpqEvalNat q) ∧
    s.regs 10 ≤ N ∧ s.regs 11 ≤ N
  have hScan := RAMProg.execFor_inv 6 (rpqWitnessScanBody.exec inp) N ScanInv (fun _ ↦ 12) Bscan
    (fun v hv s hInv ↦ by
      rcases hInv with ⟨hr0, hr3, hmem, hr9b, hr9iff, hr9wit, hr10le, hr11le⟩
      set tv := stT.mem 9 (v * Q + 1) with htv_def
      have hvQ1_lt : v * Q + 1 < N * Q := by
        calc v * Q + 1 < v * Q + Q := by omega
          _ = (v + 1) * Q := by ring
          _ ≤ N * Q := Nat.mul_le_mul_right Q hv
      have htv_le : tv ≤ N := by
        by_cases h0 : tv = 0
        · omega
        · obtain ⟨u, hu_eq, _⟩ := (hT_tag_spec ⟨v, hv⟩).2 h0
          dsimp only at hu_eq
          rw [htv_def, hu_eq]; exact u.isLt
      have hQ_B : Q ≤ Bscan := by
        have : Q ≤ N * Q := Nat.le_mul_of_pos_left Q (by omega)
        have : N * Q + 1 ≤ Bscan := le_max_left _ _
        omega
      have hvQ1_B : v * Q + 1 ≤ Bscan := by have : N * Q + 1 ≤ Bscan := le_max_left _ _; omega
      have hN1_B : N + 1 ≤ Bscan := (le_max_left _ _).trans (le_max_right _ _)
      have h10_B : 10 ≤ Bscan := (le_max_right _ _).trans (le_max_right _ _)
      dsimp [-ne_eq, rpqWitnessScanBody, RAMProg.exec_ite, RAMProg.exec_forRange,
        RAMProg.exec_whileFuel]
      simp only [RAMState.setReg_regs_self,
        RAMState.setReg_regs_ne _ (by decide : (3 : ℕ) ≠ 6),
        hr3, hmem]
      by_cases htv0 : tv = 0
      · have htv0' : stT.mem 9 (v * Q + 1) = 0 := htv0
        simp only [htv0', ne_eq, not_true_eq_false, ↓reduceIte]
        refine ⟨⟨by simp [hr0], by simp [hr3], by simp [hmem], by simp [hr9b], ?_,
          by simpa using hr9wit, by simp [hr10le], by simp [hr11le]⟩, by omega, ?_⟩
        · simp only [RAMState.setReg_regs_ne _ (by decide : (9 : ℕ) ≠ 13),
            RAMState.setReg_regs_ne _ (by decide : (9 : ℕ) ≠ 6), hr9iff]
          constructor
          · rintro ⟨u, v', hv', huv⟩; exact ⟨u, v', by omega, huv⟩
          · rintro ⟨u, v', hv', huv⟩
            by_cases hvv : v'.val = v
            · have hv'_eq : v' = ⟨v, hv⟩ := Fin.ext hvv
              rw [hv'_eq] at huv
              exact False.elim (((hT_tag_spec ⟨v, hv⟩).1.mpr ⟨u, huv⟩) htv0')
            · exact ⟨u, v', by omega, huv⟩
        · repeat
            first | apply max_le | exact hvQ1_B | exact hQ_B | omega
      · have htvne : ¬ stT.mem 9 (v * Q + 1) = 0 := htv0
        obtain ⟨u, hu_eq, huv⟩ := (hT_tag_spec ⟨v, hv⟩).2 htv0
        simp only [htvne, ne_eq, not_false_eq_true, ↓reduceIte, RAMState.setReg_regs_self,
          RAMState.setReg_regs_ne _ (by decide : (13 : ℕ) ≠ 9),
          RAMState.setReg_regs_ne _ (by decide : (6 : ℕ) ≠ 10),
          RAMState.setReg_regs_ne _ (by decide : (6 : ℕ) ≠ 9),
          RAMState.setReg_regs_ne _ (by decide : (6 : ℕ) ≠ 13)]
        have hsub : stT.mem 9 (v * Q + 1) - 1 = u.val := by rw [hu_eq]; omega
        have h10_le : stT.mem 9 (v * Q + 1) - 1 ≤ N := by rw [hsub]; exact u.isLt.le
        refine ⟨⟨by simp [hr0], by simp [hr3], by simp [hmem], Or.inr (by simp), ?_, ?_,
          by simp [h10_le], by simp [hv.le]⟩, by omega, ?_⟩
        · simp only [RAMState.setReg_regs_ne _ (by decide : (9 : ℕ) ≠ 11),
            RAMState.setReg_regs_ne _ (by decide : (9 : ℕ) ≠ 10), RAMState.setReg_regs_self]
          exact ⟨fun _ ↦ ⟨u, ⟨v, hv⟩, by simp, huv⟩, fun _ ↦ trivial⟩
        · intro _
          simp only [RAMState.setReg_regs_ne _ (by decide : (10 : ℕ) ≠ 11),
            RAMState.setReg_regs_self, hsub, AdjGraphDB.mem_rpqEvalNat_iff]
          exact ⟨u.isLt, hv, huv⟩
        · repeat
            first | apply max_le | exact hvQ1_B | exact hQ_B | omega)
    stSc0
    ⟨by simp [stSc0, hT_r0], by simp [stSc0, hT_r3], rfl, Or.inl (by simp [stSc0]),
     by simp [stSc0], by simp [stSc0], by simp [stSc0], by simp [stSc0]⟩
  rcases hpSc : RAMProg.execFor 6 (rpqWitnessScanBody.exec inp) N 0 stSc0 with ⟨stSc, sSc, mSc⟩
  rw [hpSc] at hScan; dsimp only at hScan
  rcases hScan with ⟨⟨h0, h3, hm, h9b, h9iff, h9wit, h10, h11⟩, hsSc, hmSc⟩
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at hsSc
  dsimp only; rw [hpSc]; dsimp only
  refine ⟨h0, h3, hm, h9b, ?_, h9wit, h10, h11, by omega, hmSc⟩
  rw [h9iff]; constructor
  · rintro ⟨u, v, _, huv⟩; exact ⟨u, v, huv⟩
  · rintro ⟨u, v, huv⟩; exact ⟨u, v, v.isLt, huv⟩

private theorem rpqWitness_phase3_bfs {Sym : Type*} [Fintype Sym] [DecidableEq Sym]
    (D : AdjGraphDB Sym) (q : RE Sym) (inp : RAMInput) (Q : ℕ) (hQ_ge2 : 2 ≤ Q)
    (G : CSRGraph) (hG_nv : G.numVerts = D.numVerts * Q)
    (hG_reaches : ∀ u v : Fin D.numVerts,
      G.reaches (u.val * Q + 0) (v.val * Q + 1) ↔ (u, v) ∈ rpqEval D.toGraphDB q)
    (stS : RAMState) (hS_r0 : stS.regs 0 = D.numVerts) (hS_r3 : stS.regs 3 = Q)
    (hS_r4 : stS.regs 4 = D.numVerts * Q)
    (hS_m1 : ∀ a, stS.mem 1 a = G.off a) (hS_m2 : ∀ a, stS.mem 2 a = G.dst a)
    (hS_m9 : ∀ x, stS.mem 9 x = if ∃ u < D.numVerts, x = u * Q then x / Q + 1 else 0)
    (hS_m10 : ∀ i < D.numVerts, stS.mem 10 i = i * Q) :
    let N := D.numVerts
    let stBfs0 := (stS.setReg 7 0).setReg 8 N
    let (stT, sT, mT) := (bfsTagProg 4 7 8 20 1 2 9 10).exec inp stBfs0
    stT.regs 0 = N ∧ stT.regs 3 = Q ∧
    (∀ v : Fin N,
      (stT.mem 9 (v.val * Q + 1) ≠ 0 ↔ ∃ u : Fin N, (u, v) ∈ rpqEval D.toGraphDB q) ∧
      (stT.mem 9 (v.val * Q + 1) ≠ 0 →
        ∃ u : Fin N, stT.mem 9 (v.val * Q + 1) = u.val + 1 ∧ (u, v) ∈ rpqEval D.toGraphDB q)) ∧
    sT ≤ 20 * G.numVerts + 14 * G.numEdges + 15 ∧
    mT ≤ max (G.numVerts + 1) (max G.numEdges 10) := by
  set N := D.numVerts
  have hQ_pos : 0 < Q := by omega
  set stBfs0 := (stS.setReg 7 0).setReg 8 N
  have hBfs := bfsTagProg_spec 4 7 8 20 1 2 9 10 (by omega) (by omega) (by omega)
    (by decide) (by decide) (by decide) (by decide) G inp stBfs0 N
    (by simp [stBfs0, hS_r4, hG_nv])
    (by simp [stBfs0])
    (by simp only [stBfs0, RAMState.setReg_regs_self, hG_nv]
        exact Nat.le_mul_of_pos_right N hQ_pos)
    (fun i _ ↦ by simp [stBfs0, hS_m1])
    (fun p _ ↦ by simp [stBfs0, hS_m2])
    (fun x _ ↦ by
      simp only [stBfs0, RAMState.setReg_mem, hS_m9]
      split_ifs with hex
      · rcases hex with ⟨u, hu, rfl⟩
        rw [Nat.mul_div_cancel _ hQ_pos]; omega
      · exact Nat.zero_le _)
    (fun i hi ↦ by
      simp only [stBfs0, RAMState.setReg_regs_self] at hi
      simp only [stBfs0, RAMState.setReg_mem, hS_m10 i hi, hS_m9, hG_nv]
      refine ⟨Nat.mul_lt_mul_of_pos_right hi hQ_pos, ?_⟩
      have hex : ∃ u < N, i * Q = u * Q := ⟨i, hi, rfl⟩
      simp only [hex, ↓reduceIte]; exact Nat.succ_ne_zero _)
    (fun i hi j hj hij ↦ by
      simp only [stBfs0, RAMState.setReg_regs_self] at hi hj
      simp only [stBfs0, RAMState.setReg_mem, hS_m10 i hi, hS_m10 j hj]
      intro heq; exact hij (Nat.eq_of_mul_eq_mul_right hQ_pos heq))
    (fun x _ hnz ↦ by
      simp only [stBfs0, RAMState.setReg_mem, hS_m9] at hnz
      split_ifs at hnz with hex
      · rcases hex with ⟨u, hu, rfl⟩
        exact ⟨u, by simp [stBfs0, hu], by simp [stBfs0, hS_m10 u hu]⟩
      · exact False.elim (hnz rfl))
  rcases hpT : (bfsTagProg 4 7 8 20 1 2 9 10).exec inp stBfs0 with ⟨stT, sT, mT⟩
  rw [hpT] at hBfs; dsimp only at hBfs
  rcases hBfs with ⟨hT_tag, _, hT_othR, hsT, hmT⟩
  have hT_r0 : stT.regs 0 = N :=
    (hT_othR 0 (by omega) (by decide) (by decide)).trans (by simp [stBfs0, hS_r0])
  have hT_r3 : stT.regs 3 = Q :=
    (hT_othR 3 (by omega) (by decide) (by decide)).trans (by simp [stBfs0, hS_r3])
  have hT_tag_spec : ∀ v : Fin N,
      (stT.mem 9 (v.val * Q + 1) ≠ 0 ↔ ∃ u : Fin N, (u, v) ∈ rpqEval D.toGraphDB q) ∧
      (stT.mem 9 (v.val * Q + 1) ≠ 0 →
        ∃ u : Fin N, stT.mem 9 (v.val * Q + 1) = u.val + 1 ∧
          (u, v) ∈ rpqEval D.toGraphDB q) := by
    intro v
    have hvQ1 : v.val * Q + 1 < G.numVerts := by
      rw [hG_nv]
      calc v.val * Q + 1 < v.val * Q + Q := by omega
        _ = (v.val + 1) * Q := by ring
        _ ≤ N * Q := Nat.mul_le_mul_right Q v.isLt
    have ht := hT_tag (v.val * Q + 1) hvQ1
    constructor
    · rw [ht.1]
      constructor
      · rintro ⟨s, _, hsnz, hreach⟩
        simp only [stBfs0, RAMState.setReg_mem, hS_m9] at hsnz
        split_ifs at hsnz with hex
        · rcases hex with ⟨u, hu, rfl⟩
          exact ⟨⟨u, hu⟩, (hG_reaches ⟨u, hu⟩ v).mp (by simpa using hreach)⟩
        · exact False.elim (hsnz rfl)
      · rintro ⟨u, huv⟩
        have huQ : u.val * Q < G.numVerts := by
          rw [hG_nv]; exact Nat.mul_lt_mul_of_pos_right u.isLt hQ_pos
        refine ⟨u.val * Q, huQ, ?_, ?_⟩
        · simp only [stBfs0, RAMState.setReg_mem, hS_m9]
          have hex : ∃ u' < N, u.val * Q = u' * Q := ⟨u.val, u.isLt, rfl⟩
          simp only [hex, ↓reduceIte]; exact Nat.succ_ne_zero _
        · simpa using (hG_reaches u v).mpr huv
    · intro hnz
      obtain ⟨s, _, hseq, hreach⟩ := ht.2 hnz
      have hsnz : stBfs0.mem 9 s ≠ 0 := by rw [hseq]; exact hnz
      simp only [stBfs0, RAMState.setReg_mem, hS_m9] at hseq hsnz
      split_ifs at hseq hsnz with hex
      · rcases hex with ⟨u, hu, rfl⟩
        rw [Nat.mul_div_cancel _ hQ_pos] at hseq
        exact ⟨⟨u, hu⟩, hseq.symm, (hG_reaches ⟨u, hu⟩ v).mp (by simpa using hreach)⟩
      · exact False.elim (hnz hseq.symm)
  have hmT' : mT ≤ max (G.numVerts + 1) (max G.numEdges 10) := by
    have hN_le : N ≤ G.numVerts + 1 := by
      rw [hG_nv]; exact (Nat.le_mul_of_pos_right N hQ_pos).trans (Nat.le_succ _)
    exact hmT.trans (max_le (max_le (le_max_left _ _)
      (max_le (le_max_of_le_right (le_max_left _ _)) (hN_le.trans (le_max_left _ _))))
      (le_max_of_le_right (le_max_of_le_right (by omega))))
  dsimp only; rw [hpT]; dsimp only
  exact ⟨hT_r0, hT_r3, hT_tag_spec, hsT, hmT'⟩

private theorem rpqWitness_wordBound (N K L Q E Mprod fnd wu wv mB mS mT mSc Z : ℕ)
    (hQ : Q = 2 * L) (hfnd : fnd = 0 ∨ fnd = 1) (hwu : wu ≤ N) (hwv : wv ≤ N)
    (hMprod : Mprod ≤ 2 * Q * (N + E))
    (hmB : mB ≤ max (2 * Q * (N + E) + Q + 2) (max (N * K + 1) (max (K + 3) 20)))
    (hmS : mS ≤ max N (max (N * Q + 1) (max (N + 1) 10)))
    (hmT : mT ≤ max (N * Q + 1) (max Mprod 10))
    (hmSc : mSc ≤ max N (max (N * Q + 1) (max (N + 1) 10)))
    (hNK_Z : N * K + 1 ≤ Z) (hE_Z : E ≤ Z) (hK_Z : K ≤ Z) (hL_Z : L ≤ Z)
    (hN_Z : N ≤ Z) (hZ15 : 15 ≤ Z) :
    max mB (max (max N mS) (max (max 0 (max N mT))
      (max 0 (max 0 (max 0 (max (max N mSc)
        (max (max 0 (max 0 fnd)) (max (max 0 (max 1 wu))
          (max (max 0 (max 2 wv)) (max 3 1)))))))))) ≤ Z ^ 3 := by
  have hQ_Z : Q ≤ 2 * Z := by omega
  have hZ2_ge : 15 * Z ≤ Z ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right Z hZ15
  have hZ3_ge : 15 * Z ^ 2 ≤ Z ^ 3 := by
    rw [show Z ^ 3 = Z * Z ^ 2 by ring]; exact Nat.mul_le_mul_right (Z ^ 2) hZ15
  have hZ_Z3 : Z ≤ Z ^ 3 := by omega
  have h15_Z3 : 15 ≤ Z ^ 3 := hZ15.trans hZ_Z3
  have hB_Z3 : 2 * Q * (N + E) + Q + 2 ≤ Z ^ 3 := by
    have h1 : 2 * Q * (N + E) ≤ 2 * (2 * Z) * (Z + Z) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 2 hQ_Z) (Nat.add_le_add hN_Z hE_Z)
    have h2 : 2 * (2 * Z) * (Z + Z) = 8 * Z ^ 2 := by ring
    omega
  have hNK1_Z3 : N * K + 1 ≤ Z ^ 3 := hNK_Z.trans hZ_Z3
  have hK3_Z3 : K + 3 ≤ Z ^ 3 := by omega
  have h20_Z3 : 20 ≤ Z ^ 3 := by omega
  have h10_Z3 : 10 ≤ Z ^ 3 := by omega
  have h3_Z3 : 3 ≤ Z ^ 3 := by omega
  have hMp_Z3 : Mprod ≤ Z ^ 3 := by omega
  have hNQ1_Z3 : N * Q + 1 ≤ Z ^ 3 := by
    have : N * Q ≤ 2 * Q * (N + E) := by
      rw [Nat.mul_comm N Q]; exact Nat.mul_le_mul (by omega) (by omega)
    omega
  have hmB_Z3 : mB ≤ Z ^ 3 := hmB.trans (max_le hB_Z3 (max_le hNK1_Z3 (max_le hK3_Z3 h20_Z3)))
  have hmS_Z3 : mS ≤ Z ^ 3 :=
    hmS.trans (max_le (hN_Z.trans hZ_Z3) (max_le hNQ1_Z3 (max_le (by omega) h10_Z3)))
  have hmT_Z3 : mT ≤ Z ^ 3 := hmT.trans (max_le hNQ1_Z3 (max_le hMp_Z3 h10_Z3))
  have hmSc_Z3 : mSc ≤ Z ^ 3 :=
    hmSc.trans (max_le (hN_Z.trans hZ_Z3) (max_le hNQ1_Z3 (max_le (by omega) h10_Z3)))
  have hfnd_Z3 : fnd ≤ Z ^ 3 := by rcases hfnd with rfl | rfl <;> omega
  have h0_Z3 : 0 ≤ Z ^ 3 := Nat.zero_le _
  have h1_Z3 : 1 ≤ Z ^ 3 := by omega
  have h2_Z3 : 2 ≤ Z ^ 3 := by omega
  have hN_Z3 : N ≤ Z ^ 3 := hN_Z.trans hZ_Z3
  have hwu_Z3 : wu ≤ Z ^ 3 := hwu.trans hN_Z3
  have hwv_Z3 : wv ≤ Z ^ 3 := hwv.trans hN_Z3
  repeat' first | apply max_le | exact hmB_Z3 | exact hmS_Z3 | exact hmT_Z3 | exact hmSc_Z3 |
    exact hfnd_Z3 | exact h0_Z3 | exact h1_Z3 | exact h2_Z3 | exact h3_Z3 | exact hN_Z3 |
    exact hwu_Z3 | exact hwv_Z3

private theorem rpqWitness_exec_decomp (inp : RAMInput) (N : ℕ)
    (stB : RAMState) (sB mB : ℕ)
    (hpB : (buildProductCSRProg 0 1 2 3 4 5 10 3 4 5 6 7 8 1 2).exec inp .init = (stB, sB, mB))
    (hB_rN : stB.regs 0 = N)
    (stS : RAMState) (sS mS : ℕ)
    (hpS : RAMProg.execFor 6 (rpqWitnessSeedBody.exec inp) N 0 stB = (stS, sS, mS))
    (hS_r0 : stS.regs 0 = N)
    (stT : RAMState) (sT mT : ℕ)
    (hpT : (bfsTagProg 4 7 8 20 1 2 9 10).exec inp ((stS.setReg 7 0).setReg 8 N) = (stT, sT, mT))
    (hT_r0 : stT.regs 0 = N)
    (stSc : RAMState) (sSc mSc : ℕ)
    (hpSc : RAMProg.execFor 6 (rpqWitnessScanBody.exec inp) N 0
      (((stT.setReg 9 0).setReg 10 0).setReg 11 0) = (stSc, sSc, mSc)) :
    rpqWitnessProg.exec inp .init =
      ((((((stSc.setMem 0 0 (stSc.regs 9)).setMem 0 1 (stSc.regs 10)).setMem 0 2
          (stSc.regs 11)).setReg 12 3).setReg 14 1),
        sB + (1 + sS) + 2 + sT + 3 + (1 + sSc) + 5,
        max mB (max (max N mS) (max (max 0 (max N mT))
          (max 0 (max 0 (max 0 (max (max N mSc)
            (max (max 0 (max 0 (stSc.regs 9))) (max (max 0 (max 1 (stSc.regs 10)))
              (max (max 0 (max 2 (stSc.regs 11))) (max 3 1))))))))))) := by
  change (RAMProg.seq (buildProductCSRProg 0 1 2 3 4 5 10 3 4 5 6 7 8 1 2)
    (RAMProg.seq (.forRange 6 (.reg 0) rpqWitnessSeedBody)
      (RAMProg.seq (.assign 7 (.lit 0))
        (RAMProg.seq (.assign 8 (.reg 0))
          (RAMProg.seq (bfsTagProg 4 7 8 20 1 2 9 10)
            (RAMProg.seq (.assign 9 (.lit 0))
              (RAMProg.seq (.assign 10 (.lit 0))
                (RAMProg.seq (.assign 11 (.lit 0))
                  (RAMProg.seq (.forRange 6 (.reg 0) rpqWitnessScanBody)
                    (RAMProg.seq (.store (.lit 0) (.lit 0) (.reg 9))
                      (RAMProg.seq (.store (.lit 0) (.lit 1) (.reg 10))
                        (RAMProg.seq (.store (.lit 0) (.lit 2) (.reg 11))
                          (RAMProg.seq (.assign 12 (.lit 3))
                            (.assign 14 (.lit 1))))))))))))))).exec inp .init = _
  rw [RAMProg.exec_seq, hpB]; dsimp only
  rw [RAMProg.exec_seq, RAMProg.exec_forRange]
  simp only [RAMExpr.eval_reg, RAMExpr.maxVal_reg, RAMExpr.ops_reg, hB_rN, hpS]
  rw [RAMProg.exec_seq, RAMProg.exec_assign]
  simp only [RAMExpr.eval_lit, RAMExpr.maxVal_lit, RAMExpr.ops_lit]
  rw [RAMProg.exec_seq, RAMProg.exec_assign]
  simp only [RAMExpr.eval_reg, RAMExpr.maxVal_reg, RAMExpr.ops_reg,
    RAMState.setReg_regs_ne _ (by decide : (0 : ℕ) ≠ 7), hS_r0]
  rw [RAMProg.exec_seq, hpT]; dsimp only
  rw [RAMProg.exec_seq, RAMProg.exec_assign]
  simp only [RAMExpr.eval_lit, RAMExpr.maxVal_lit, RAMExpr.ops_lit]
  rw [RAMProg.exec_seq, RAMProg.exec_assign]
  simp only [RAMExpr.eval_lit, RAMExpr.maxVal_lit, RAMExpr.ops_lit]
  rw [RAMProg.exec_seq, RAMProg.exec_assign]
  simp only [RAMExpr.eval_lit, RAMExpr.maxVal_lit, RAMExpr.ops_lit]
  rw [RAMProg.exec_seq, RAMProg.exec_forRange]
  simp only [RAMExpr.eval_reg, RAMExpr.maxVal_reg, RAMExpr.ops_reg,
    RAMState.setReg_regs_ne _ (by decide : (0 : ℕ) ≠ 11),
    RAMState.setReg_regs_ne _ (by decide : (0 : ℕ) ≠ 10),
    RAMState.setReg_regs_ne _ (by decide : (0 : ℕ) ≠ 9), hT_r0, hpSc]
  rw [RAMProg.exec_seq, RAMProg.exec_store]
  simp only [RAMExpr.eval_lit, RAMExpr.eval_reg, RAMExpr.maxVal_lit, RAMExpr.maxVal_reg,
    RAMExpr.ops_lit, RAMExpr.ops_reg]
  rw [RAMProg.exec_seq, RAMProg.exec_store]
  simp only [RAMExpr.eval_lit, RAMExpr.eval_reg, RAMExpr.maxVal_lit, RAMExpr.maxVal_reg,
    RAMExpr.ops_lit, RAMExpr.ops_reg, RAMState.setMem_regs]
  rw [RAMProg.exec_seq, RAMProg.exec_store]
  simp only [RAMExpr.eval_lit, RAMExpr.eval_reg, RAMExpr.maxVal_lit, RAMExpr.maxVal_reg,
    RAMExpr.ops_lit, RAMExpr.ops_reg, RAMState.setMem_regs]
  rw [RAMProg.exec_seq, RAMProg.exec_assign]
  simp only [RAMExpr.eval_lit, RAMExpr.maxVal_lit, RAMExpr.ops_lit, RAMState.setMem_regs]
  rw [RAMProg.exec_assign]
  simp only [RAMExpr.eval_lit, RAMExpr.maxVal_lit, RAMExpr.ops_lit]
  refine Prod.ext rfl (Prod.ext (by dsimp only; omega) (by dsimp only; simp only [max_assoc]))

private theorem rpqWitness_Z_wordBound {Sym : Type*} [Fintype Sym] [DecidableEq Sym]
    (D : AdjGraphDB Sym) (q : RE Sym)
    (Q E Mprod fnd wu wv mB mS mT mSc steps : ℕ)
    (hQ : Q = 2 * q.nodeCount) (hfnd : fnd = 0 ∨ fnd = 1)
    (hwu : wu ≤ D.numVerts) (hwv : wv ≤ D.numVerts)
    (hE : E = D.toGraphDB.edges.card)
    (hMprod : Mprod ≤ 2 * Q * (D.numVerts + E))
    (hmB : mB ≤ max (2 * Q * (D.numVerts + E) + Q + 2)
      (max (D.numVerts * (Fintype.card Sym + 1) + 1) (max ((Fintype.card Sym + 1) + 3) 20)))
    (hmS : mS ≤ max D.numVerts (max (D.numVerts * Q + 1) (max (D.numVerts + 1) 10)))
    (hmT : mT ≤ max (D.numVerts * Q + 1) (max Mprod 10))
    (hmSc : mSc ≤ max D.numVerts (max (D.numVerts * Q + 1) (max (D.numVerts + 1) 10)))
    (hsteps14 : 12 ≤ steps) :
    let inp := encodeDBQuery (D, q)
    let N := D.numVerts
    max mB (max (max N mS) (max (max 0 (max N mT))
      (max 0 (max 0 (max 0 (max (max N mSc)
        (max (max 0 (max 0 fnd)) (max (max 0 (max 1 wu))
          (max (max 0 (max 2 wv)) (max 3 1)))))))))) ≤
      (inp.baseBound + (1 + steps) + 2) ^ 3 := by
  intro inp N
  set K := Fintype.card Sym + 1; set L := q.nodeCount
  set Z := inp.baseBound + (1 + steps) + 2
  have hAdj := encodeAdjGraph_spec D.toAdjSigmaGraph
  have hread0 : ∀ i, inp.read 0 i = (encodeAdjGraph D.toAdjSigmaGraph).read 0 i := fun i ↦ by
    simp [inp, encodeDBQuery_eq, RAMInput.read_eq, encodeAdjGraph_eq]
  have hNK_Z : N * K + 1 ≤ Z := by
    have hlen1 : inp.bankLen 1 = N * K + 1 := by
      have : inp.bankLen 1 = (encodeAdjGraph D.toAdjSigmaGraph).bankLen 1 := by
        simp [inp, encodeDBQuery_eq, encodeAdjGraph_eq]
      rw [this]; exact hAdj.2.1
    have hle := inp.bankLen_le_baseBound 1
    clear * - hlen1 hle; omega
  have hE_Z : E ≤ Z := by
    have hr02 : inp.read 0 2 = E := (hread0 2).trans (by rw [hE]; exact hAdj.2.2.2.2.2.1)
    have hle := inp.read_le_baseBound 0 2
    clear * - hr02 hle; omega
  have hK_Z : K ≤ Z := by
    have hr01 : inp.read 0 1 = K := (hread0 1).trans hAdj.2.2.2.2.1
    have hle := inp.read_le_baseBound 0 1
    clear * - hr01 hle; omega
  have hL_Z : L ≤ Z := by
    have hlen : inp.bankLen 3 = L := by simp [inp, encodeDBQuery_eq, RE.length_toPrefixTokens, L]
    have hle := inp.bankLen_le_baseBound 3
    clear * - hlen hle; omega
  have hN_Z : N ≤ Z := by
    have hr00 : inp.read 0 0 = N := (hread0 0).trans hAdj.2.2.2.1
    have hle := inp.read_le_baseBound 0 0
    clear * - hr00 hle; omega
  exact rpqWitness_wordBound N K L Q E Mprod fnd wu wv mB mS mT mSc Z hQ
    hfnd hwu hwv hMprod hmB hmS hmT hmSc hNK_Z hE_Z hK_Z hL_Z hN_Z (by clear * - hsteps14; omega)

private theorem rpqWitness_phases {Sym : Type*} [Fintype Sym] [DecidableEq Sym]
    (D : AdjGraphDB Sym) (q : RE Sym) :
    let inp := encodeDBQuery (D, q)
    let N := D.numVerts
    let K := Fintype.card Sym + 1
    let Q := 2 * q.nodeCount
    let E := D.toGraphDB.edges.card
    ∃ (stB : RAMState) (sB mB : ℕ) (stS : RAMState) (sS mS : ℕ)
      (stT : RAMState) (sT mT : ℕ) (stSc : RAMState) (sSc mSc Mprod : ℕ),
      (buildProductCSRProg 0 1 2 3 4 5 10 3 4 5 6 7 8 1 2).exec inp .init = (stB, sB, mB) ∧
      stB.regs 0 = N ∧
      RAMProg.execFor 6 (rpqWitnessSeedBody.exec inp) N 0 stB = (stS, sS, mS) ∧
      stS.regs 0 = N ∧
      (bfsTagProg 4 7 8 20 1 2 9 10).exec inp ((stS.setReg 7 0).setReg 8 N) = (stT, sT, mT) ∧
      stT.regs 0 = N ∧
      RAMProg.execFor 6 (rpqWitnessScanBody.exec inp) N 0
        (((stT.setReg 9 0).setReg 10 0).setReg 11 0) = (stSc, sSc, mSc) ∧
      Mprod ≤ 2 * Q * (N + E) ∧
      (stSc.regs 9 = 0 ∨ stSc.regs 9 = 1) ∧
      (stSc.regs 9 = 1 ↔ ∃ (u v : Fin N), (u, v) ∈ rpqEval D.toGraphDB q) ∧
      (stSc.regs 9 = 1 → (stSc.regs 10, stSc.regs 11) ∈ D.rpqEvalNat q) ∧
      stSc.regs 10 ≤ N ∧ stSc.regs 11 ≤ N ∧
      sB ≤ 210 * Q * (N + E) + 55 ∧
      sS ≤ 6 * N ∧
      sT ≤ 20 * (N * Q) + 14 * Mprod + 15 ∧
      sSc ≤ 13 * N ∧
      mB ≤ max (2 * Q * (N + E) + Q + 2) (max (N * K + 1) (max (K + 3) 20)) ∧
      mS ≤ max N (max (N * Q + 1) (max (N + 1) 10)) ∧
      mT ≤ max (N * Q + 1) (max Mprod 10) ∧
      mSc ≤ max N (max (N * Q + 1) (max (N + 1) 10)) := by
  intro inp N K Q E
  have hL_pos : 1 ≤ q.nodeCount := q.one_le_nodeCount
  have hQ_ge2 : 2 ≤ Q := by omega
  have hQ_pos : 0 < Q := by omega
  have hbp := buildProductCSRProg_spec 0 1 2 3 4 5 10 3 4 5 6 7 8 1 2
    (by decide) (by omega) (by decide) D q .init
  dsimp only at hbp
  obtain ⟨stB, sB, mB, hpB_eq⟩ : ∃ stB sB mB,
      (buildProductCSRProg 0 1 2 3 4 5 10 3 4 5 6 7 8 1 2).exec inp .init = (stB, sB, mB) :=
    ⟨_, _, _, rfl⟩
  rw [show (buildProductCSRProg 0 1 2 3 4 5 10 3 4 5 6 7 8 1 2).exec (encodeDBQuery (D, q)) .init =
    (stB, sB, mB) from hpB_eq] at hbp
  dsimp only at hbp
  rcases hbp with ⟨hB_rN, _, _, hB_rQ, hB_rNQ, hB_Mprod, hB_off0, hB_offEnd, hB_mono,
    hB_dstLt, hB_edge, hB_othB, _, hsB, hmB⟩
  set Mprod := stB.regs 5
  have hB_m9 : ∀ a, stB.mem 9 a = 0 := fun a ↦
    hB_othB 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) a
  have hB_m0 : ∀ a, stB.mem 0 a = 0 := fun a ↦
    hB_othB 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) a
  let G : CSRGraph :=
    { numVerts := N * Q, off := fun i ↦ stB.mem 1 i, dst := fun k ↦ stB.mem 2 k
      hoff0 := hB_off0, hmono := fun i hi ↦ hB_mono i hi
      hdst := fun k hk ↦ hB_dstLt k (hB_offEnd ▸ hk) }
  have hG_reaches : ∀ u v : Fin N,
      G.reaches (u.val * Q + 0) (v.val * Q + 1) ↔ (u, v) ∈ rpqEval D.toGraphDB q := fun u v ↦
    productCSR_reaches_iff_rpqEval D q G rfl (fun u₁ v₁ p₁ p₂ ↦ hB_edge u₁ v₁ p₁ p₂) u v
  have hSeed := rpqWitness_phase2_seed inp N Q Mprod hQ_pos stB
    hB_rN hB_rQ hB_rNQ rfl hB_m0 hB_m9
  obtain ⟨stS, sS, mS, hpS_eq⟩ : ∃ stS sS mS,
      RAMProg.execFor 6 (rpqWitnessSeedBody.exec inp) N 0 stB = (stS, sS, mS) := ⟨_, _, _, rfl⟩
  rw [hpS_eq] at hSeed; dsimp only at hSeed
  rcases hSeed with ⟨hS_r0, hS_r3, hS_r4, _, hS_m1, hS_m2, _, hS_m9, hS_m10, hsS, hmS⟩
  set stBfs0 := (stS.setReg 7 0).setReg 8 N
  have hBfs := rpqWitness_phase3_bfs D q inp Q hQ_ge2 G rfl hG_reaches stS hS_r0 hS_r3 hS_r4
    hS_m1 hS_m2 hS_m9 hS_m10
  dsimp only at hBfs
  obtain ⟨stT, sT, mT, hpT_eq⟩ : ∃ stT sT mT,
      (bfsTagProg 4 7 8 20 1 2 9 10).exec inp stBfs0 = (stT, sT, mT) := ⟨_, _, _, rfl⟩
  rw [hpT_eq] at hBfs; dsimp only at hBfs
  rcases hBfs with ⟨hT_r0, hT_r3, hT_tag_spec, hsT, hmT⟩
  set stSc0 := ((stT.setReg 9 0).setReg 10 0).setReg 11 0
  have hScan := rpqWitness_phase4_scan D q inp Q hQ_ge2 stT hT_r0 hT_r3 hT_tag_spec
  dsimp only at hScan
  obtain ⟨stSc, sSc, mSc, hpSc_eq⟩ : ∃ stSc sSc mSc,
      RAMProg.execFor 6 (rpqWitnessScanBody.exec inp) N 0 stSc0 = (stSc, sSc, mSc) := ⟨_, _, _, rfl⟩
  rw [hpSc_eq] at hScan; dsimp only at hScan
  rcases hScan with ⟨_, _, _, hSc_9b, hSc_iff, hSc_wit, hSc_10, hSc_11, hsSc, hmSc⟩
  have hG_ne : G.numEdges = Mprod := by dsimp only [CSRGraph.numEdges_eq, G]; exact hB_offEnd
  have hG_nv : G.numVerts = N * Q := rfl
  rw [hG_nv, hG_ne] at hsT hmT
  have hmB' : mB ≤ max (2 * Q * (N + E) + Q + 2) (max (N * K + 1) (max (K + 3) 20)) :=
    hmB.trans (max_le (le_max_left _ _)
      (max_le (le_max_of_le_right (le_max_left _ _))
        (max_le (le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))
          (by clear * -; omega))))
  exact ⟨stB, sB, mB, stS, sS, mS, stT, sT, mT, stSc, sSc, mSc, Mprod,
    hpB_eq, hB_rN, hpS_eq, hS_r0, hpT_eq, hT_r0, hpSc_eq, hB_Mprod, hSc_9b, hSc_iff, hSc_wit,
    hSc_10, hSc_11, hsB, hsS, hsT, hsSc, hmB', hmS, hmT, hmSc⟩

private theorem rpqWitness_assemble {Sym : Type*} [Fintype Sym] [DecidableEq Sym]
    (D : AdjGraphDB Sym) (q : RE Sym)
    (stSc : RAMState) (sB sS sT sSc Mprod mB mS mT mSc : ℕ)
    (hB_Mprod : Mprod ≤ 2 * (2 * q.nodeCount) * (D.numVerts + D.toGraphDB.edges.card))
    (hSc_9b : stSc.regs 9 = 0 ∨ stSc.regs 9 = 1)
    (hSc_iff : stSc.regs 9 = 1 ↔ ∃ (u v : Fin D.numVerts), (u, v) ∈ rpqEval D.toGraphDB q)
    (hSc_wit : stSc.regs 9 = 1 → (stSc.regs 10, stSc.regs 11) ∈ D.rpqEvalNat q)
    (hSc_10 : stSc.regs 10 ≤ D.numVerts)
    (hSc_11 : stSc.regs 11 ≤ D.numVerts)
    (hsB : sB ≤ 210 * (2 * q.nodeCount) * (D.numVerts + D.toGraphDB.edges.card) + 55)
    (hsS : sS ≤ 6 * D.numVerts)
    (hsT : sT ≤ 20 * (D.numVerts * (2 * q.nodeCount)) + 14 * Mprod + 15)
    (hsSc : sSc ≤ 13 * D.numVerts)
    (hmB : mB ≤ max (2 * (2 * q.nodeCount) * (D.numVerts + D.toGraphDB.edges.card) +
        (2 * q.nodeCount) + 2)
      (max (D.numVerts * (Fintype.card Sym + 1) + 1) (max ((Fintype.card Sym + 1) + 3) 20)))
    (hmS : mS ≤ max D.numVerts (max (D.numVerts * (2 * q.nodeCount) + 1)
      (max (D.numVerts + 1) 10)))
    (hmT : mT ≤ max (D.numVerts * (2 * q.nodeCount) + 1) (max Mprod 10))
    (hmSc : mSc ≤ max D.numVerts (max (D.numVerts * (2 * q.nodeCount) + 1)
      (max (D.numVerts + 1) 10))) :
    let inp := encodeDBQuery (D, q)
    let stF := (((((stSc.setMem 0 0 (stSc.regs 9)).setMem 0 1 (stSc.regs 10)).setMem 0 2
      (stSc.regs 11)).setReg 12 3).setReg 14 1)
    let steps := sB + (1 + sS) + 2 + sT + 3 + (1 + sSc) + 5
    let maxW := max mB (max (max D.numVerts mS) (max (max 0 (max D.numVerts mT))
      (max 0 (max 0 (max 0 (max (max D.numVerts mSc)
        (max (max 0 (max 0 (stSc.regs 9))) (max (max 0 (max 1 (stSc.regs 10)))
          (max (max 0 (max 2 (stSc.regs 11))) (max 3 1))))))))))
    stF.regs 12 = 3 ∧
    stF.regs 14 = 1 ∧
    (stF.mem 0 0 = 1 ↔ rpqBoole D.toGraphDB q) ∧
    (stF.mem 0 0 = 1 → (stF.mem 0 1, stF.mem 0 2) ∈ D.rpqEvalNat q) ∧
    steps ≤ 350 * (2 * q.nodeCount) * (D.numVerts + D.toGraphDB.edges.card) + 120 ∧
    maxW ≤ (inp.baseBound + (1 + steps) + 2) ^ 3 := by
  intro inp stF steps maxW
  have hr12 : stF.regs 12 = 3 := by
    simp only [stF, RAMState.setReg_regs_ne _ (by decide : (12 : ℕ) ≠ 14),
      RAMState.setReg_regs_self]
  have hr14 : stF.regs 14 = 1 := by
    simp only [stF, RAMState.setReg_regs_self]
  have hm0 : stF.mem 0 0 = stSc.regs 9 := by
    simp [stF, RAMState.setMem_eq]
  have hm1 : stF.mem 0 1 = stSc.regs 10 := by
    simp [stF, RAMState.setMem_eq]
  have hm2 : stF.mem 0 2 = stSc.regs 11 := by
    simp [stF, RAMState.setMem_eq]
  have hfnd_iff : stF.mem 0 0 = 1 ↔ rpqBoole D.toGraphDB q := by
    rw [hm0, hSc_iff]
    exact ⟨fun ⟨u, v, huv⟩ ↦ ⟨(u, v), huv⟩, fun ⟨⟨u, v⟩, huv⟩ ↦ ⟨u, v, huv⟩⟩
  have hwit_ok : stF.mem 0 0 = 1 → (stF.mem 0 1, stF.mem 0 2) ∈ D.rpqEvalNat q := by
    rw [hm0, hm1, hm2]; exact hSc_wit
  have hsteps_le :
      steps ≤ 350 * (2 * q.nodeCount) * (D.numVerts + D.toGraphDB.edges.card) + 120 := by
    have hQ_ge2 : 2 ≤ 2 * q.nodeCount := by have := q.one_le_nodeCount; omega
    clear * - hsB hsS hsT hsSc hB_Mprod hQ_ge2
    have hN_le : D.numVerts ≤ (2 * q.nodeCount) * (D.numVerts + D.toGraphDB.edges.card) := by
      calc D.numVerts ≤ 1 * (D.numVerts + D.toGraphDB.edges.card) := by omega
        _ ≤ (2 * q.nodeCount) * (D.numVerts + D.toGraphDB.edges.card) :=
          Nat.mul_le_mul_right _ (by omega)
    have hNQ_le : D.numVerts * (2 * q.nodeCount) ≤
        (2 * q.nodeCount) * (D.numVerts + D.toGraphDB.edges.card) := by
      rw [Nat.mul_comm D.numVerts (2 * q.nodeCount)]; exact Nat.mul_le_mul_left _ (by omega)
    have h210 : 210 * (2 * q.nodeCount) * (D.numVerts + D.toGraphDB.edges.card) =
        210 * ((2 * q.nodeCount) * (D.numVerts + D.toGraphDB.edges.card)) := by ring
    have h2q : 2 * (2 * q.nodeCount) * (D.numVerts + D.toGraphDB.edges.card) =
        2 * ((2 * q.nodeCount) * (D.numVerts + D.toGraphDB.edges.card)) := by ring
    have h350 : 350 * (2 * q.nodeCount) * (D.numVerts + D.toGraphDB.edges.card) =
        350 * ((2 * q.nodeCount) * (D.numVerts + D.toGraphDB.edges.card)) := by ring
    dsimp only [steps]
    omega
  refine ⟨hr12, hr14, hfnd_iff, hwit_ok, hsteps_le, ?_⟩
  exact rpqWitness_Z_wordBound D q (2 * q.nodeCount) D.toGraphDB.edges.card Mprod
    (stSc.regs 9) (stSc.regs 10) (stSc.regs 11) mB mS mT mSc steps rfl
    hSc_9b hSc_10 hSc_11 rfl hB_Mprod hmB hmS hmT hmSc (by clear * -; dsimp only [steps]; omega)

/-- Full specification of `rpqWitnessProg` on `encodeDBQuery (D, q)`: correctness, word bound, and
`O(|D| |q|)` step bound. -/
theorem rpqWitnessProg_spec {Sym : Type*} [Fintype Sym] [DecidableEq Sym]
    (D : AdjGraphDB Sym) (q : RE Sym) :
    let inp := encodeDBQuery (D, q)
    let (stF, steps, maxW) := rpqWitnessProg.exec inp .init
    stF.regs 12 = 3 ∧
    stF.regs 14 = 1 ∧
    (stF.mem 0 0 = 1 ↔ rpqBoole D.toGraphDB q) ∧
    (stF.mem 0 0 = 1 → (stF.mem 0 1, stF.mem 0 2) ∈ D.rpqEvalNat q) ∧
    steps ≤ 350 * (2 * q.nodeCount) * (D.numVerts + D.toGraphDB.edges.card) + 120 ∧
    maxW ≤ (inp.baseBound + (1 + steps) + 2) ^ 3 := by
  intro inp
  generalize hres_eq : rpqWitnessProg.exec inp .init = res
  rcases res with ⟨stF, steps, maxW⟩
  obtain ⟨stB, sB, mB, stS, sS, mS, stT, sT, mT, stSc, sSc, mSc, Mprod,
    hpB, hB_rN, hpS, hS_r0, hpT, hT_r0, hpSc, hB_Mprod, hSc_9b, hSc_iff, hSc_wit,
    hSc_10, hSc_11, hsB, hsS, hsT, hsSc, hmB, hmS, hmT, hmSc⟩ := rpqWitness_phases D q
  have hrun := rpqWitness_exec_decomp inp D.numVerts stB sB mB hpB hB_rN stS sS mS hpS hS_r0
    stT sT mT hpT hT_r0 stSc sSc mSc hpSc
  rw [hrun] at hres_eq
  rcases Prod.mk.inj hres_eq with ⟨rfl, h2⟩
  rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
  exact rpqWitness_assemble D q stSc sB sS sT sSc Mprod mB mS mT mSc
    hB_Mprod hSc_9b hSc_iff hSc_wit hSc_10 hSc_11 hsB hsS hsT hsSc hmB hmS hmT hmSc

/-- `rpqWitnessRAM` computes `IsRPQWitnessOutput` in `O(|D| |q|)` time (Theorem 5.4, Witness). -/
theorem rpqWitnessRAM_spec (Sym : Type*) [Fintype Sym] [DecidableEq Sym] :
    rpqWitnessRAM.Computes (encodeDBQuery (Sym := Sym)) IsRPQWitnessOutput ∧
    rpqWitnessRAM.RunsInTime (encodeDBQuery (Sym := Sym))
      (fun p ↦ (p.1.toGraphDB.graph.size : ℝ) * (p.2.size : ℝ)) := by
  refine ⟨fun ⟨D, q⟩ ↦ ?_, ?_⟩
  · have h := rpqWitnessProg_spec D q
    rcases hp : rpqWitnessProg.exec (encodeDBQuery (D, q)) .init with ⟨stF, sF, mF⟩
    dsimp only at h; rw [hp] at h; dsimp only at h
    rcases h with ⟨h12, _, hiff, hwit, _, hmW⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [WordRAM.wordBounded_iff, WordRAM.maxWord_eq, WordRAM.time_eq, WordRAM.runInit_eq,
        show rpqWitnessRAM.prog = rpqWitnessProg from rfl, hp]
      exact hmW
    · rw [WordRAM.evalRaw_eq, WordRAM.runInit_eq,
        show rpqWitnessRAM.prog = rpqWitnessProg from rfl, hp]
      simp [rpqWitnessRAM, h12]
    · rw [WordRAM.evalRaw_eq, WordRAM.runInit_eq,
        show rpqWitnessRAM.prog = rpqWitnessProg from rfl, hp]
      simpa [rpqWitnessRAM, RAMInput.read_eq, h12] using hiff
    · rw [WordRAM.evalRaw_eq, WordRAM.runInit_eq,
        show rpqWitnessRAM.prog = rpqWitnessProg from rfl, hp]
      simpa [rpqWitnessRAM, RAMInput.read_eq, h12] using hwit
  · refine ⟨2921, by norm_num, fun ⟨D, q⟩ ↦ ?_⟩
    have h := rpqWitnessProg_spec D q
    rcases hp : rpqWitnessProg.exec (encodeDBQuery (D, q)) .init with ⟨stF, sF, mF⟩
    dsimp only at h; rw [hp] at h; dsimp only at h
    have htime : rpqWitnessRAM.time (encodeDBQuery (D, q)) ≤
        350 * (2 * q.nodeCount) * (D.numVerts + D.toGraphDB.edges.card) + 121 := by
      rw [WordRAM.time_eq, WordRAM.runInit_eq, show rpqWitnessRAM.prog = rpqWitnessProg from rfl,
        hp]
      dsimp only; omega
    have hnc : q.nodeCount ≤ q.size := RE.nodeCount_le_size q
    have hszD : D.numVerts + D.toGraphDB.edges.card ≤ 2 * D.toGraphDB.graph.size := by
      have hv : D.numVerts ≤ D.toGraphDB.graph.size := by
        simpa [AdjGraphDB.toGraphDB_eq, AdjSigmaGraph.toSigmaGraph_eq] using
          D.toGraphDB.graph.card_verts_le_size
      have he : D.toGraphDB.edges.card ≤ D.toGraphDB.graph.size :=
        D.toGraphDB.graph.card_edges_le_size
      omega
    have hprod : 350 * (2 * q.nodeCount) * (D.numVerts + D.toGraphDB.edges.card) ≤
        2800 * (D.toGraphDB.graph.size * q.size) := by
      have h1 : 350 * (2 * q.nodeCount) ≤ 1400 * q.size := by omega
      calc 350 * (2 * q.nodeCount) * (D.numVerts + D.toGraphDB.edges.card)
          ≤ (1400 * q.size) * (2 * D.toGraphDB.graph.size) := Nat.mul_le_mul h1 hszD
        _ = 2800 * (D.toGraphDB.graph.size * q.size) := by ring
    have hnat : rpqWitnessRAM.time (encodeDBQuery (D, q)) ≤
        2800 * (D.toGraphDB.graph.size * q.size) + 121 := by omega
    have hR : (rpqWitnessRAM.time (encodeDBQuery (D, q)) : ℝ) ≤
        2800 * ((D.toGraphDB.graph.size : ℝ) * (q.size : ℝ)) + 121 := by
      exact_mod_cast hnat
    have hge1 : (1 : ℝ) ≤ max 1 ((D.toGraphDB.graph.size : ℝ) * (q.size : ℝ)) := le_max_left _ _
    have hgeP : (D.toGraphDB.graph.size : ℝ) * (q.size : ℝ) ≤
        max 1 ((D.toGraphDB.graph.size : ℝ) * (q.size : ℝ)) := le_max_right _ _
    linarith

/-- `rpqBooleRAM` decides `rpqBoolePred` in `O(|D| |q|)` time (Theorem 5.4, Boole). -/
theorem rpqBooleRAM_spec (Sym : Type*) [Fintype Sym] [DecidableEq Sym] :
    rpqBooleRAM.Decides (encodeDBQuery (Sym := Sym)) rpqBoolePred ∧
    rpqBooleRAM.RunsInTime (encodeDBQuery (Sym := Sym))
      (fun p ↦ (p.1.toGraphDB.graph.size : ℝ) * (p.2.size : ℝ)) := by
  refine ⟨fun ⟨D, q⟩ ↦ ?_, ?_⟩
  · have h := rpqWitnessProg_spec D q
    rcases hp : rpqWitnessProg.exec (encodeDBQuery (D, q)) .init with ⟨stF, sF, mF⟩
    dsimp only at h; rw [hp] at h; dsimp only at h
    rcases h with ⟨_, h14, hiff, _, _, hmW⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [WordRAM.wordBounded_iff, WordRAM.maxWord_eq, WordRAM.time_eq, WordRAM.runInit_eq,
        show rpqBooleRAM.prog = rpqWitnessProg from rfl, hp]
      exact hmW
    · rw [WordRAM.evalRaw_eq, WordRAM.runInit_eq,
        show rpqBooleRAM.prog = rpqWitnessProg from rfl, hp]
      simp [rpqBooleRAM, h14]
    · rw [WordRAM.evalRaw_eq, WordRAM.runInit_eq,
        show rpqBooleRAM.prog = rpqWitnessProg from rfl, hp]
      simpa [rpqBooleRAM, RAMInput.read_eq, h14, rpqBoolePred] using hiff
  · obtain ⟨_, C, hC, hb⟩ := rpqWitnessRAM_spec Sym
    refine ⟨C, hC, fun p ↦ ?_⟩
    have heq : rpqBooleRAM.time (encodeDBQuery p) = rpqWitnessRAM.time (encodeDBQuery p) := rfl
    rw [heq]; exact hb p

end

end Papers.arxiv_2101_01945
