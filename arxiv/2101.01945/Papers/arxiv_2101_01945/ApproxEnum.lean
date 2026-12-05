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

public import Papers.arxiv_2101_01945.GraphTraversal
public import Papers.arxiv_2101_01945.ProductGraphRAMSpec
public import Papers.arxiv_2101_01945.RAMEnum

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 7.2: Enumeration of Representative Subsets (`RPQ-ApprEnum`)

Formalizes **Lemma 7.4 (`computeAppLemma`)** and **Theorem 7.5 (`apprEnumTheorem`)**:
1. `computeAppProg` builds `G_⊠(D, thompsonNFA q)` in CSR format, runs a forward multi-source
   tag-propagating BFS seeded with `u + 1` at `(u, p₀)` (filling `S'`), reverses the CSR in
   `O(|D||q|)` time, runs a backward multi-source tag-propagating BFS seeded with `v + 1` at
   `(v, p_f)` (filling `T'`), and assembles the duplicate-free representative subset
   `A = {(u, T'[u, p₀] - 1) | T'[u, p₀] ≠ 0} ∪ {(S'[v, p_f] - 1, v) | S'[v, p_f] ≠ 0}`
   in `O(|D||q|)` time.
2. `apprEnumRAM` uses `computeAppProg` as preprocessing and emits the precomputed pairs from
   banks `17, 18` with `O(1)` worst-case delay.
-/

namespace Papers.arxiv_2101_01945

public section

/-- Static `q(D)`-approximation predicate for `AdjGraphDB` (vertex IDs in `ℕ`): `A ⊆ q(D)` such
that every `(u, v) ∈ q(D)` has some `(u, v') ∈ A` and some `(u', v) ∈ A`. -/
@[expose] def IsRPQApproxNat {Sym : Type*} [Fintype Sym] [DecidableEq Sym]
    (D : AdjGraphDB Sym) (q : RE Sym) (A : Finset (ℕ × ℕ)) : Prop :=
  (∀ p ∈ A, p ∈ D.rpqEvalNat q) ∧
  ∀ u v, (u, v) ∈ D.rpqEvalNat q → (∃ v', (u, v') ∈ A) ∧ (∃ u', (u', v) ∈ A)

/-- Output predicate for **Lemma 7.4**: `out` encodes a duplicate-free list of pairs forming a
`q(D)`-approximation. -/
@[expose] def IsRPQApproxOutput {Sym : Type*} [Fintype Sym] [DecidableEq Sym]
    (p : AdjGraphDB Sym × RE Sym) (out : RAMInput) : Prop :=
  ∃ A : Finset (ℕ × ℕ), IsRPQApproxNat p.1 p.2 A ∧ RAMEnumerator.IsPairListOutput A out

/-- Static `RAMEnumerator` specification for `RPQ-ApprEnum`: enumerates without duplicates some
`q(D)`-approximation `A` with preprocessing and delay bounds. -/
@[expose] def RAMEnumerator.EnumeratesApprox {Sym : Type*} [Fintype Sym] [DecidableEq Sym]
    (E : RAMEnumerator) : Prop :=
  ∀ p : AdjGraphDB Sym × RE Sym,
    let inp := encodeDBQuery p
    let fuel := (p.1.rpqEvalNat p.2).card + 1
    let (st0, sp, mp) := E.prep.exec inp .init
    let (items, _, _, done) := E.runTrace inp fuel st0
    done = true ∧
    items.Nodup ∧
    IsRPQApproxNat p.1 p.2 items.toFinset ∧
    mp ≤ (inp.baseBound + (1 + sp) + 2) ^ E.wExp ∧
    E.TraceWordBounded inp fuel (1 + sp) st0

/-- Helper: reachability in a reversed CSR graph is the reverse of reachability in `G`. -/
private theorem csr_reaches_reverse_iff (G GR : CSRGraph) (hN : GR.numVerts = G.numVerts)
    (hrev : ∀ u v, GR.hasEdge u v ↔ G.hasEdge v u) (x y : ℕ) :
    GR.reaches x y ↔ G.reaches y x := by
  constructor
  · rintro ⟨hx, hy, hr⟩
    refine ⟨hN ▸ hy, hN ▸ hx, ?_⟩
    clear hx hy
    induction hr with
    | refl => exact .refl
    | tail _ he ih => exact Relation.ReflTransGen.head ((hrev _ _).mp he) ih
  · rintro ⟨hy, hx, hr⟩
    refine ⟨hN.symm ▸ hx, hN.symm ▸ hy, ?_⟩
    clear hx hy
    induction hr with
    | refl => exact .refl
    | tail _ he ih => exact Relation.ReflTransGen.head ((hrev _ _).mpr he) ih

/-- Core `O(|D||q|)` Word-RAM program computing a duplicate-free `q(D)`-approximation into
banks `17` (first coord) and `18` (second coord) with count in register `11`, and resetting
cursor register `12 := 0`. -/
@[expose] def computeAppProg : RAMProg :=
  RAMProg.seqList
    [ -- 1. Build product graph CSR in banks 1 (off), 2 (dst); r0=N, r3=Q, r4=N*Q, r5=Mprod
      buildProductCSRProg 0 1 2 3 4 5 10 3 4 5 6 7 8 1 2
      -- 2. Forward BFS seeded at `(u, 0)` with tag `u + 1` in bank 9 (queue bank 10)
    , .forRange 6 (.reg 0)
        (RAMProg.seqList
          [ .assign 7 (.binOp .mul (.reg 6) (.reg 3))
          , .store (.lit 9) (.reg 7) (.binOp .add (.reg 6) (.lit 1))
          , .store (.lit 10) (.reg 6) (.reg 7)
          ])
    , .assign 7 (.lit 0)
    , .assign 8 (.reg 0)
    , bfsTagProg 4 7 8 20 1 2 9 10
      -- 3. Reverse product graph CSR from banks 1, 2 into banks 11, 12 (scratch 13, 14)
    , reverseCSRProg 4 20 1 2 11 12 13 14
      -- 4. Backward BFS seeded at `(v, 1)` with tag `v + 1` in bank 15 (queue bank 16)
    , .forRange 6 (.reg 0)
        (RAMProg.seqList
          [ .assign 7 (.binOp .add (.binOp .mul (.reg 6) (.reg 3)) (.lit 1))
          , .store (.lit 15) (.reg 7) (.binOp .add (.reg 6) (.lit 1))
          , .store (.lit 16) (.reg 6) (.reg 7)
          ])
    , .assign 7 (.lit 0)
    , .assign 8 (.reg 0)
    , bfsTagProg 4 7 8 20 11 12 15 16
      -- 5. Assemble duplicate-free approximation into banks 17, 18 with count in r11
    , .assign 11 (.lit 0)
    , -- Pass 1: emit `(u, T'[u, 0] - 1)` for all `u < N` with `T'[u, 0] ≠ 0`
      .forRange 6 (.reg 0)
        (RAMProg.seqList
          [ .load 13 (.lit 15) (.binOp .mul (.reg 6) (.reg 3))
          , .ite (.reg 13)
              (RAMProg.seqList
                [ .store (.lit 17) (.reg 11) (.reg 6)
                , .store (.lit 18) (.reg 11) (.binOp .sub (.reg 13) (.lit 1))
                , .assign 11 (.binOp .add (.reg 11) (.lit 1))
                ])
              .skip
          ])
    , -- Pass 2: emit `(S'[v, 1] - 1, v)` when `S'[v, 1] ≠ 0` and `T'[u, 0] ≠ v + 1`
      .forRange 6 (.reg 0)
        (RAMProg.seqList
          [ .load 13 (.lit 9) (.binOp .add (.binOp .mul (.reg 6) (.reg 3)) (.lit 1))
          , .ite (.reg 13)
              (RAMProg.seqList
                [ .assign 14 (.binOp .sub (.reg 13) (.lit 1))
                , .load 15 (.lit 15) (.binOp .mul (.reg 14) (.reg 3))
                , .ite (.binOp .eq (.reg 15) (.binOp .add (.reg 6) (.lit 1)))
                    .skip
                    (RAMProg.seqList
                      [ .store (.lit 17) (.reg 11) (.reg 14)
                      , .store (.lit 18) (.reg 11) (.reg 6)
                      , .assign 11 (.binOp .add (.reg 11) (.lit 1))
                      ])
                ])
              .skip
          ])
    , .assign 12 (.lit 0)
    ]

/-- Word-RAM machine for **Lemma 7.4** computing a `q(D)`-approximation in `O(|D||q|)` time. -/
@[expose] def computeAppRAM : WordRAM where
  wExp := 3
  hwExp := by omega
  outBanks := 2
  outLenReg := fun _ ↦ 11
  outBank := fun b ↦ if b = 0 then 17 else 18
  prog := computeAppProg

/-- Static Word-RAM enumerator for **Theorem 7.5** (`O(|D||q|)` preprocessing, `O(1)` delay). -/
@[expose] def apprEnumRAM : RAMEnumerator where
  wExp := 3
  hwExp := by omega
  hasItemReg := 13
  outFstReg := 14
  outSndReg := 15
  prep := computeAppProg
  next :=
    .ite (.binOp .lt (.reg 12) (.reg 11))
      (RAMProg.seqList
        [ .load 14 (.lit 17) (.reg 12)
        , .load 15 (.lit 18) (.reg 12)
        , .assign 12 (.binOp .add (.reg 12) (.lit 1))
        , .assign 13 (.lit 1)
        ])
      (.assign 13 (.lit 0))

-- linear output-assembly loops.
private def approxPass1Body : RAMProg := RAMProg.seqList
  [ .load 13 (.lit 15) (.binOp .mul (.reg 6) (.reg 3))
  , .ite (.reg 13)
      (RAMProg.seqList
        [ .store (.lit 17) (.reg 11) (.reg 6)
        , .store (.lit 18) (.reg 11) (.binOp .sub (.reg 13) (.lit 1))
        , .assign 11 (.binOp .add (.reg 11) (.lit 1)) ])
      .skip ]

private def approxPass2Body : RAMProg := RAMProg.seqList
  [ .load 13 (.lit 9) (.binOp .add (.binOp .mul (.reg 6) (.reg 3)) (.lit 1))
  , .ite (.reg 13)
      (RAMProg.seqList
        [ .assign 14 (.binOp .sub (.reg 13) (.lit 1))
        , .load 15 (.lit 15) (.binOp .mul (.reg 14) (.reg 3))
        , .ite (.binOp .eq (.reg 15) (.binOp .add (.reg 6) (.lit 1)))
            .skip
            (RAMProg.seqList
              [ .store (.lit 17) (.reg 11) (.reg 14)
              , .store (.lit 18) (.reg 11) (.reg 6)
              , .assign 11 (.binOp .add (.reg 11) (.lit 1)) ]) ])
      .skip ]

private theorem approxPasses_spec {Sym : Type*} [Fintype Sym] [DecidableEq Sym]
    (D : AdjGraphDB Sym) (q : RE Sym) (inp : RAMInput) (stBF stBB : RAMState)
    (hBB0 : stBB.regs 0 = D.numVerts) (hBB3 : stBB.regs 3 = 2 * q.nodeCount)
    (hBB9 : ∀ a, stBB.mem 9 a = stBF.mem 9 a)
    (hTagF_spec : ∀ v < D.numVerts,
      (stBF.mem 9 (v * (2 * q.nodeCount) + 1) ≠ 0 ↔ ∃ u, (u, v) ∈ D.rpqEvalNat q) ∧
      (stBF.mem 9 (v * (2 * q.nodeCount) + 1) ≠ 0 →
        ∃ u < D.numVerts,
          stBF.mem 9 (v * (2 * q.nodeCount) + 1) = u + 1 ∧ (u, v) ∈ D.rpqEvalNat q))
    (hTagB_spec : ∀ u < D.numVerts,
      (stBB.mem 15 (u * (2 * q.nodeCount)) ≠ 0 ↔ ∃ v, (u, v) ∈ D.rpqEvalNat q) ∧
      (stBB.mem 15 (u * (2 * q.nodeCount)) ≠ 0 →
        ∃ v < D.numVerts,
          stBB.mem 15 (u * (2 * q.nodeCount)) = v + 1 ∧ (u, v) ∈ D.rpqEvalNat q)) :
    let N := D.numVerts
    let Q := 2 * q.nodeCount
    let Bpass := max (N * Q + 1) (max (2 * N + 2) 20)
    let (stP1, sP1, mP1) := RAMProg.execFor 6 (approxPass1Body.exec inp) N 0 (stBB.setReg 11 0)
    let (stP2, sP2, mP2) := RAMProg.execFor 6 (approxPass2Body.exec inp) N 0 stP1
    let len1 := stP1.regs 11
    stP1.regs 0 = N ∧ stP1.regs 3 = Q ∧ len1 ≤ N ∧
    (∀ a, stP1.mem 9 a = stBF.mem 9 a) ∧ (∀ a, stP1.mem 15 a = stBB.mem 15 a) ∧
    (∀ i < len1, stP1.mem 17 i < N ∧ stBB.mem 15 (stP1.mem 17 i * Q) = stP1.mem 18 i + 1) ∧
    (∀ i < len1, ∀ j < len1, i ≠ j → stP1.mem 17 i ≠ stP1.mem 17 j) ∧
    (∀ u < N, stBB.mem 15 (u * Q) ≠ 0 →
      ∃ i < len1, stP1.mem 17 i = u ∧ stP1.mem 18 i = stBB.mem 15 (u * Q) - 1) ∧
    sP1 ≤ N + N * 12 ∧ mP1 ≤ max N Bpass ∧
    stP2.regs 0 = N ∧ len1 ≤ stP2.regs 11 ∧ stP2.regs 11 ≤ len1 + N ∧
    (∀ i < len1, stP2.mem 17 i = stP1.mem 17 i ∧ stP2.mem 18 i = stP1.mem 18 i) ∧
    (∀ i, len1 ≤ i → i < stP2.regs 11 →
      stP2.mem 17 i < N ∧ stP2.mem 18 i < N ∧
      (stP2.mem 17 i, stP2.mem 18 i) ∈ D.rpqEvalNat q ∧
      stBB.mem 15 (stP2.mem 17 i * Q) ≠ stP2.mem 18 i + 1) ∧
    (∀ i, len1 ≤ i → i < stP2.regs 11 → ∀ j, len1 ≤ j → j < stP2.regs 11 → i ≠ j →
      stP2.mem 18 i ≠ stP2.mem 18 j) ∧
    (∀ v < N, stBF.mem 9 (v * Q + 1) ≠ 0 →
      ∃ i < stP2.regs 11, stP2.mem 18 i = v ∧ (stP2.mem 17 i, v) ∈ D.rpqEvalNat q) ∧
    sP2 ≤ N + N * 22 ∧ mP2 ≤ max N Bpass := by
  set N := D.numVerts
  set Q := 2 * q.nodeCount
  have hL_pos : 1 ≤ q.nodeCount := q.one_le_nodeCount
  have hQ_pos : 0 < Q := by omega
  set Bpass := max (N * Q + 1) (max (2 * N + 2) 20)
  have hNQ_Bp : N * Q + 1 ≤ Bpass := le_max_left _ _
  have h2N_Bp : 2 * N + 2 ≤ Bpass := (le_max_left _ _).trans (le_max_right _ _)
  have h20_Bp : 20 ≤ Bpass := (le_max_right _ _).trans (le_max_right _ _)
  let Pass1Inv (k : ℕ) (s : RAMState) : Prop :=
    s.regs 0 = N ∧ s.regs 3 = Q ∧ s.regs 11 ≤ k ∧
    (∀ a, s.mem 9 a = stBF.mem 9 a) ∧ (∀ a, s.mem 15 a = stBB.mem 15 a) ∧
    (∀ i < s.regs 11, s.mem 17 i < k ∧ stBB.mem 15 (s.mem 17 i * Q) = s.mem 18 i + 1) ∧
    (∀ i < s.regs 11, ∀ j < s.regs 11, i ≠ j → s.mem 17 i ≠ s.mem 17 j) ∧
    (∀ u < k, stBB.mem 15 (u * Q) ≠ 0 →
      ∃ i < s.regs 11, s.mem 17 i = u ∧ s.mem 18 i = stBB.mem 15 (u * Q) - 1)
  have hPass1 := RAMProg.execFor_inv 6 (approxPass1Body.exec inp) N Pass1Inv (fun _ ↦ 12) Bpass
    (fun u hu s ⟨hr0, hr3, h11le, hm9, hm15, hval, hnd, hcov⟩ ↦ by
      set t := stBB.mem 15 (u * Q)
      have huQ_lt : u * Q < N * Q := Nat.mul_lt_mul_of_pos_right hu hQ_pos
      have hQ_Bp : Q ≤ Bpass := (Nat.le_mul_of_pos_left Q (by omega : 0 < N)).trans (by omega)
      dsimp [-ne_eq, approxPass1Body, RAMProg.exec_ite, RAMProg.exec_forRange,
        RAMProg.exec_whileFuel]
      simp only [RAMState.setReg_regs_self,
        RAMState.setReg_regs_ne _ (by decide : (3 : ℕ) ≠ 6),
        RAMState.setReg_regs_ne _ (by decide : (6 : ℕ) ≠ 13),
        RAMState.setReg_regs_ne _ (by decide : (11 : ℕ) ≠ 13),
        RAMState.setReg_regs_ne _ (by decide : (11 : ℕ) ≠ 6),
        hr3, hm15]
      by_cases ht0 : t = 0
      · simp only [show stBB.mem 15 (u * Q) = 0 from ht0, ne_eq, not_true_eq_false, ↓reduceIte]
        refine ⟨⟨by simp [hr0], by simp [hr3], by simp; omega, hm9, hm15,
          fun i hi ↦ by
            simp only [RAMState.setReg_mem]
            have hi' : i < s.regs 11 := by simpa using hi
            exact ⟨by have := (hval i hi').1; omega, (hval i hi').2⟩,
          fun i hi j hj hij ↦ by
            simp only [RAMState.setReg_mem]
            exact hnd i (by simpa using hi) j (by simpa using hj) hij,
          fun u' hu' hnz ↦ by
            by_cases heq : u' = u
            · subst heq; exact absurd ht0 hnz
            · simpa using hcov u' (by omega) hnz⟩, by omega,
          by repeat' first | apply max_le | exact hQ_Bp | omega⟩
      · obtain ⟨v, hv, htv, _⟩ := (hTagB_spec u hu).2 ht0
        simp only [show stBB.mem 15 (u * Q) = v + 1 from htv, ne_eq, Nat.succ_ne_zero,
          not_false_eq_true, ↓reduceIte, Nat.add_sub_cancel]
        refine ⟨⟨by simp [hr0], by simp [hr3], by simp; omega,
          fun a ↦ by simp [RAMState.setMem_eq, hm9 a],
          fun a ↦ by simp [RAMState.setMem_eq, hm15 a],
          fun i hi ↦ ?_, fun i hi j hj hij ↦ ?_, fun u' hu' hnz ↦ ?_⟩, by omega,
          by repeat' first | apply max_le | exact hQ_Bp | omega⟩
        · simp only [RAMState.setReg_regs_self] at hi
          by_cases hil : i = s.regs 11
          · subst hil; simp [RAMState.setMem_eq, htv]
          · simp only [RAMState.setMem_eq, hil, and_false, ↓reduceIte, RAMState.setReg_mem]
            obtain ⟨h1, h2⟩ := hval i (by omega)
            exact ⟨by omega, h2⟩
        · simp only [RAMState.setReg_regs_self] at hi hj
          by_cases hil : i = s.regs 11
          · subst hil
            have hjl : j < s.regs 11 := by omega
            simp only [RAMState.setMem_eq, and_self, show (17 : ℕ) ≠ 18 by decide, false_and,
              show j ≠ s.regs 11 by omega, and_false, ↓reduceIte, RAMState.setReg_mem]
            have := (hval j hjl).1; omega
          · by_cases hjl : j = s.regs 11
            · subst hjl
              have hil' : i < s.regs 11 := by omega
              simp only [RAMState.setMem_eq, and_self, show (17 : ℕ) ≠ 18 by decide, false_and,
                show i ≠ s.regs 11 by omega, and_false, ↓reduceIte, RAMState.setReg_mem]
              have := (hval i hil').1; omega
            · simp only [RAMState.setMem_eq, hil, hjl, and_false, ↓reduceIte, RAMState.setReg_mem]
              exact hnd i (by omega) j (by omega) hij
        · simp only [RAMState.setReg_regs_self]
          by_cases heq : u' = u
          · subst heq
            exact ⟨s.regs 11, by omega, by simp [RAMState.setMem_eq], by simp [RAMState.setMem_eq,
              htv]⟩
          · obtain ⟨i, hi, h17, h18⟩ := hcov u' (by omega) hnz
            exact ⟨i, by omega,
              by simp [RAMState.setMem_eq, show i ≠ s.regs 11 by omega, h17],
              by simp [RAMState.setMem_eq, show i ≠ s.regs 11 by omega, h18]⟩)
    (stBB.setReg 11 0)
    ⟨by simp [hBB0], by simp [hBB3], by simp, hBB9, fun _ ↦ rfl,
     fun _ h ↦ by simp at h, fun _ h ↦ by simp at h, fun _ h ↦ by omega⟩
  rcases hpP1 : RAMProg.execFor 6 (approxPass1Body.exec inp) N 0 (stBB.setReg 11 0)
    with ⟨stP1, sP1, mP1⟩
  rw [hpP1] at hPass1; dsimp only at hPass1
  rcases hPass1 with ⟨⟨hP1_0, hP1_3, hP1_11, hP1_9, hP1_15, hP1_val, hP1_nd, hP1_cov⟩, hsP1, hmP1⟩
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at hsP1
  set len1 := stP1.regs 11
  let Pass2Inv (k : ℕ) (s : RAMState) : Prop :=
    s.regs 0 = N ∧ s.regs 3 = Q ∧ len1 ≤ s.regs 11 ∧ s.regs 11 ≤ len1 + k ∧
    (∀ a, s.mem 9 a = stBF.mem 9 a) ∧ (∀ a, s.mem 15 a = stBB.mem 15 a) ∧
    (∀ i < len1, s.mem 17 i = stP1.mem 17 i ∧ s.mem 18 i = stP1.mem 18 i) ∧
    (∀ i, len1 ≤ i → i < s.regs 11 →
      s.mem 17 i < N ∧ s.mem 18 i < k ∧
      (s.mem 17 i, s.mem 18 i) ∈ D.rpqEvalNat q ∧
      stBB.mem 15 (s.mem 17 i * Q) ≠ s.mem 18 i + 1) ∧
    (∀ i, len1 ≤ i → i < s.regs 11 → ∀ j, len1 ≤ j → j < s.regs 11 → i ≠ j →
      s.mem 18 i ≠ s.mem 18 j) ∧
    (∀ v < k, stBF.mem 9 (v * Q + 1) ≠ 0 →
      ∃ i < s.regs 11, s.mem 18 i = v ∧ (s.mem 17 i, v) ∈ D.rpqEvalNat q)
  have hPass2 := RAMProg.execFor_inv 6 (approxPass2Body.exec inp) N Pass2Inv (fun _ ↦ 22) Bpass
    (fun v hv s ⟨hr0, hr3, h11ge, h11le, hm9, hm15, hpres1, hval2, hnd2, hcov2⟩ ↦ by
      set t := stBF.mem 9 (v * Q + 1)
      have hvQ1_lt : v * Q + 1 < N * Q := by
        calc v * Q + 1 < v * Q + Q := by omega
          _ = (v + 1) * Q := by ring
          _ ≤ N * Q := Nat.mul_le_mul_right Q hv
      have hQ_Bp : Q ≤ Bpass := (Nat.le_mul_of_pos_left Q (by omega : 0 < N)).trans (by omega)
      dsimp [-ne_eq, approxPass2Body, RAMProg.exec_ite, RAMProg.exec_forRange,
        RAMProg.exec_whileFuel]
      simp only [RAMState.setReg_regs_self,
        RAMState.setReg_regs_ne _ (by decide : (3 : ℕ) ≠ 6),
        RAMState.setReg_regs_ne _ (by decide : (3 : ℕ) ≠ 13),
        RAMState.setReg_regs_ne _ (by decide : (3 : ℕ) ≠ 14),
        RAMState.setReg_regs_ne _ (by decide : (6 : ℕ) ≠ 13),
        RAMState.setReg_regs_ne _ (by decide : (6 : ℕ) ≠ 14),
        RAMState.setReg_regs_ne _ (by decide : (6 : ℕ) ≠ 15),
        RAMState.setReg_regs_ne _ (by decide : (11 : ℕ) ≠ 6),
        RAMState.setReg_regs_ne _ (by decide : (11 : ℕ) ≠ 13),
        RAMState.setReg_regs_ne _ (by decide : (11 : ℕ) ≠ 14),
        RAMState.setReg_regs_ne _ (by decide : (11 : ℕ) ≠ 15),
        RAMState.setReg_regs_ne _ (by decide : (14 : ℕ) ≠ 15),
        hr3, hm9, hm15]
      by_cases ht0 : t = 0
      · simp only [show stBF.mem 9 (v * Q + 1) = 0 from ht0, ne_eq, not_true_eq_false, ↓reduceIte]
        refine ⟨⟨by simp [hr0], by simp [hr3], by simp; omega, by simp; omega,
          hm9, hm15, hpres1,
          fun i hi1 hi2 ↦ by
            simp only [RAMState.setReg_mem]
            obtain ⟨a, b, c, d⟩ := hval2 i hi1 (by simpa using hi2)
            exact ⟨a, by omega, c, d⟩,
          fun i hi1 hi2 j hj1 hj2 hij ↦ by
            simp only [RAMState.setReg_mem]
            exact hnd2 i hi1 (by simpa using hi2) j hj1 (by simpa using hj2) hij,
          fun v' hv' hnz ↦ by
            by_cases heq : v' = v
            · subst heq; exact absurd ht0 hnz
            · simpa using hcov2 v' (by omega) hnz⟩, by omega,
          by repeat' first | apply max_le | exact hQ_Bp | omega⟩
      · obtain ⟨u, hu, htu, huv⟩ := (hTagF_spec v hv).2 ht0
        have huQ_lt : u * Q < N * Q := Nat.mul_lt_mul_of_pos_right hu hQ_pos
        simp only [show stBF.mem 9 (v * Q + 1) = u + 1 from htu, ne_eq, Nat.succ_ne_zero,
          not_false_eq_true, ↓reduceIte, Nat.add_sub_cancel]
        have htb_le : stBB.mem 15 (u * Q) ≤ N := by
          by_cases h0 : stBB.mem 15 (u * Q) = 0
          · omega
          · obtain ⟨w, hw, htw, _⟩ := (hTagB_spec u hu).2 h0; omega
        by_cases hdup : stBB.mem 15 (u * Q) = v + 1
        · simp only [hdup, one_ne_zero, not_false_eq_true, ↓reduceIte]
          refine ⟨⟨by simp [hr0], by simp [hr3], by simp; omega, by simp; omega,
            hm9, hm15, hpres1,
            fun i hi1 hi2 ↦ by
              simp only [RAMState.setReg_mem]
              obtain ⟨a, b, c, d⟩ := hval2 i hi1 (by simpa using hi2)
              exact ⟨a, by omega, c, d⟩,
            fun i hi1 hi2 j hj1 hj2 hij ↦ by
              simp only [RAMState.setReg_mem]
              exact hnd2 i hi1 (by simpa using hi2) j hj1 (by simpa using hj2) hij,
            fun v' hv' hnz ↦ by
              by_cases heq : v' = v
              · subst heq
                obtain ⟨i, hi, h17, h18⟩ := hP1_cov u hu (by omega)
                obtain ⟨hp17, hp18⟩ := hpres1 i hi
                exact ⟨i, by simp; omega,
                  by simp only [RAMState.setReg_mem]; rw [hp18, h18, hdup]; simp,
                  by simp only [RAMState.setReg_mem]; rw [hp17, h17]; exact huv⟩
              · simpa using hcov2 v' (by omega) hnz⟩, by omega,
            by repeat' first | apply max_le | exact hQ_Bp | omega⟩
        · simp only [hdup, not_true_eq_false, ↓reduceIte]
          refine ⟨⟨by simp [hr0], by simp [hr3], by simp; omega, by simp; omega,
            fun a ↦ by simp [RAMState.setMem_eq, hm9 a],
            fun a ↦ by simp [RAMState.setMem_eq, hm15 a],
            fun i hi ↦ by
              have hne : i ≠ s.regs 11 := by omega
              simp [RAMState.setMem_eq, hne, (hpres1 i hi).1, (hpres1 i hi).2],
            fun i hi1 hi2 ↦ ?_, fun i hi1 hi2 j hj1 hj2 hij ↦ ?_, fun v' hv' hnz ↦ ?_⟩, by omega,
            by repeat' first | apply max_le | exact hQ_Bp | omega⟩
          · simp only [RAMState.setReg_regs_self] at hi2
            by_cases hil : i = s.regs 11
            · subst hil; simp [RAMState.setMem_eq, hu, huv, hdup]
            · simp only [RAMState.setMem_eq, hil, and_false, ↓reduceIte, RAMState.setReg_mem]
              obtain ⟨a, b, c, d⟩ := hval2 i hi1 (by omega)
              exact ⟨a, by omega, c, d⟩
          · simp only [RAMState.setReg_regs_self] at hi2 hj2
            by_cases hil : i = s.regs 11
            · subst hil
              have hjl : j < s.regs 11 := by omega
              simp only [RAMState.setMem_eq, and_self, show j ≠ s.regs 11 by omega, and_false,
                ↓reduceIte, RAMState.setReg_mem]
              have := (hval2 j hj1 hjl).2.1; omega
            · by_cases hjl : j = s.regs 11
              · subst hjl
                have hil' : i < s.regs 11 := by omega
                simp only [RAMState.setMem_eq, and_self, show i ≠ s.regs 11 by omega, and_false,
                  ↓reduceIte, RAMState.setReg_mem]
                have := (hval2 i hi1 hil').2.1; omega
              · simp only [RAMState.setMem_eq, hil, hjl, and_false, ↓reduceIte, RAMState.setReg_mem]
                exact hnd2 i hi1 (by omega) j hj1 (by omega) hij
          · simp only [RAMState.setReg_regs_self]
            by_cases heq : v' = v
            · subst heq
              exact ⟨s.regs 11, by omega, by simp [RAMState.setMem_eq], by simp [RAMState.setMem_eq,
                huv]⟩
            · obtain ⟨i, hi, h18, hrpq⟩ := hcov2 v' (by omega) hnz
              exact ⟨i, by omega,
                by simp [RAMState.setMem_eq, show i ≠ s.regs 11 by omega, h18],
                by simp [RAMState.setMem_eq, show i ≠ s.regs 11 by omega, hrpq]⟩)
    stP1 ⟨hP1_0, hP1_3, le_rfl, by omega, hP1_9, hP1_15, fun _ _ ↦ ⟨rfl, rfl⟩,
      fun _ h1 h2 ↦ by omega, fun _ h1 h2 ↦ by omega, fun _ h ↦ by omega⟩
  rcases hpP2 : RAMProg.execFor 6 (approxPass2Body.exec inp) N 0 stP1 with ⟨stP2, sP2, mP2⟩
  rw [hpP2] at hPass2; dsimp only at hPass2
  rcases hPass2 with ⟨⟨hP2_0, _, hP2_ge, hP2_le, _, _, hP2_pres1, hP2_val2, hP2_nd2, hP2_cov2⟩,
    hsP2, hmP2⟩
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at hsP2
  dsimp only; rw [hpP1, hpP2]; dsimp only
  exact ⟨hP1_0, hP1_3, hP1_11, hP1_9, hP1_15, hP1_val, hP1_nd, hP1_cov, hsP1, hmP1,
    hP2_0, hP2_ge, hP2_le, hP2_pres1, hP2_val2, hP2_nd2, hP2_cov2, hsP2, hmP2⟩

private theorem approx_wordBound_aux (N L E Mprod B Z K1 : ℕ)
    (hN : N ≤ B) (hL_b : L ≤ B) (hE : E ≤ B) (hK1 : K1 ≤ B) (hZ : B + 13 ≤ Z)
    (hMprod : Mprod ≤ 2 * (2 * L) * (N + E)) :
    20 ≤ Z ^ 3 ∧
    N * (2 * L) + 1 ≤ Z ^ 3 ∧
    Mprod ≤ Z ^ 3 ∧
    max (N * (2 * L) + 1) (max (N + 1) 20) ≤ Z ^ 3 ∧
    max (N * (2 * L) + 1) (max (2 * N + 2) 20) ≤ Z ^ 3 ∧
    2 * (2 * L) * (N + E) + 2 * L + 2 ≤ Z ^ 3 ∧
    N * K1 + 1 ≤ Z ^ 3 ∧
    (K1 + 3 ≤ Z ^ 3) ∧
    (∀ x ≤ Z, x ≤ Z ^ 3) := by
  have hB13_cube : (B + 13) ^ 3 = B ^ 3 + 39 * B ^ 2 + 507 * B + 2197 := by ring
  have hB13_Z3 : (B + 13) ^ 3 ≤ Z ^ 3 := Nat.pow_le_pow_left hZ 3
  have hZ_ge : 13 ≤ Z := by omega
  have hZ_le_cube : ∀ x ≤ Z, x ≤ Z ^ 3 := fun x hx ↦
    hx.trans (le_trans (Nat.le_mul_self Z) (by
      have : Z ^ 3 = Z * Z * Z := by ring
      rw [this]; exact Nat.le_mul_of_pos_right _ (by omega)))
  have h20 : 20 ≤ Z ^ 3 := (by omega : 20 ≤ (B + 13) ^ 3).trans hB13_Z3
  have hNQ : N * (2 * L) + 1 ≤ Z ^ 3 := by
    have h1 : N * (2 * L) ≤ B * (2 * B) := Nat.mul_le_mul hN (by omega)
    have h2 : B * (2 * B) = 2 * B ^ 2 := by ring
    omega
  have hQNE_mul : (2 * L) * (N + E) ≤ (2 * B) * (2 * B) := Nat.mul_le_mul (by omega) (by omega)
  have hQNE_sq : 2 * ((2 * B) * (2 * B)) = 8 * B ^ 2 := by ring
  have hMprod_Z3 : Mprod ≤ Z ^ 3 := by
    have h2 : 2 * (2 * L) * (N + E) = 2 * ((2 * L) * (N + E)) := by ring
    omega
  have hBseed : max (N * (2 * L) + 1) (max (N + 1) 20) ≤ Z ^ 3 :=
    max_le hNQ (max_le (hZ_le_cube _ (by omega)) h20)
  have hBpass : max (N * (2 * L) + 1) (max (2 * N + 2) 20) ≤ Z ^ 3 := by
    have h2N : 2 * N + 2 ≤ Z ^ 3 := by omega
    exact max_le hNQ (max_le h2N h20)
  have h1B : 2 * (2 * L) * (N + E) + 2 * L + 2 ≤ Z ^ 3 := by
    have h2 : 2 * (2 * L) * (N + E) = 2 * ((2 * L) * (N + E)) := by ring
    omega
  have h2B : N * K1 + 1 ≤ Z ^ 3 := by
    have hmul : N * K1 ≤ B * B := Nat.mul_le_mul hN hK1
    have hsq : B * B = B ^ 2 := by ring
    omega
  exact ⟨h20, hNQ, hMprod_Z3, hBseed, hBpass, h1B, h2B, hZ_le_cube _ (by omega), hZ_le_cube⟩

/-- Full specification of `computeAppProg` on `encodeDBQuery (D, q)`: produces a duplicate-free
list in banks `17, 18` of length `stF.regs 11 ≤ 2 * D.numVerts` forming a `q(D)`-approximation,
in `O(|D||q|)` steps and logarithmically bounded word values. -/
theorem computeAppProg_spec {Sym : Type*} [Fintype Sym] [DecidableEq Sym]
    (D : AdjGraphDB Sym) (q : RE Sym) :
    let inp := encodeDBQuery (D, q)
    ∃ stF steps maxW,
      computeAppProg.exec inp .init = (stF, steps, maxW) ∧
      let len := stF.regs 11
      let pairs := (List.range len).map fun i ↦ (stF.mem 17 i, stF.mem 18 i)
      stF.regs 12 = 0 ∧
      len ≤ 2 * D.numVerts ∧
      pairs.Nodup ∧
      IsRPQApproxNat D q pairs.toFinset ∧
      (∀ i < len, stF.mem 17 i < D.numVerts ∧ stF.mem 18 i < D.numVerts) ∧
      steps ≤ 600 * (2 * q.nodeCount) * (D.numVerts + D.toGraphDB.edges.card) + 250 ∧
      maxW ≤ (inp.baseBound + (1 + steps) + 2) ^ 3 := by
  set inp := encodeDBQuery (D, q)
  set N := D.numVerts
  set L := q.nodeCount
  set Q := 2 * L
  set E := D.toGraphDB.edges.card
  have hL_pos : 1 ≤ L := q.one_le_nodeCount
  have hQ_ge2 : 2 ≤ Q := by omega
  have hQ_pos : 0 < Q := by omega
  -- Phase 1: build product graph CSR
  let bp := buildProductCSRProg 0 1 2 3 4 5 10 3 4 5 6 7 8 1 2
  have hbp := buildProductCSRProg_spec 0 1 2 3 4 5 10 3 4 5 6 7 8 1 2
    (by decide) (by omega) (by decide) D q .init
  rcases hpB : bp.exec inp .init with ⟨stB, sB, mB⟩
  dsimp only at hbp
  rw [show (buildProductCSRProg 0 1 2 3 4 5 10 3 4 5 6 7 8 1 2).exec inp .init =
    (stB, sB, mB) from hpB] at hbp
  dsimp only at hbp
  rcases hbp with ⟨hB_rN, _, _, hB_rQ, hB_rNQ, hB_Mprod, hB_off0, hB_offEnd, hB_mono,
    hB_dstLt, hB_edge, hB_othB, _, hsB, hmB⟩
  set Mprod := stB.regs 5
  have hB_clean : ∀ b ≥ 9, ∀ a, stB.mem b a = 0 := fun b hb a ↦
    hB_othB b (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) a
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
  set Bseed := max (N * Q + 1) (max (N + 1) 20)
  have hNQ_Bs : N * Q + 1 ≤ Bseed := le_max_left _ _
  have hN1_Bs : N + 1 ≤ Bseed := (le_max_left _ _).trans (le_max_right _ _)
  have h20_Bs : 20 ≤ Bseed := (le_max_right _ _).trans (le_max_right _ _)
  -- Phase 2: forward seed loop
  let seedF : RAMProg := RAMProg.seqList
    [ .assign 7 (.binOp .mul (.reg 6) (.reg 3))
    , .store (.lit 9) (.reg 7) (.binOp .add (.reg 6) (.lit 1))
    , .store (.lit 10) (.reg 6) (.reg 7) ]
  let SeedFInv (k : ℕ) (s : RAMState) : Prop :=
    s.regs 0 = N ∧ s.regs 3 = Q ∧ s.regs 4 = N * Q ∧
    (∀ a, s.mem 1 a = stB.mem 1 a) ∧ (∀ a, s.mem 2 a = stB.mem 2 a) ∧
    (∀ b ≥ 11, ∀ a, s.mem b a = 0) ∧
    (∀ x, s.mem 9 x = if ∃ u < k, x = u * Q then x / Q + 1 else 0) ∧
    (∀ i < k, s.mem 10 i = i * Q)
  have hSeedF := RAMProg.execFor_inv 6 (seedF.exec inp) N SeedFInv (fun _ ↦ 5) Bseed
    (fun u hu s ⟨hr0, hr3, hr4, hm1, hm2, hge11, hm9, hm10⟩ ↦ by
      dsimp [-ne_eq, seedF, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
      simp only [RAMState.setReg_regs_self,
        RAMState.setReg_regs_ne _ (by decide : (3 : ℕ) ≠ 6),
        RAMState.setReg_regs_ne _ (by decide : (6 : ℕ) ≠ 7), hr3]
      have huQ_lt : u * Q < N * Q := Nat.mul_lt_mul_of_pos_right hu hQ_pos
      have hQ_Bs : Q ≤ Bseed := (Nat.le_mul_of_pos_left Q (by omega : 0 < N)).trans (by omega)
      refine ⟨⟨by simp [hr0], by simp [hr3], by simp [hr4],
        fun a ↦ by simp [RAMState.setMem_eq, hm1 a], fun a ↦ by simp [RAMState.setMem_eq, hm2 a],
        fun b hb a ↦ by simp [RAMState.setMem_eq, show b ≠ 10 by omega,
          show b ≠
          9 by omega, hge11 b hb a],
        fun x ↦ ?_, fun i hi ↦ ?_⟩, by omega,
        by repeat first | apply max_le | exact hQ_Bs | omega⟩
      · by_cases hx : x = u * Q
        · subst hx
          have hex : ∃ u' < u + 1, u * Q = u' * Q := ⟨u, by omega, rfl⟩
          simp only [RAMState.setMem_eq, show ¬((9 : ℕ) = 10 ∧ u * Q = u) by omega, and_self,
            ↓reduceIte, hex, Nat.mul_div_cancel _ hQ_pos]
        · simp only [RAMState.setMem_eq, show ¬((9 : ℕ) = 10 ∧ x = u) by omega, hx, and_false,
            ↓reduceIte, RAMState.setReg_mem, hm9 x]
          have hiff : (∃ u' < u, x = u' * Q) ↔ (∃ u' < u + 1, x = u' * Q) := by
            constructor
            · rintro ⟨u', hu', h⟩; exact ⟨u', by omega, h⟩
            · rintro ⟨u', hu', h⟩
              by_cases he : u' = u
              · subst he; exact False.elim (hx h)
              · exact ⟨u', by omega, h⟩
          simp only [hiff]
      · by_cases hiu : i = u
        · subst hiu; simp [RAMState.setMem_eq]
        · simp only [RAMState.setMem_eq, hiu, and_false,
            show ¬((10 : ℕ) = 9 ∧ i = u * Q) by omega, ↓reduceIte, RAMState.setReg_mem]
          exact hm10 i (by omega))
    stB ⟨hB_rN, hB_rQ, hB_rNQ, fun _ ↦ rfl, fun _ ↦ rfl, fun b hb a ↦ hB_clean b (by omega) a,
      fun x ↦ by simp [hB_clean 9 (by omega) x], fun _ hi ↦ by omega⟩
  rcases hpSF : RAMProg.execFor 6 (seedF.exec inp) N 0 stB with ⟨stSF, sSF, mSF⟩
  rw [hpSF] at hSeedF; dsimp only at hSeedF
  rcases hSeedF with ⟨⟨hSF0, hSF3, hSF4, hSF1, hSF2, hSFge11, hSF9, hSF10⟩, hsSF, hmSF⟩
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at hsSF
  -- Phase 3: forward BFS
  set stBF0 := (stSF.setReg 7 0).setReg 8 N
  have hBF := bfsTagProg_spec 4 7 8 20 1 2 9 10 (by omega) (by omega) (by omega)
    (by decide) (by decide) (by decide) (by decide) G inp stBF0 N
    (by simp [stBF0, hSF4, G]) (by simp [stBF0])
    (by simp only [stBF0, RAMState.setReg_regs_self, G]; exact Nat.le_mul_of_pos_right N hQ_pos)
    (fun i _ ↦ by simp [stBF0, hSF1, G]) (fun p _ ↦ by simp [stBF0, hSF2, G])
    (fun x _ ↦ by
      simp only [stBF0, RAMState.setReg_mem, hSF9]
      split_ifs with hex
      · rcases hex with ⟨u, hu, rfl⟩; rw [Nat.mul_div_cancel _ hQ_pos]; omega
      · exact Nat.zero_le _)
    (fun i hi ↦ by
      simp only [stBF0, RAMState.setReg_regs_self] at hi
      simp only [stBF0, RAMState.setReg_mem, hSF10 i hi, hSF9, G]
      have hex : ∃ u < N, i * Q = u * Q := ⟨i, hi, rfl⟩
      exact ⟨Nat.mul_lt_mul_of_pos_right hi hQ_pos,
        by simp only [hex, ↓reduceIte]; exact Nat.succ_ne_zero _⟩)
    (fun i hi j hj hij ↦ by
      simp only [stBF0, RAMState.setReg_regs_self] at hi hj
      simp only [stBF0, RAMState.setReg_mem, hSF10 i hi, hSF10 j hj]
      intro h; exact hij (Nat.eq_of_mul_eq_mul_right hQ_pos h))
    (fun x _ hx ↦ by
      simp only [stBF0, RAMState.setReg_mem, hSF9] at hx
      split_ifs at hx with hex
      · rcases hex with ⟨u, hu, rfl⟩
        exact ⟨u, by simp [stBF0, hu], by simp [stBF0, hSF10 u hu]⟩
      · exact absurd rfl hx)
  rcases hpBF : (bfsTagProg 4 7 8 20 1 2 9 10).exec inp stBF0 with ⟨stBF, sBF, mBF⟩
  rw [hpBF] at hBF; dsimp only at hBF
  rcases hBF with ⟨hBF_tag, hBF_mem, hBF_reg, hsBF, hmBF⟩
  have hBF0 : stBF.regs 0 = N := (hBF_reg 0 (by omega) (by decide) (by decide)).trans
    (by simp [stBF0, hSF0])
  have hBF3 : stBF.regs 3 = Q := (hBF_reg 3 (by omega) (by decide) (by decide)).trans
    (by simp [stBF0, hSF3])
  have hBF4 : stBF.regs 4 = N * Q := (hBF_reg 4 (by omega) (by decide) (by decide)).trans
    (by simp [stBF0, hSF4])
  -- Semantic summary of forward BFS tag bank 9
  have hTagF_spec : ∀ v < N,
      (stBF.mem 9 (v * Q + 1) ≠ 0 ↔ ∃ u, (u, v) ∈ D.rpqEvalNat q) ∧
      (stBF.mem 9 (v * Q + 1) ≠ 0 →
        ∃ u < N, stBF.mem 9 (v * Q + 1) = u + 1 ∧ (u, v) ∈ D.rpqEvalNat q) := by
    intro v hv
    have hvQ1 : v * Q + 1 < G.numVerts := by
      dsimp only [G]
      calc v * Q + 1 < v * Q + Q := by omega
        _ = (v + 1) * Q := by ring
        _ ≤ N * Q := Nat.mul_le_mul_right Q hv
    obtain ⟨hiff, hwit⟩ := hBF_tag (v * Q + 1) hvQ1
    constructor
    · rw [hiff]
      constructor
      · rintro ⟨s, _, hs_nz, hreach⟩
        simp only [stBF0, RAMState.setReg_mem, hSF9] at hs_nz
        split_ifs at hs_nz with hex
        · rcases hex with ⟨u, hu, rfl⟩
          exact ⟨u, (AdjGraphDB.mem_rpqEvalNat_iff D q u v).mpr
            ⟨hu, hv, (hG_reaches ⟨u, hu⟩ ⟨v, hv⟩).mp (by simpa using hreach)⟩⟩
        · exact absurd rfl hs_nz
      · rintro ⟨u, huv⟩
        obtain ⟨hu, _, hrel⟩ := (AdjGraphDB.mem_rpqEvalNat_iff D q u v).mp huv
        refine ⟨u * Q, Nat.mul_lt_mul_of_pos_right hu hQ_pos, ?_,
          by simpa using (hG_reaches ⟨u, hu⟩ ⟨v, hv⟩).mpr hrel⟩
        have hex : ∃ u' < N, u * Q = u' * Q := ⟨u, hu, rfl⟩
        simp only [stBF0, RAMState.setReg_mem, hSF9, hex, ↓reduceIte]
        exact Nat.succ_ne_zero _
    · intro hnz
      obtain ⟨s, _, hseq, hreach⟩ := hwit hnz
      have hs_nz : stBF0.mem 9 s ≠ 0 := hseq ▸ hnz
      simp only [stBF0, RAMState.setReg_mem, hSF9] at hseq hs_nz
      split_ifs at hs_nz with hex
      · rcases hex with ⟨u, hu, rfl⟩
        have hex' : ∃ u' < N, u * Q = u' * Q := ⟨u, hu, rfl⟩
        simp only [hex', ↓reduceIte, Nat.mul_div_cancel _ hQ_pos] at hseq
        exact ⟨u, hu, hseq.symm, (AdjGraphDB.mem_rpqEvalNat_iff D q u v).mpr
          ⟨hu, hv, (hG_reaches ⟨u, hu⟩ ⟨v, hv⟩).mp (by simpa using hreach)⟩⟩
      · exact absurd rfl hs_nz
  -- Phase 4: reverse CSR from banks 1, 2 into banks 11, 12 (scratch 13, 14)
  have hRev := reverseCSRProg_spec 4 20 1 2 11 12 13 14 (by omega) (by decide) G inp stBF
    (by simp [hBF4, G])
    (fun i _ ↦ (hBF_mem 1 (by decide) (by decide) i).trans (by simp [stBF0, hSF1, G]))
    (fun p _ ↦ (hBF_mem 2 (by decide) (by decide) p).trans (by simp [stBF0, hSF2, G]))
    (fun v _ ↦ (hBF_mem 13 (by decide) (by decide) v).trans
      (by simp [stBF0, hSFge11 13 (by omega) v]))
  rcases hpRev : (reverseCSRProg 4 20 1 2 11 12 13 14).exec inp stBF with ⟨stRev, sRev, mRev⟩
  rw [hpRev] at hRev; dsimp only at hRev
  rcases hRev with ⟨⟨GR, hGR_N, hGR_M, hGR_off, hGR_dst, hGR_edge⟩, hRev_mem, hRev_reg, hsRev,
    hmRev⟩
  have hRev0 : stRev.regs 0 = N := (hRev_reg 0 (by omega)).trans hBF0
  have hRev3 : stRev.regs 3 = Q := (hRev_reg 3 (by omega)).trans hBF3
  have hRev4 : stRev.regs 4 = N * Q := (hRev_reg 4 (by omega)).trans hBF4
  have hRev9 : ∀ a, stRev.mem 9 a = stBF.mem 9 a :=
    hRev_mem 9 (by decide) (by decide) (by decide) (by decide)
  have hRev_ge15 : ∀ b ≥ 15, ∀ a, stRev.mem b a = 0 := fun b hb a ↦
    (hRev_mem b (by omega) (by omega) (by omega) (by omega) a).trans
      ((hBF_mem b (by omega) (by omega) a).trans (by simp [stBF0, hSFge11 b (by omega) a]))
  -- Phase 5: backward seed loop
  let seedB : RAMProg := RAMProg.seqList
    [ .assign 7 (.binOp .add (.binOp .mul (.reg 6) (.reg 3)) (.lit 1))
    , .store (.lit 15) (.reg 7) (.binOp .add (.reg 6) (.lit 1))
    , .store (.lit 16) (.reg 6) (.reg 7) ]
  let SeedBInv (k : ℕ) (s : RAMState) : Prop :=
    s.regs 0 = N ∧ s.regs 3 = Q ∧ s.regs 4 = N * Q ∧
    (∀ a, s.mem 9 a = stBF.mem 9 a) ∧
    (∀ i ≤ N * Q, s.mem 11 i = GR.off i) ∧ (∀ p < Mprod, s.mem 12 p = GR.dst p) ∧
    (∀ x, s.mem 15 x = if ∃ v < k, x = v * Q + 1 then x / Q + 1 else 0) ∧
    (∀ i < k, s.mem 16 i = i * Q + 1)
  have hSeedB := RAMProg.execFor_inv 6 (seedB.exec inp) N SeedBInv (fun _ ↦ 6) Bseed
    (fun v hv s ⟨hr0, hr3, hr4, hm9, hm11, hm12, hm15, hm16⟩ ↦ by
      dsimp [-ne_eq, seedB, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
      simp only [RAMState.setReg_regs_self,
        RAMState.setReg_regs_ne _ (by decide : (3 : ℕ) ≠ 6),
        RAMState.setReg_regs_ne _ (by decide : (6 : ℕ) ≠ 7), hr3]
      have hvQ1_lt : v * Q + 1 < N * Q := by
        calc v * Q + 1 < v * Q + Q := by omega
          _ = (v + 1) * Q := by ring
          _ ≤ N * Q := Nat.mul_le_mul_right Q hv
      have hQ_Bs : Q ≤ Bseed := (Nat.le_mul_of_pos_left Q (by omega : 0 < N)).trans (by omega)
      have hdiv : (v * Q + 1) / Q = v := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hQ_pos, Nat.div_eq_of_lt (by omega : 1 < Q),
          Nat.zero_add]
      refine ⟨⟨by simp [hr0], by simp [hr3], by simp [hr4],
        fun a ↦ by simp [RAMState.setMem_eq, hm9 a],
        fun i hi ↦ by simp [RAMState.setMem_eq, hm11 i hi],
        fun p hp ↦ by simp [RAMState.setMem_eq, hm12 p hp],
        fun x ↦ ?_, fun i hi ↦ ?_⟩, by omega,
        by repeat first | apply max_le | exact hQ_Bs | omega⟩
      · by_cases hx : x = v * Q + 1
        · subst hx
          have hex : ∃ v' < v + 1, v * Q + 1 = v' * Q + 1 := ⟨v, by omega, rfl⟩
          simp only [RAMState.setMem_eq, show ¬((15 : ℕ) = 16 ∧ v * Q + 1 = v) by omega,
            and_self, ↓reduceIte, hex, hdiv]
        · simp only [RAMState.setMem_eq, show ¬((15 : ℕ) = 16 ∧ x = v) by omega, hx, and_false,
            ↓reduceIte, RAMState.setReg_mem, hm15 x]
          have hiff : (∃ v' < v, x = v' * Q + 1) ↔ (∃ v' < v + 1, x = v' * Q + 1) := by
            constructor
            · rintro ⟨v', hv', h⟩; exact ⟨v', by omega, h⟩
            · rintro ⟨v', hv', h⟩
              by_cases he : v' = v
              · subst he; exact False.elim (hx h)
              · exact ⟨v', by omega, h⟩
          simp only [hiff]
      · by_cases hiv : i = v
        · subst hiv; simp [RAMState.setMem_eq]
        · simp only [RAMState.setMem_eq, hiv, and_false,
            show ¬((16 : ℕ) = 15 ∧ i = v * Q + 1) by omega, ↓reduceIte, RAMState.setReg_mem]
          exact hm16 i (by omega))
    stRev ⟨hRev0, hRev3, hRev4, hRev9,
      fun i hi ↦ hGR_off i (by simpa [G] using hi),
      fun p hp ↦ hGR_dst p (by rw [CSRGraph.numEdges_eq]; dsimp only [G]; rw [hB_offEnd]; exact hp),
      fun x ↦ by simp [hRev_ge15 15 (by omega) x], fun _ hi ↦ by omega⟩
  rcases hpSB : RAMProg.execFor 6 (seedB.exec inp) N 0 stRev with ⟨stSB, sSB, mSB⟩
  rw [hpSB] at hSeedB; dsimp only at hSeedB
  rcases hSeedB with ⟨⟨hSB0, hSB3, hSB4, hSB9, hSB11, hSB12, hSB15, hSB16⟩, hsSB, hmSB⟩
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at hsSB
  -- Phase 6: backward BFS on GR
  set stBB0 := (stSB.setReg 7 0).setReg 8 N
  have hBB := bfsTagProg_spec 4 7 8 20 11 12 15 16 (by omega) (by omega) (by omega)
    (by decide) (by decide) (by decide) (by decide) GR inp stBB0 N
    (by simp [stBB0, hSB4, hGR_N, G]) (by simp [stBB0])
    (by simp only [stBB0, RAMState.setReg_regs_self, hGR_N, G]
        exact Nat.le_mul_of_pos_right N hQ_pos)
    (fun i hi ↦ by
      simp only [stBB0, RAMState.setReg_mem]
      exact hSB11 i (by simpa [hGR_N, G] using hi))
    (fun p hp ↦ by
      simp only [stBB0, RAMState.setReg_mem]
      have hp' : p < Mprod := by
        rw [hGR_M, CSRGraph.numEdges_eq] at hp; dsimp only [G] at hp; rwa [hB_offEnd] at hp
      exact hSB12 p hp')
    (fun x _ ↦ by
      simp only [stBB0, RAMState.setReg_mem, hSB15]
      split_ifs with hex
      · rcases hex with ⟨v, hv, rfl⟩
        have hdiv : (v * Q + 1) / Q = v := by
          rw [Nat.add_comm, Nat.add_mul_div_right _ _ hQ_pos, Nat.div_eq_of_lt (by omega : 1 < Q),
            Nat.zero_add]
        rw [hdiv]; omega
      · exact Nat.zero_le _)
    (fun i hi ↦ by
      simp only [stBB0, RAMState.setReg_regs_self] at hi
      simp only [stBB0, RAMState.setReg_mem, hSB16 i hi, hSB15, hGR_N, G]
      have hex : ∃ v < N, i * Q + 1 = v * Q + 1 := ⟨i, hi, rfl⟩
      refine ⟨?_, by simp only [hex, ↓reduceIte]; exact Nat.succ_ne_zero _⟩
      calc i * Q + 1 < i * Q + Q := by omega
        _ = (i + 1) * Q := by ring
        _ ≤ N * Q := Nat.mul_le_mul_right Q hi)
    (fun i hi j hj hij ↦ by
      simp only [stBB0, RAMState.setReg_regs_self] at hi hj
      simp only [stBB0, RAMState.setReg_mem, hSB16 i hi, hSB16 j hj]
      intro h; exact hij (Nat.eq_of_mul_eq_mul_right hQ_pos (by omega)))
    (fun x _ hx ↦ by
      simp only [stBB0, RAMState.setReg_mem, hSB15] at hx
      split_ifs at hx with hex
      · rcases hex with ⟨v, hv, rfl⟩
        exact ⟨v, by simp [stBB0, hv], by simp [stBB0, hSB16 v hv]⟩
      · exact absurd rfl hx)
  rcases hpBB : (bfsTagProg 4 7 8 20 11 12 15 16).exec inp stBB0 with ⟨stBB, sBB, mBB⟩
  rw [hpBB] at hBB; dsimp only at hBB
  rcases hBB with ⟨hBB_tag, hBB_mem, hBB_reg, hsBB, hmBB⟩
  have hBB0 : stBB.regs 0 = N := (hBB_reg 0 (by omega) (by decide) (by decide)).trans
    (by simp [stBB0, hSB0])
  have hBB3 : stBB.regs 3 = Q := (hBB_reg 3 (by omega) (by decide) (by decide)).trans
    (by simp [stBB0, hSB3])
  have hBB9 : ∀ a, stBB.mem 9 a = stBF.mem 9 a := fun a ↦
    (hBB_mem 9 (by decide) (by decide) a).trans (by simp [stBB0, hSB9 a])
  -- Semantic summary of backward BFS tag bank 15
  have hTagB_spec : ∀ u < N,
      (stBB.mem 15 (u * Q) ≠ 0 ↔ ∃ v, (u, v) ∈ D.rpqEvalNat q) ∧
      (stBB.mem 15 (u * Q) ≠ 0 →
        ∃ v < N, stBB.mem 15 (u * Q) = v + 1 ∧ (u, v) ∈ D.rpqEvalNat q) := by
    intro u hu
    have huQ : u * Q < GR.numVerts := by rw [hGR_N]; exact Nat.mul_lt_mul_of_pos_right hu hQ_pos
    obtain ⟨hiff, hwit⟩ := hBB_tag (u * Q) huQ
    constructor
    · rw [hiff]
      constructor
      · rintro ⟨s, _, hs_nz, hreach⟩
        simp only [stBB0, RAMState.setReg_mem, hSB15] at hs_nz
        split_ifs at hs_nz with hex
        · rcases hex with ⟨v, hv, rfl⟩
          have hreachG : G.reaches (u * Q) (v * Q + 1) :=
            (csr_reaches_reverse_iff G GR hGR_N hGR_edge _ _).mp hreach
          exact ⟨v, (AdjGraphDB.mem_rpqEvalNat_iff D q u v).mpr
            ⟨hu, hv, (hG_reaches ⟨u, hu⟩ ⟨v, hv⟩).mp (by simpa using hreachG)⟩⟩
        · exact absurd rfl hs_nz
      · rintro ⟨v, huv⟩
        obtain ⟨_, hv, hrel⟩ := (AdjGraphDB.mem_rpqEvalNat_iff D q u v).mp huv
        have hvQ1 : v * Q + 1 < GR.numVerts := by
          rw [hGR_N]; dsimp only [G]
          calc v * Q + 1 < v * Q + Q := by omega
            _ = (v + 1) * Q := by ring
            _ ≤ N * Q := Nat.mul_le_mul_right Q hv
        refine ⟨v * Q + 1, hvQ1, ?_,
          (csr_reaches_reverse_iff G GR hGR_N hGR_edge _ _).mpr
            (by simpa using (hG_reaches ⟨u, hu⟩ ⟨v, hv⟩).mpr hrel)⟩
        have hex : ∃ v' < N, v * Q + 1 = v' * Q + 1 := ⟨v, hv, rfl⟩
        simp only [stBB0, RAMState.setReg_mem, hSB15, hex, ↓reduceIte]
        exact Nat.succ_ne_zero _
    · intro hnz
      obtain ⟨s, _, hseq, hreach⟩ := hwit hnz
      have hs_nz : stBB0.mem 15 s ≠ 0 := hseq ▸ hnz
      simp only [stBB0, RAMState.setReg_mem, hSB15] at hseq hs_nz
      split_ifs at hs_nz with hex
      · rcases hex with ⟨v, hv, rfl⟩
        have hdiv : (v * Q + 1) / Q = v := by
          rw [Nat.add_comm, Nat.add_mul_div_right _ _ hQ_pos, Nat.div_eq_of_lt (by omega : 1 < Q),
            Nat.zero_add]
        have hex' : ∃ v' < N, v * Q + 1 = v' * Q + 1 := ⟨v, hv, rfl⟩
        simp only [hex', ↓reduceIte, hdiv] at hseq
        have hreachG : G.reaches (u * Q) (v * Q + 1) :=
          (csr_reaches_reverse_iff G GR hGR_N hGR_edge _ _).mp hreach
        exact ⟨v, hv, hseq.symm, (AdjGraphDB.mem_rpqEvalNat_iff D q u v).mpr
          ⟨hu, hv, (hG_reaches ⟨u, hu⟩ ⟨v, hv⟩).mp (by simpa using hreachG)⟩⟩
      · exact absurd rfl hs_nz
  -- Phases 7 & 8: Pass 1 and Pass 2
  set Bpass := max (N * Q + 1) (max (2 * N + 2) 20)
  have hPasses := approxPasses_spec D q inp stBF stBB hBB0 hBB3 hBB9 hTagF_spec hTagB_spec
  rcases hpP1 : RAMProg.execFor 6 (approxPass1Body.exec inp) N 0 (stBB.setReg 11 0) with
    ⟨stP1, sP1, mP1⟩
  rcases hpP2 : RAMProg.execFor 6 (approxPass2Body.exec inp) N 0 stP1 with ⟨stP2, sP2, mP2⟩
  dsimp only at hPasses
  rw [hpP1, hpP2] at hPasses
  dsimp only at hPasses
  rcases hPasses with ⟨hP1_0, _, hP1_11, _, _, hP1_val, hP1_nd, hP1_cov, hsP1, hmP1,
    _, hP2_ge, hP2_le, hP2_pres1, hP2_val2, hP2_nd2, hP2_cov2, hsP2, hmP2⟩
  set len1 := stP1.regs 11
  -- Assemble full execution of `computeAppProg`
  have hrun : computeAppProg.exec inp .init =
      (stP2.setReg 12 0,
       sB + (1 + sSF) + 2 + sBF + sRev + (1 + sSB) + 2 + sBB + 1 + (1 + sP1) + (1 + sP2) + 1,
       max mB (max (max N mSF) (max 0 (max N (max mBF (max mRev
         (max (max N mSB)
           (max 0 (max N (max mBB (max 0 (max (max N mP1) (max (max N mP2) 0))))))))))))) := by
    change (RAMProg.seq (buildProductCSRProg 0 1 2 3 4 5 10 3 4 5 6 7 8 1 2)
      (RAMProg.seq (.forRange 6 (.reg 0) seedF)
        (RAMProg.seq (.assign 7 (.lit 0))
          (RAMProg.seq (.assign 8 (.reg 0))
            (RAMProg.seq (bfsTagProg 4 7 8 20 1 2 9 10)
              (RAMProg.seq (reverseCSRProg 4 20 1 2 11 12 13 14)
                (RAMProg.seq (.forRange 6 (.reg 0) seedB)
                  (RAMProg.seq (.assign 7 (.lit 0))
                    (RAMProg.seq (.assign 8 (.reg 0))
                      (RAMProg.seq (bfsTagProg 4 7 8 20 11 12 15 16)
                        (RAMProg.seq (.assign 11 (.lit 0))
                          (RAMProg.seq (.forRange 6 (.reg 0) approxPass1Body)
                            (RAMProg.seq (.forRange 6 (.reg 0) approxPass2Body)
                              (.assign 12 (.lit 0))))))))))))))).exec inp .init = _
    dsimp [-ne_eq, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
    rw [show (buildProductCSRProg 0 1 2 3 4 5 10 3 4 5 6 7 8 1 2).exec inp .init =
      (stB, sB, mB) from hpB]; dsimp only
    rw [hB_rN, hpSF]; dsimp only
    rw [RAMState.setReg_regs_ne _ (by decide : (0 : ℕ) ≠ 7), hSF0]
    rw [show (stSF.setReg 7 0).setReg 8 N = stBF0 from rfl, hpBF]; dsimp only
    rw [hpRev]; dsimp only
    rw [hRev0, hpSB]; dsimp only
    rw [RAMState.setReg_regs_ne _ (by decide : (0 : ℕ) ≠ 7), hSB0]
    rw [show (stSB.setReg 7 0).setReg 8 N = stBB0 from rfl, hpBB]; dsimp only
    rw [RAMState.setReg_regs_ne _ (by decide : (0 : ℕ) ≠ 11), hBB0, hpP1]; dsimp only
    rw [hP1_0, hpP2]; dsimp only
    exact Prod.ext rfl (Prod.ext (by dsimp only; omega) rfl)
  refine ⟨_, _, _, hrun, ?_⟩
  dsimp only
  set len := stP2.regs 11
  have h11_set : (stP2.setReg 12 0).regs 11 = len :=
    RAMState.setReg_regs_ne _ (by decide : (11 : ℕ) ≠ 12) _
  rw [h11_set]
  simp only [RAMState.setReg_mem]
  have hlen_le : len ≤ 2 * N := by omega
  -- Every emitted pair is in `D.rpqEvalNat q` and has coordinates `< N`
  have hpair_in : ∀ i < len,
      stP2.mem 17 i < N ∧ stP2.mem 18 i < N ∧ (stP2.mem 17 i, stP2.mem 18 i) ∈ D.rpqEvalNat q := by
    intro i hi
    by_cases hi1 : i < len1
    · obtain ⟨hp17, hp18⟩ := hP2_pres1 i hi1
      obtain ⟨hu, htb⟩ := hP1_val i hi1
      have htb' : stBB.mem 15 (stP1.mem 17 i * Q) = stP1.mem 18 i + 1 := htb
      obtain ⟨v, hv, htv, huv⟩ := (hTagB_spec (stP1.mem 17 i) hu).2
        (by rw [htb']; exact Nat.succ_ne_zero _)
      have hv_eq : stP1.mem 18 i = v := Nat.succ.inj (htb'.symm.trans htv)
      rw [hp17, hp18, hv_eq]
      exact ⟨hu, hv, huv⟩
    · obtain ⟨hu, hv, huv, _⟩ := hP2_val2 i (by omega) hi
      exact ⟨hu, hv, huv⟩
  -- Duplicate-freeness of `pairs`
  have hnodup : ((List.range len).map fun i ↦ (stP2.mem 17 i, stP2.mem 18 i)).Nodup := by
    rw [List.nodup_map_iff_inj_on List.nodup_range]
    intro i hi j hj heq
    simp only [List.mem_range] at hi hj
    simp only [Prod.mk.injEq] at heq
    rcases heq with ⟨h17, h18⟩
    by_cases hi1 : i < len1
    · by_cases hj1 : j < len1
      · by_contra hne
        exact hP1_nd i hi1 j hj1 hne (by rw [← (hP2_pres1 i hi1).1, ← (hP2_pres1 j hj1).1, h17])
      · obtain ⟨hp17, hp18⟩ := hP2_pres1 i hi1
        have htb := (hP1_val i hi1).2
        have hne_tb := (hP2_val2 j (by omega) hj).2.2.2
        rw [← h17, ← h18, hp17, hp18] at hne_tb
        exact absurd htb hne_tb
    · by_cases hj1 : j < len1
      · obtain ⟨hp17, hp18⟩ := hP2_pres1 j hj1
        have htb := (hP1_val j hj1).2
        have hne_tb := (hP2_val2 i (by omega) hi).2.2.2
        rw [h17, h18, hp17, hp18] at hne_tb
        exact absurd htb hne_tb
      · by_contra hne
        exact hP2_nd2 i (by omega) hi j (by omega) hj hne h18
  -- Approximation property `IsRPQApproxNat`
  have happrox : IsRPQApproxNat D q
      (((List.range len).map fun i ↦ (stP2.mem 17 i, stP2.mem 18 i)).toFinset) := by
    refine ⟨fun p hp ↦ ?_, fun u v huv ↦ ?_⟩
    · simp only [List.mem_toFinset, List.mem_map, List.mem_range] at hp
      rcases hp with ⟨i, hi, rfl⟩
      exact (hpair_in i hi).2.2
    · obtain ⟨hu, hv, _⟩ := (AdjGraphDB.mem_rpqEvalNat_iff D q u v).mp huv
      constructor
      · have hnzB : stBB.mem 15 (u * Q) ≠ 0 := (hTagB_spec u hu).1.mpr ⟨v, huv⟩
        obtain ⟨i, hi, h17, _⟩ := hP1_cov u hu hnzB
        refine ⟨stP2.mem 18 i, ?_⟩
        simp only [List.mem_toFinset, List.mem_map, List.mem_range]
        exact ⟨i, by omega, by rw [(hP2_pres1 i hi).1, h17]⟩
      · have hnzF : stBF.mem 9 (v * Q + 1) ≠ 0 := (hTagF_spec v hv).1.mpr ⟨u, huv⟩
        obtain ⟨i, hi, h18, _⟩ := hP2_cov2 v hv hnzF
        refine ⟨stP2.mem 17 i, ?_⟩
        simp only [List.mem_toFinset, List.mem_map, List.mem_range]
        exact ⟨i, hi, by rw [h18]⟩
  -- Step bound
  have hMprod_le : Mprod ≤ 2 * Q * (N + E) := by have := hB_Mprod; dsimp only [Mprod]; omega
  have hNQ_le : N * Q ≤ Q * (N + E) := by
    have : N * Q = Q * N := by ring
    rw [this]; exact Nat.mul_le_mul_left Q (by omega)
  have hN_le : N ≤ Q * (N + E) := le_trans (Nat.le_mul_of_pos_right N hQ_pos) hNQ_le
  have hsteps : sB + (1 + sSF) + 2 + sBF + sRev + (1 + sSB) + 2 + sBB + 1 +
      (1 + sP1) + (1 + sP2) + 1 ≤ 600 * Q * (N + E) + 250 := by
    have h0 : sB ≤ 210 * (Q * (N + E)) + 55 := by
      have : 210 * (2 * q.nodeCount) * (D.numVerts + D.toGraphDB.edges.card) =
          210 * (Q * (N + E)) := by dsimp only [Q, L, N, E]; ring
      omega
    have h1 : sBF ≤ 20 * (N * Q) + 14 * Mprod + 15 := by
      have : G.numVerts = N * Q := rfl
      have : G.numEdges = Mprod := hB_offEnd
      omega
    have h2 : sRev ≤ 30 * (N * Q) + 30 * Mprod + 30 := by
      have : G.numVerts = N * Q := rfl
      have : G.numEdges = Mprod := hB_offEnd
      omega
    have h3 : sBB ≤ 20 * (N * Q) + 14 * Mprod + 15 := by
      have : GR.numVerts = N * Q := hGR_N
      have : GR.numEdges = Mprod := hGR_M.trans hB_offEnd
      omega
    have h4 : 58 * Mprod ≤ 116 * (Q * (N + E)) := by
      have := Nat.mul_le_mul_left 58 hMprod_le
      have hring : 58 * (2 * Q * (N + E)) = 116 * (Q * (N + E)) := by ring
      omega
    have h600 : 600 * Q * (N + E) = 600 * (Q * (N + E)) := by ring
    omega
  -- Word bound
  set S := sB + (1 + sSF) + 2 + sBF + sRev + (1 + sSB) + 2 + sBB + 1 + (1 + sP1) + (1 + sP2) + 1
  set B := inp.baseBound
  set Z := B + (1 + S) + 2
  have hAdj := encodeAdjGraph_spec D.toAdjSigmaGraph
  have hread0 : ∀ i, inp.read 0 i = (encodeAdjGraph D.toAdjSigmaGraph).read 0 i := fun i ↦ by
    simp [inp, encodeDBQuery_eq, RAMInput.read_eq, encodeAdjGraph_eq]
  have hN_b : N ≤ B := by
    have hr00 : inp.read 0 0 = N := (hread0 0).trans hAdj.2.2.2.1
    rw [← hr00]; exact inp.read_le_baseBound 0 0
  have hL_b : L ≤ B := by
    have hlen3 : inp.bankLen 3 = L := by
      simp [inp, encodeDBQuery_eq, RE.length_toPrefixTokens, L]
    rw [← hlen3]; exact inp.bankLen_le_baseBound 3
  have hE_b : E ≤ B := by
    have hr02 : inp.read 0 2 = E := (hread0 2).trans hAdj.2.2.2.2.2.1
    rw [← hr02]; exact inp.read_le_baseBound 0 2
  have hK1_b : Fintype.card Sym + 1 ≤ B := by
    have hr01 : inp.read 0 1 = Fintype.card Sym + 1 := (hread0 1).trans hAdj.2.2.2.2.1
    rw [← hr01]; exact inp.read_le_baseBound 0 1
  have hB13_le_Z : B + 13 ≤ Z := by omega
  obtain ⟨h20_Z3, hNQ_Z3, hMprod_Z3, hBseed_Z3, hBpass_Z3, h1B, h2B, h3B, hZ_le_cube⟩ :=
    approx_wordBound_aux N L E Mprod B Z (Fintype.card Sym + 1)
      hN_b hL_b hE_b hK1_b hB13_le_Z hMprod_le
  have hN_Z3 : N ≤ Z ^ 3 := hZ_le_cube N (by omega)
  have hmB_Z3 : mB ≤ Z ^ 3 := hmB.trans (by
    change max _ _ ≤ Z ^ 3
    repeat' first | apply max_le | exact h1B | exact h2B | exact h3B |
      exact (by omega : _ ≤ 20).trans h20_Z3)
  have hmSF_Z3 : mSF ≤ Z ^ 3 := hmSF.trans (max_le hN_Z3 hBseed_Z3)
  have hmSB_Z3 : mSB ≤ Z ^ 3 := hmSB.trans (max_le hN_Z3 hBseed_Z3)
  have hmP1_Z3 : mP1 ≤ Z ^ 3 := hmP1.trans (max_le hN_Z3 hBpass_Z3)
  have hmP2_Z3 : mP2 ≤ Z ^ 3 := hmP2.trans (max_le hN_Z3 hBpass_Z3)
  have hmBF_Z3 : mBF ≤ Z ^ 3 := hmBF.trans (by
    have h1 : G.numVerts + 1 = N * Q + 1 := rfl
    have h2 : G.numEdges = Mprod := hB_offEnd
    rw [h1, h2]
    repeat' first | apply max_le | exact hNQ_Z3 | exact hMprod_Z3 | exact hN_Z3 |
      exact (by omega : _ ≤ 20).trans h20_Z3)
  have hmRev_Z3 : mRev ≤ Z ^ 3 := hmRev.trans (by
    have h1 : G.numVerts = N * Q := rfl
    have h2 : G.numEdges = Mprod := hB_offEnd
    rw [h1, h2]
    repeat' first | apply max_le | exact (Nat.le_succ _).trans hNQ_Z3 |
      exact hMprod_Z3 | exact (by omega : _ ≤ 20).trans h20_Z3)
  have hmBB_Z3 : mBB ≤ Z ^ 3 := hmBB.trans (by
    have h1 : GR.numVerts + 1 = N * Q + 1 := by rw [hGR_N]
    have h2 : GR.numEdges = Mprod := hGR_M.trans hB_offEnd
    rw [h1, h2]
    repeat' first | apply max_le | exact hNQ_Z3 | exact hMprod_Z3 |
      exact hN_Z3 | exact (by omega : _ ≤ 20).trans h20_Z3)
  refine ⟨by simp, hlen_le, hnodup, happrox, fun i hi ↦ ⟨(hpair_in i hi).1, (hpair_in i hi).2.1⟩,
    hsteps, ?_⟩
  exact max_le hmB_Z3 (max_le (max_le hN_Z3 hmSF_Z3) (max_le (Nat.zero_le _) (max_le hN_Z3
    (max_le hmBF_Z3 (max_le hmRev_Z3 (max_le (max_le hN_Z3 hmSB_Z3) (max_le (Nat.zero_le _)
      (max_le hN_Z3 (max_le hmBB_Z3 (max_le (Nat.zero_le _)
        (max_le (max_le hN_Z3 hmP1_Z3) (max_le (max_le hN_Z3 hmP2_Z3) (Nat.zero_le _)))))))))))))

/-- **Lemma 7.4 (`computeAppLemma`)**: Given a graph database `D` and an RPQ `q`, a
`q(D)`-approximation can be computed on a Word-RAM in time `O(|D||q|)`. -/
theorem computeAppLemma {Sym : Type*} [Fintype Sym] [DecidableEq Sym] :
    computeAppRAM.Computes (encodeDBQuery (Sym := Sym)) IsRPQApproxOutput ∧
    computeAppRAM.RunsInTime (encodeDBQuery (Sym := Sym))
      (fun p ↦ (p.1.toGraphDB.graph.size : ℝ) * (p.2.nodeCount : ℝ)) := by
  refine ⟨fun ⟨D, q⟩ ↦ ?_, 2651, by positivity, fun ⟨D, q⟩ ↦ ?_⟩
  · rcases computeAppProg_spec D q with
      ⟨stF, steps, maxW, hExec, _, _, hnodup, happrox, _, _, hmax⟩
    set inp := encodeDBQuery (D, q)
    have hwb : computeAppRAM.WordBounded inp := by
      simp only [WordRAM.wordBounded_iff, WordRAM.maxWord_eq, WordRAM.time_eq,
        WordRAM.runInit_eq, computeAppRAM]
      rw [hExec]; exact hmax
    have hcard : (((List.range (stF.regs 11)).map fun i ↦ (stF.mem 17 i,
      stF.mem 18 i)).toFinset).card =
        stF.regs 11 := by
      rw [List.toFinset_card_of_nodup hnodup, List.length_map, List.length_range]
    refine ⟨hwb, ((List.range (stF.regs 11)).map fun i ↦ (stF.mem 17 i, stF.mem 18 i)).toFinset,
      happrox, ?_, ?_, ?_, ?_⟩
    · dsimp only [WordRAM.evalRaw_eq, WordRAM.runInit_eq, RAMInput.bankLen_eq, computeAppRAM]
      rw [hExec, hcard]; simp
    · dsimp only [WordRAM.evalRaw_eq, WordRAM.runInit_eq, RAMInput.bankLen_eq, computeAppRAM]
      rw [hExec, hcard]; simp
    · intro i hi j hj hij heq
      rcases Prod.mk.inj heq with ⟨heq0, heq1⟩
      rw [hcard] at hi hj
      dsimp only [WordRAM.evalRaw_eq, WordRAM.runInit_eq, RAMInput.read_eq,
        computeAppRAM] at heq0 heq1
      rw [hExec] at heq0 heq1
      simp only [hi, hj, ↓reduceIte, one_ne_zero, show (0 : ℕ) < 2 by decide,
        show (1 : ℕ) < 2 by decide, and_self] at heq0 heq1
      have hidx := (List.nodup_map_iff_inj_on List.nodup_range).mp hnodup
        i (List.mem_range.mpr hi) j (List.mem_range.mpr hj) (Prod.ext heq0 heq1)
      exact hij hidx
    · intro p
      rw [hcard]
      simp only [List.mem_toFinset, List.mem_map, List.mem_range]
      dsimp only [WordRAM.evalRaw_eq, WordRAM.runInit_eq, RAMInput.read_eq, computeAppRAM]
      rw [hExec]
      constructor
      · rintro ⟨i, hi, rfl⟩
        exact ⟨i, hi, by simp [hi]⟩
      · rintro ⟨i, hi, hread⟩
        exact ⟨i, hi, by simpa [hi] using hread⟩
  · rcases computeAppProg_spec D q with
      ⟨stF, steps, maxW, hExec, _, _, _, _, _, hsteps, _⟩
    have htime : computeAppRAM.time (encodeDBQuery (D, q)) ≤
        600 * (2 * q.nodeCount) * (D.numVerts + D.toGraphDB.edges.card) + 251 := by
      dsimp only [WordRAM.time_eq, WordRAM.runInit_eq, computeAppRAM]
      rw [hExec]; dsimp only; omega
    have hv : D.numVerts ≤ D.toGraphDB.graph.size := by
      simpa [AdjGraphDB.toGraphDB_eq, AdjSigmaGraph.toSigmaGraph_eq] using
        D.toGraphDB.graph.card_verts_le_size
    have he : D.toGraphDB.edges.card ≤ D.toGraphDB.graph.size :=
      D.toGraphDB.graph.card_edges_le_size
    have hsum : D.numVerts + D.toGraphDB.edges.card ≤ 2 * D.toGraphDB.graph.size := by omega
    have h1 : 600 * (2 * q.nodeCount) * (D.numVerts + D.toGraphDB.edges.card) ≤
        2400 * (D.toGraphDB.graph.size * q.nodeCount) := by
      have : 600 * (2 * q.nodeCount) * (D.numVerts + D.toGraphDB.edges.card) ≤
          600 * (2 * q.nodeCount) * (2 * D.toGraphDB.graph.size) :=
        Nat.mul_le_mul_left _ hsum
      linarith
    have hR : (computeAppRAM.time (encodeDBQuery (D, q)) : ℝ) ≤
        2400 * ((D.toGraphDB.graph.size : ℝ) * (q.nodeCount : ℝ)) + 251 := by
      have : computeAppRAM.time (encodeDBQuery (D, q)) ≤
          2400 * (D.toGraphDB.graph.size * q.nodeCount) + 251 := by omega
      exact_mod_cast this
    have h1m : (1 : ℝ) ≤ max 1 ((D.toGraphDB.graph.size : ℝ) * (q.nodeCount : ℝ)) :=
      le_max_left _ _
    have h2m : (D.toGraphDB.graph.size : ℝ) * (q.nodeCount : ℝ) ≤
        max 1 ((D.toGraphDB.graph.size : ℝ) * (q.nodeCount : ℝ)) := le_max_right _ _
    linarith

/-- Helper: trace of `apprEnumRAM.next` from cursor `idx ≤ len` emits `(mem 17 i, mem 18 i)` for
`idx ≤ i < len` with worst-case delay `≤ 12` and word bound `max 18 (max len N)`. -/
private theorem apprEnumRAM_trace_go (inp : RAMInput) (len N : ℕ) :
    ∀ rem idx (st : RAMState) (t0 : ℕ),
      st.regs 11 = len → st.regs 12 = idx → idx ≤ len → len - idx < rem →
      (∀ i < len, st.mem 17 i < N ∧ st.mem 18 i < N) →
      max 18 (max len N) ≤ (inp.baseBound + (t0 + 1) + 2) ^ 3 →
      let (items, dMax, _, done) := apprEnumRAM.runTrace inp rem st
      done = true ∧
      items = ((List.range (len - idx)).map fun k ↦
        (st.mem 17 (idx + k), st.mem 18 (idx + k))) ∧
      dMax ≤ 12 ∧
      apprEnumRAM.TraceWordBounded inp rem t0 st := by
  intro rem
  induction rem with
  | zero => intro _ _ _ _ _ _ hlt; omega
  | succ rem ih =>
    intro idx st t0 h11 h12 hle hlt hbd hmaxW
    by_cases hlt_idx : idx < len
    · have hstep : apprEnumRAM.next.exec inp st =
          ((((st.setReg 14 (st.mem 17 idx)).setReg 15 (st.mem 18 idx)).setReg 12
              (idx + 1)).setReg 13 1,
           7,
           max (max 1 (max idx len))
             (max (max (max 17 idx) (st.mem 17 idx))
               (max (max (max 18 idx) (st.mem 18 idx))
                 (max (max (idx + 1) (max idx 1)) 1)))) := by
        dsimp [-ne_eq, apprEnumRAM, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
        simp only [h11, h12, hlt_idx, ↓reduceIte, ne_eq, one_ne_zero, not_false_eq_true,
          RAMState.setReg_regs_ne _ (by decide : (12 : ℕ) ≠ 14),
          RAMState.setReg_regs_ne _ (by decide : (12 : ℕ) ≠ 15)]
      set st1 := (((st.setReg 14 (st.mem 17 idx)).setReg 15 (st.mem 18 idx)).setReg 12
        (idx + 1)).setReg 13 1
      have h1_m : (apprEnumRAM.next.exec inp st).2.2 ≤
          (inp.baseBound + (t0 + 1 + (apprEnumRAM.next.exec inp st).2.1) + 2) ^
            apprEnumRAM.wExp := by
        rw [hstep]; dsimp only [apprEnumRAM]
        have hmono : max 18 (max len N) ≤ (inp.baseBound + (t0 + 1 + 7) + 2) ^ 3 :=
          hmaxW.trans (Nat.pow_le_pow_left (by omega) 3)
        have h17i : st.mem 17 idx < N := (hbd idx hlt_idx).1
        have h18i : st.mem 18 idx < N := (hbd idx hlt_idx).2
        have hlenM : len ≤ max 18 (max len N) := (le_max_left _ _).trans (le_max_right _ _)
        have hNM : N ≤ max 18 (max len N) := (le_max_right _ _).trans (le_max_right _ _)
        have h18M : 18 ≤ max 18 (max len N) := le_max_left _ _
        refine (?_ : _ ≤ max 18 (max len N)).trans hmono
        repeat' first | apply max_le | omega
      have hrec := ih (idx + 1) st1 (t0 + 1 + 7)
        (by simp [st1, h11]) (by simp [st1]) (by omega) (by omega)
        (fun i hi ↦ by simp [st1, hbd i hi])
        (hmaxW.trans (Nat.pow_le_pow_left (by omega) 3))
      rcases hr : apprEnumRAM.runTrace inp rem st1 with ⟨rest, dR, mR, doneR⟩
      rw [hr] at hrec; dsimp only at hrec
      rcases hrec with ⟨hdoneR, hrest, hdR, htwbR⟩
      simp only [RAMEnumerator.runTrace_succ,
        RAMEnumerator.TraceWordBounded_succ]
      rw [hstep]; dsimp only
      have hr13 : st1.regs 13 = 1 := by simp [st1]
      have hr14 : st1.regs 14 = st.mem 17 idx := by simp [st1]
      have hr15 : st1.regs 15 = st.mem 18 idx := by simp [st1]
      simp only [show apprEnumRAM.hasItemReg = 13 from rfl,
        show apprEnumRAM.outFstReg = 14 from rfl, show apprEnumRAM.outSndReg = 15 from rfl,
        hr13, hr14, hr15, one_ne_zero, ↓reduceIte]
      rw [hr]; dsimp only
      refine ⟨hdoneR, ?_, by omega, by simpa [hstep] using h1_m, Or.inr htwbR⟩
      have hsub : len - idx = (len - (idx + 1)) + 1 := by omega
      rw [hsub, List.range_succ_eq_map, List.map_cons, List.map_map, hrest]
      congr 1
      apply List.map_congr_left
      intro k _; dsimp only [Function.comp_apply, st1, RAMState.setReg_mem]
      congr 2 <;> omega
    · have hstep : apprEnumRAM.next.exec inp st =
          (st.setReg 13 0, 3, max (max 0 (max idx len)) 0) := by
        dsimp [-ne_eq, apprEnumRAM, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
        simp only [h11, h12, hlt_idx, ↓reduceIte, ne_eq, not_true_eq_false]
      have h1_m : (apprEnumRAM.next.exec inp st).2.2 ≤
          (inp.baseBound + (t0 + 1 + (apprEnumRAM.next.exec inp st).2.1) + 2) ^
            apprEnumRAM.wExp := by
        rw [hstep]; dsimp only [apprEnumRAM]
        have hmono : max 18 (max len N) ≤ (inp.baseBound + (t0 + 1 + 3) + 2) ^ 3 :=
          hmaxW.trans (Nat.pow_le_pow_left (by omega) 3)
        have hlenM : len ≤ max 18 (max len N) := (le_max_left _ _).trans (le_max_right _ _)
        refine (?_ : _ ≤ max 18 (max len N)).trans hmono
        repeat' first | apply max_le | omega
      simp only [RAMEnumerator.runTrace_succ,
        RAMEnumerator.TraceWordBounded_succ]
      rw [hstep]; dsimp only
      have hr13_0 : (st.setReg 13 0).regs apprEnumRAM.hasItemReg = 0 := by simp [apprEnumRAM]
      rw [hr13_0]
      simp only [↓reduceIte]
      have h0 : len - idx = 0 := by omega
      exact ⟨trivial, by simp [h0], by omega, by simpa [hstep] using h1_m, Or.inl trivial⟩

private theorem enumeratesApprox_of_exec {Sym : Type*} [Fintype Sym] [DecidableEq Sym]
    (E : RAMEnumerator)
    (h : ∀ p : AdjGraphDB Sym × RE Sym,
      let inp := encodeDBQuery p
      let fuel := (p.1.rpqEvalNat p.2).card + 1
      ∃ st0 sp mp items dMax mT done,
        E.prep.exec inp .init = (st0, sp, mp) ∧
        E.runTrace inp fuel st0 = (items, dMax, mT, done) ∧
        done = true ∧ items.Nodup ∧ IsRPQApproxNat p.1 p.2 items.toFinset ∧
        mp ≤ (inp.baseBound + (1 + sp) + 2) ^ E.wExp ∧
        E.TraceWordBounded inp fuel (1 + sp) st0) :
    E.EnumeratesApprox (Sym := Sym) := by
  intro p
  rcases h p with ⟨st0, sp, mp, items, dMax, mT, done, hp, ht, h1, h2, h3, h4, h5⟩
  dsimp only [RAMEnumerator.EnumeratesApprox]
  rw [hp]; dsimp only; rw [ht]; dsimp only
  exact ⟨h1, h2, h3, h4, h5⟩

private theorem runAll_of_exec (E : RAMEnumerator) (inp : RAMInput) (fuel : ℕ)
    {st0 : RAMState} {sp mp dMax mT : ℕ} {items : List (ℕ × ℕ)} {done : Bool}
    (hp : E.prep.exec inp .init = (st0, sp, mp))
    (ht : E.runTrace inp fuel st0 = (items, dMax, mT, done)) :
    E.runAll inp fuel = (items, 1 + sp, dMax, max mp mT, done) := by
  dsimp only [RAMEnumerator.runAll_eq]
  rw [hp]; dsimp only; rw [ht]

private theorem apprEnumRAM_main {Sym : Type*} [Fintype Sym] [DecidableEq Sym]
    (p : AdjGraphDB Sym × RE Sym) :
    let inp := encodeDBQuery p
    let fuel := (p.1.rpqEvalNat p.2).card + 1
    ∃ st0 sp mp items dMax mT done,
      apprEnumRAM.prep.exec inp .init = (st0, sp, mp) ∧
      apprEnumRAM.runTrace inp fuel st0 = (items, dMax, mT, done) ∧
      done = true ∧
      items.Nodup ∧
      IsRPQApproxNat p.1 p.2 items.toFinset ∧
      mp ≤ (inp.baseBound + (1 + sp) + 2) ^ apprEnumRAM.wExp ∧
      apprEnumRAM.TraceWordBounded inp fuel (1 + sp) st0 ∧
      1 + sp ≤ 2400 * (p.1.toGraphDB.graph.size * p.2.nodeCount) + 251 ∧
      dMax ≤ 12 := by
  rcases p with ⟨D, q⟩
  rcases computeAppProg_spec D q with
    ⟨st0, sp, mp, hExec, hr12, hlen_le, hnodup, happrox, hbd, hsteps, hmax⟩
  set inp := encodeDBQuery (D, q)
  set len := st0.regs 11
  have hlen_card : len ≤ (D.rpqEvalNat q).card := by
    have hsub : ((List.range len).map fun i ↦ (st0.mem 17 i, st0.mem 18 i)).toFinset ⊆
        D.rpqEvalNat q := fun x hx ↦ happrox.1 x hx
    have hcard := Finset.card_le_card hsub
    rw [List.toFinset_card_of_nodup hnodup, List.length_map, List.length_range] at hcard
    exact hcard
  have hN_b : D.numVerts ≤ inp.baseBound := by
    have hAdj := encodeAdjGraph_spec D.toAdjSigmaGraph
    have hr00 : inp.read 0 0 = D.numVerts := by
      have hlt : inp.read 0 0 = (encodeAdjGraph D.toAdjSigmaGraph).read 0 0 := by
        simp [inp, encodeDBQuery_eq, encodeAdjGraph_eq]
      rw [hlt]; exact hAdj.2.2.2.1
    rw [← hr00]; exact inp.read_le_baseBound 0 0
  have hmaxW : max 18 (max len D.numVerts) ≤ (inp.baseBound + (1 + sp + 1) + 2) ^ 3 := by
    set W := inp.baseBound + (1 + sp + 1) + 2
    have hW : 4 ≤ W := by omega
    have hW3 : W ^ 3 = W * (W * W) := by ring
    have h18 : 18 ≤ W ^ 3 := by
      have : 4 ^ 3 ≤ W ^ 3 := Nat.pow_le_pow_left hW 3
      omega
    have hW2 : 2 * W ≤ W * W := Nat.mul_le_mul_right W (by omega)
    have hW23 : W * W ≤ W * (W * W) := Nat.le_mul_of_pos_left _ (by omega)
    have hlenW : len ≤ W ^ 3 := by
      have : len ≤ 2 * W := by omega
      omega
    have hNW : D.numVerts ≤ W ^ 3 := by omega
    exact max_le h18 (max_le hlenW hNW)
  have htr := apprEnumRAM_trace_go inp len D.numVerts ((D.rpqEvalNat q).card + 1) 0 st0 (1 + sp)
    rfl hr12 (Nat.zero_le _) (by omega) hbd hmaxW
  rcases htrEq : apprEnumRAM.runTrace inp ((D.rpqEvalNat q).card + 1) st0 with
    ⟨items, dMax, mT, done⟩
  rw [htrEq] at htr; dsimp only at htr
  rcases htr with ⟨hdone, hitems, hdMax, htwb⟩
  simp only [Nat.sub_zero, Nat.zero_add] at hitems
  have hv : D.numVerts ≤ D.toGraphDB.graph.size := by
    simpa [AdjGraphDB.toGraphDB_eq, AdjSigmaGraph.toSigmaGraph_eq] using
      D.toGraphDB.graph.card_verts_le_size
  have he : D.toGraphDB.edges.card ≤ D.toGraphDB.graph.size :=
    D.toGraphDB.graph.card_edges_le_size
  have hsteps_sz : 1 + sp ≤ 2400 * (D.toGraphDB.graph.size * q.nodeCount) + 251 := by
    have h1 : 600 * (2 * q.nodeCount) * (D.numVerts + D.toGraphDB.edges.card) ≤
        600 * (2 * q.nodeCount) * (2 * D.toGraphDB.graph.size) :=
      Nat.mul_le_mul_left _ (by omega)
    linarith
  exact ⟨st0, sp, mp, items, dMax, mT, done, hExec, htrEq, hdone, hitems ▸ hnodup,
    hitems ▸ happrox, hmax, htwb, hsteps_sz, hdMax⟩

private theorem apprEnumTheorem_aux {Sym : Type*} [Fintype Sym] [DecidableEq Sym]
    (E : RAMEnumerator)
    (hmain : ∀ p : AdjGraphDB Sym × RE Sym,
      let inp := encodeDBQuery p
      let fuel := (p.1.rpqEvalNat p.2).card + 1
      ∃ st0 sp mp items dMax mT done,
        E.prep.exec inp .init = (st0, sp, mp) ∧
        E.runTrace inp fuel st0 = (items, dMax, mT, done) ∧
        done = true ∧
        items.Nodup ∧
        IsRPQApproxNat p.1 p.2 items.toFinset ∧
        mp ≤ (inp.baseBound + (1 + sp) + 2) ^ E.wExp ∧
        E.TraceWordBounded inp fuel (1 + sp) st0 ∧
        1 + sp ≤ 2400 * (p.1.toGraphDB.graph.size * p.2.nodeCount) + 251 ∧
        dMax ≤ 12) :
    E.EnumeratesApprox (Sym := Sym) ∧
    (∃ C₁ : ℝ, 0 < C₁ ∧ ∀ p : AdjGraphDB Sym × RE Sym,
      ((E.runAll (encodeDBQuery p) ((p.1.rpqEvalNat p.2).card + 1)).2.1 : ℝ) ≤
        C₁ * max 1 ((p.1.toGraphDB.graph.size : ℝ) * (p.2.nodeCount : ℝ))) ∧
    (∃ C₂ : ℝ, 0 < C₂ ∧ ∀ p : AdjGraphDB Sym × RE Sym,
      ((E.runAll (encodeDBQuery p) ((p.1.rpqEvalNat p.2).card + 1)).2.2.1 : ℝ) ≤
        C₂) := by
  refine ⟨?_, ⟨2651, by positivity, fun p ↦ ?_⟩, ⟨12, by positivity, fun p ↦ ?_⟩⟩
  · exact enumeratesApprox_of_exec (Sym := Sym) E fun p ↦ by
      rcases hmain p with
        ⟨st0, sp, mp, items, dMax, mT, done, hExec, htrEq, h1, h2, h3, h4, h5, _, _⟩
      exact ⟨st0, sp, mp, items, dMax, mT, done, hExec, htrEq, h1, h2, h3, h4, h5⟩
  · rcases hmain p with
      ⟨st0, sp, mp, items, dMax, mT, done, hExec, htrEq, _, _, _, _, _, h, _⟩
    rw [runAll_of_exec E _ _ hExec htrEq]; dsimp only
    have hR : ((1 + sp : ℕ) : ℝ) ≤
        2400 * ((p.1.toGraphDB.graph.size : ℝ) * (p.2.nodeCount : ℝ)) + 251 := by
      exact_mod_cast h
    have h1m : (1 : ℝ) ≤ max 1 ((p.1.toGraphDB.graph.size : ℝ) * (p.2.nodeCount : ℝ)) :=
      le_max_left _ _
    have h2m : (p.1.toGraphDB.graph.size : ℝ) * (p.2.nodeCount : ℝ) ≤
        max 1 ((p.1.toGraphDB.graph.size : ℝ) * (p.2.nodeCount : ℝ)) := le_max_right _ _
    linarith
  · rcases hmain p with
      ⟨st0, sp, mp, items, dMax, mT, done, hExec, htrEq, _, _, _, _, _, _, h⟩
    rw [runAll_of_exec E _ _ hExec htrEq]; dsimp only
    exact_mod_cast h

/-- **Theorem 7.5 (`apprEnumTheorem`)**: `RPQ-ApprEnum` can be solved on a Word-RAM with
`O(|D||q|)` preprocessing and `O(1)` delay. -/
theorem apprEnumTheorem {Sym : Type*} [Fintype Sym] [DecidableEq Sym] :
    apprEnumRAM.EnumeratesApprox (Sym := Sym) ∧
    (∃ C₁ : ℝ, 0 < C₁ ∧ ∀ p : AdjGraphDB Sym × RE Sym,
      ((apprEnumRAM.runAll (encodeDBQuery p) ((p.1.rpqEvalNat p.2).card + 1)).2.1 : ℝ) ≤
        C₁ * max 1 ((p.1.toGraphDB.graph.size : ℝ) * (p.2.nodeCount : ℝ))) ∧
    (∃ C₂ : ℝ, 0 < C₂ ∧ ∀ p : AdjGraphDB Sym × RE Sym,
      ((apprEnumRAM.runAll (encodeDBQuery p) ((p.1.rpqEvalNat p.2).card + 1)).2.2.1 : ℝ) ≤
        C₂) :=
  apprEnumTheorem_aux apprEnumRAM apprEnumRAM_main

end

end Papers.arxiv_2101_01945
