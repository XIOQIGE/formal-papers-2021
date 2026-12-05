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
public import Papers.arxiv_2101_01945.RestrictedRPQDefs

import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 7.3: Basic Transitive RPQs (`BTRPQ`) — Theorem 7.8

Formalizes **Theorem 7.8 (`BTRPQTheorem`)** with a unified semi-sorted Word-RAM enumerator
`btrpqEnumRAM`:
- **Theorem 7.8a (`btrpqStarTheorem`)**: On `BTRPQStar` (`q = (x₁ | ... | x_k)*`), `btrpqEnumRAM`
  enumerates `q(D)` semi-sorted with `O(|q|)` preprocessing (`O(1)` in data complexity, without
  scanning `D`) and `O(max 1 Δ(D))` delay.
- **Theorem 7.8b (`btrpqTheorem`)**: On all of `BTRPQ = BTRPQStar ∪ BTRPQPlus`, `btrpqEnumRAM`
  enumerates `q(D)` semi-sorted with `O(|V_D| + |q|)` preprocessing and `O(max 1 Δ(D))` delay.
- **Zero-preprocessing impossibility for `BTRPQPlus` (`not_btrpqPlus_without_preproc`)**:
  Unconditional pigeonhole adversary proof over `Fin 2` (`q = a⁺`) showing that any `RAMEnumerator`
  with `O(max 1 Δ(D))` delay requires `Ω(|V_D|)` preprocessing on `BTRPQPlus` (a single-cell CSR
  flip between `(u, b, u)` and `(u, a, u)` witnesses the lower bound).
-/

namespace Papers.arxiv_2101_01945

public section

/-! ### 1. Unified Semi-Sorted Word-RAM Enumerator `btrpqEnumRAM` -/

/-- Expand all active outgoing neighbors of vertex `reg rNode` in `D` (labels `c` with
`bank 0[c] ≠ 0`), marking unvisited targets with timestamp `r4 + 1` in `bank 2` and appending
them to BFS queue `bank 3` at `r8`. Uses scratch registers `12..19`. -/
@[expose] def btrpqExpandProg (rNode : ℕ) : RAMProg :=
  .forRange 12 (.reg 1)
    (RAMProg.seqList
      [ .load 13 (.lit 0) (.reg 12)
      , .ite (.reg 13)
          (RAMProg.seqList
            [ .assign 14 (.binOp .add (.binOp .mul (.reg rNode) (.reg 1)) (.reg 12))
            , .readIn 15 1 (.reg 14)
            , .readIn 16 1 (.binOp .add (.reg 14) (.lit 1))
            , .forRange 17 (.binOp .sub (.reg 16) (.reg 15))
                (RAMProg.seqList
                  [ .readIn 18 2 (.binOp .add (.reg 15) (.reg 17))
                  , .load 19 (.lit 2) (.reg 18)
                  , .ite (.binOp .eq (.reg 19) (.binOp .add (.reg 4) (.lit 1)))
                      .skip
                      (RAMProg.seqList
                        [ .store (.lit 2) (.reg 18) (.binOp .add (.reg 4) (.lit 1))
                        , .store (.lit 3) (.reg 8) (.reg 18)
                        , .assign 8 (.binOp .add (.reg 8) (.lit 1)) ]) ]) ])
          .skip ])

/-- Preprocessing program for `btrpqEnumRAM`. -/
@[expose] def btrpqPrepProg : RAMProg :=
  RAMProg.seqList
    [ .readIn 0 0 (.lit 0)
    , .readIn 1 0 (.lit 1)
    , .forRange 12 (.inLen 3)
        (RAMProg.seqList
          [ .readIn 13 3 (.reg 12)
          , .ite (.binOp .lt (.lit 0) (.reg 13))
              (.ite (.binOp .lt (.reg 13) (.reg 1))
                (.store (.lit 0) (.reg 13) (.lit 1))
                .skip)
              .skip ])
    , .readIn 12 3 (.lit 0)
    , .assign 2 (.binOp .eq (.reg 12) (.binOp .add (.reg 1) (.lit 2)))
    , .ite (.reg 2)
        (.assign 3 (.reg 0))
        (RAMProg.seqList
          [ .assign 3 (.lit 0)
          , .forRange 12 (.reg 0)
              (RAMProg.seqList
                [ .assign 13 (.lit 0)
                , .forRange 14 (.reg 1)
                    (RAMProg.seqList
                      [ .load 15 (.lit 0) (.reg 14)
                      , .ite (.reg 15)
                          (RAMProg.seqList
                            [ .assign 16 (.binOp .add (.binOp .mul (.reg 12) (.reg 1)) (.reg 14))
                            , .readIn 17 1 (.reg 16)
                            , .readIn 18 1 (.binOp .add (.reg 16) (.lit 1))
                            , .ite (.binOp .lt (.reg 17) (.reg 18))
                                (.assign 13 (.lit 1))
                                .skip ])
                          .skip ])
                , .ite (.reg 13)
                    (RAMProg.seqList
                      [ .store (.lit 1) (.reg 3) (.reg 12)
                      , .assign 3 (.binOp .add (.reg 3) (.lit 1)) ])
                    .skip ]) ])
    , .assign 4 (.lit 0)
    , .assign 5 (.lit 0) ]

/-- Next-item program for `btrpqEnumRAM`. -/
@[expose] def btrpqNextProg : RAMProg :=
  RAMProg.seqList
    [ .ite (.reg 5)
        .skip
        (.ite (.binOp .lt (.reg 4) (.reg 3))
          (RAMProg.seqList
            [ .ite (.reg 2)
                (RAMProg.seqList
                  [ .assign 6 (.reg 4)
                  , .store (.lit 2) (.reg 6) (.binOp .add (.reg 4) (.lit 1))
                  , .store (.lit 3) (.lit 0) (.reg 6)
                  , .assign 7 (.lit 0)
                  , .assign 8 (.lit 1) ])
                (RAMProg.seqList
                  [ .load 6 (.lit 1) (.reg 4)
                  , .assign 7 (.lit 0)
                  , .assign 8 (.lit 0)
                  , btrpqExpandProg 6 ])
            , .assign 5 (.lit 1) ])
          (.assign 9 (.lit 0)))
    , .ite (.reg 5)
        (RAMProg.seqList
          [ .assign 10 (.reg 6)
          , .load 11 (.lit 3) (.reg 7)
          , .assign 7 (.binOp .add (.reg 7) (.lit 1))
          , .assign 9 (.lit 1)
          , btrpqExpandProg 11
          , .ite (.binOp .eq (.reg 7) (.reg 8))
              (RAMProg.seqList
                [ .assign 5 (.lit 0)
                , .assign 4 (.binOp .add (.reg 4) (.lit 1)) ])
              .skip ])
        .skip ]

theorem btrpqNextProg_eq :
    btrpqNextProg =
      RAMProg.seqList
        [ .ite (.reg 5)
            .skip
            (.ite (.binOp .lt (.reg 4) (.reg 3))
              (RAMProg.seqList
                [ .ite (.reg 2)
                    (RAMProg.seqList
                      [ .assign 6 (.reg 4)
                      , .store (.lit 2) (.reg 6) (.binOp .add (.reg 4) (.lit 1))
                      , .store (.lit 3) (.lit 0) (.reg 6)
                      , .assign 7 (.lit 0)
                      , .assign 8 (.lit 1) ])
                    (RAMProg.seqList
                      [ .load 6 (.lit 1) (.reg 4)
                      , .assign 7 (.lit 0)
                      , .assign 8 (.lit 0)
                      , btrpqExpandProg 6 ])
                , .assign 5 (.lit 1) ])
              (.assign 9 (.lit 0)))
        , .ite (.reg 5)
            (RAMProg.seqList
              [ .assign 10 (.reg 6)
              , .load 11 (.lit 3) (.reg 7)
              , .assign 7 (.binOp .add (.reg 7) (.lit 1))
              , .assign 9 (.lit 1)
              , btrpqExpandProg 11
              , .ite (.binOp .eq (.reg 7) (.reg 8))
                  (RAMProg.seqList
                    [ .assign 5 (.lit 0)
                    , .assign 4 (.binOp .add (.reg 4) (.lit 1)) ])
                  .skip ])
            .skip ] := rfl

/-- Unified semi-sorted Word-RAM enumerator for `BTRPQ` (**Theorem 7.8**). -/
@[expose] def btrpqEnumRAM : RAMEnumerator where
  wExp := 2
  hwExp := by omega
  hasItemReg := 9
  outFstReg := 10
  outSndReg := 11
  prep := btrpqPrepProg
  next := btrpqNextProg

/-! ### 2. Structural Lemmas & Active-Source Lists -/

/-- Active source vertices for `q ∈ BTRPQ`: all `0 .. N-1` for `BTRPQStar`, or vertices `u < N`
with at least one `S`-labeled outgoing edge for `BTRPQPlus`. -/
@[expose] noncomputable def btrpqActiveSrcs {Sym : Type*}
    (D : AdjGraphDB Sym) (S : Finset Sym) (isStar : Bool) : List ℕ :=
  if isStar then List.range D.numVerts
  else (List.range D.numVerts).filter fun u ↦
    @decide (∃ v, D.hasSymEdge S u v) (Classical.propDecidable _)

theorem btrpqActiveSrcs_eq {Sym : Type*} (D : AdjGraphDB Sym)
    (S : Finset Sym) (isStar : Bool) :
    btrpqActiveSrcs D S isStar =
      if isStar then List.range D.numVerts
        else (List.range D.numVerts).filter fun u ↦
          @decide (∃ v, D.hasSymEdge S u v) (Classical.propDecidable _) := rfl

theorem btrpqActiveSrcs_lt {Sym : Type*}
    (D : AdjGraphDB Sym) (S : Finset Sym) (isStar : Bool) {u : ℕ}
    (hu : u ∈ btrpqActiveSrcs D S isStar) : u < D.numVerts := by
  unfold btrpqActiveSrcs at hu
  cases isStar <;> simp only [Bool.false_eq_true, ↓reduceIte, List.mem_filter, List.mem_range] at hu
  · exact hu.1
  · exact hu

theorem btrpqActiveSrcs_sorted {Sym : Type*}
    (D : AdjGraphDB Sym) (S : Finset Sym) (isStar : Bool) :
    (btrpqActiveSrcs D S isStar).Pairwise (· < ·) := by
  unfold btrpqActiveSrcs
  cases isStar
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact List.pairwise_lt_range.filter _
  · simp only [↓reduceIte]
    exact List.pairwise_lt_range

theorem btrpqActiveSrcs_length_le {Sym : Type*}
    (D : AdjGraphDB Sym) (S : Finset Sym) (isStar : Bool) :
    (btrpqActiveSrcs D S isStar).length ≤ D.numVerts := by
  unfold btrpqActiveSrcs
  cases isStar
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact (List.length_filter_le _ _).trans (by simp)
  · simp

theorem btrpqActiveSrcs_has_edge {Sym : Type*}
    (D : AdjGraphDB Sym) (S : Finset Sym) {u : ℕ}
    (hu : u ∈ btrpqActiveSrcs D S false) : ∃ v, D.hasSymEdge S u v := by
  classical
  unfold btrpqActiveSrcs at hu
  simp only [Bool.false_eq_true, ↓reduceIte, List.mem_filter, List.mem_range,
    decide_eq_true_eq] at hu
  exact hu.2

/-- Reachability along `S`-labeled edges in `D` (`S*` when `isStar = true`, `S+` otherwise). -/
@[expose] def btrpqReach {Sym : Type*}
    (D : AdjGraphDB Sym) (S : Finset Sym) (isStar : Bool) (u v : ℕ) : Prop :=
  if isStar then u < D.numVerts ∧ Relation.ReflTransGen (D.hasSymEdge S) u v
  else Relation.TransGen (D.hasSymEdge S) u v

theorem btrpqReach_iff {Sym : Type*} (D : AdjGraphDB Sym)
    (S : Finset Sym) (isStar : Bool) (u v : ℕ) :
    btrpqReach D S isStar u v ↔
      if isStar then u < D.numVerts ∧ Relation.ReflTransGen (D.hasSymEdge S) u v
        else Relation.TransGen (D.hasSymEdge S) u v := Iff.rfl

theorem btrpqReach_lt_right {Sym : Type*}
    {D : AdjGraphDB Sym} {S : Finset Sym} {isStar : Bool} {u v : ℕ}
    (h : btrpqReach D S isStar u v) : v < D.numVerts := by
  unfold btrpqReach at h
  cases isStar
  · simp only [Bool.false_eq_true, ↓reduceIte] at h
    cases h with
    | single he => exact he.2.1
    | tail _ he => exact he.2.1
  · simp only [↓reduceIte] at h
    rcases h with ⟨hu, hr⟩
    cases hr with
    | refl => exact hu
    | tail _ he => exact he.2.1

theorem btrpqReach_mem_activeSrcs {Sym : Type*}
    {D : AdjGraphDB Sym} {S : Finset Sym} {isStar : Bool} {u v : ℕ}
    (h : btrpqReach D S isStar u v) : u ∈ btrpqActiveSrcs D S isStar := by
  classical
  unfold btrpqReach at h
  unfold btrpqActiveSrcs
  cases isStar
  · simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
    rw [List.mem_filter, List.mem_range, decide_eq_true_eq]
    induction h with
    | single hw => exact ⟨hw.1, ⟨_, hw⟩⟩
    | tail _ _ ih => exact ih
  · simp only [↓reduceIte, List.mem_range] at h ⊢
    exact h.1

/-! ### 3. Verification of `btrpqExpandProg` -/

theorem btrpqExpandProg_spec {Sym : Type*} [Fintype Sym] [DecidableEq Sym]
    (D : AdjGraphDB Sym) (q : RE Sym) (S : Finset Sym) (rNode : ℕ)
    (hrNode : rNode < 12) (_hrNode1 : rNode ≠ 1) (_hrNode4 : rNode ≠ 4) (hrNode8 : rNode ≠ 8)
    (st : RAMState) (srcIdx qTail0 : ℕ)
    (h1 : st.regs 1 = Fintype.card Sym + 1)
    (h4 : st.regs 4 = srcIdx)
    (h8 : st.regs 8 = qTail0)
    (hx : st.regs rNode < D.numVerts)
    (hActive : ∀ c, st.mem 0 c =
      if h : 1 ≤ c ∧ c < Fintype.card Sym + 1 then
        if (Fintype.equivFin Sym).symm ⟨c - 1, by omega⟩ ∈ S then 1 else 0
      else 0)
    (hVis_le : ∀ v, st.mem 2 v ≤ srcIdx + 1)
    (hVis_bd : ∀ v, v < D.numVerts → st.mem 2 v = srcIdx + 1 →
      ∃ idx < qTail0, st.mem 3 idx = v)
    (hQ_lt : ∀ idx < qTail0, st.mem 3 idx < D.numVerts)
    (hQ_vis : ∀ idx < qTail0, st.mem 2 (st.mem 3 idx) = srcIdx + 1)
    (hQ_inj : ∀ i j, i < qTail0 → j < qTail0 → st.mem 3 i = st.mem 3 j → i = j)
    (hqTail_le : qTail0 ≤ D.numVerts) :
    let inp := encodeDBQuery (D, q)
    let x := st.regs rNode
    let r := (btrpqExpandProg rNode).exec inp st
    let qTail1 := r.1.regs 8
    (∀ reg < 12, reg ≠ 8 → r.1.regs reg = st.regs reg) ∧
    (∀ b a, b ≠ 2 → b ≠ 3 → r.1.mem b a = st.mem b a) ∧
    qTail0 ≤ qTail1 ∧ qTail1 ≤ D.numVerts ∧
    (∀ idx < qTail0, r.1.mem 3 idx = st.mem 3 idx) ∧
    (∀ idx < qTail1, r.1.mem 3 idx < D.numVerts) ∧
    (∀ idx < qTail1, r.1.mem 2 (r.1.mem 3 idx) = srcIdx + 1) ∧
    (∀ i j, i < qTail1 → j < qTail1 → r.1.mem 3 i = r.1.mem 3 j → i = j) ∧
    (∀ v < D.numVerts, r.1.mem 2 v = srcIdx + 1 ↔
      st.mem 2 v = srcIdx + 1 ∨ D.hasSymEdge S x v) ∧
    (∀ v < D.numVerts, r.1.mem 2 v = srcIdx + 1 → ∃ idx < qTail1, r.1.mem 3 idx = v) ∧
    (∀ v, r.1.mem 2 v ≤ srcIdx + 1) ∧
    r.2.1 ≤ (Fintype.card Sym + 1) * (16 * D.toGraphDB.maxDegree + 14) + 2 ∧
    r.2.2 ≤ max (D.numVerts * (Fintype.card Sym + 1) + 1)
      (max D.toGraphDB.edges.card (max (srcIdx + 1) (max (Fintype.card Sym + 1)
        (max D.numVerts 10)))) := by
  set inp := encodeDBQuery (D, q)
  set N := D.numVerts
  set K := Fintype.card Sym + 1
  set E := D.toGraphDB.edges.card
  set x := st.regs rNode
  set B := max (N * K + 1) (max E (max (srcIdx + 1) (max K (max N 10))))
  have hspec := encodeAdjGraph_spec D.toAdjSigmaGraph
  have hread_lt3 : ∀ b < 3, ∀ i, inp.read b i = (encodeAdjGraph D.toAdjSigmaGraph).read b i :=
    fun b hb i ↦ by
      simp only [inp, RAMInput.read_eq, encodeDBQuery_eq, encodeAdjGraph_eq, hb,
        show b < 4 by omega, ↓reduceIte]
  have hB_NK : N * K + 1 ≤ B := le_max_left _ _
  have hB_E : E ≤ B := (le_max_left _ _).trans (le_max_right _ _)
  have hB_s1 : srcIdx + 1 ≤ B :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hB_K : K ≤ B :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hB_N : N ≤ B :=
    ((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
      (le_max_right _ _)).trans (le_max_right _ _)
  have hB_10 : 10 ≤ B :=
    ((((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
      (le_max_right _ _)).trans (le_max_right _ _)
  set hasEdgeLt : ℕ → ℕ → Prop := fun c v ↦
    ∃ (hv : v < N) (a : Sym),
      a ∈ S ∧ 1 + (Fintype.equivFin Sym a).val < c ∧
      (⟨v, hv⟩ : Fin N) ∈ D.adj ⟨x, hx⟩ (some a)
  set OuterInv : ℕ → RAMState → Prop := fun c s ↦
    (∀ reg < 12, reg ≠ 8 → s.regs reg = st.regs reg) ∧
    (∀ b a, b ≠ 2 → b ≠ 3 → s.mem b a = st.mem b a) ∧
    qTail0 ≤ s.regs 8 ∧ s.regs 8 ≤ N ∧
    (∀ idx < qTail0, s.mem 3 idx = st.mem 3 idx) ∧
    (∀ idx < s.regs 8, s.mem 3 idx < N) ∧
    (∀ idx < s.regs 8, s.mem 2 (s.mem 3 idx) = srcIdx + 1) ∧
    (∀ i j, i < s.regs 8 → j < s.regs 8 → s.mem 3 i = s.mem 3 j → i = j) ∧
    (∀ v < N, s.mem 2 v = srcIdx + 1 ↔ st.mem 2 v = srcIdx + 1 ∨ hasEdgeLt c v) ∧
    (∀ v < N, s.mem 2 v = srcIdx + 1 → ∃ idx < s.regs 8, s.mem 3 idx = v) ∧
    (∀ v, s.mem 2 v ≤ srcIdx + 1)
  set outerBody : RAMProg := RAMProg.seqList
    [ .load 13 (.lit 0) (.reg 12)
    , .ite (.reg 13)
        (RAMProg.seqList
          [ .assign 14 (.binOp .add (.binOp .mul (.reg rNode) (.reg 1)) (.reg 12))
          , .readIn 15 1 (.reg 14)
          , .readIn 16 1 (.binOp .add (.reg 14) (.lit 1))
          , .forRange 17 (.binOp .sub (.reg 16) (.reg 15))
              (RAMProg.seqList
                [ .readIn 18 2 (.binOp .add (.reg 15) (.reg 17))
                , .load 19 (.lit 2) (.reg 18)
                , .ite (.binOp .eq (.reg 19) (.binOp .add (.reg 4) (.lit 1)))
                    .skip
                    (RAMProg.seqList
                      [ .store (.lit 2) (.reg 18) (.binOp .add (.reg 4) (.lit 1))
                      , .store (.lit 3) (.reg 8) (.reg 18)
                      , .assign 8 (.binOp .add (.reg 8) (.lit 1)) ]) ]) ])
        .skip ]
  have hLoop := RAMProg.execFor_inv 12 (outerBody.exec inp) K OuterInv
    (fun _ ↦ 16 * D.toGraphDB.maxDegree + 13) B
    (fun c hc s hs ↦ by
      obtain ⟨hfr, hfm, hq0, hqN, hQpre, hQlt, hQvis, hQinj, hViff, hVex, hVle⟩ := hs
      have hact_c : s.mem 0 c =
          if h : 1 ≤ c ∧ c < K then
            if (Fintype.equivFin Sym).symm ⟨c - 1, by omega⟩ ∈ S then 1 else 0
          else 0 := by rw [hfm 0 c (by decide) (by decide)]; exact hActive c
      have hseq : ∀ p₁ p₂ s', (RAMProg.seq p₁ p₂).exec inp s' =
          let r1 := p₁.exec inp s'; let r2 := p₂.exec inp r1.1
          (r2.1, r1.2.1 + r2.2.1, max r1.2.2 r2.2.2) := fun _ _ _ ↦ rfl
      by_cases hact : ∃ _ : 1 ≤ c ∧ c < K, (Fintype.equivFin Sym).symm ⟨c - 1, by omega⟩ ∈ S
      · rcases hact with ⟨⟨hc1, hcK⟩, haS⟩
        set a : Sym := (Fintype.equivFin Sym).symm ⟨c - 1, by omega⟩
        have ha_code : 1 + (Fintype.equivFin Sym a).val = c := by simp [a]; omega
        have hopt : optionCode.symm ⟨c, hc⟩ = some a := by
          apply optionCode.injective
          rw [Equiv.apply_symm_apply]
          exact Fin.ext (by dsimp only; rw [optionCode_some]; omega)
        have hact_val : s.mem 0 c = 1 := by
          rw [hact_c]; simp [hc1, hcK, show (Fintype.equivFin Sym).symm ⟨c - 1, by omega⟩ = a
            from rfl, haS]
        set slot := x * K + c
        have hslot_lt : slot < N * K := by
          calc x * K + c < x * K + K := by omega
            _ = (x + 1) * K := by ring
            _ ≤ N * K := Nat.mul_le_mul_right K hx
        set sOff := (encodeAdjGraph D.toAdjSigmaGraph).read 1 slot
        set eOff := (encodeAdjGraph D.toAdjSigmaGraph).read 1 (slot + 1)
        have hle_se : sOff ≤ eOff := hspec.2.2.2.2.2.2.2.2.1 slot hslot_lt
        have hmono1 : ∀ p q', p ≤ q' → q' ≤ N * K →
            (encodeAdjGraph D.toAdjSigmaGraph).read 1 p ≤
            (encodeAdjGraph D.toAdjSigmaGraph).read 1 q' := by
          intro p q' hpq hq'
          induction q' with
          | zero =>
            have hp0 : p = 0 := by omega
            rw [hp0]
          | succ q' ih =>
            rcases Nat.eq_or_lt_of_le hpq with rfl | hlt
            · exact le_rfl
            · exact (ih (by omega) (by omega)).trans
                (hspec.2.2.2.2.2.2.2.2.1 q' (by dsimp only [N, K] at hq'; omega))
        have heOff_le : eOff ≤ E :=
          (hmono1 (slot + 1) (N * K) (by omega) le_rfl).trans (le_of_eq hspec.2.2.2.2.2.2.2.1)
        have hlen_eq : eOff - sOff = (D.adj ⟨x, hx⟩ (some a)).length := by
          have := hspec.2.2.2.2.2.2.2.2.2.2.1 ⟨x, hx⟩ ⟨c, hc⟩
          dsimp only at this; rw [hopt] at this; exact this
        have hdeg_le : eOff - sOff ≤ D.toGraphDB.maxDegree := by
          rw [hlen_eq]
          have hsub : (D.adj ⟨x, hx⟩ (some a)).toFinset ⊆
              D.toGraphDB.graph.outNeighbors ⟨x, hx⟩ := by
            intro v hv
            rw [SigmaGraph.mem_outNeighbors]
            refine ⟨some a, ?_⟩
            rw [AdjGraphDB.toGraphDB_eq, AdjSigmaGraph.mem_toSigmaGraph_edges]
            exact List.mem_toFinset.mp hv
          have hcard := Finset.card_le_card hsub
          rw [List.toFinset_card_of_nodup (D.adj_nodup ⟨x, hx⟩ (some a))] at hcard
          exact hcard.trans (D.toGraphDB.graph.outDegree_le_maxDegree (by
            simp [AdjGraphDB.toGraphDB_eq, AdjSigmaGraph.toSigmaGraph_eq]))
        set stMid := (((((s.setReg 12 c).setReg 13 1).setReg 14 slot).setReg 15 sOff).setReg
          16 eOff)
        set innerBody : RAMProg := RAMProg.seqList
          [ .readIn 18 2 (.binOp .add (.reg 15) (.reg 17))
          , .load 19 (.lit 2) (.reg 18)
          , .ite (.binOp .eq (.reg 19) (.binOp .add (.reg 4) (.lit 1)))
              .skip
              (RAMProg.seqList
                [ .store (.lit 2) (.reg 18) (.binOp .add (.reg 4) (.lit 1))
                , .store (.lit 3) (.reg 8) (.reg 18)
                , .assign 8 (.binOp .add (.reg 8) (.lit 1)) ]) ]
        set InnerInv : ℕ → RAMState → Prop := fun j t ↦
          (∀ reg < 12, reg ≠ 8 → t.regs reg = st.regs reg) ∧
          t.regs 15 = sOff ∧ t.regs 16 = eOff ∧
          (∀ b a', b ≠ 2 → b ≠ 3 → t.mem b a' = st.mem b a') ∧
          qTail0 ≤ t.regs 8 ∧ t.regs 8 ≤ N ∧
          (∀ idx < qTail0, t.mem 3 idx = st.mem 3 idx) ∧
          (∀ idx < t.regs 8, t.mem 3 idx < N) ∧
          (∀ idx < t.regs 8, t.mem 2 (t.mem 3 idx) = srcIdx + 1) ∧
          (∀ i₁ i₂, i₁ < t.regs 8 → i₂ < t.regs 8 → t.mem 3 i₁ = t.mem 3 i₂ → i₁ = i₂) ∧
          (∀ v < N, t.mem 2 v = srcIdx + 1 ↔
            s.mem 2 v = srcIdx + 1 ∨
            ∃ k < j, (encodeAdjGraph D.toAdjSigmaGraph).read 2 (sOff + k) = v) ∧
          (∀ v < N, t.mem 2 v = srcIdx + 1 → ∃ idx < t.regs 8, t.mem 3 idx = v) ∧
          (∀ v, t.mem 2 v ≤ srcIdx + 1)
        have hIn := RAMProg.execFor_inv 17 (innerBody.exec inp) (eOff - sOff) InnerInv
          (fun _ ↦ 15) B
          (fun j hj t ht ↦ by
            obtain ⟨tfr, tr15, tr16, tfm, tq0, tqN, tQpre, tQlt, tQvis, tQinj, tViff, tVex,
              tVle⟩ := ht
            have hp_lt : sOff + j < E := by omega
            set y := (encodeAdjGraph D.toAdjSigmaGraph).read 2 (sOff + j)
            have hy_lt : y < N := hspec.2.2.2.2.2.2.2.2.2.1 (sOff + j) hp_lt
            have htr4 : t.regs 4 = srcIdx := (tfr 4 (by omega) (by omega)).trans h4
            have hty_le : t.mem 2 y ≤ srcIdx + 1 := tVle y
            dsimp [-ne_eq, innerBody, RAMProg.exec_ite, RAMProg.exec_forRange,
              RAMProg.exec_whileFuel]
            simp only [RAMState.setReg_regs_self,
              RAMState.setReg_regs_ne _ (by decide : (15 : ℕ) ≠ 17),
              RAMState.setReg_regs_ne _ (by decide : (4 : ℕ) ≠ 19),
              RAMState.setReg_regs_ne _ (by decide : (4 : ℕ) ≠ 18),
              RAMState.setReg_regs_ne _ (by decide : (4 : ℕ) ≠ 17),
              RAMState.setReg_regs_ne _ (by decide : (18 : ℕ) ≠ 19),
              tr15, htr4, hread_lt3 2 (by omega),
              show (encodeAdjGraph D.toAdjSigmaGraph).read 2 (sOff + j) = y from rfl]
            by_cases hvis : t.mem 2 y = srcIdx + 1
            · simp only [hvis, ite_true, show ((1 : ℕ) ≠ 0) = True by decide]
              refine ⟨⟨fun r hr hne ↦ by
                simp [show r ≠ 19 by omega, show r ≠ 18 by omega, show r ≠ 17 by omega,
                  tfr r hr hne],
                by simp [tr15], by simp [tr16], tfm, by simp [tq0], by simp [tqN], tQpre,
                by simpa using tQlt, by simpa using tQvis, by simpa using tQinj,
                fun v hv ↦ by
                  simp only [RAMState.setReg_mem]
                  rw [tViff v hv]; constructor
                  · rintro (h | ⟨k, hk, hkv⟩)
                    · exact Or.inl h
                    · exact Or.inr ⟨k, by omega, hkv⟩
                  · rintro (h | ⟨k, hk, hkv⟩)
                    · exact Or.inl h
                    · by_cases hkj : k < j
                      · exact Or.inr ⟨k, hkj, hkv⟩
                      · have hkeq : k = j := by omega
                        subst hkeq; rw [← hkv]; exact (tViff y hy_lt).mp hvis,
                by simpa using tVex, tVle⟩, by omega, ?_⟩
              repeat' first | apply max_le | omega
            · have hq_lt_N : t.regs 8 < N := by
                have hsub : (Finset.range (t.regs 8)).image (fun i ↦ t.mem 3 i) ⊆
                    (Finset.range N).erase y := by
                  intro v hv
                  rcases Finset.mem_image.mp hv with ⟨i, hi, rfl⟩
                  have hi' := Finset.mem_range.mp hi
                  refine Finset.mem_erase.mpr ⟨?_, Finset.mem_range.mpr (tQlt i hi')⟩
                  intro heq; rw [← heq] at hvis; exact hvis (tQvis i hi')
                have hcard := Finset.card_le_card hsub
                rw [Finset.card_image_of_injOn (fun i hi j hj hij ↦
                  tQinj i j (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) hij),
                  Finset.card_range, Finset.card_erase_of_mem (Finset.mem_range.mpr hy_lt),
                  Finset.card_range] at hcard
                omega
              simp only [hvis, ite_false, show ((0 : ℕ) ≠ 0) = False by decide,
                RAMState.setReg_regs_ne _ (by decide : (8 : ℕ) ≠ 19),
                RAMState.setReg_regs_ne _ (by decide : (8 : ℕ) ≠ 18),
                RAMState.setReg_regs_ne _ (by decide : (8 : ℕ) ≠ 17)]
              set t' := (((((t.setReg 17 j).setReg 18 y).setReg 19 (t.mem 2 y)).setMem 2 y
                (srcIdx + 1)).setMem 3 (t.regs 8) y).setReg 8 (t.regs 8 + 1)
              have hm2_t' : ∀ v, t'.mem 2 v = if v = y then srcIdx + 1 else t.mem 2 v := fun v ↦ by
                simp [t', RAMState.setMem_eq]
              have hm3_t' : ∀ idx, t'.mem 3 idx = if idx = t.regs 8 then y else t.mem 3 idx :=
                fun idx ↦ by simp [t', RAMState.setMem_eq]
              refine ⟨⟨fun r hr hne ↦ by
                simp [t', hne, show r ≠ 19 by omega, show r ≠ 18 by omega, show r ≠ 17 by omega,
                  tfr r hr hne],
                by simp [t', tr15], by simp [t', tr16],
                fun b a' hb2 hb3 ↦ by simp [t', RAMState.setMem_eq, hb2, hb3, tfm b a' hb2 hb3],
                by simp [t']; omega, by simp [t']; omega,
                fun idx hidx ↦ by rw [hm3_t']; simp [show idx ≠ t.regs 8 by omega, tQpre idx hidx],
                fun idx hidx ↦ by
                  simp only [t', RAMState.setReg_regs_self] at hidx
                  rw [hm3_t']; split_ifs
                  · exact hy_lt
                  · exact tQlt idx (by omega),
                fun idx hidx ↦ by
                  simp only [t', RAMState.setReg_regs_self] at hidx
                  rw [hm3_t', hm2_t']; split_ifs with h1' h2'
                  · rfl
                  · exact (h2' rfl).elim
                  · rfl
                  · exact tQvis idx (by omega),
                fun i₁ i₂ h₁ h₂ heq ↦ by
                  simp only [t', RAMState.setReg_regs_self] at h₁ h₂
                  rw [hm3_t', hm3_t'] at heq
                  by_cases hi1 : i₁ = t.regs 8 <;> by_cases hi2 : i₂ = t.regs 8
                  · omega
                  · simp only [hi1, hi2, ↓reduceIte] at heq
                    exact (hvis (heq ▸ tQvis i₂ (by omega))).elim
                  · simp only [hi1, hi2, ↓reduceIte] at heq
                    exact (hvis (heq.symm ▸ tQvis i₁ (by omega))).elim
                  · simp only [hi1, hi2, ↓reduceIte] at heq
                    exact tQinj i₁ i₂ (by omega) (by omega) heq,
                fun v hv ↦ by
                  rw [hm2_t']
                  by_cases hvy : v = y
                  · subst hvy; simp only [↓reduceIte, true_iff]
                    exact Or.inr ⟨j, by omega, rfl⟩
                  · simp only [hvy, ↓reduceIte, tViff v hv]
                    constructor
                    · rintro (h | ⟨k, hk, hkv⟩)
                      · exact Or.inl h
                      · exact Or.inr ⟨k, by omega, hkv⟩
                    · rintro (h | ⟨k, hk, hkv⟩)
                      · exact Or.inl h
                      · by_cases hkj : k < j
                        · exact Or.inr ⟨k, hkj, hkv⟩
                        · have hkeq : k = j := by omega
                          subst hkeq; exact (hvy hkv.symm).elim,
                fun v hv hmv ↦ by
                  rw [hm2_t'] at hmv
                  by_cases hvy : v = y
                  · subst hvy
                    refine ⟨t.regs 8, by simp [t'], ?_⟩
                    rw [hm3_t']; simp
                  · simp only [hvy, ↓reduceIte] at hmv
                    obtain ⟨idx, hidx, hget⟩ := tVex v hv hmv
                    refine ⟨idx, by simp [t']; omega, ?_⟩
                    rw [hm3_t']; simp [show idx ≠ t.regs 8 by omega, hget],
                fun v ↦ by
                  rw [hm2_t']; split_ifs
                  · exact le_rfl
                  · exact tVle v⟩, by omega, ?_⟩
              repeat' first | apply max_le | omega)
          stMid ⟨fun r hr hne ↦ by
              simp [stMid, show r ≠ 16 by omega, show r ≠ 15 by omega, show r ≠ 14 by omega,
                show r ≠ 13 by omega, show r ≠ 12 by omega, hfr r hr hne],
            by simp [stMid], by simp [stMid], fun b a' hb2 hb3 ↦ hfm b a' hb2 hb3,
            by simp [stMid, hq0], by simp [stMid, hqN], hQpre,
            by simpa [stMid] using hQlt, by simpa [stMid] using hQvis,
            by simpa [stMid] using hQinj, fun v _ ↦ by simp [stMid],
            by simpa [stMid] using hVex, hVle⟩
        rcases hrIn : RAMProg.execFor 17 (innerBody.exec inp) (eOff - sOff) 0 stMid
          with ⟨sF, sIn, mIn⟩
        rw [hrIn] at hIn; dsimp only at hIn
        obtain ⟨hInInv, hsIn_le, hmIn_le⟩ := hIn
        obtain ⟨hFfr, _, _, hFfm, hFq0, hFqN, hFQpre, hFQlt, hFQvis, hFQinj, hFViff, hFVex,
          hFVle⟩ := hInInv
        have hmIn_B : mIn ≤ B := hmIn_le.trans (max_le (by omega) le_rfl)
        have hxK : x * K ≤ N * K := Nat.mul_le_mul_right K (Nat.le_of_lt hx)
        have hpeel : (outerBody.exec inp (s.setReg 12 c)).1 = sF ∧
            (outerBody.exec inp (s.setReg 12 c)).2.1 ≤ 11 + sIn ∧
            (outerBody.exec inp (s.setReg 12 c)).2.2 ≤ B := by
          have hstep1 : ∃ mO, outerBody.exec inp (s.setReg 12 c) =
              (let s1 := (s.setReg 12 c).setReg 13 1
               let s2 := ((s1.setReg 14 slot).setReg 15 sOff).setReg 16 eOff
               let r := RAMProg.execFor 17 (innerBody.exec inp) (eOff - sOff) 0 s2
               (r.1, 1 + 0 + (1 + 0 + (1 + 2 + (1 + 0 + (1 + 1 + (1 + 1 + r.2.1))))), mO)) ∧
              mO ≤ B := by
            have hseq : ∀ p q st0, (RAMProg.seq p q).exec inp st0 =
                let r1 := p.exec inp st0; let r2 := q.exec inp r1.1
                (r2.1, r1.2.1 + r2.2.1, max r1.2.2 r2.2.2) := fun _ _ _ ↦ rfl
            have hload : ∀ r b i st0, (RAMProg.load r b i).exec inp st0 =
                (st0.setReg r (st0.mem (b.eval inp st0.regs) (i.eval inp st0.regs)),
                  1 + b.ops + i.ops,
                  max (max (b.maxVal inp st0.regs) (i.maxVal inp st0.regs))
                    (st0.mem (b.eval inp st0.regs) (i.eval inp st0.regs))) :=
              fun _ _ _ _ ↦ rfl
            have hite : ∀ cond p q st0, (RAMProg.ite cond p q).exec inp st0 =
                let r := if cond.eval inp st0.regs ≠ 0 then p.exec inp st0 else q.exec inp st0
                (r.1, 1 + cond.ops + r.2.1, max (cond.maxVal inp st0.regs) r.2.2) :=
              fun _ _ _ _ ↦ rfl
            have hassign : ∀ r e st0, (RAMProg.assign r e).exec inp st0 =
                (st0.setReg r (e.eval inp st0.regs), 1 + e.ops, e.maxVal inp st0.regs) :=
              fun _ _ _ ↦ rfl
            have hread : ∀ r b i st0, (RAMProg.readIn r b i).exec inp st0 =
                (st0.setReg r (inp.read b (i.eval inp st0.regs)), 1 + i.ops,
                  max (i.maxVal inp st0.regs) (inp.read b (i.eval inp st0.regs))) :=
              fun _ _ _ _ ↦ rfl
            have hfor : ∀ r e body st0, (RAMProg.forRange r e body).exec inp st0 =
                let n := e.eval inp st0.regs
                let res := RAMProg.execFor r (body.exec inp) n 0 st0
                (res.1, 1 + e.ops + res.2.1, max (e.maxVal inp st0.regs) res.2.2) :=
              fun _ _ _ _ ↦ rfl
            dsimp only [outerBody, RAMProg.seqList_cons_cons, RAMProg.seqList_singleton]
            rw [hseq, hload]; dsimp [-ne_eq, -RAMProg.exec_seq]
            simp only [RAMState.setReg_regs_self, hact_val]
            rw [hite]; dsimp [-ne_eq, -RAMProg.exec_seq]
            simp only [RAMState.setReg_regs_self, show ((1 : ℕ) ≠ 0) = True by decide, ite_true]
            rw [hseq, hassign]
            dsimp [-ne_eq, -RAMProg.exec_seq]
            simp only [RAMState.setReg_regs_ne _ (by omega : rNode ≠ 13),
              RAMState.setReg_regs_ne _ (by omega : rNode ≠ 12),
              RAMState.setReg_regs_ne _ (by decide : (1 : ℕ) ≠ 13),
              RAMState.setReg_regs_ne _ (by decide : (1 : ℕ) ≠ 12),
              RAMState.setReg_regs_ne _ (by decide : (12 : ℕ) ≠ 13),
              RAMState.setReg_regs_self, hfr rNode hrNode hrNode8,
              show st.regs rNode = x from rfl, hfr 1 (by omega) (by omega), h1,
              show x * K + c = slot from rfl]
            rw [hseq, hread]; dsimp [-ne_eq, -RAMProg.exec_seq]
            simp only [RAMState.setReg_regs_self, hread_lt3 1 (by omega),
              show (encodeAdjGraph D.toAdjSigmaGraph).read 1 slot = sOff from rfl]
            rw [hseq, hread]; dsimp [-ne_eq, -RAMProg.exec_seq]
            simp only [RAMState.setReg_regs_ne _ (by decide : (14 : ℕ) ≠ 15),
              RAMState.setReg_regs_self, hread_lt3 1 (by omega),
              show (encodeAdjGraph D.toAdjSigmaGraph).read 1 (slot + 1) = eOff from rfl]
            rw [hfor]; dsimp [-ne_eq, -RAMProg.exec_seq]
            simp only [RAMState.setReg_regs_ne _ (by decide : (15 : ℕ) ≠ 16),
              RAMState.setReg_regs_self]
            dsimp [-ne_eq, innerBody] at hrIn
            refine ⟨_, rfl, ?_⟩
            rw [show (((((s.setReg 12 c).setReg 13 1).setReg 14 slot).setReg 15 sOff).setReg
              16 eOff) = stMid from rfl, hrIn]; dsimp only
            repeat' first | apply max_le | exact hmIn_B | omega
          rcases hstep1 with ⟨mO, hstep1_eq, hmO_B⟩
          rw [hstep1_eq]; dsimp only
          rw [show (((((s.setReg 12 c).setReg 13 1).setReg 14 slot).setReg 15 sOff).setReg
            16 eOff) = stMid from rfl, hrIn]; dsimp only
          exact ⟨rfl, by omega, hmO_B⟩
        have hsumIn : (Finset.range (eOff - sOff)).sum (fun _ ↦ 15) = 15 * (eOff - sOff) := by
          simp; ring
        rcases hO : outerBody.exec inp (s.setReg 12 c) with ⟨sF', sO', mO'⟩
        rw [hO] at hpeel; dsimp only at hpeel ⊢
        rcases hpeel with ⟨rfl, hsO', hmO'⟩
        refine ⟨⟨hFfr, hFfm, hFq0, hFqN, hFQpre, hFQlt, hFQvis, hFQinj, fun v hv ↦ ?_, hFVex,
          hFVle⟩, by omega, hmO'⟩
        rw [hFViff v hv, hViff v hv, or_assoc]
        refine or_congr_right ?_
        have hmem_iff : (∃ k < eOff - sOff,
            (encodeAdjGraph D.toAdjSigmaGraph).read 2 (sOff + k) = v) ↔
            (⟨v, hv⟩ : Fin N) ∈ D.adj ⟨x, hx⟩ (some a) := by
          have hEiff := hspec.2.2.2.2.2.2.2.2.2.2.2.1 ⟨x, hx⟩ ⟨c, hc⟩ ⟨v, hv⟩
          dsimp only at hEiff
          rw [hopt, AdjSigmaGraph.mem_toSigmaGraph_edges] at hEiff
          rw [hEiff]
          constructor
          · rintro ⟨k, hk, hkv⟩
            dsimp only [sOff, eOff, slot, K] at hle_se hk hkv ⊢
            exact ⟨(encodeAdjGraph D.toAdjSigmaGraph).read 1 (x * (Fintype.card Sym + 1) + c) + k,
              by omega, by omega, hkv⟩
          · rintro ⟨p, hp1, hp2, hpv⟩
            dsimp only [sOff, eOff, slot, K] at hle_se ⊢
            exact ⟨p - (encodeAdjGraph D.toAdjSigmaGraph).read 1 (x * (Fintype.card Sym + 1) + c),
              by omega, by rwa [Nat.add_sub_cancel' hp1]⟩
        rw [hmem_iff]
        constructor
        · rintro (⟨hv', b, hbS, hblt, hbadj⟩ | haadj)
          · exact ⟨hv', b, hbS, by omega, hbadj⟩
          · exact ⟨hv, a, haS, by omega, haadj⟩
        · rintro ⟨hv', b, hbS, hblt, hbadj⟩
          by_cases hbeq : 1 + (Fintype.equivFin Sym b).val < c
          · exact Or.inl ⟨hv', b, hbS, hbeq, hbadj⟩
          · have hcode_eq : 1 + (Fintype.equivFin Sym b).val = c := by omega
            have hba : b = a := (Fintype.equivFin Sym).injective (Fin.ext (by omega))
            subst hba; exact Or.inr hbadj
      · have hact_val : s.mem 0 c = 0 := by
          rw [hact_c]; split_ifs with h1' h2'
          · exact (hact ⟨h1', h2'⟩).elim
          · rfl
          · rfl
        have hpeel : outerBody.exec inp (s.setReg 12 c) =
            ((s.setReg 12 c).setReg 13 0, 2, max (max 0 (max c 0)) 0) := by
          dsimp [-ne_eq, outerBody, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
          simp [hact_val]
        rw [hpeel]; dsimp only
        refine ⟨⟨fun r hr hne ↦ by
            simp [show r ≠ 13 by omega, show r ≠ 12 by omega, hfr r hr hne],
          hfm, by simp [hq0], by simp [hqN], hQpre, by simpa using hQlt, by simpa using hQvis,
          by simpa using hQinj, fun v hv ↦ ?_, by simpa using hVex, hVle⟩, by omega, ?_⟩
        · simp only [RAMState.setReg_mem]
          rw [hViff v hv]; refine or_congr_right ?_
          constructor
          · rintro ⟨hv', b, hbS, hblt, hbadj⟩; exact ⟨hv', b, hbS, by omega, hbadj⟩
          · rintro ⟨hv', b, hbS, hblt, hbadj⟩
            by_cases hlt : 1 + (Fintype.equivFin Sym b).val < c
            · exact ⟨hv', b, hbS, hlt, hbadj⟩
            · have heq : 1 + (Fintype.equivFin Sym b).val = c := by omega
              have hb_eq : (Fintype.equivFin Sym).symm ⟨c - 1, by omega⟩ = b := by
                apply (Fintype.equivFin Sym).injective; apply Fin.ext; simp; omega
              exact (hact ⟨⟨by omega, hc⟩, by rwa [hb_eq]⟩).elim
        · repeat' first | apply max_le | omega)
    st ⟨fun _ _ _ ↦ rfl, fun _ _ _ _ ↦ rfl, h8 ▸ le_rfl, h8 ▸ hqTail_le, fun _ _ ↦ rfl,
      h8 ▸ hQ_lt, h8 ▸ hQ_vis, h8 ▸ hQ_inj, fun v _ ↦ by simp [hasEdgeLt],
      h8 ▸ hVis_bd, hVis_le⟩
  rcases hrL : RAMProg.execFor 12 (outerBody.exec inp) K 0 st with ⟨stF, sF, mF⟩
  rw [hrL] at hLoop; dsimp only at hLoop
  obtain ⟨⟨hFfr, hFfm, hFq0, hFqN, hFQpre, hFQlt, hFQvis, hFQinj, hFViff, hFVex, hFVle⟩,
    hsF_le, hmF_le⟩ := hLoop
  have hExec : (btrpqExpandProg rNode).exec inp st = (stF, 1 + sF, max K mF) := by
    change (RAMProg.forRange 12 (.reg 1) outerBody).exec inp st = _
    dsimp [-ne_eq, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
    rw [h1, hrL]
  dsimp only; rw [hExec]; dsimp only
  have hsumK : (Finset.range K).sum (fun _ ↦ 16 * D.toGraphDB.maxDegree + 13) =
      K * (16 * D.toGraphDB.maxDegree + 13) := by simp
  refine ⟨hFfr, hFfm, hFq0, hFqN, hFQpre, hFQlt, hFQvis, hFQinj, fun v hv ↦ ?_, hFVex, hFVle,
    by
      rw [hsumK] at hsF_le
      have : K + K * (16 * D.toGraphDB.maxDegree + 13) =
          K * (16 * D.toGraphDB.maxDegree + 14) := by ring
      omega,
    max_le hB_K (hmF_le.trans (max_le hB_K le_rfl))⟩
  rw [hFViff v hv]; refine or_congr_right ?_
  constructor
  · rintro ⟨hv', a, haS, _, hadj⟩; exact ⟨hx, hv', a, haS, hadj⟩
  · rintro ⟨_, hv', a, haS, hadj⟩
    exact ⟨hv', a, haS, by have := (Fintype.equivFin Sym a).isLt; omega, hadj⟩

/-! ### 4. Verification of `btrpqPrepProg` & `btrpqNextProg` -/

/-- Persistent enumeration invariant of `btrpqEnumRAM` between `next` calls. -/
@[expose] def btrpqInv {Sym : Type*} [Fintype Sym] [DecidableEq Sym]
    (D : AdjGraphDB Sym) (S : Finset Sym) (isStar : Bool) (emitted : List (ℕ × ℕ))
    (st : RAMState) : Prop :=
  let srcs := btrpqActiveSrcs D S isStar
  st.regs 0 = D.numVerts ∧
  st.regs 1 = Fintype.card Sym + 1 ∧
  st.regs 2 = (if isStar then 1 else 0) ∧
  st.regs 3 = srcs.length ∧
  st.regs 4 ≤ srcs.length ∧
  (st.regs 5 = 0 ∨ st.regs 5 = 1) ∧
  (∀ c, st.mem 0 c =
    if h : 1 ≤ c ∧ c < Fintype.card Sym + 1 then
      if (Fintype.equivFin Sym).symm ⟨c - 1, by omega⟩ ∈ S then 1 else 0
    else 0) ∧
  (isStar = false → ∀ i (hi : i < srcs.length), st.mem 1 i = srcs[i]) ∧
  (∀ v, st.mem 2 v ≤ if st.regs 5 = 1 then st.regs 4 + 1 else st.regs 4) ∧
  emitted.Nodup ∧
  emitted.Pairwise (fun a b ↦ a.1 ≤ b.1) ∧
  (st.regs 5 = 0 →
    ∀ u v, (u, v) ∈ emitted ↔
      ∃ (i : ℕ) (hi : i < min (st.regs 4) srcs.length),
        srcs[i]'(Nat.lt_of_lt_of_le hi (min_le_right _ _)) = u ∧ btrpqReach D S isStar u v) ∧
  (st.regs 5 = 1 →
    ∃ h4lt : st.regs 4 < srcs.length,
      st.regs 6 = srcs[st.regs 4]'h4lt ∧
      st.regs 7 < st.regs 8 ∧ st.regs 8 ≤ D.numVerts ∧
      (∀ idx < st.regs 8, st.mem 3 idx < D.numVerts) ∧
      (∀ idx < st.regs 8, st.mem 2 (st.mem 3 idx) = st.regs 4 + 1) ∧
      (∀ i j, i < st.regs 8 → j < st.regs 8 → st.mem 3 i = st.mem 3 j → i = j) ∧
      (∀ idx < st.regs 8, btrpqReach D S isStar (st.regs 6) (st.mem 3 idx)) ∧
      (∀ v < D.numVerts, st.mem 2 v = st.regs 4 + 1 → ∃ idx < st.regs 8, st.mem 3 idx = v) ∧
      (∀ idx < st.regs 7, ∀ w, D.hasSymEdge S (st.mem 3 idx) w →
        st.mem 2 w = st.regs 4 + 1) ∧
      (if isStar then st.mem 2 (st.regs 6) = st.regs 4 + 1
       else ∀ w, D.hasSymEdge S (st.regs 6) w → st.mem 2 w = st.regs 4 + 1) ∧
      (∀ u v, (u, v) ∈ emitted ↔
        (∃ (i : ℕ) (hi : i < st.regs 4), srcs[i]'(by omega) = u ∧ btrpqReach D S isStar u v) ∨
        (u = st.regs 6 ∧ ∃ idx < st.regs 7, st.mem 3 idx = v)))

theorem btrpqPrepProg_spec {Sym : Type*} [Fintype Sym] [DecidableEq Sym]
    (D : AdjGraphDB Sym) (r : RE Sym) (hr : IsSymAlt r) (isStar : Bool) :
    let q := if isStar then RE.star r else .plus r
    let inp := encodeDBQuery (D, q)
    let res := btrpqPrepProg.exec inp .init
    btrpqInv D r.symSet isStar [] res.1 ∧
    res.2.1 ≤ (if isStar then 12 * q.nodeCount + 25
               else 12 * q.nodeCount + (15 * (Fintype.card Sym + 1) + 18) * D.numVerts + 30) ∧
    res.2.2 ≤ (inp.baseBound + (1 + res.2.1) + 2) ^ 2 := by
  set q := if isStar then RE.star r else .plus r
  set inp := encodeDBQuery (D, q)
  set N := D.numVerts
  set K := Fintype.card Sym + 1
  set E := D.toGraphDB.edges.card
  set L := q.nodeCount
  have hspec := encodeAdjGraph_spec D.toAdjSigmaGraph
  have hlen3 : inp.len 3 = L := by
    simp [inp, encodeDBQuery_eq, RE.length_toPrefixTokens, L]
  have hread_lt3 : ∀ b < 3, ∀ i, inp.read b i = (encodeAdjGraph D.toAdjSigmaGraph).read b i :=
    fun b hb i ↦ by
      simp only [inp, RAMInput.read_eq, encodeDBQuery_eq, encodeAdjGraph_eq, hb,
        show b < 4 by omega, ↓reduceIte]
  have hread3 : ∀ i (hi : i < L),
      inp.read 3 i = q.toPrefixTokens[i]'(by rw [RE.length_toPrefixTokens]; exact hi) := by
    intro i hi
    have hi' : i < q.toPrefixTokens.length := by
      rw [RE.length_toPrefixTokens]; exact hi
    simp only [inp, RAMInput.read_eq, encodeDBQuery_eq, show (3 : ℕ) < 4 by omega,
      show ¬ (3 : ℕ) < 3 by omega, hi', and_self, ↓reduceIte]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi', Option.getD_some]
  have htok_mem : ∀ a : Sym, 1 + (Fintype.equivFin Sym a).val ∈ q.toPrefixTokens ↔
    a ∈ r.symSet := by
    cases isStar
    · exact (RE.prefixTokens_btrpqPlus hr).2
    · exact (RE.prefixTokens_btrpqStar hr).2
  have htok0 : inp.read 3 0 = if isStar then K + 2 else K := by
    have hLpos : 0 < L := RE.one_le_nodeCount q
    rw [hread3 0 hLpos]
    cases isStar
    · simp only [q, Bool.false_eq_true, ↓reduceIte,
        RE.toPrefixTokens_plus,
        List.getElem_cons_zero, K]
    · simp only [q, ↓reduceIte, RE.star_eq, RE.toPrefixTokens_atom_none,
        RE.toPrefixTokens_plus,
        RE.toPrefixTokens_alt, List.getElem_cons_zero, K]
  have hpeel5 : ∀ (a1 a2 a3 a4 a5 b : RAMProg) (s : RAMState),
      (RAMProg.seq a1 (RAMProg.seq a2 (RAMProg.seq a3
        (RAMProg.seq a4 (RAMProg.seq a5 b))))).exec inp s =
        let r1 := (RAMProg.seq a1 (RAMProg.seq a2 (RAMProg.seq a3
          (RAMProg.seq a4 a5)))).exec inp s
        let r2 := b.exec inp r1.1
        (r2.1, r1.2.1 + r2.2.1, max r1.2.2 r2.2.2) := fun a1 a2 a3 a4 a5 b s ↦ by
    dsimp [-ne_eq, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
    exact Prod.ext rfl (Prod.ext (by simp only [Nat.add_assoc]) (by simp only [max_assoc]))
  have hB_NK : N * K + 1 ≤ inp.baseBound := by
    have := inp.bankLen_le_baseBound 1
    have hbl1 : inp.bankLen 1 = N * K + 1 := by
      have h1 := hspec.2.1
      simpa [inp, RAMInput.bankLen_eq, encodeDBQuery_eq, encodeAdjGraph_eq, N, K] using h1
    omega
  have hB_E : E ≤ inp.baseBound := by
    have := inp.bankLen_le_baseBound 2
    have hbl2 : inp.bankLen 2 = E := by
      have h2 := hspec.2.2.1
      have hEeq : D.toAdjSigmaGraph.toSigmaGraph.edges.card = E := rfl
      rw [hEeq] at h2
      simpa [inp, RAMInput.bankLen_eq, encodeDBQuery_eq, encodeAdjGraph_eq] using h2
    omega
  have hB_L : L ≤ inp.baseBound := by
    have := inp.bankLen_le_baseBound 3
    have hbl3 : inp.bankLen 3 = L := by
      simpa [inp, RAMInput.bankLen_eq, encodeDBQuery_eq] using hlen3
    omega
  have hB_K : K ≤ inp.baseBound := by
    have h1 := inp.read_le_baseBound 0 1
    rw [hread_lt3 0 (by omega), hspec.2.2.2.2.1] at h1; exact h1
  have hB_N : N ≤ inp.baseBound := by
    have h1 := inp.read_le_baseBound 0 0
    rw [hread_lt3 0 (by omega), hspec.2.2.2.1] at h1; exact h1
  have hB_tok : ∀ i, inp.read 3 i ≤ inp.baseBound := fun i ↦ inp.read_le_baseBound 3 i
  set B := inp.baseBound + 10
  -- Phase 1: read N, K and build bank 0 bitmap
  set st01 := (RAMState.init.setReg 0 N).setReg 1 K
  set bmpBody : RAMProg := RAMProg.seqList
    [ .readIn 13 3 (.reg 12)
    , .ite (.binOp .lt (.lit 0) (.reg 13))
        (.ite (.binOp .lt (.reg 13) (.reg 1))
          (.store (.lit 0) (.reg 13) (.lit 1))
          .skip)
        .skip ]
  set BmpInv : ℕ → RAMState → Prop := fun j s ↦
    s.regs 0 = N ∧ s.regs 1 = K ∧
    (∀ b, b ≠ 0 → ∀ a, s.mem b a = 0) ∧
    (∀ c, s.mem 0 c =
      if 1 ≤ c ∧ c < K ∧ ∃ k < j, inp.read 3 k = c then 1 else 0)
  have hBmp := RAMProg.execFor_inv 12 (bmpBody.exec inp) L BmpInv (fun _ ↦ 10) B
    (fun j hj s ⟨hs0, hs1, hmo, hm0⟩ ↦ by
      set tok := inp.read 3 j
      have htok_B : tok ≤ inp.baseBound := hB_tok j
      dsimp [-ne_eq, bmpBody, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
      simp only [RAMState.setReg_regs_self,
        RAMState.setReg_regs_ne _ (by decide : (1 : ℕ) ≠ 13),
        RAMState.setReg_regs_ne _ (by decide : (1 : ℕ) ≠ 12), hs1,
        show inp.read 3 j = tok from rfl]
      by_cases hgt0 : 0 < tok
      · simp only [hgt0, ite_true, show ((1 : ℕ) ≠ 0) = True by decide]
        by_cases hltK : tok < K
        · simp only [hltK, ite_true, show ((1 : ℕ) ≠ 0) = True by decide]
          refine ⟨⟨by simp [hs0], by simp [hs1],
            fun b hb a ↦ by simp [RAMState.setMem_eq, hb, hmo b hb a], fun c ↦ ?_⟩, by omega, ?_⟩
          · simp only [RAMState.setMem_eq, RAMState.setReg_mem, true_and]
            by_cases hct : c = tok
            · subst hct; simp only [↓reduceIte, show 1 ≤ tok by omega, hltK, true_and]
              have hex : ∃ k < j + 1, inp.read 3 k = tok := ⟨j, by omega, rfl⟩
              simp only [hex, ↓reduceIte]
            · simp only [hct, ↓reduceIte, hm0 c]
              refine if_congr ?_ rfl rfl
              refine ⟨fun ⟨h1, h2, k, hk, hkeq⟩ ↦ ⟨h1, h2, k, by omega, hkeq⟩,
                fun ⟨h1, h2, k, hk, hkeq⟩ ↦ ⟨h1, h2, k, ?_, hkeq⟩⟩
              by_cases hkj : k < j
              · exact hkj
              · have : k = j := by omega
                subst this; exact (hct hkeq.symm).elim
          · repeat' first | apply max_le | omega
        · simp only [hltK, ite_false, show ((0 : ℕ) ≠ 0) = False by decide]
          refine ⟨⟨by simp [hs0], by simp [hs1], hmo, fun c ↦ ?_⟩, by omega, ?_⟩
          · simp only [RAMState.setReg_mem]; rw [hm0 c]; congr 1; apply propext
            refine ⟨fun ⟨h1, h2, k, hk, hkeq⟩ ↦ ⟨h1, h2, k, by omega, hkeq⟩,
              fun ⟨h1, h2, k, hk, hkeq⟩ ↦ ⟨h1, h2, k, ?_, hkeq⟩⟩
            by_cases hkj : k < j
            · exact hkj
            · have : k = j := by omega
              subst this; omega
          · repeat' first | apply max_le | omega
      · simp only [hgt0, ite_false, show ((0 : ℕ) ≠ 0) = False by decide]
        refine ⟨⟨by simp [hs0], by simp [hs1], hmo, fun c ↦ ?_⟩, by omega, ?_⟩
        · simp only [RAMState.setReg_mem]; rw [hm0 c]; congr 1; apply propext
          refine ⟨fun ⟨h1, h2, k, hk, hkeq⟩ ↦ ⟨h1, h2, k, by omega, hkeq⟩,
            fun ⟨h1, h2, k, hk, hkeq⟩ ↦ ⟨h1, h2, k, ?_, hkeq⟩⟩
          by_cases hkj : k < j
          · exact hkj
          · have : k = j := by omega
            subst this; omega
        · repeat' first | apply max_le | omega)
    st01 ⟨by simp [st01], by simp [st01], fun _ _ _ ↦ rfl, fun c ↦ by simp [st01, RAMState.init_eq]⟩
  rcases hrBmp : RAMProg.execFor 12 (bmpBody.exec inp) L 0 st01 with ⟨stB, sB, mB⟩
  rw [hrBmp] at hBmp; dsimp only at hBmp
  obtain ⟨⟨hB0, hB1, hBmo, hBm0⟩, hsB_le, hmB_le⟩ := hBmp
  have hActiveB : ∀ c, stB.mem 0 c =
      if h : 1 ≤ c ∧ c < K then
        if (Fintype.equivFin Sym).symm ⟨c - 1, by omega⟩ ∈ r.symSet then 1 else 0
      else 0 := fun c ↦ by
    rw [hBm0 c]
    by_cases hc : 1 ≤ c ∧ c < K
    · simp only [hc, true_and, ↓reduceDIte]
      set a : Sym := (Fintype.equivFin Sym).symm ⟨c - 1, by omega⟩
      have ha_eq : 1 + (Fintype.equivFin Sym a).val = c := by simp [a]; omega
      have hiff : (∃ k < L, inp.read 3 k = c) ↔ a ∈ r.symSet := by
        rw [← htok_mem a, ← ha_eq]
        constructor
        · rintro ⟨k, hk, hkc⟩
          rw [hread3 k hk] at hkc; rw [← hkc]; exact List.getElem_mem _
        · intro hmem
          obtain ⟨k, hk, hkeq⟩ := List.getElem_of_mem hmem
          have hkL : k < L := by rwa [RE.length_toPrefixTokens] at hk
          exact ⟨k, hkL, by rw [hread3 k hkL]; exact hkeq⟩
      by_cases ha : a ∈ r.symSet
      · simp [ha, hiff.mpr ha]
      · simp [ha, show ¬ ∃ k < L, inp.read 3 k = c from fun h ↦ ha (hiff.mp h)]
    · by_cases hc1 : 1 ≤ c
      · have hc2 : ¬ c < K := fun h ↦ hc ⟨hc1, h⟩
        simp [hc2]
      · simp [hc1]
  have hsB_bd : sB ≤ 11 * L := by
    have hsum : (Finset.range L).sum (fun _ ↦ 10) = 10 * L := by simp; ring
    omega
  have hmB_B : mB ≤ B := hmB_le.trans (max_le (by omega) le_rfl)
  -- Phase 2: check `isStar` and branch
  set stTag := (stB.setReg 12 (if isStar then K + 2 else K)).setReg 2 (if isStar then 1 else 0)
  have hPrefixExec :
      let rP := (RAMProg.seq (.readIn 0 0 (.lit 0))
        (RAMProg.seq (.readIn 1 0 (.lit 1))
        (RAMProg.seq (.forRange 12 (.inLen 3) bmpBody)
        (RAMProg.seq (.readIn 12 3 (.lit 0))
          (.assign 2 (.binOp .eq (.reg 12) (.binOp .add (.reg 1) (.lit 2)))))))).exec inp .init
      rP.1 = stTag ∧ 6 ≤ rP.2.1 ∧ rP.2.1 ≤ 10 + sB ∧ rP.2.2 ≤ B := by
    have hbl3 : inp.bankLen 3 = L := by
      simpa [inp, RAMInput.bankLen_eq, encodeDBQuery_eq] using hlen3
    dsimp [-ne_eq, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
    rw [hread_lt3 0 (by omega) 0, hspec.2.2.2.1, hread_lt3 0 (by omega) 1, hspec.2.2.2.2.1, hbl3]
    rw [show (RAMState.init.setReg 0 N).setReg 1 K = st01 from rfl, hrBmp]
    dsimp only
    rw [htok0]
    simp only [RAMState.setReg_regs_self,
      RAMState.setReg_regs_ne _ (by decide : (1 : ℕ) ≠ 12), hB1]
    cases isStar <;> simp only [↓reduceIte, Bool.false_eq_true, show K ≠ K + 2 by omega]
    · refine ⟨rfl, by omega, by omega, ?_⟩
      repeat' first | apply max_le | exact hmB_B | omega
    · refine ⟨rfl, by omega, by omega, ?_⟩
      repeat' first | apply max_le | exact hmB_B | omega
  cases isStar
  · -- Case `isStar = false` (`BTRPQPlus`): scan `u = 0 .. N-1` for active sources
    classical
    set stC0 := stTag.setReg 3 0
    set innerC : RAMProg := RAMProg.seqList
      [ .load 15 (.lit 0) (.reg 14)
      , .ite (.reg 15)
          (RAMProg.seqList
            [ .assign 16 (.binOp .add (.binOp .mul (.reg 12) (.reg 1)) (.reg 14))
            , .readIn 17 1 (.reg 16)
            , .readIn 18 1 (.binOp .add (.reg 16) (.lit 1))
            , .ite (.binOp .lt (.reg 17) (.reg 18))
                (.assign 13 (.lit 1))
                .skip ])
          .skip ]
    set outerU : RAMProg := RAMProg.seqList
      [ .assign 13 (.lit 0)
      , .forRange 14 (.reg 1) innerC
      , .ite (.reg 13)
          (RAMProg.seqList
            [ .store (.lit 1) (.reg 3) (.reg 12)
            , .assign 3 (.binOp .add (.reg 3) (.lit 1)) ])
          .skip ]
    set prefSrcs : ℕ → List ℕ := fun m ↦
      (List.range m).filter fun u ↦ decide (∃ v, D.hasSymEdge r.symSet u v)
    set ScanInv : ℕ → RAMState → Prop := fun m s ↦
      s.regs 0 = N ∧ s.regs 1 = K ∧ s.regs 2 = 0 ∧
      s.regs 3 = (prefSrcs m).length ∧
      (∀ c, s.mem 0 c = stB.mem 0 c) ∧
      (∀ b, b ≠ 0 → b ≠ 1 → ∀ a, s.mem b a = 0) ∧
      (∀ i (hi : i < (prefSrcs m).length), s.mem 1 i = (prefSrcs m)[i])
    have hScan := RAMProg.execFor_inv 12 (outerU.exec inp) N ScanInv
      (fun _ ↦ 15 * K + 17) B
      (fun u hu s ⟨hs0, hs1, hs2, hs3, hsm0, hsmo, hsm1⟩ ↦ by
        have hpref_len : (prefSrcs u).length ≤ u :=
          (List.length_filter_le _ _).trans (by simp)
        set hasElt : ℕ → Prop := fun c ↦
          ∃ a ∈ r.symSet, 1 + (Fintype.equivFin Sym a).val < c ∧
            ∃ v : Fin N, v ∈ D.adj ⟨u, hu⟩ (some a)
        set CInv : ℕ → RAMState → Prop := fun c t ↦
          t.regs 0 = N ∧ t.regs 1 = K ∧ t.regs 2 = 0 ∧
          t.regs 3 = (prefSrcs u).length ∧ t.regs 12 = u ∧
          (t.regs 13 = 0 ∨ t.regs 13 = 1) ∧
          (t.regs 13 = 1 ↔ hasElt c) ∧
          t.mem = s.mem
        have hC := RAMProg.execFor_inv 14 (innerC.exec inp) K CInv (fun _ ↦ 14) B
          (fun c hc t ⟨t0, t1, t2, t3, t12, t13_01, t13_iff, tmem⟩ ↦ by
            have hm0c : t.mem 0 c = stB.mem 0 c := by rw [tmem]; exact hsm0 c
            by_cases hact : ∃ _ : 1 ≤ c ∧
              c < K, (Fintype.equivFin Sym).symm ⟨c - 1, by omega⟩ ∈ r.symSet
            · rcases hact with ⟨⟨hc1, hcK⟩, haS⟩
              set a : Sym := (Fintype.equivFin Sym).symm ⟨c - 1, by omega⟩
              have ha_code : 1 + (Fintype.equivFin Sym a).val = c := by simp [a]; omega
              have hopt : optionCode.symm ⟨c, hc⟩ = some a := by
                apply optionCode.injective
                rw [Equiv.apply_symm_apply]
                exact Fin.ext (by dsimp only; rw [optionCode_some]; omega)
              have hact_val : t.mem 0 c = 1 := by
                rw [hm0c, hActiveB c]; simp [hc1, hcK, show (Fintype.equivFin Sym).symm ⟨c -
                  1, by omega⟩ = a from rfl, haS]
              set slot := u * K + c
              have hslot_lt : slot < N * K := by
                calc u * K + c < u * K + K := by omega
                  _ = (u + 1) * K := by ring
                  _ ≤ N * K := Nat.mul_le_mul_right K hu
              set sOff := (encodeAdjGraph D.toAdjSigmaGraph).read 1 slot
              set eOff := (encodeAdjGraph D.toAdjSigmaGraph).read 1 (slot + 1)
              have hs_B : sOff ≤ inp.baseBound := by
                dsimp only [sOff]; rw [← hread_lt3 1 (by omega)]; exact inp.read_le_baseBound 1 slot
              have he_B : eOff ≤ inp.baseBound := by
                dsimp only [eOff]; rw [← hread_lt3 1 (by omega)]
                exact inp.read_le_baseBound 1 (slot + 1)
              have hle_se : sOff ≤ eOff := hspec.2.2.2.2.2.2.2.2.1 slot hslot_lt
              have hlen_eq : eOff - sOff = (D.adj ⟨u, hu⟩ (some a)).length := by
                have := hspec.2.2.2.2.2.2.2.2.2.2.1 ⟨u, hu⟩ ⟨c, hc⟩
                dsimp only at this; rw [hopt] at this; exact this
              have hlt_iff : sOff < eOff ↔ ∃ v : Fin N, v ∈ D.adj ⟨u, hu⟩ (some a) := by
                constructor
                · intro hlt
                  have hpos : 0 < (D.adj ⟨u, hu⟩ (some a)).length := by omega
                  exact ⟨(D.adj ⟨u, hu⟩ (some a))[0]'hpos, List.getElem_mem _⟩
                · rintro ⟨v, hv⟩
                  have hpos : 0 < (D.adj ⟨u, hu⟩ (some a)).length := List.length_pos_of_mem hv
                  omega
              dsimp [-ne_eq, innerC, RAMProg.exec_ite, RAMProg.exec_forRange,
                RAMProg.exec_whileFuel]
              simp only [RAMState.setReg_regs_self, hact_val,
                show ((1 : ℕ) ≠ 0) = True by decide, ite_true,
                RAMState.setReg_regs_ne _ (by decide : (12 : ℕ) ≠ 15),
                RAMState.setReg_regs_ne _ (by decide : (12 : ℕ) ≠ 14),
                RAMState.setReg_regs_ne _ (by decide : (1 : ℕ) ≠ 15),
                RAMState.setReg_regs_ne _ (by decide : (1 : ℕ) ≠ 14),
                RAMState.setReg_regs_ne _ (by decide : (14 : ℕ) ≠ 15),
                RAMState.setReg_regs_ne _ (by decide : (16 : ℕ) ≠ 17),
                RAMState.setReg_regs_ne _ (by decide : (17 : ℕ) ≠ 18),
                t12, t1, hread_lt3 1 (by omega),
                show (encodeAdjGraph D.toAdjSigmaGraph).read 1 (u * K + c) = sOff from rfl,
                show (encodeAdjGraph D.toAdjSigmaGraph).read 1 (u * K + c + 1) = eOff from rfl]
              have huK : u * K ≤ N * K := Nat.mul_le_mul_right K (Nat.le_of_lt hu)
              by_cases hlt : sOff < eOff
              · simp only [hlt, ite_true, show ((1 : ℕ) ≠ 0) = True by decide]
                refine ⟨⟨by simp [t0], by simp [t1], by simp [t2], by simp [t3], by simp [t12],
                  Or.inr (by simp), ?_, by simp [tmem]⟩, by omega, ?_⟩
                · simp only [RAMState.setReg_regs_self, true_iff]
                  obtain ⟨v, hv⟩ := hlt_iff.mp hlt
                  exact ⟨a, haS, by omega, v, hv⟩
                · repeat' first | apply max_le | omega
              · simp only [hlt, ite_false, show ((0 : ℕ) ≠ 0) = False by decide]
                refine ⟨⟨by simp [t0], by simp [t1], by simp [t2], by simp [t3], by simp [t12],
                  by simpa using t13_01, ?_, by simp [tmem]⟩, by omega, ?_⟩
                · simp only [RAMState.setReg_regs_ne _ (by decide : (13 : ℕ) ≠ 18),
                    RAMState.setReg_regs_ne _ (by decide : (13 : ℕ) ≠ 17),
                    RAMState.setReg_regs_ne _ (by decide : (13 : ℕ) ≠ 16),
                    RAMState.setReg_regs_ne _ (by decide : (13 : ℕ) ≠ 15),
                    RAMState.setReg_regs_ne _ (by decide : (13 : ℕ) ≠ 14), t13_iff]
                  constructor
                  · rintro ⟨b, hbS, hblt, v, hv⟩; exact ⟨b, hbS, by omega, v, hv⟩
                  · rintro ⟨b, hbS, hblt, v, hv⟩
                    by_cases hbl : 1 + (Fintype.equivFin Sym b).val < c
                    · exact ⟨b, hbS, hbl, v, hv⟩
                    · have hcode : 1 + (Fintype.equivFin Sym b).val = c := by omega
                      have hba : b = a := (Fintype.equivFin Sym).injective (Fin.ext (by omega))
                      subst hba; exact (hlt (hlt_iff.mpr ⟨v, hv⟩)).elim
                · repeat' first | apply max_le | omega
            · have hact_val : t.mem 0 c = 0 := by
                rw [hm0c, hActiveB c]; split_ifs with h1' h2'
                · exact (hact ⟨h1', h2'⟩).elim
                · rfl
                · rfl
              dsimp [-ne_eq, innerC, RAMProg.exec_ite, RAMProg.exec_forRange,
                RAMProg.exec_whileFuel]
              simp only [RAMState.setReg_regs_self, hact_val,
                show ((0 : ℕ) ≠ 0) = False by decide, ite_false]
              refine ⟨⟨by simp [t0], by simp [t1], by simp [t2], by simp [t3], by simp [t12],
                by simpa using t13_01, ?_, by simp [tmem]⟩, by omega, ?_⟩
              · simp only [RAMState.setReg_regs_ne _ (by decide : (13 : ℕ) ≠ 15),
                  RAMState.setReg_regs_ne _ (by decide : (13 : ℕ) ≠ 14), t13_iff]
                constructor
                · rintro ⟨b, hbS, hblt, v, hv⟩; exact ⟨b, hbS, by omega, v, hv⟩
                · rintro ⟨b, hbS, hblt, v, hv⟩
                  by_cases hbl : 1 + (Fintype.equivFin Sym b).val < c
                  · exact ⟨b, hbS, hbl, v, hv⟩
                  · have hcode : 1 + (Fintype.equivFin Sym b).val = c := by omega
                    have hb_eq : (Fintype.equivFin Sym).symm ⟨c - 1, by omega⟩ = b := by
                      apply (Fintype.equivFin Sym).injective; apply Fin.ext; simp; omega
                    exact (hact ⟨⟨by omega, hc⟩, by rwa [hb_eq]⟩).elim
              · repeat' first | apply max_le | omega)
          ((s.setReg 12 u).setReg 13 0)
          ⟨by simp [hs0], by simp [hs1], by simp [hs2], by simp [hs3], by simp, Or.inl (by simp),
            by simp [hasElt], rfl⟩
        rcases hrC : RAMProg.execFor 14 (innerC.exec inp) K 0 ((s.setReg 12 u).setReg 13 0)
          with ⟨sC, sCs, mC⟩
        rw [hrC] at hC; dsimp only at hC
        obtain ⟨⟨hC0, hC1, hC2, hC3, hC12, hC13_01, hC13_iff, hCmem⟩, hsC_le, hmC_le⟩ := hC
        have hEdge_iff : sC.regs 13 = 1 ↔ ∃ v, D.hasSymEdge r.symSet u v := by
          rw [hC13_iff]
          constructor
          · rintro ⟨a, haS, _, v, hv⟩; exact ⟨v.val, hu, v.isLt, a, haS, hv⟩
          · rintro ⟨v, _, hv, a, haS, hadj⟩
            exact ⟨a, haS, by have := (Fintype.equivFin Sym a).isLt; omega, ⟨v, hv⟩, hadj⟩
        have hpref_succ : prefSrcs (u + 1) =
            if ∃ v, D.hasSymEdge r.symSet u v then prefSrcs u ++ [u] else prefSrcs u := by
          dsimp only [prefSrcs]
          rw [List.range_succ, List.filter_append, List.filter_cons, List.filter_nil]
          by_cases he : ∃ v, D.hasSymEdge r.symSet u v
          · simp [he]
          · simp [he]
        set r1 := (RAMProg.ite (.reg 13)
          (RAMProg.seqList [.store (.lit 1) (.reg 3) (.reg 12),
            .assign 3 (.binOp .add (.reg 3) (.lit 1))]) .skip).exec inp sC
        have hpeelU : ∃ sU, outerU.exec inp (s.setReg 12 u) =
            (r1.1, sU, max 0 (max (max K mC) r1.2.2)) ∧
            sU ≤ 4 + sCs + r1.2.1 := by
          have hseq : ∀ p q st0, (RAMProg.seq p q).exec inp st0 =
              let a := p.exec inp st0; let b := q.exec inp a.1
              (b.1, a.2.1 + b.2.1, max a.2.2 b.2.2) := fun _ _ _ ↦ rfl
          have hassign : ∀ r e st0, (RAMProg.assign r e).exec inp st0 =
              (st0.setReg r (e.eval inp st0.regs), 1 + e.ops, e.maxVal inp st0.regs) :=
            fun _ _ _ ↦ rfl
          have hfor : ∀ r e b st0, (RAMProg.forRange r e b).exec inp st0 =
              let res := RAMProg.execFor r (b.exec inp) (e.eval inp st0.regs) 0 st0
              (res.1, 1 + e.ops + res.2.1, max (e.maxVal inp st0.regs) res.2.2) :=
            fun _ _ _ _ ↦ rfl
          have hdefU : outerU =
              RAMProg.seq (.assign 13 (.lit 0))
                (RAMProg.seq (.forRange 14 (.reg 1) innerC)
                  (.ite (.reg 13)
                    (RAMProg.seqList
                      [ .store (.lit 1) (.reg 3) (.reg 12)
                      , .assign 3 (.binOp .add (.reg 3) (.lit 1)) ])
                    .skip)) := rfl
          rw [hdefU, hseq, hassign]
          dsimp only [RAMExpr.eval_lit, RAMExpr.ops_lit, RAMExpr.maxVal_lit]
          rw [hseq, hfor]
          dsimp only [RAMExpr.eval_reg, RAMExpr.ops_reg, RAMExpr.maxVal_reg]
          simp only [RAMState.setReg_regs_ne _ (by decide : (1 : ℕ) ≠ 13),
            RAMState.setReg_regs_ne _ (by decide : (1 : ℕ) ≠ 12), hs1, hrC]
          rw [show (RAMProg.ite (.reg 13)
            (RAMProg.seqList [.store (.lit 1) (.reg 3) (.reg 12),
              .assign 3 (.binOp .add (.reg 3) (.lit 1))]) .skip).exec inp sC = r1 from rfl]
          exact ⟨_, rfl, by omega⟩
        rcases hpeelU with ⟨sU, hpeelU_eq, hsU_le⟩
        rw [hpeelU_eq]; dsimp only [r1] at hsU_le ⊢
        have hsumC : (Finset.range K).sum (fun _ ↦ 14) = 14 * K := by simp; ring
        have hmC_B : mC ≤ B := hmC_le.trans (max_le (by omega) le_rfl)
        rcases hC13_01 with h13z | h13o
        · have hno : ¬ ∃ v, D.hasSymEdge r.symSet u v := fun h ↦ by
            have := hEdge_iff.mpr h; omega
          dsimp [-ne_eq, RAMProg.exec_ite, RAMProg.exec_forRange,
            RAMProg.exec_whileFuel] at hsU_le ⊢
          simp only [h13z, show ((0 : ℕ) ≠ 0) = False by decide, ite_false] at hsU_le ⊢
          refine ⟨⟨hC0, hC1, hC2, by rw [hpref_succ]; simp [hno, hC3],
            fun c ↦ by rw [hCmem]; exact hsm0 c,
              fun b hb0 hb1 a ↦ by rw [hCmem]; exact hsmo b hb0 hb1 a,
            fun i hi ↦ by
              simp only [hpref_succ, hno, ↓reduceIte] at hi ⊢
              rw [hCmem]; exact hsm1 i hi⟩, by omega, ?_⟩
          repeat' first | apply max_le | exact hmC_B | omega
        · have hyes : ∃ v, D.hasSymEdge r.symSet u v := hEdge_iff.mp h13o
          dsimp [-ne_eq, RAMProg.exec_ite, RAMProg.exec_forRange,
            RAMProg.exec_whileFuel] at hsU_le ⊢
          simp only [h13o, show ((1 : ℕ) ≠ 0) = True by decide, ite_true,
            hC3, hC12] at hsU_le ⊢
          refine ⟨⟨by simp [hC0], by simp [hC1], by simp [hC2],
            by rw [hpref_succ]; simp [hyes],
            fun c ↦ by simp [RAMState.setMem_eq, hCmem, hsm0 c],
            fun b hb0 hb1 a ↦ by simp [RAMState.setMem_eq, hb1, hCmem, hsmo b hb0 hb1 a],
            fun i hi ↦ by
              simp only [hpref_succ, hyes, ↓reduceIte] at hi ⊢
              simp only [List.length_append, List.length_singleton] at hi
              by_cases hlt : i < (prefSrcs u).length
              · rw [List.getElem_append_left hlt]
                simp [RAMState.setMem_eq, show i ≠ (prefSrcs u).length by omega, hCmem, hsm1 i hlt]
              · have hieq : i = (prefSrcs u).length := by omega
                subst hieq; simp [RAMState.setMem_eq]⟩, by omega, ?_⟩
          repeat' first | apply max_le | exact hmC_B | omega)
      stC0 ⟨by simp [stC0, stTag, hB0], by simp [stC0, stTag, hB1], by simp [stC0, stTag],
        by simp [stC0, prefSrcs], fun _ ↦ rfl, fun b hb0 _ a ↦ hBmo b hb0 a,
        fun i hi ↦ by simp [prefSrcs] at hi⟩
    rcases hrSc : RAMProg.execFor 12 (outerU.exec inp) N 0 stC0 with ⟨stS, sS, mS⟩
    rw [hrSc] at hScan; dsimp only at hScan
    obtain ⟨⟨hS0, hS1, hS2, hS3, hSm0, hSmo, hSm1⟩, hsS_le, hmS_le⟩ := hScan
    have hmS_B : mS ≤ B := hmS_le.trans (max_le (by omega) le_rfl)
    have hstTag_eq : stTag = (stB.setReg 12 K).setReg 2 0 := by simp [stTag]
    have hFull : (btrpqPrepProg.exec inp .init).1 = (stS.setReg 4 0).setReg 5 0 ∧
        8 ≤ (btrpqPrepProg.exec inp .init).2.1 ∧
        (btrpqPrepProg.exec inp .init).2.1 ≤ (10 + sB) + (8 + sS) ∧
        (btrpqPrepProg.exec inp .init).2.2 ≤ B := by
      set pPrefix := RAMProg.seq (.readIn 0 0 (.lit 0))
        (RAMProg.seq (.readIn 1 0 (.lit 1))
        (RAMProg.seq (.forRange 12 (.inLen 3) bmpBody)
        (RAMProg.seq (.readIn 12 3 (.lit 0))
          (.assign 2 (.binOp .eq (.reg 12) (.binOp .add (.reg 1) (.lit 2)))))))
      rcases hrP : pPrefix.exec inp .init with ⟨stP, sP, mP⟩
      rw [hrP] at hPrefixExec; dsimp only at hPrefixExec
      obtain ⟨hstP_eq, hsP_ge, hsP_le, hmP_B⟩ := hPrefixExec
      have htop : btrpqPrepProg.exec inp .init =
          let r2 := (RAMProg.seq (.ite (.reg 2) (.assign 3 (.reg 0))
            (RAMProg.seq (.assign 3 (.lit 0)) (.forRange 12 (.reg 0) outerU)))
            (RAMProg.seq (.assign 4 (.lit 0)) (.assign 5 (.lit 0)))).exec inp stP
          (r2.1, sP + r2.2.1, max mP r2.2.2) := by
        have hdef : btrpqPrepProg =
            RAMProg.seq (.readIn 0 0 (.lit 0))
              (RAMProg.seq (.readIn 1 0 (.lit 1))
                (RAMProg.seq (.forRange 12 (.inLen 3) bmpBody)
                  (RAMProg.seq (.readIn 12 3 (.lit 0))
                    (RAMProg.seq (.assign 2 (.binOp .eq (.reg 12) (.binOp .add (.reg 1) (.lit 2))))
                      (RAMProg.seq (.ite (.reg 2) (.assign 3 (.reg 0))
                        (RAMProg.seq (.assign 3 (.lit 0)) (.forRange 12 (.reg 0) outerU)))
                        (RAMProg.seq (.assign 4 (.lit 0)) (.assign 5 (.lit 0)))))))) := rfl
        rw [hdef, hpeel5]
        change let r1 := pPrefix.exec inp .init; _
        rw [hrP]
      rw [htop]; dsimp only
      rw [hstP_eq, hstTag_eq]
      have hseq : ∀ p q st0, (RAMProg.seq p q).exec inp st0 =
          let a := p.exec inp st0; let b := q.exec inp a.1
          (b.1, a.2.1 + b.2.1, max a.2.2 b.2.2) := fun _ _ _ ↦ rfl
      have hite : ∀ c p q st0, (RAMProg.ite c p q).exec inp st0 =
          let r := if c.eval inp st0.regs ≠ 0 then p.exec inp st0 else q.exec inp st0
          (r.1, 1 + c.ops + r.2.1, max (c.maxVal inp st0.regs) r.2.2) := fun _ _ _ _ ↦ rfl
      have hassign : ∀ r e st0, (RAMProg.assign r e).exec inp st0 =
          (st0.setReg r (e.eval inp st0.regs), 1 + e.ops, e.maxVal inp st0.regs) :=
        fun _ _ _ ↦ rfl
      have hfor : ∀ r e b st0, (RAMProg.forRange r e b).exec inp st0 =
          let res := RAMProg.execFor r (b.exec inp) (e.eval inp st0.regs) 0 st0
          (res.1, 1 + e.ops + res.2.1, max (e.maxVal inp st0.regs) res.2.2) :=
        fun _ _ _ _ ↦ rfl
      have hbranch : (RAMProg.ite (.reg 2) (.assign 3 (.reg 0))
            (RAMProg.seq (.assign 3 (.lit 0)) (.forRange 12 (.reg 0) outerU))).exec inp
            ((stB.setReg 12 K).setReg 2 0) =
          (stS, 1 + (1 + (1 + sS)), max 0 (max 0 (max N mS))) := by
        rw [hite]; dsimp [-ne_eq, -RAMProg.exec_seq]
        simp only [RAMState.setReg_regs_self, show ((0 : ℕ) ≠ 0) = False by decide, ite_false]
        rw [hseq, hassign]; dsimp [-ne_eq, -RAMProg.exec_seq]
        rw [hfor]; dsimp [-ne_eq, -RAMProg.exec_seq]
        simp only [RAMState.setReg_regs_ne _ (by decide : (0 : ℕ) ≠ 3),
          RAMState.setReg_regs_ne _ (by decide : (0 : ℕ) ≠ 2),
          RAMState.setReg_regs_ne _ (by decide : (0 : ℕ) ≠ 12), hB0]
        have hstC0_eq : ((stB.setReg 12 K).setReg 2 0).setReg 3 0 = stC0 := by
          simp [stC0, hstTag_eq]
        rw [hstC0_eq, hrSc]
      have hfin : (RAMProg.seq (.assign 4 (.lit 0)) (.assign 5 (.lit 0))).exec inp stS =
          ((stS.setReg 4 0).setReg 5 0, 1 + 1, max 0 0) := rfl
      have htail : (RAMProg.seq (.ite (.reg 2) (.assign 3 (.reg 0))
            (RAMProg.seq (.assign 3 (.lit 0)) (.forRange 12 (.reg 0) outerU)))
            (RAMProg.seq (.assign 4 (.lit 0)) (.assign 5 (.lit 0)))).exec inp
            ((stB.setReg 12 K).setReg 2 0) =
          ((stS.setReg 4 0).setReg 5 0, 1 + (1 + (1 + sS)) + (1 + 1),
            max (max 0 (max 0 (max N mS))) (max 0 0)) := by
        rw [hseq, hbranch]; dsimp only; rw [hfin]
      rw [htail]; dsimp only
      refine ⟨rfl, by omega, by omega, ?_⟩
      repeat' first | apply max_le | exact hmP_B | exact hmS_B | omega
    rcases hPrep : btrpqPrepProg.exec inp .init with ⟨stF, sF, mF⟩
    rw [hPrep] at hFull; dsimp only at hFull
    obtain ⟨hstF_eq, hsF_ge, hsF_le, hmF_le⟩ := hFull
    have hsumS : (Finset.range N).sum (fun _ ↦ 15 * K + 17) = N * (15 * K + 17) := by simp
    have hstep_bd : sF ≤ 12 * L + (15 * K + 18) * N + 30 := by
      have : N + N * (15 * K + 17) = (15 * K + 18) * N := by ring
      omega
    have hB_sq : B ≤ (inp.baseBound + (1 + sF) + 2) ^ 2 := by
      set Z := inp.baseBound + (1 + sF) + 2
      have hBZ : B ≤ Z := by omega
      have : Z ≤ Z * Z := by nlinarith
      exact hBZ.trans (by simpa [sq] using this)
    have hPrefEq : prefSrcs N = btrpqActiveSrcs D r.symSet false := rfl
    dsimp only
    rw [hPrep]; dsimp only
    rw [hstF_eq]
    refine ⟨⟨by simp [hS0, N], by simp [hS1, K], by simp [hS2], by simp [hS3, hPrefEq],
      by simp, Or.inl (by simp),
      fun c ↦ by simp only [RAMState.setReg_mem, hSm0 c, hActiveB c]; rfl,
      fun _ i hi ↦ by simpa [hPrefEq] using hSm1 i (by simpa [hPrefEq] using hi),
      fun v ↦ by simp [hSmo 2 (by decide) (by decide) v],
      List.nodup_nil, List.Pairwise.nil, fun _ u v ↦ by simp, fun h ↦ by simp at h⟩,
      by simpa [L, K, N] using hstep_bd, hmF_le.trans hB_sq⟩
  · -- Case `isStar = true` (`BTRPQStar`): `O(|q|)` steps, zero graph scan!
    have hstTag_eq : stTag = (stB.setReg 12 (K + 2)).setReg 2 1 := by simp [stTag]
    have hstTag2 : stTag.regs 2 = 1 := by rw [hstTag_eq]; rfl
    have hstTag0 : stTag.regs 0 = N := by rw [hstTag_eq]; simp [hB0]
    have hFull : (btrpqPrepProg.exec inp .init).1 = ((stTag.setReg 3 N).setReg 4 0).setReg 5 0 ∧
        8 ≤ (btrpqPrepProg.exec inp .init).2.1 ∧
        (btrpqPrepProg.exec inp .init).2.1 ≤ (10 + sB) + 8 ∧
        (btrpqPrepProg.exec inp .init).2.2 ≤ B := by
      set pPrefix := RAMProg.seq (.readIn 0 0 (.lit 0))
        (RAMProg.seq (.readIn 1 0 (.lit 1))
        (RAMProg.seq (.forRange 12 (.inLen 3) bmpBody)
        (RAMProg.seq (.readIn 12 3 (.lit 0))
          (.assign 2 (.binOp .eq (.reg 12) (.binOp .add (.reg 1) (.lit 2)))))))
      rcases hrP : pPrefix.exec inp .init with ⟨stP, sP, mP⟩
      rw [hrP] at hPrefixExec; dsimp only at hPrefixExec
      obtain ⟨hstP_eq, hsP_ge, hsP_le, hmP_B⟩ := hPrefixExec
      have hite_true : ∀ (p q : RAMProg) (st0 : RAMState), st0.regs 2 = 1 →
          (RAMProg.ite (.reg 2) p q).exec inp st0 =
            let r := p.exec inp st0
            (r.1, 1 + r.2.1, max 1 r.2.2) := by
        intro p q st0 h2
        change let r := if st0.regs 2 ≠ 0 then p.exec inp st0 else q.exec inp st0
          (r.1, 1 + 0 + r.2.1, max (st0.regs 2) r.2.2) = _
        simp only [h2, show ((1 : ℕ) ≠ 0) = True by decide, ite_true, Nat.add_zero]
      have hassign : ∀ r e st0, (RAMProg.assign r e).exec inp st0 =
          (st0.setReg r (e.eval inp st0.regs), 1 + e.ops, e.maxVal inp st0.regs) :=
        fun _ _ _ ↦ rfl
      have htop : ∀ (pElse : RAMProg),
          (RAMProg.seq (.ite (.reg 2) (.assign 3 (.reg 0)) pElse)
            (RAMProg.seq (.assign 4 (.lit 0)) (.assign 5 (.lit 0)))).exec inp stTag =
          (((stTag.setReg 3 N).setReg 4 0).setReg 5 0, 1 + 1 + (1 + 1),
            max (max 1 N) (max 0 0)) := by
        intro pElse
        change let a := (RAMProg.ite (.reg 2) (.assign 3 (.reg 0)) pElse).exec inp stTag
          let b := (RAMProg.seq (.assign 4 (.lit 0)) (.assign 5 (.lit 0))).exec inp a.1
          (b.1, a.2.1 + b.2.1, max a.2.2 b.2.2) = _
        rw [hite_true _ _ _ hstTag2, hassign]
        dsimp only [RAMExpr.eval_reg, RAMExpr.ops_reg, RAMExpr.maxVal_reg]
        rw [hstTag0]
        rfl
      have hfull_eq : btrpqPrepProg.exec inp .init =
          (((stTag.setReg 3 N).setReg 4 0).setReg 5 0, sP + (1 + 1 + (1 + 1)),
            max mP (max (max 1 N) (max 0 0))) := by
        have hdef : ∃ pElse : RAMProg, btrpqPrepProg =
            RAMProg.seq (.readIn 0 0 (.lit 0))
              (RAMProg.seq (.readIn 1 0 (.lit 1))
                (RAMProg.seq (.forRange 12 (.inLen 3) bmpBody)
                  (RAMProg.seq (.readIn 12 3 (.lit 0))
                    (RAMProg.seq (.assign 2 (.binOp .eq (.reg 12) (.binOp .add (.reg 1) (.lit 2))))
                      (RAMProg.seq (.ite (.reg 2) (.assign 3 (.reg 0)) pElse)
                        (RAMProg.seq (.assign 4 (.lit 0)) (.assign 5 (.lit 0)))))))) :=
          ⟨_, rfl⟩
        rcases hdef with ⟨pElse, hdef⟩
        rw [hdef, hpeel5]
        change let r1 := pPrefix.exec inp .init; _
        rw [hrP]; dsimp only
        rw [hstP_eq, htop]
      rw [hfull_eq]; dsimp only
      refine ⟨rfl, by omega, by omega, ?_⟩
      repeat' first | apply max_le | exact hmP_B | omega
    rcases hPrep : btrpqPrepProg.exec inp .init with ⟨stF, sF, mF⟩
    rw [hPrep] at hFull; dsimp only at hFull
    obtain ⟨hstF_eq, hsF_ge, hsF_le, hmF_le⟩ := hFull
    have hB_sq : B ≤ (inp.baseBound + (1 + sF) + 2) ^ 2 := by
      set Z := inp.baseBound + (1 + sF) + 2
      have hBZ : B ≤ Z := by omega
      have : Z ≤ Z * Z := by nlinarith
      exact hBZ.trans (by simpa [sq] using this)
    dsimp only
    rw [hPrep]; dsimp only
    rw [hstF_eq]
    refine ⟨⟨by simp [stTag, hB0, N], by simp [stTag, hB1, K], by simp [stTag],
      by simp [btrpqActiveSrcs, N], by simp, Or.inl (by simp),
      fun c ↦ by simp only [RAMState.setReg_mem, stTag, hActiveB c]; rfl,
      fun h ↦ by simp at h,
      fun v ↦ by simp [stTag, hBmo 2 (by decide) v],
      List.nodup_nil, List.Pairwise.nil, fun _ u v ↦ by simp, fun h ↦ by simp at h⟩,
      by dsimp only [L] at hsB_bd; simp only [↓reduceIte]; omega,
      hmF_le.trans hB_sq⟩


end

end Papers.arxiv_2101_01945
