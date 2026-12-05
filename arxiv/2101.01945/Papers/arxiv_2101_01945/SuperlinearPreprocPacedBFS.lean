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

public import Papers.arxiv_2101_01945.SuperlinearPreprocDP
public import Papers.arxiv_2101_01945.RAMEnum

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 7.1 Support: Paced-BFS `O(|V_D|)`-Delay Enumeration Engine
Implements the shared enumeration routine `pacedBFSNext` used by both **Theorem 7.1** (sorted)
and **Corollary 7.3** (unsorted):
- Given the product CSR graph `G` (banks `1, 2`), SCC map `comp` (bank `19`), and precomputed
  SCC prefix lists `Z[c]` (banks `26, 27`) of size `min K |sccTargets c|` where
  `K * max 1 N ≥ 2 * V + M + 1`:
- Rows with `|Z[c]| = 0` are skipped in `O(1)` per row (`O(N)` total per `next` call).
- Rows with `0 < |Z[c]| < K` emit directly from `Z[c]` in `O(1)` per pair.
- Rows with `|Z[c]| = K` emit the `K` items of `Z[c]` while pacing a full BFS from `(curU, 0)`
  at `max 1 N` micro-steps per output (completing the BFS in `≤ 2V + M < K * max 1 N` micro-steps),
  then scan `T[0 .. N)` in `O(N)` per output to emit remaining targets not in `Z[c]`.
-/
namespace Papers.arxiv_2101_01945
public section
/-! ### 1. Paced-BFS Enumeration Programs -/
/-- One micro-step of incremental BFS on CSR graph `G` (banks `1, 2`, vertex count `r4 = V`,
NFA state count `r3 = Q`, timestamp `r9 + 1 = curU + 1`), using `bfsVis` (bank `28`),
`bfsQ` (bank `29`), `T` (bank `30`), and cursor registers `r14..r18`. Scratch: `r30..r32`. -/
@[expose] def bfsMicroStepProg : RAMProg :=
  .ite (.binOp .lt (.reg 16) (.reg 4))
    (.ite (.binOp .lt (.reg 17) (.reg 18))
      (RAMProg.seqList
        [ .load 30 (.lit 2) (.reg 17)
        , .assign 17 (.binOp .add (.reg 17) (.lit 1))
        , .load 31 (.lit 28) (.reg 30)
        , .ite (.binOp .eq (.reg 31) (.binOp .add (.reg 9) (.lit 1)))
            .skip
            (RAMProg.seqList
              [ .store (.lit 28) (.reg 30) (.binOp .add (.reg 9) (.lit 1))
              , .store (.lit 29) (.reg 15) (.reg 30)
              , .assign 15 (.binOp .add (.reg 15) (.lit 1))
              , .assign 32 (.binOp .mod (.reg 30) (.reg 3))
              , .ite (.binOp .eq (.reg 32) (.lit 1))
                  (.store (.lit 30) (.binOp .div (.reg 30) (.reg 3))
                    (.binOp .add (.reg 9) (.lit 1)))
                  .skip ]) ])
      (.assign 16 (.reg 4)))
    (.ite (.binOp .lt (.reg 14) (.reg 15))
      (RAMProg.seqList
        [ .load 30 (.lit 29) (.reg 14)
        , .assign 14 (.binOp .add (.reg 14) (.lit 1))
        , .assign 16 (.reg 30)
        , .load 17 (.lit 1) (.reg 30)
        , .load 18 (.lit 1) (.binOp .add (.reg 30) (.lit 1)) ])
      .skip)
theorem bfsMicroStepProg_eq :
    bfsMicroStepProg =
      .ite (.binOp .lt (.reg 16) (.reg 4))
        (.ite (.binOp .lt (.reg 17) (.reg 18))
          (RAMProg.seqList
            [ .load 30 (.lit 2) (.reg 17)
            , .assign 17 (.binOp .add (.reg 17) (.lit 1))
            , .load 31 (.lit 28) (.reg 30)
            , .ite (.binOp .eq (.reg 31) (.binOp .add (.reg 9) (.lit 1)))
                .skip
                (RAMProg.seqList
                  [ .store (.lit 28) (.reg 30) (.binOp .add (.reg 9) (.lit 1))
                  , .store (.lit 29) (.reg 15) (.reg 30)
                  , .assign 15 (.binOp .add (.reg 15) (.lit 1))
                  , .assign 32 (.binOp .mod (.reg 30) (.reg 3))
                  , .ite (.binOp .eq (.reg 32) (.lit 1))
                      (.store (.lit 30) (.binOp .div (.reg 30) (.reg 3))
                        (.binOp .add (.reg 9) (.lit 1)))
                      .skip ]) ])
          (.assign 16 (.reg 4)))
        (.ite (.binOp .lt (.reg 14) (.reg 15))
          (RAMProg.seqList
            [ .load 30 (.lit 29) (.reg 14)
            , .assign 14 (.binOp .add (.reg 14) (.lit 1))
            , .assign 16 (.reg 30)
            , .load 17 (.lit 1) (.reg 30)
            , .load 18 (.lit 1) (.binOp .add (.reg 30) (.lit 1)) ])
          .skip) := rfl
/-- Stage A body: check whether `scanIdx` (`r19`) is a newly reached target (`T[scanIdx] = curU+1`
and `inZ[scanIdx] ≠ curU+1`), emitting `(curU, scanIdx)` if so, and increment `r19`. -/
@[expose] def pacedStageABody : RAMProg :=
  RAMProg.seqList
    [ .load 30 (.lit 30) (.reg 19)
    , .load 31 (.lit 31) (.reg 19)
    , .ite (.binOp .eq (.reg 30) (.binOp .add (.reg 9) (.lit 1)))
        (.ite (.binOp .eq (.reg 31) (.binOp .add (.reg 9) (.lit 1)))
          .skip
          (RAMProg.seqList
            [ .assign 20 (.lit 1)
            , .assign 21 (.reg 9)
            , .assign 22 (.reg 19) ]))
        .skip
    , .assign 19 (.binOp .add (.reg 19) (.lit 1)) ]
/-- Stage A: if `mode = 3`, scan `r19 ∈ [0 .. N)` for the next unemitted target; if none remains,
advance `curU` and reset `mode := 0`. -/
@[expose] def pacedStageAProg : RAMProg :=
  .ite (.binOp .eq (.reg 10) (.lit 3))
    (RAMProg.seqList
      [ .whileFuel (.reg 0)
          (.binOp .and (.binOp .eq (.reg 20) (.lit 0)) (.binOp .lt (.reg 19) (.reg 0)))
          pacedStageABody
      , .ite (.binOp .eq (.reg 20) (.lit 0))
          (RAMProg.seqList
            [ .assign 9 (.binOp .add (.reg 9) (.lit 1))
            , .assign 10 (.lit 0) ])
          .skip ])
    .skip
/-- Stage B body: inspect row `curU` (`r9`); skip if `Z[comp[curU*Q]]` is empty, else enter
`mode = 1` (if `zLen < K`) or initialize paced BFS and enter `mode = 2` (if `zLen = K`). -/
@[expose] def pacedStageBBody : RAMProg :=
  RAMProg.seqList
    [ .assign 30 (.binOp .mul (.reg 9) (.reg 3))
    , .load 31 (.lit 19) (.reg 30)
    , .load 11 (.lit 26) (.reg 31)
    , .load 32 (.lit 26) (.binOp .add (.reg 31) (.lit 1))
    , .assign 12 (.binOp .sub (.reg 32) (.reg 11))
    , .ite (.binOp .eq (.reg 12) (.lit 0))
        (.assign 9 (.binOp .add (.reg 9) (.lit 1)))
        (RAMProg.seqList
          [ .assign 13 (.lit 0)
          , .ite (.binOp .lt (.reg 12) (.reg 6))
              (.assign 10 (.lit 1))
              (RAMProg.seqList
                [ .store (.lit 28) (.reg 30) (.binOp .add (.reg 9) (.lit 1))
                , .store (.lit 29) (.lit 0) (.reg 30)
                , .assign 14 (.lit 0)
                , .assign 15 (.lit 1)
                , .assign 16 (.reg 4)
                , .assign 17 (.lit 0)
                , .assign 18 (.lit 0)
                , .assign 10 (.lit 2) ]) ]) ]
theorem pacedStageBBody_eq :
    pacedStageBBody =
      RAMProg.seqList
        [ .assign 30 (.binOp .mul (.reg 9) (.reg 3))
        , .load 31 (.lit 19) (.reg 30)
        , .load 11 (.lit 26) (.reg 31)
        , .load 32 (.lit 26) (.binOp .add (.reg 31) (.lit 1))
        , .assign 12 (.binOp .sub (.reg 32) (.reg 11))
        , .ite (.binOp .eq (.reg 12) (.lit 0))
            (.assign 9 (.binOp .add (.reg 9) (.lit 1)))
            (RAMProg.seqList
              [ .assign 13 (.lit 0)
              , .ite (.binOp .lt (.reg 12) (.reg 6))
                  (.assign 10 (.lit 1))
                  (RAMProg.seqList
                    [ .store (.lit 28) (.reg 30) (.binOp .add (.reg 9) (.lit 1))
                    , .store (.lit 29) (.lit 0) (.reg 30)
                    , .assign 14 (.lit 0)
                    , .assign 15 (.lit 1)
                    , .assign 16 (.reg 4)
                    , .assign 17 (.lit 0)
                    , .assign 18 (.lit 0)
                    , .assign 10 (.lit 2) ]) ]) ] := rfl
/-- Stage B: if `hasItem = 0 ∧ mode = 0`, advance `curU` until finding a non-empty row or `N`. -/
@[expose] def pacedStageBProg : RAMProg :=
  .ite (.binOp .and (.binOp .eq (.reg 20) (.lit 0)) (.binOp .eq (.reg 10) (.lit 0)))
    (.whileFuel (.reg 0)
      (.binOp .and (.binOp .eq (.reg 10) (.lit 0)) (.binOp .lt (.reg 9) (.reg 0)))
      pacedStageBBody)
    .skip
theorem pacedStageBProg_eq :
    pacedStageBProg =
      .ite (.binOp .and (.binOp .eq (.reg 20) (.lit 0)) (.binOp .eq (.reg 10) (.lit 0)))
        (.whileFuel (.reg 0)
          (.binOp .and (.binOp .eq (.reg 10) (.lit 0)) (.binOp .lt (.reg 9) (.reg 0)))
          pacedStageBBody)
        .skip := rfl
/-- Stage C: if `hasItem = 0 ∧ mode = 1`, emit `(curU, zVals[zStart + zIdx])` in `O(1)`. -/
@[expose] def pacedStageCProg : RAMProg :=
  .ite (.binOp .and (.binOp .eq (.reg 20) (.lit 0)) (.binOp .eq (.reg 10) (.lit 1)))
    (RAMProg.seqList
      [ .load 30 (.lit 27) (.binOp .add (.reg 11) (.reg 13))
      , .assign 20 (.lit 1)
      , .assign 21 (.reg 9)
      , .assign 22 (.reg 30)
      , .assign 13 (.binOp .add (.reg 13) (.lit 1))
      , .ite (.binOp .eq (.reg 13) (.reg 12))
          (RAMProg.seqList
            [ .assign 9 (.binOp .add (.reg 9) (.lit 1))
            , .assign 10 (.lit 0) ])
          .skip ])
    .skip
theorem pacedStageCProg_eq :
    pacedStageCProg =
      .ite (.binOp .and (.binOp .eq (.reg 20) (.lit 0)) (.binOp .eq (.reg 10) (.lit 1)))
        (RAMProg.seqList
          [ .load 30 (.lit 27) (.binOp .add (.reg 11) (.reg 13))
          , .assign 20 (.lit 1)
          , .assign 21 (.reg 9)
          , .assign 22 (.reg 30)
          , .assign 13 (.binOp .add (.reg 13) (.lit 1))
          , .ite (.binOp .eq (.reg 13) (.reg 12))
              (RAMProg.seqList
                [ .assign 9 (.binOp .add (.reg 9) (.lit 1))
                , .assign 10 (.lit 0) ])
              .skip ])
        .skip := rfl
/-- Stage D: if `hasItem = 0 ∧ mode = 2`, emit `(curU, zVals[zStart + zIdx])`, mark `inZ`,
run `stepUnit = r8` micro-steps of BFS, and switch to `mode = 3` once `zIdx = K`. -/
@[expose] def pacedStageDProg : RAMProg :=
  .ite (.binOp .and (.binOp .eq (.reg 20) (.lit 0)) (.binOp .eq (.reg 10) (.lit 2)))
    (RAMProg.seqList
      [ .load 30 (.lit 27) (.binOp .add (.reg 11) (.reg 13))
      , .assign 20 (.lit 1)
      , .assign 21 (.reg 9)
      , .assign 22 (.reg 30)
      , .store (.lit 31) (.reg 30) (.binOp .add (.reg 9) (.lit 1))
      , .forRange 35 (.reg 8) bfsMicroStepProg
      , .assign 13 (.binOp .add (.reg 13) (.lit 1))
      , .ite (.binOp .eq (.reg 13) (.reg 6))
          (RAMProg.seqList
            [ .assign 19 (.lit 0)
            , .assign 10 (.lit 3) ])
          .skip ])
    .skip
theorem pacedStageDProg_eq :
    pacedStageDProg =
      .ite (.binOp .and (.binOp .eq (.reg 20) (.lit 0)) (.binOp .eq (.reg 10) (.lit 2)))
        (RAMProg.seqList
          [ .load 30 (.lit 27) (.binOp .add (.reg 11) (.reg 13))
          , .assign 20 (.lit 1)
          , .assign 21 (.reg 9)
          , .assign 22 (.reg 30)
          , .store (.lit 31) (.reg 30) (.binOp .add (.reg 9) (.lit 1))
          , .forRange 35 (.reg 8) bfsMicroStepProg
          , .assign 13 (.binOp .add (.reg 13) (.lit 1))
          , .ite (.binOp .eq (.reg 13) (.reg 6))
              (RAMProg.seqList
                [ .assign 19 (.lit 0)
                , .assign 10 (.lit 3) ])
              .skip ])
        .skip := rfl
/-- Complete `O(max 1 N)`-delay `next` program shared by **Theorem 7.1** and **Corollary 7.3**. -/
@[expose] def pacedBFSNext : RAMProg :=
  RAMProg.seqList
    [ .assign 20 (.lit 0)
    , pacedStageAProg
    , pacedStageBProg
    , pacedStageCProg
    , pacedStageDProg ]
theorem pacedBFSNext_eq :
    pacedBFSNext =
      RAMProg.seqList
        [ .assign 20 (.lit 0)
        , pacedStageAProg
        , pacedStageBProg
        , pacedStageCProg
        , pacedStageDProg ] := rfl
/-! ### 2. Incremental BFS Invariant & Potential Function -/
/-- Exact invariant of the incremental BFS state for source `s = curU * Q` on CSR graph `G`. -/
structure BFSStateInv (G : CSRGraph) (N Q curU : ℕ) (st : RAMState) : Prop where
  hQ : 2 ≤ Q
  hV : G.numVerts = N * Q
  hcurU : curU < N
  hr3 : st.regs 3 = Q
  hr4 : st.regs 4 = G.numVerts
  hr9 : st.regs 9 = curU
  hGoff : ∀ i ≤ G.numVerts, st.mem 1 i = G.off i
  hGdst : ∀ p < G.numEdges, st.mem 2 p = G.dst p
  hHeadLe : st.regs 14 ≤ st.regs 15
  hTailPos : 1 ≤ st.regs 15
  hTailLe : st.regs 15 ≤ G.numVerts
  hq0 : st.mem 29 0 = curU * Q
  hqLt : ∀ i < st.regs 15, st.mem 29 i < G.numVerts
  hqInj : ∀ i j, i < st.regs 15 → j < st.regs 15 → st.mem 29 i = st.mem 29 j → i = j
  hVisIff : ∀ v < G.numVerts, st.mem 28 v = curU + 1 ↔ ∃ i < st.regs 15, st.mem 29 i = v
  hVisLe : ∀ v < G.numVerts, st.mem 28 v ≤ curU + 1
  hReach : ∀ i < st.regs 15, G.reaches (curU * Q) (st.mem 29 i)
  hTIff : ∀ y < N, st.mem 30 y = curU + 1 ↔ st.mem 28 (y * Q + 1) = curU + 1
  hTLe : ∀ y < N, st.mem 30 y ≤ curU + 1
  hCurActive : st.regs 16 = G.numVerts ∨
    (1 ≤ st.regs 14 ∧ st.regs 16 = st.mem 29 (st.regs 14 - 1) ∧
     G.off (st.regs 16) ≤ st.regs 17 ∧ st.regs 17 ≤ st.regs 18 ∧
     st.regs 18 = G.off (st.regs 16 + 1) ∧
     ∀ p, G.off (st.regs 16) ≤ p → p < st.regs 17 → st.mem 28 (G.dst p) = curU + 1)
  hDoneEdges : ∀ i, i < (if st.regs 16 < G.numVerts then st.regs 14 - 1 else st.regs 14) →
    ∀ w, G.hasEdge (st.mem 29 i) w → st.mem 28 w = curU + 1
/-- Monotone BFS progress potential `work(st) = bfsHead + finishedVerts + edgesScanned`. -/
@[expose] def bfsWork (G : CSRGraph) (st : RAMState) : ℕ :=
  let fin := if st.regs 16 < G.numVerts then st.regs 14 - 1 else st.regs 14
  st.regs 14 + fin +
    (∑ i ∈ Finset.range fin, (G.off (st.mem 29 i + 1) - G.off (st.mem 29 i))) +
    (if st.regs 16 < G.numVerts then st.regs 17 - G.off (st.regs 16) else 0)
theorem bfsWork_eq (G : CSRGraph) (st : RAMState) :
    bfsWork G st =
      (let fin := if st.regs 16 < G.numVerts then st.regs 14 - 1 else st.regs 14;
       st.regs 14 + fin +
         (∑ i ∈ Finset.range fin, (G.off (st.mem 29 i + 1) - G.off (st.mem 29 i))) +
         (if st.regs 16 < G.numVerts then st.regs 17 - G.off (st.regs 16) else 0)) := rfl
theorem BFSStateInv.work_le {G : CSRGraph} {N Q curU : ℕ} {st : RAMState}
    (h : BFSStateInv G N Q curU st) :
    bfsWork G st ≤ 2 * G.numVerts + G.numEdges := by
  dsimp only [bfsWork]
  have hsum_le : ∀ k ≤ st.regs 15,
      (∑ i ∈ Finset.range k, (G.off (st.mem 29 i + 1) - G.off (st.mem 29 i))) ≤ G.numEdges := by
    intro k hk
    let f : ℕ → ℕ := fun v ↦ G.off (v + 1) - G.off v
    have hinj : ∀ a ∈ Finset.range k, ∀ b ∈ Finset.range k,
        st.mem 29 a = st.mem 29 b → a = b := fun a ha b hb heq ↦
      h.hqInj a b (by rw [Finset.mem_range] at ha; omega)
        (by rw [Finset.mem_range] at hb; omega) heq
    have himg : (Finset.range k).image (st.mem 29) ⊆ Finset.range G.numVerts := by
      intro v hv; rw [Finset.mem_image] at hv; obtain ⟨i, hi, rfl⟩ := hv
      rw [Finset.mem_range] at hi ⊢; exact h.hqLt i (by omega)
    calc (∑ i ∈ Finset.range k, f (st.mem 29 i))
        = ∑ v ∈ (Finset.range k).image (st.mem 29), f v :=
          (Finset.sum_image (fun a ha b hb heq ↦ hinj a ha b hb heq)).symm
      _ ≤ ∑ v ∈ Finset.range G.numVerts, f v :=
          Finset.sum_le_sum_of_subset_of_nonneg himg (fun _ _ _ ↦ Nat.zero_le _)
      _ = G.numEdges := by
          have htel : ∀ m ≤ G.numVerts, (∑ v ∈ Finset.range m, f v) = G.off m := by
            intro m; induction m with
            | zero => intro _; simp [G.hoff0]
            | succ m ih =>
              intro hm; rw [Finset.sum_range_succ, ih (by omega)]
              have := G.hmono m (by omega); dsimp only [f]; omega
          exact htel G.numVerts le_rfl
  rcases h.hCurActive with hEq | ⟨h14pos, h16eq, h17lo, h17hi, h18eq, _⟩
  · simp only [hEq, lt_self_iff_false, ↓reduceIte, add_zero]
    have hs := hsum_le (st.regs 14) h.hHeadLe
    have h14 := h.hHeadLe.trans h.hTailLe
    omega
  · have h16lt : st.regs 16 < G.numVerts := by
      rw [h16eq]; exact h.hqLt _ (by have := h.hHeadLe; omega)
    simp only [h16lt, ↓reduceIte]
    have h14 := h.hHeadLe.trans h.hTailLe
    have hsum_add : (∑ i ∈ Finset.range (st.regs 14 - 1),
          (G.off (st.mem 29 i + 1) - G.off (st.mem 29 i))) +
        (st.regs 17 - G.off (st.regs 16)) ≤
        ∑ i ∈ Finset.range (st.regs 14),
          (G.off (st.mem 29 i + 1) - G.off (st.mem 29 i)) := by
      have hsplit : st.regs 14 = (st.regs 14 - 1) + 1 := by omega
      conv_rhs => rw [hsplit, Finset.sum_range_succ]
      rw [← h16eq]; omega
    have hs := hsum_le (st.regs 14) h.hHeadLe
    omega
theorem BFSStateInv.complete_iff {G : CSRGraph} {N Q curU : ℕ} {st : RAMState}
    (h : BFSStateInv G N Q curU st)
    (hFin : st.regs 16 = G.numVerts ∧ st.regs 14 = st.regs 15) :
    (∀ v < G.numVerts, st.mem 28 v = curU + 1 ↔ G.reaches (curU * Q) v) ∧
    (∀ y < N, st.mem 30 y = curU + 1 ↔ G.reaches (curU * Q) (y * Q + 1)) := by
  have hvis : ∀ v < G.numVerts, st.mem 28 v = curU + 1 ↔ G.reaches (curU * Q) v := by
    intro v hv
    constructor
    · intro h28
      obtain ⟨i, hi, rfl⟩ := (h.hVisIff v hv).mp h28
      exact h.hReach i hi
    · rintro ⟨hs, hv', hrt⟩
      clear hv'
      induction hrt with
      | refl => exact (h.hVisIff (curU * Q) hs).mpr ⟨0, h.hTailPos, h.hq0⟩
      | @tail a b _ hab ih =>
        have ha : a < G.numVerts := hab.1
        have h28a := ih ha
        obtain ⟨i, hi, rfl⟩ := (h.hVisIff a ha).mp h28a
        have hdone := h.hDoneEdges i (by simp [hFin.1, hFin.2, hi]) b hab
        exact hdone
  refine ⟨hvis, fun y hy ↦ ?_⟩
  rw [h.hTIff y hy]
  have hyQ1 : y * Q + 1 < G.numVerts := by
    rw [h.hV]
    calc y * Q + 1 < y * Q + Q := by have := h.hQ; omega
      _ = (y + 1) * Q := by ring
      _ ≤ N * Q := Nat.mul_le_mul_right Q hy
  exact hvis (y * Q + 1) hyQ1
/-- Exact specification of a single `bfsMicroStepProg` step: preserves `BFSStateInv`, preserves all
registers `< 14` and `19..29`, preserves all banks other than `28, 29, 30`, and strictly increases
`bfsWork` whenever BFS is not yet finished. -/
theorem bfsMicroStepProg_spec (G : CSRGraph) (N Q curU : ℕ) (inp : RAMInput) (st : RAMState)
    (h : BFSStateInv G N Q curU st) :
    let (st', s, m) := bfsMicroStepProg.exec inp st
    BFSStateInv G N Q curU st' ∧
    (∀ r < 30, r ≠ 14 → r ≠ 15 → r ≠ 16 → r ≠ 17 → r ≠ 18 → st'.regs r = st.regs r) ∧
    (∀ b, b ≠ 28 → b ≠ 29 → b ≠ 30 → ∀ a, st'.mem b a = st.mem b a) ∧
    ((st.regs 16 = G.numVerts ∧ st.regs 14 = st.regs 15) ∨
      bfsWork G st + 1 ≤ bfsWork G st') ∧
    s ≤ 25 ∧
    m ≤ max (G.numVerts + 1) (max (G.numEdges + 1) (max (N + 1) (max Q 32))) := by
  have hQ := h.hQ
  have hV := h.hV
  have hcurU := h.hcurU
  have hcurU_lt_V : curU * Q < G.numVerts := by
    rw [hV]; calc curU * Q < (curU + 1) * Q := by nlinarith
      _ ≤ N * Q := Nat.mul_le_mul_right Q hcurU
  have hseq : ∀ a b s, (RAMProg.seq a b).exec inp s =
      let r1 := a.exec inp s; let r2 := b.exec inp r1.1
      (r2.1, r1.2.1 + r2.2.1, max r1.2.2 r2.2.2) := fun _ _ _ ↦ rfl
  simp only [bfsMicroStepProg, RAMProg.exec_skip, RAMProg.exec_assign,
    RAMProg.exec_ite,
    RAMExpr.eval_reg,
    RAMExpr.eval_binOp, RAMExpr.ops_reg,
    RAMExpr.ops_binOp, RAMExpr.maxVal_reg,
    RAMExpr.maxVal_binOp, RAMBinOp.eval_def, h.hr4]
  rcases h.hCurActive with hEq | ⟨h14pos, h16eq, h17lo, h17hi, h18eq, h17vis⟩
  · -- Branch: `bfsCurV = V`
    simp only [hEq, lt_self_iff_false, ↓reduceIte, show ((0 : ℕ) ≠ 0) = False by decide]
    by_cases hht : st.regs 14 < st.regs 15
    · -- Subbranch: pop `v := bfsQ[bfsHead]`
      simp only [hht, ↓reduceIte, show ((1 : ℕ) ≠ 0) = True by decide,
        RAMProg.seqList_singleton, RAMProg.seqList_cons_cons,
        RAMProg.exec_assign, RAMProg.exec_load,
        RAMProg.exec_seq,
        RAMExpr.eval_lit, RAMExpr.eval_reg, RAMExpr.eval_binOp,
        RAMExpr.ops_lit, RAMExpr.ops_reg, RAMExpr.ops_binOp,
        RAMExpr.maxVal_lit, RAMExpr.maxVal_reg, RAMExpr.maxVal_binOp,
        RAMBinOp.eval_def]
      simp only [RAMState.setReg_regs_self, RAMState.setReg_mem,
        RAMState.setReg_regs_ne _ (by decide : (14 : ℕ) ≠ 30),
        RAMState.setReg_regs_ne _ (by decide : (30 : ℕ) ≠ 14),
        RAMState.setReg_regs_ne _ (by decide : (30 : ℕ) ≠ 16),
        RAMState.setReg_regs_ne _ (by decide : (30 : ℕ) ≠ 17)]
      set v := st.mem 29 (st.regs 14)
      have hv_lt : v < G.numVerts := h.hqLt _ hht
      have hoff_v : st.mem 1 v = G.off v := h.hGoff v hv_lt.le
      have hoff_v1 : st.mem 1 (v + 1) = G.off (v + 1) := h.hGoff (v + 1) hv_lt
      have hGmono := G.hmono v hv_lt
      have hGoff_le : G.off (v + 1) ≤ G.numEdges := G.off_le_numEdges (v + 1) hv_lt
      rw [hoff_v, hoff_v1]
      set st' :=
        (((((st.setReg 30 v).setReg 14 (st.regs 14 + 1)).setReg 16 v).setReg 17 (G.off v)).setReg
          18 (G.off (v + 1)))
      have hInv' : BFSStateInv G N Q curU st' :=
        { hQ := hQ, hV := hV, hcurU := hcurU,
          hr3 := by simp [st', h.hr3],
          hr4 := by simp [st', h.hr4],
          hr9 := by simp [st', h.hr9],
          hGoff := fun i hi ↦ by simp [st', h.hGoff i hi],
          hGdst := fun p hp ↦ by simp [st', h.hGdst p hp],
          hHeadLe := by simp [st']; omega,
          hTailPos := by simp [st', h.hTailPos],
          hTailLe := by simp [st', h.hTailLe],
          hq0 := by simp [st', h.hq0],
          hqLt := fun i hi ↦ by simpa [st'] using h.hqLt i (by simpa [st'] using hi),
          hqInj := fun i j hi hj heq ↦ h.hqInj i j (by simpa [st'] using hi)
            (by simpa [st'] using hj) (by simpa [st'] using heq),
          hVisIff := fun u hu ↦ by simpa [st'] using h.hVisIff u hu,
          hVisLe := fun u hu ↦ by simpa [st'] using h.hVisLe u hu,
          hReach := fun i hi ↦ by simpa [st'] using h.hReach i (by simpa [st'] using hi),
          hTIff := fun y hy ↦ by simpa [st'] using h.hTIff y hy,
          hTLe := fun y hy ↦ by simpa [st'] using h.hTLe y hy,
          hCurActive := Or.inr ⟨by simp [st'], by simp [st', v], by simp [st'],
            by simp [st', hGmono], by simp [st'], fun p hp1 hp2 ↦ by simp [st'] at hp1 hp2; omega⟩,
          hDoneEdges := fun i hi w hw ↦ by
            simp only [st', RAMState.setReg_regs_self, RAMState.setReg_mem,
              RAMState.setReg_regs_ne _ (by decide : (14 : ℕ) ≠ 18),
              RAMState.setReg_regs_ne _ (by decide : (14 : ℕ) ≠ 17),
              RAMState.setReg_regs_ne _ (by decide : (14 : ℕ) ≠ 16),
              RAMState.setReg_regs_ne _ (by decide : (16 : ℕ) ≠ 18),
              RAMState.setReg_regs_ne _ (by decide : (16 : ℕ) ≠ 17),
              hv_lt, ↓reduceIte, Nat.add_sub_cancel] at hi ⊢
            exact h.hDoneEdges i (by simpa [hEq] using hi) w hw }
      refine ⟨hInv', fun r hr h14 h15 h16 h17 h18 ↦ by
          simp [st', show r ≠ 30 by omega, h14, h16, h17, h18],
        by simp, Or.inr ?_, by omega, by
          have := h.hTailLe; repeat' first | apply max_le | omega⟩
      dsimp only [bfsWork]
      simp only [st', hEq, lt_self_iff_false, hv_lt, ↓reduceIte, RAMState.setReg_regs_self,
        RAMState.setReg_mem, RAMState.setReg_regs_ne _ (by decide : (14 : ℕ) ≠ 18),
        RAMState.setReg_regs_ne _ (by decide : (14 : ℕ) ≠ 17),
        RAMState.setReg_regs_ne _ (by decide : (14 : ℕ) ≠ 16),
        RAMState.setReg_regs_ne _ (by decide : (16 : ℕ) ≠ 18),
        RAMState.setReg_regs_ne _ (by decide : (16 : ℕ) ≠ 17),
        RAMState.setReg_regs_ne _ (by decide : (17 : ℕ) ≠ 18), Nat.add_sub_cancel, Nat.sub_self,
        add_zero]
      omega
    · -- Subbranch: BFS already finished (`bfsHead = bfsTail`)
      simp only [hht, ↓reduceIte, show ((0 : ℕ) ≠ 0) = False by decide]
      refine ⟨h, by simp, by simp,
        Or.inl ⟨trivial, by have := h.hHeadLe; omega⟩, by omega,
        by have := h.hTailLe; have := h.hHeadLe; repeat' first | apply max_le | omega⟩
  · -- Branch: `bfsCurV < V`
    have h16lt : st.regs 16 < G.numVerts := by
      rw [h16eq]; exact h.hqLt _ (by have := h.hHeadLe; omega)
    have h18le : st.regs 18 ≤ G.numEdges := by
      rw [h18eq]; exact G.off_le_numEdges (st.regs 16 + 1) h16lt
    simp only [h16lt, ↓reduceIte, show ((1 : ℕ) ≠ 0) = True by decide]
    by_cases hpe : st.regs 17 < st.regs 18
    · -- Subbranch: scan edge `p := bfsEdgePtr` -> `w := dst[p]`
      simp only [hpe, ↓reduceIte, show ((1 : ℕ) ≠ 0) = True by decide,
        RAMProg.seqList_singleton, RAMProg.seqList_cons_cons, RAMProg.exec_skip,
        RAMProg.exec_assign, RAMProg.exec_load, RAMProg.exec_store,
        RAMProg.exec_seq, RAMProg.exec_ite,
        RAMExpr.eval_lit, RAMExpr.eval_reg, RAMExpr.eval_binOp,
        RAMExpr.ops_lit, RAMExpr.ops_reg, RAMExpr.ops_binOp,
        RAMExpr.maxVal_lit, RAMExpr.maxVal_reg, RAMExpr.maxVal_binOp,
        RAMBinOp.eval_def]
      simp only [RAMState.setReg_regs_self, RAMState.setReg_mem,
        RAMState.setReg_regs_ne _ (by decide : (17 : ℕ) ≠ 30),
        RAMState.setReg_regs_ne _ (by decide : (30 : ℕ) ≠ 17),
        RAMState.setReg_regs_ne _ (by decide : (9 : ℕ) ≠ 31),
        RAMState.setReg_regs_ne _ (by decide : (9 : ℕ) ≠ 17),
        RAMState.setReg_regs_ne _ (by decide : (9 : ℕ) ≠ 30),
        h.hr9, h.hGdst (st.regs 17) (by omega)]
      set p := st.regs 17
      set w := G.dst p
      have hw_lt : w < G.numVerts := G.hdst p (by change p < G.numEdges; dsimp only [p]; omega)
      have hedge : G.hasEdge (st.regs 16) w :=
        ⟨h16lt, p, h17lo, by rw [← h18eq]; exact hpe, rfl⟩
      have hw_reach : G.reaches (curU * Q) w :=
        CSRGraph.reaches_trans
          (h16eq ▸ h.hReach (st.regs 14 - 1) (by have := h.hHeadLe; omega))
          (G.reaches_single hedge)
      have hvis_le : st.mem 28 w ≤ curU + 1 := h.hVisLe w hw_lt
      by_cases hvis : st.mem 28 w = curU + 1
      · -- Already visited
        simp only [hvis, ↓reduceIte, show ((1 : ℕ) ≠ 0) = True by decide]
        set st' := ((st.setReg 30 w).setReg 17 (p + 1)).setReg 31 (curU + 1)
        have hInv' : BFSStateInv G N Q curU st' :=
          { hQ := hQ, hV := hV, hcurU := hcurU,
            hr3 := by simp [st', h.hr3],
            hr4 := by simp [st', h.hr4],
            hr9 := by simp [st', h.hr9],
            hGoff := fun i hi ↦ by simp [st', h.hGoff i hi],
            hGdst := fun q hq ↦ by simp [st', h.hGdst q hq],
            hHeadLe := by simp [st', h.hHeadLe],
            hTailPos := by simp [st', h.hTailPos],
            hTailLe := by simp [st', h.hTailLe],
            hq0 := by simp [st', h.hq0],
            hqLt := fun i hi ↦ by simpa [st'] using h.hqLt i (by simpa [st'] using hi),
            hqInj := fun i j hi hj heq ↦ h.hqInj i j (by simpa [st'] using hi)
              (by simpa [st'] using hj) (by simpa [st'] using heq),
            hVisIff := fun u hu ↦ by simpa [st'] using h.hVisIff u hu,
            hVisLe := fun u hu ↦ by simpa [st'] using h.hVisLe u hu,
            hReach := fun i hi ↦ by simpa [st'] using h.hReach i (by simpa [st'] using hi),
            hTIff := fun y hy ↦ by simpa [st'] using h.hTIff y hy,
            hTLe := fun y hy ↦ by simpa [st'] using h.hTLe y hy,
            hCurActive := Or.inr ⟨by simp [st', h14pos], by simp [st', h16eq],
              by simp [st']; omega, by simp [st']; omega, by simp [st', h18eq],
              fun q hq1 hq2 ↦ by
                simp only [st', RAMState.setReg_regs_self, RAMState.setReg_mem,
                  RAMState.setReg_regs_ne _ (by decide : (16 : ℕ) ≠ 31),
                  RAMState.setReg_regs_ne _ (by decide : (16 : ℕ) ≠ 17),
                  RAMState.setReg_regs_ne _ (by decide : (16 : ℕ) ≠ 30),
                  RAMState.setReg_regs_ne _ (by decide : (17 : ℕ) ≠ 31)] at hq1 hq2 ⊢
                by_cases hqp : q = p
                · subst hqp; exact hvis
                · exact h17vis q hq1 (by omega)⟩,
            hDoneEdges := fun i hi u hu ↦ by
              simp only [st', RAMState.setReg_regs_ne _ (by decide : (16 : ℕ) ≠ 31),
                RAMState.setReg_regs_ne _ (by decide : (16 : ℕ) ≠ 17),
                RAMState.setReg_regs_ne _ (by decide : (16 : ℕ) ≠ 30),
                RAMState.setReg_regs_ne _ (by decide : (14 : ℕ) ≠ 31),
                RAMState.setReg_regs_ne _ (by decide : (14 : ℕ) ≠ 17),
                RAMState.setReg_regs_ne _ (by decide : (14 : ℕ) ≠ 30),
                RAMState.setReg_mem] at hi ⊢
              exact h.hDoneEdges i hi u hu }
        refine ⟨hInv', fun r hr h14 h15 h16 h17 h18 ↦ by
            simp [st', show r ≠ 30 by omega, show r ≠ 31 by omega, h17],
          fun _ _ _ _ _ ↦ rfl, Or.inr ?_, by omega, by
            repeat' first | apply max_le | omega⟩
        dsimp only [bfsWork]
        simp only [st', RAMState.setReg_regs_self, RAMState.setReg_mem,
          RAMState.setReg_regs_ne _ (by decide : (14 : ℕ) ≠ 31),
          RAMState.setReg_regs_ne _ (by decide : (14 : ℕ) ≠ 17),
          RAMState.setReg_regs_ne _ (by decide : (14 : ℕ) ≠ 30),
          RAMState.setReg_regs_ne _ (by decide : (16 : ℕ) ≠ 31),
          RAMState.setReg_regs_ne _ (by decide : (16 : ℕ) ≠ 17),
          RAMState.setReg_regs_ne _ (by decide : (16 : ℕ) ≠ 30),
          RAMState.setReg_regs_ne _ (by decide : (17 : ℕ) ≠ 31), h16lt, ↓reduceIte]
        omega
      · -- Newly discovered vertex `w`!
        have hw_notin : ∀ i < st.regs 15, st.mem 29 i ≠ w := fun i hi heq ↦
          hvis ((h.hVisIff w hw_lt).mpr ⟨i, hi, heq⟩)
        have htail_lt : st.regs 15 < G.numVerts := by
          have hinj : ∀ a ∈ Finset.range (st.regs 15), ∀ b ∈ Finset.range (st.regs 15),
              st.mem 29 a = st.mem 29 b → a = b := fun a ha b hb heq ↦
            h.hqInj a b (Finset.mem_range.mp ha) (Finset.mem_range.mp hb) heq
          have hsub : (Finset.range (st.regs 15)).image (st.mem 29) ⊆
              (Finset.range G.numVerts).erase w := by
            intro u hu; rw [Finset.mem_image] at hu; obtain ⟨i, hi, rfl⟩ := hu
            exact Finset.mem_erase.mpr ⟨hw_notin i (Finset.mem_range.mp hi),
              Finset.mem_range.mpr (h.hqLt i (Finset.mem_range.mp hi))⟩
          have hc := Finset.card_le_card hsub
          rw [Finset.card_image_of_injOn (fun a ha b hb heq ↦ hinj a ha b hb heq),
            Finset.card_range, Finset.card_erase_of_mem (Finset.mem_range.mpr hw_lt),
            Finset.card_range] at hc
          omega
        simp only [hvis, ↓reduceIte, show ((0 : ℕ) ≠ 0) = False by decide]
        simp only [RAMState.setReg_regs_self, RAMState.setMem_regs,
          RAMState.setReg_regs_ne _ (by decide : (30 : ℕ) ≠ 31),
          RAMState.setReg_regs_ne _ (by decide : (30 : ℕ) ≠ 17),
          RAMState.setReg_regs_ne _ (by decide : (30 : ℕ) ≠ 15),
          RAMState.setReg_regs_ne _ (by decide : (30 : ℕ) ≠ 32),
          RAMState.setReg_regs_ne _ (by decide : (9 : ℕ) ≠ 31),
          RAMState.setReg_regs_ne _ (by decide : (9 : ℕ) ≠ 17),
          RAMState.setReg_regs_ne _ (by decide : (9 : ℕ) ≠ 30),
          RAMState.setReg_regs_ne _ (by decide : (9 : ℕ) ≠ 15),
          RAMState.setReg_regs_ne _ (by decide : (9 : ℕ) ≠ 32),
          RAMState.setReg_regs_ne _ (by decide : (15 : ℕ) ≠ 31),
          RAMState.setReg_regs_ne _ (by decide : (15 : ℕ) ≠ 17),
          RAMState.setReg_regs_ne _ (by decide : (15 : ℕ) ≠ 30),
          RAMState.setReg_regs_ne _ (by decide : (3 : ℕ) ≠ 31),
          RAMState.setReg_regs_ne _ (by decide : (3 : ℕ) ≠ 17),
          RAMState.setReg_regs_ne _ (by decide : (3 : ℕ) ≠ 30),
          RAMState.setReg_regs_ne _ (by decide : (3 : ℕ) ≠ 15),
          RAMState.setReg_regs_ne _ (by decide : (3 : ℕ) ≠ 32),
          h.hr9, h.hr3]
        set st1 :=
          ((((((st.setReg 30 w).setReg 17 (p + 1)).setReg 31 (st.mem 28 w)).setMem 28 w
            (curU + 1)).setMem 29 (st.regs 15) w).setReg 15 (st.regs 15 + 1)).setReg 32 (w % Q)
        set st' := if w % Q = 1 then st1.setMem 30 (w / Q) (curU + 1) else st1
        have hst'_eq : (if (if w % Q = 1 then 1 else 0) ≠ 0 then
            (st1.setMem 30 (w / Q) (curU + 1), 1 + (0 + (1 + (0 + 0)) + (1 + (0 + 0))),
             max 30 (max (max (w / Q) (max w Q)) (max (curU + 1) (max curU 1))))
          else (st1, 0, 0)).1 = st' := by
          by_cases hmod : w % Q = 1 <;> simp [st', hmod]
        have hst'_regs : ∀ r, st'.regs r = st1.regs r := fun r ↦ by
          dsimp only [st']; split_ifs <;> rfl
        have hst'_m_ne30 : ∀ b ≠ 30, ∀ a, st'.mem b a = st1.mem b a := fun b hb a ↦ by
          dsimp only [st']; split_ifs
          · simp [RAMState.setMem_eq, hb]
          · rfl
        have hst'_m28 : ∀ u, st'.mem 28 u = if u = w then curU + 1 else st.mem 28 u := fun u ↦ by
          rw [hst'_m_ne30 28 (by decide)]
          simp [st1, RAMState.setMem_eq]
        have hst'_m29 : ∀ i, st'.mem 29 i = if i = st.regs 15 then w else st.mem 29 i := fun i ↦ by
          rw [hst'_m_ne30 29 (by decide)]
          simp [st1, RAMState.setMem_eq]
        have hst'_m30 : ∀ y, st'.mem 30 y =
            if w % Q = 1 ∧ y = w / Q then curU + 1 else st.mem 30 y := fun y ↦ by
          dsimp only [st']
          by_cases hmod : w % Q = 1
          · simp only [hmod, true_and, ↓reduceIte, RAMState.setMem_eq]
            by_cases hy : y = w / Q
            · simp [hy]
            · simp [hy, st1, RAMState.setMem_eq]
          · simp [hmod, st1, RAMState.setMem_eq]
        have hInv' : BFSStateInv G N Q curU st' :=
          { hQ := hQ, hV := hV, hcurU := hcurU,
            hr3 := by rw [hst'_regs]; simp [st1, h.hr3],
            hr4 := by rw [hst'_regs]; simp [st1, h.hr4],
            hr9 := by rw [hst'_regs]; simp [st1, h.hr9],
            hGoff := fun i hi ↦ by rw [hst'_m_ne30 1 (by decide)]; simp [st1, RAMState.setMem_eq,
              h.hGoff i hi],
            hGdst := fun q hq ↦ by rw [hst'_m_ne30 2 (by decide)]; simp [st1, RAMState.setMem_eq,
              h.hGdst q hq],
            hHeadLe := by rw [hst'_regs, hst'_regs]; simp [st1]; have := h.hHeadLe; omega,
            hTailPos := by rw [hst'_regs]; simp [st1],
            hTailLe := by rw [hst'_regs]; simp [st1]; omega,
            hq0 := by rw [hst'_m29 0]; have :=
              h.hTailPos; simp [show (0 : ℕ) ≠ st.regs 15 by omega, h.hq0],
            hqLt := fun i hi ↦ by
              rw [hst'_regs] at hi; simp only [st1, RAMState.setReg_regs_self,
                RAMState.setReg_regs_ne _ (by decide : (15 : ℕ) ≠ 32)] at hi
              rw [hst'_m29 i]
              split_ifs with heq
              · exact hw_lt
              · exact h.hqLt i (by omega),
            hqInj := fun i j hi hj heq ↦ by
              rw [hst'_regs] at hi hj; simp only [st1, RAMState.setReg_regs_self,
                RAMState.setReg_regs_ne _ (by decide : (15 : ℕ) ≠ 32)] at hi hj
              rw [hst'_m29 i, hst'_m29 j] at heq
              split_ifs at heq with hi' hj'
              · omega
              · exact absurd heq.symm (hw_notin j (by omega))
              · exact absurd heq (hw_notin i (by omega))
              · exact h.hqInj i j (by omega) (by omega) heq,
            hVisIff := fun u hu ↦ by
              rw [hst'_m28 u, hst'_regs]
              simp only [st1, RAMState.setReg_regs_self,
                RAMState.setReg_regs_ne _ (by decide : (15 : ℕ) ≠ 32)]
              by_cases huw : u = w
              · subst huw; simp only [↓reduceIte, true_iff]
                exact ⟨st.regs 15, Nat.lt_succ_self _, by rw [hst'_m29]; simp⟩
              · simp only [huw, ↓reduceIte, h.hVisIff u hu]
                constructor
                · rintro ⟨i, hi, rfl⟩
                  exact ⟨i, by omega, by rw [hst'_m29]; simp [show i ≠ st.regs 15 by omega]⟩
                · rintro ⟨i, hi, hiq⟩
                  rw [hst'_m29] at hiq
                  split_ifs at hiq with heq
                  · exact absurd hiq.symm huw
                  · exact ⟨i, by omega, hiq⟩,
            hVisLe := fun u hu ↦ by
              rw [hst'_m28 u]; split_ifs
              · exact le_rfl
              · exact h.hVisLe u hu,
            hReach := fun i hi ↦ by
              rw [hst'_regs] at hi; simp only [st1, RAMState.setReg_regs_self,
                RAMState.setReg_regs_ne _ (by decide : (15 : ℕ) ≠ 32)] at hi
              rw [hst'_m29 i]; split_ifs with heq
              · exact hw_reach
              · exact h.hReach i (by omega),
            hTIff := fun y hy ↦ by
              rw [hst'_m30 y, hst'_m28 (y * Q + 1)]
              have heq_iff : (w % Q = 1 ∧ y = w / Q) ↔ y * Q + 1 = w := by
                constructor
                · rintro ⟨hm, rfl⟩
                  have := Nat.div_add_mod w Q; rw [hm] at this; linarith [Nat.mul_comm Q (w / Q)]
                · intro hyeq
                  rw [← hyeq]
                  refine ⟨by rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)], ?_⟩
                  rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega)]; omega
              by_cases hc : y * Q + 1 = w
              · have h1 := heq_iff.mpr hc
                simp only [show (w % Q = 1 ∧ y = w / Q) ↔ True from iff_true_intro h1,
                  show (y * Q + 1 = w) ↔ True from iff_true_intro hc, ↓reduceIte]
              · have h1 : ¬ (w % Q = 1 ∧ y = w / Q) := fun h2 ↦ hc (heq_iff.mp h2)
                simp [h1, hc, h.hTIff y hy],
            hTLe := fun y hy ↦ by
              rw [hst'_m30 y]; split_ifs
              · exact le_rfl
              · exact h.hTLe y hy,
            hCurActive := Or.inr ⟨by rw [hst'_regs]; simp [st1, h14pos],
              by
                rw [hst'_regs, hst'_regs, hst'_m29]
                simp only [st1, RAMState.setMem_regs,
                  RAMState.setReg_regs_ne _ (by decide : (14 : ℕ) ≠ 32),
                  RAMState.setReg_regs_ne _ (by decide : (14 : ℕ) ≠ 15),
                  RAMState.setReg_regs_ne _ (by decide : (14 : ℕ) ≠ 31),
                  RAMState.setReg_regs_ne _ (by decide : (14 : ℕ) ≠ 17),
                  RAMState.setReg_regs_ne _ (by decide : (14 : ℕ) ≠ 30),
                  RAMState.setReg_regs_ne _ (by decide : (16 : ℕ) ≠ 32),
                  RAMState.setReg_regs_ne _ (by decide : (16 : ℕ) ≠ 15),
                  RAMState.setReg_regs_ne _ (by decide : (16 : ℕ) ≠ 31),
                  RAMState.setReg_regs_ne _ (by decide : (16 : ℕ) ≠ 17),
                  RAMState.setReg_regs_ne _ (by decide : (16 : ℕ) ≠ 30)]
                have hne : st.regs 14 - 1 ≠ st.regs 15 := by have := h.hHeadLe; omega
                simp [hne, h16eq],
              by rw [hst'_regs, hst'_regs]; simp [st1]; omega,
              by rw [hst'_regs, hst'_regs]; simp [st1]; omega,
              by rw [hst'_regs, hst'_regs]; simp [st1, h18eq],
              fun q hq1 hq2 ↦ by
                rw [hst'_regs] at hq1 hq2
                simp only [st1, RAMState.setReg_regs_self, RAMState.setMem_regs,
                  RAMState.setReg_regs_ne _ (by decide : (16 : ℕ) ≠ 32),
                  RAMState.setReg_regs_ne _ (by decide : (16 : ℕ) ≠ 15),
                  RAMState.setReg_regs_ne _ (by decide : (16 : ℕ) ≠ 31),
                  RAMState.setReg_regs_ne _ (by decide : (16 : ℕ) ≠ 17),
                  RAMState.setReg_regs_ne _ (by decide : (16 : ℕ) ≠ 30),
                  RAMState.setReg_regs_ne _ (by decide : (17 : ℕ) ≠ 32),
                  RAMState.setReg_regs_ne _ (by decide : (17 : ℕ) ≠ 15),
                  RAMState.setReg_regs_ne _ (by decide : (17 : ℕ) ≠ 31)] at hq1 hq2
                rw [hst'_m28]
                by_cases hqp : q = p
                · subst hqp; simp [w]
                · split_ifs
                  · rfl
                  · exact h17vis q hq1 (by omega)⟩,
            hDoneEdges := fun i hi u hu ↦ by
              rw [hst'_regs, hst'_regs] at hi
              simp only [st1, RAMState.setMem_regs,
                RAMState.setReg_regs_ne _ (by decide : (16 : ℕ) ≠ 32),
                RAMState.setReg_regs_ne _ (by decide : (16 : ℕ) ≠ 15),
                RAMState.setReg_regs_ne _ (by decide : (16 : ℕ) ≠ 31),
                RAMState.setReg_regs_ne _ (by decide : (16 : ℕ) ≠ 17),
                RAMState.setReg_regs_ne _ (by decide : (16 : ℕ) ≠ 30),
                RAMState.setReg_regs_ne _ (by decide : (14 : ℕ) ≠ 32),
                RAMState.setReg_regs_ne _ (by decide : (14 : ℕ) ≠ 15),
                RAMState.setReg_regs_ne _ (by decide : (14 : ℕ) ≠ 31),
                RAMState.setReg_regs_ne _ (by decide : (14 : ℕ) ≠ 17),
                RAMState.setReg_regs_ne _ (by decide : (14 : ℕ) ≠ 30)] at hi
              have hi_lt : i < st.regs 15 := by
                have := h.hHeadLe; simp only [h16lt, ↓reduceIte] at hi; omega
              rw [hst'_m29 i] at hu
              simp only [show i ≠ st.regs 15 by omega, ↓reduceIte] at hu
              rw [hst'_m28 u]; split_ifs
              · rfl
              · exact h.hDoneEdges i hi u hu }
        rw [hst'_eq]
        refine ⟨hInv', fun r hr h14 h15 h16 h17 h18 ↦ by
            rw [hst'_regs]; simp [st1, show r ≠ 30 by omega, show r ≠ 31 by omega,
              show r ≠ 32 by omega, h15, h17],
          fun b hb28 hb29 hb30 a ↦ by
            rw [hst'_m_ne30 b hb30]; simp [st1, RAMState.setMem_eq, hb28, hb29],
          Or.inr ?_, by split_ifs <;> omega, ?_⟩
        · dsimp only [bfsWork]
          rw [hst'_regs, hst'_regs, hst'_regs]
          simp only [st1, RAMState.setReg_regs_self, RAMState.setMem_regs,
            RAMState.setReg_regs_ne _ (by decide : (14 : ℕ) ≠ 32),
            RAMState.setReg_regs_ne _ (by decide : (14 : ℕ) ≠ 15),
            RAMState.setReg_regs_ne _ (by decide : (14 : ℕ) ≠ 31),
            RAMState.setReg_regs_ne _ (by decide : (14 : ℕ) ≠ 17),
            RAMState.setReg_regs_ne _ (by decide : (14 : ℕ) ≠ 30),
            RAMState.setReg_regs_ne _ (by decide : (16 : ℕ) ≠ 32),
            RAMState.setReg_regs_ne _ (by decide : (16 : ℕ) ≠ 15),
            RAMState.setReg_regs_ne _ (by decide : (16 : ℕ) ≠ 31),
            RAMState.setReg_regs_ne _ (by decide : (16 : ℕ) ≠ 17),
            RAMState.setReg_regs_ne _ (by decide : (16 : ℕ) ≠ 30),
            RAMState.setReg_regs_ne _ (by decide : (17 : ℕ) ≠ 32),
            RAMState.setReg_regs_ne _ (by decide : (17 : ℕ) ≠ 15),
            RAMState.setReg_regs_ne _ (by decide : (17 : ℕ) ≠ 31), h16lt, ↓reduceIte]
          have hsum_eq : (∑ i ∈ Finset.range (st.regs 14 - 1),
                (G.off (st'.mem 29 i + 1) - G.off (st'.mem 29 i))) =
              ∑ i ∈ Finset.range (st.regs 14 - 1),
                (G.off (st.mem 29 i + 1) - G.off (st.mem 29 i)) :=
            Finset.sum_congr rfl fun i hi ↦ by
              rw [Finset.mem_range] at hi
              have := h.hHeadLe
              rw [hst'_m29 i]; simp [show i ≠ st.regs 15 by omega]
          rw [hsum_eq]; omega
        · have hdiv_le : w / Q ≤ N := by
            have := Nat.div_le_self w Q; rw [hV] at hw_lt
            exact (Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])).le
          have hmod_le : w % Q ≤ Q := (Nat.mod_lt w (by omega)).le
          split_ifs <;> repeat' first | apply max_le | omega
    · -- Subbranch: finished scanning all edges of `bfsCurV`; set `bfsCurV := V`
      have hp_eq : st.regs 17 = st.regs 18 := by omega
      simp only [hpe, ↓reduceIte, show ((0 : ℕ) ≠ 0) = False by decide]
      set st' := st.setReg 16 G.numVerts
      have hInv' : BFSStateInv G N Q curU st' :=
        { hQ := hQ, hV := hV, hcurU := hcurU,
          hr3 := by simp [st', h.hr3],
          hr4 := by simp [st', h.hr4],
          hr9 := by simp [st', h.hr9],
          hGoff := fun i hi ↦ h.hGoff i hi,
          hGdst := fun q hq ↦ h.hGdst q hq,
          hHeadLe := by simp [st', h.hHeadLe],
          hTailPos := by simp [st', h.hTailPos],
          hTailLe := by simp [st', h.hTailLe],
          hq0 := h.hq0,
          hqLt := fun i hi ↦ h.hqLt i (by simpa [st'] using hi),
          hqInj := fun i j hi hj heq ↦ h.hqInj i j (by simpa [st'] using hi)
            (by simpa [st'] using hj) heq,
          hVisIff := fun u hu ↦ by simpa [st'] using h.hVisIff u hu,
          hVisLe := fun u hu ↦ h.hVisLe u hu,
          hReach := fun i hi ↦ h.hReach i (by simpa [st'] using hi),
          hTIff := fun y hy ↦ h.hTIff y hy,
          hTLe := fun y hy ↦ h.hTLe y hy,
          hCurActive := Or.inl (by simp [st']),
          hDoneEdges := fun i hi u hu ↦ by
            simp only [st', RAMState.setReg_regs_self, lt_self_iff_false, ↓reduceIte,
              RAMState.setReg_regs_ne _ (by decide : (14 : ℕ) ≠ 16), RAMState.setReg_mem] at hi hu
            by_cases hilast : i = st.regs 14 - 1
            · subst hilast
              rcases hu with ⟨_, q, hq1, hq2, rfl⟩
              rw [← h16eq] at hq1 hq2
              exact h17vis q hq1 (by omega)
            · exact h.hDoneEdges i (by simp only [h16lt, ↓reduceIte]; omega) u hu }
      refine ⟨hInv', fun r _ _ _ h16 _ _ ↦ by simp [st', h16],
        fun _ _ _ _ _ ↦ rfl, Or.inr ?_, by omega,
        by repeat' first | apply max_le | omega⟩
      dsimp only [bfsWork]
      simp only [st', RAMState.setReg_regs_self, lt_self_iff_false, h16lt, ↓reduceIte,
        RAMState.setReg_regs_ne _ (by decide : (14 : ℕ) ≠ 16), RAMState.setReg_mem, add_zero]
      have hsplit : st.regs 14 = (st.regs 14 - 1) + 1 := by omega
      have hsum_add : (∑ i ∈ Finset.range (st.regs 14),
            (G.off (st.mem 29 i + 1) - G.off (st.mem 29 i))) =
          (∑ i ∈ Finset.range (st.regs 14 - 1),
            (G.off (st.mem 29 i + 1) - G.off (st.mem 29 i))) +
          (st.regs 17 - G.off (st.regs 16)) := by
        conv_lhs => rw [hsplit, Finset.sum_range_succ]
        rw [← h16eq, hp_eq, h18eq]
      rw [hsum_add]; omega
/-- Iterating `bfsMicroStepProg` `t` times preserves `BFSStateInv` and advances `bfsWork` by at
least `t` unless BFS already finished. -/
theorem bfsMicroStepProg_forRange_spec (G : CSRGraph) (N Q curU : ℕ) (inp : RAMInput)
    (st : RAMState) (h : BFSStateInv G N Q curU st) (t : ℕ) :
    let (st', s, m) := RAMProg.execFor 35 (bfsMicroStepProg.exec inp) t 0 st
    BFSStateInv G N Q curU st' ∧
    (∀ r < 30, r ≠ 14 → r ≠ 15 → r ≠ 16 → r ≠ 17 → r ≠ 18 → st'.regs r = st.regs r) ∧
    (∀ b, b ≠ 28 → b ≠ 29 → b ≠ 30 → ∀ a, st'.mem b a = st.mem b a) ∧
    ((st'.regs 16 = G.numVerts ∧ st'.regs 14 = st'.regs 15) ∨
      bfsWork G st + t ≤ bfsWork G st') ∧
    s ≤ t * 26 ∧
    m ≤ max (t + 1) (max (G.numVerts + 1) (max (G.numEdges + 1) (max (N + 1) (max Q 32)))) := by
  induction t with
  | zero =>
    exact ⟨h, fun _ _ _ _ _ _ _ ↦ rfl, fun _ _ _ _ _ ↦ rfl, Or.inr le_rfl, Nat.zero_le _,
      Nat.zero_le _⟩
  | succ t ih =>
    have hadd := RAMProg.execFor_add 35 (bfsMicroStepProg.exec inp) t 1 0 st
    rcases hr : RAMProg.execFor 35 (bfsMicroStepProg.exec inp) t 0 st with ⟨st1, s1, m1⟩
    rw [hr] at ih hadd; dsimp only at ih hadd
    rw [Nat.zero_add] at hadd; rw [hadd]; dsimp only [RAMProg.execFor_zero, RAMProg.execFor_succ]
    obtain ⟨hInv1, h1r, h1m, h1prog, hs1, hm1⟩ := ih
    set st1a := st1.setReg 35 t
    have hInv1a : BFSStateInv G N Q curU st1a :=
      { hQ := hInv1.hQ, hV := hInv1.hV, hcurU := hInv1.hcurU,
        hr3 := by simp [st1a, hInv1.hr3], hr4 := by simp [st1a, hInv1.hr4],
        hr9 := by simp [st1a, hInv1.hr9],
        hGoff := hInv1.hGoff, hGdst := hInv1.hGdst,
        hHeadLe := by simp [st1a, hInv1.hHeadLe], hTailPos := by simp [st1a, hInv1.hTailPos],
        hTailLe := by simp [st1a, hInv1.hTailLe], hq0 := hInv1.hq0,
        hqLt := fun i hi ↦ hInv1.hqLt i (by simpa [st1a] using hi),
        hqInj := fun i j hi hj heq ↦ hInv1.hqInj i j (by simpa [st1a] using hi)
          (by simpa [st1a] using hj) heq,
        hVisIff := fun u hu ↦ by simpa [st1a] using hInv1.hVisIff u hu,
        hVisLe := hInv1.hVisLe, hReach := fun i hi ↦ hInv1.hReach i (by simpa [st1a] using hi),
        hTIff := hInv1.hTIff, hTLe := hInv1.hTLe,
        hCurActive := by simpa [st1a] using hInv1.hCurActive,
        hDoneEdges := fun i hi ↦ hInv1.hDoneEdges i (by simpa [st1a] using hi) }
    have hstep := bfsMicroStepProg_spec G N Q curU inp st1a hInv1a
    rcases hr2 : bfsMicroStepProg.exec inp st1a with ⟨st2, s2, m2⟩
    rw [hr2] at hstep; dsimp only at hstep
    obtain ⟨hInv2, h2r, h2m, h2prog, hs2, hm2⟩ := hstep
    dsimp only
    have hwork1a : bfsWork G st1a = bfsWork G st1 := by simp [bfsWork, st1a]
    refine ⟨hInv2,
      fun r hr h14 h15 h16 h17 h18 ↦
        (h2r r hr h14 h15 h16 h17 h18).trans (by
          simp only [st1a, RAMState.setReg_regs_ne _ (show r ≠ 35 by omega)]
          exact h1r r hr h14 h15 h16 h17 h18),
      fun b h28 h29 h30 a ↦ (h2m b h28 h29 h30 a).trans (h1m b h28 h29 h30 a),
      ?_, by omega, ?_⟩
    · rcases h1prog with ⟨h16, h14⟩ | hw1
      · -- If `st1` was already finished, `bfsMicroStepProg` is a no-op so `st2` is also finished.
        have h16a : st1a.regs 16 = G.numVerts := by simp [st1a, h16]
        have h14a : st1a.regs 14 = st1a.regs 15 := by simp [st1a, h14]
        have hnop : (bfsMicroStepProg.exec inp st1a).1 = st1a := by
          simp only [bfsMicroStepProg, RAMProg.exec_skip,
            RAMProg.exec_ite,
            RAMExpr.eval_reg, RAMExpr.eval_binOp,
            RAMExpr.ops_reg, RAMExpr.ops_binOp,
            RAMExpr.maxVal_reg, RAMExpr.maxVal_binOp, RAMBinOp.eval_def,
            hInv1a.hr4, h16a, h14a, lt_self_iff_false, ↓reduceIte,
            show ((0 : ℕ) ≠ 0) = False by decide]
        have hst2_eq : st2 = st1a := (congrArg Prod.fst hr2).symm.trans hnop
        exact Or.inl ⟨by rw [hst2_eq]; exact h16a, by rw [hst2_eq]; exact h14a⟩
      · rcases h2prog with ⟨h16a, h14a⟩ | hw2
        · have hnop : (bfsMicroStepProg.exec inp st1a).1 = st1a := by
            simp only [bfsMicroStepProg, RAMProg.exec_skip,
              RAMProg.exec_ite,
              RAMExpr.eval_reg, RAMExpr.eval_binOp,
              RAMExpr.ops_reg, RAMExpr.ops_binOp,
              RAMExpr.maxVal_reg, RAMExpr.maxVal_binOp, RAMBinOp.eval_def,
              hInv1a.hr4, h16a, h14a, lt_self_iff_false, ↓reduceIte,
              show ((0 : ℕ) ≠ 0) = False by decide]
          have hst2_eq : st2 = st1a := (congrArg Prod.fst hr2).symm.trans hnop
          exact Or.inl ⟨by rw [hst2_eq]; exact h16a, by rw [hst2_eq]; exact h14a⟩
        · rw [hwork1a] at hw2; exact Or.inr (by omega)
    · repeat' first | apply max_le | exact hm1.trans (by repeat' first | apply max_le | omega) |
        exact hm2.trans (by repeat' first | apply max_le | omega) | omega
/-! ### 3. Read-Only Preprocessed Data Bundle & Canonical Remaining-Pairs Sequence -/
/-- Read-only data produced by preprocessing (valid for both sorted and unsorted modes). -/
structure ValidPacedData (G : CSRGraph) (N Q K ℓ : ℕ) (sorted : Bool) (st0 : RAMState) : Prop where
  hQ : 2 ≤ Q
  hK : 1 ≤ K
  hV : G.numVerts = N * Q
  hℓ : ℓ ≤ G.numVerts
  hPace : 2 * G.numVerts + G.numEdges + 1 ≤ K * max 1 N
  hGoff : ∀ i ≤ G.numVerts, st0.mem 1 i = G.off i
  hGdst : ∀ p < G.numEdges, st0.mem 2 p = G.dst p
  hcomp_lt : ∀ u < G.numVerts, st0.mem 19 u < ℓ
  hscc : ∀ u < G.numVerts, ∀ v < G.numVerts, st0.mem 19 u = st0.mem 19 v ↔ G.SameSCC u v
  hzOff0 : st0.mem 26 0 = 0
  hzOffMono : ∀ c < ℓ, st0.mem 26 c ≤ st0.mem 26 (c + 1) ∧
    st0.mem 26 (c + 1) - st0.mem 26 c ≤ K
  hzOffL : st0.mem 26 ℓ ≤ ℓ * K
  hZ : ∀ c < ℓ,
    let zs := zSlice st0 (st0.mem 26 c) (st0.mem 26 (c + 1) - st0.mem 26 c)
    zs.Nodup ∧
    (∀ x ∈ zs, x ∈ sccTargets G N Q (st0.mem 19) c) ∧
    zs.length = min K (sccTargets G N Q (st0.mem 19) c).card ∧
    (sorted = true →
      IsTopKSmallest K (sccTargets G N Q (st0.mem 19) c) zs ∧ zs.Pairwise (· < ·))
/-- Prefix list `Z[comp[u*Q]]` for row `u < N`. -/
@[expose] def rowZList (Q : ℕ) (st0 : RAMState) (u : ℕ) : List ℕ :=
  let c := st0.mem 19 (u * Q)
  zSlice st0 (st0.mem 26 c) (st0.mem 26 (c + 1) - st0.mem 26 c)
theorem rowZList_eq (Q : ℕ) (st0 : RAMState) (u : ℕ) :
    rowZList Q st0 u =
      (let c := st0.mem 19 (u * Q);
       zSlice st0 (st0.mem 26 c) (st0.mem 26 (c + 1) - st0.mem 26 c)) := rfl
/-- Tail list of targets reachable from `(u, 0)` that are not in `rowZList Q st0 u`, starting from
index `start`. -/
@[expose] noncomputable def rowTailFrom (G : CSRGraph) (N Q : ℕ) (st0 : RAMState)
    (u start : ℕ) : List ℕ :=
  let := Classical.propDecidable
  let zs := rowZList Q st0 u
  (List.range' start (N - start)).filter fun y ↦
    decide (G.reaches (u * Q) (y * Q + 1) ∧ y ∉ zs)
/-- Complete list of pairs emitted for row `u`: `rowZList` followed by `rowTailFrom 0`. -/
@[expose] noncomputable def rowEmitPairs (G : CSRGraph) (N Q : ℕ) (st0 : RAMState)
    (u : ℕ) : List (ℕ × ℕ) :=
  (rowZList Q st0 u ++ rowTailFrom G N Q st0 u 0).map (fun y ↦ (u, y))
theorem rowEmitPairs_eq (G : CSRGraph) (N Q : ℕ) (st0 : RAMState) (u : ℕ) :
    rowEmitPairs G N Q st0 u =
      (rowZList Q st0 u ++ rowTailFrom G N Q st0 u 0).map (fun y ↦ (u, y)) := rfl
/-- Complete list of pairs emitted for rows `u0 .. N - 1`. -/
@[expose] noncomputable def allPairsFrom (G : CSRGraph) (N Q : ℕ) (st0 : RAMState)
    (u0 : ℕ) : List (ℕ × ℕ) :=
  (List.range' u0 (N - u0)).flatMap (rowEmitPairs G N Q st0)
theorem allPairsFrom_eq (G : CSRGraph) (N Q : ℕ) (st0 : RAMState) (u0 : ℕ) :
    allPairsFrom G N Q st0 u0 = (List.range' u0 (N - u0)).flatMap (rowEmitPairs G N Q st0) := rfl
theorem rowTailFrom_eq_nil_of_lt_K {G : CSRGraph} {N Q K ℓ : ℕ} {sorted : Bool} {st0 : RAMState}
    (hD : ValidPacedData G N Q K ℓ sorted st0) {u : ℕ} (hu : u < N)
    (hlt : (rowZList Q st0 u).length < K) (start : ℕ) :
    rowTailFrom G N Q st0 u start = [] := by
  have huQ : u * Q < G.numVerts := by
    rw [hD.hV]; calc u * Q < (u + 1) * Q := by have := hD.hQ; nlinarith
      _ ≤ N * Q := Nat.mul_le_mul_right Q hu
  set c := st0.mem 19 (u * Q)
  have hc : c < ℓ := hD.hcomp_lt _ huQ
  obtain ⟨hnd, hsub, hlen, _⟩ := hD.hZ c hc
  change (rowZList Q st0 u).Nodup at hnd
  change (∀ x ∈ rowZList Q st0 u, x ∈ sccTargets G N Q (st0.mem 19) c) at hsub
  change (rowZList Q st0 u).length = min K (sccTargets G N Q (st0.mem 19) c).card at hlen
  have hsub_fin : (rowZList Q st0 u).toFinset ⊆ sccTargets G N Q (st0.mem 19) c := fun x hx ↦
    hsub x (List.mem_toFinset.mp hx)
  have hcard_eq : (rowZList Q st0 u).toFinset.card = (sccTargets G N Q (st0.mem 19) c).card := by
    rw [List.toFinset_card_of_nodup hnd, hlen]; omega
  have hfeq : (rowZList Q st0 u).toFinset = sccTargets G N Q (st0.mem 19) c :=
    Finset.eq_of_subset_of_card_le hsub_fin hcard_eq.ge
  rw [rowTailFrom, List.filter_eq_nil_iff]
  intro y hy
  rw [List.mem_range'] at hy
  simp only [decide_eq_true_eq, not_and, not_not]
  intro hreach
  have hy_in : y ∈ sccTargets G N Q (st0.mem 19) c :=
    (sccTargets_mem_iff_reaches hD.hscc huQ (by omega)).mpr hreach
  rw [← hfeq, List.mem_toFinset] at hy_in
  exact hy_in
theorem rowEmitPairs_eq_nil_iff {G : CSRGraph} {N Q K ℓ : ℕ} {sorted : Bool} {st0 : RAMState}
    (hD : ValidPacedData G N Q K ℓ sorted st0) {u : ℕ} (hu : u < N) :
    rowEmitPairs G N Q st0 u = [] ↔ (rowZList Q st0 u).length = 0 := by
  constructor
  · intro h; simp only [rowEmitPairs, List.map_eq_nil_iff, List.append_eq_nil_iff] at h
    simp [h.1]
  · intro h0
    have hz : rowZList Q st0 u = [] := List.eq_nil_of_length_eq_zero h0
    have ht : rowTailFrom G N Q st0 u 0 = [] :=
      rowTailFrom_eq_nil_of_lt_K hD hu (by have := hD.hK; omega) 0
    simp [rowEmitPairs, hz, ht]
theorem allPairsFrom_zero_props {G : CSRGraph} {N Q K ℓ : ℕ} {sorted : Bool} {st0 : RAMState}
    (hD : ValidPacedData G N Q K ℓ sorted st0) :
    let xs := allPairsFrom G N Q st0 0
    xs.Nodup ∧
    (∀ p, p ∈ xs ↔ p.1 < N ∧ p.2 < N ∧ G.reaches (p.1 * Q) (p.2 * Q + 1)) ∧
    (sorted = true → xs.Pairwise (fun a b ↦ a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 < b.2))) := by
  have hrow_props : ∀ u < N,
      let ys := rowZList Q st0 u ++ rowTailFrom G N Q st0 u 0
      ys.Nodup ∧
      (∀ y, y ∈ ys ↔ y < N ∧ G.reaches (u * Q) (y * Q + 1)) ∧
      (sorted = true → ys.Pairwise (· < ·)) := by
    intro u hu
    have huQ : u * Q < G.numVerts := by
      rw [hD.hV]; calc u * Q < (u + 1) * Q := by have := hD.hQ; nlinarith
        _ ≤ N * Q := Nat.mul_le_mul_right Q hu
    set c := st0.mem 19 (u * Q)
    have hc : c < ℓ := hD.hcomp_lt _ huQ
    obtain ⟨hndZ, hsubZ, hlenZ, hsortZ⟩ := hD.hZ c hc
    change (rowZList Q st0 u).Nodup at hndZ
    have hndT : (rowTailFrom G N Q st0 u 0).Nodup :=
      List.Nodup.filter _ List.nodup_range'
    have hdisj : ∀ y ∈ rowZList Q st0 u, y ∉ rowTailFrom G N Q st0 u 0 := by
      intro y hy hyt
      simp only [rowTailFrom, List.mem_filter, decide_eq_true_eq] at hyt
      exact hyt.2.2 hy
    refine ⟨List.nodup_append.mpr ⟨hndZ, hndT, fun a ha b hb heq ↦
        hdisj a ha (heq ▸ hb)⟩, fun y ↦ ?_, fun hso ↦ ?_⟩
    · simp only [List.mem_append, rowTailFrom, List.mem_filter, List.mem_range'_1,
        Nat.sub_zero, Nat.zero_add, decide_eq_true_eq]
      constructor
      · rintro (hyz | ⟨hyN, hreach, _⟩)
        · have hmem := hsubZ y hyz
          have hyN : y < N := (mem_sccTargets_iff.mp hmem).1
          exact ⟨hyN, (sccTargets_mem_iff_reaches hD.hscc huQ hyN).mp hmem⟩
        · exact ⟨hyN.2, hreach⟩
      · rintro ⟨hyN, hreach⟩
        by_cases hyz : y ∈ rowZList Q st0 u
        · exact Or.inl hyz
        · exact Or.inr ⟨⟨Nat.zero_le _, hyN⟩, hreach, hyz⟩
    · obtain ⟨hTop, hPwZ⟩ := hsortZ hso
      have hPwT : (rowTailFrom G N Q st0 u 0).Pairwise (· < ·) := by
        have hr : (List.range' 0 (N - 0)).Pairwise (· < ·) := List.pairwise_lt_range'
        exact hr.filter _
      rw [List.pairwise_append]
      refine ⟨hPwZ, hPwT, fun x hx y hy ↦ ?_⟩
      simp only [rowTailFrom, List.mem_filter, List.mem_range'_1, Nat.sub_zero, Nat.zero_add,
        decide_eq_true_eq] at hy
      have hyT : y ∈ sccTargets G N Q (st0.mem 19) c :=
        (sccTargets_mem_iff_reaches hD.hscc huQ hy.1.2).mpr hy.2.1
      exact hTop.2.2.2 x hx y hyT hy.2.2
  have hPw_range : (List.range' 0 (N - 0)).Pairwise (· < ·) := List.pairwise_lt_range'
  refine ⟨?_, ?_, ?_⟩
  · rw [allPairsFrom, List.nodup_flatMap]
    refine ⟨fun u hu ↦ ?_, ?_⟩
    · rw [List.mem_range'_1] at hu
      exact ((hrow_props u (by omega)).1).map (fun _ _ h ↦ (Prod.mk.inj h).2)
    · exact hPw_range.imp_of_mem fun {u1 u2} _ _ hlt ↦ by
        intro p hp1 hp2
        simp only [rowEmitPairs, List.mem_map] at hp1 hp2
        rcases hp1 with ⟨_, _, rfl⟩; rcases hp2 with ⟨_, _, heq⟩
        have := (Prod.mk.inj heq).1; omega
  · intro ⟨u, y⟩
    simp only [allPairsFrom, List.mem_flatMap, List.mem_range'_1, Nat.sub_zero, Nat.zero_add,
      rowEmitPairs, List.mem_map, Prod.mk.injEq]
    constructor
    · rintro ⟨u', hu', y', hy', rfl, rfl⟩
      exact ⟨hu'.2, ((hrow_props u' hu'.2).2.1 y').mp hy'⟩
    · rintro ⟨hu, hy, hreach⟩
      exact ⟨u, ⟨Nat.zero_le _, hu⟩, y, ((hrow_props u hu).2.1 y).mpr ⟨hy, hreach⟩, rfl, rfl⟩
  · intro hso
    have hflat : ∀ (us : List ℕ), (∀ u ∈ us, u < N) → us.Pairwise (· < ·) →
        (us.flatMap (rowEmitPairs G N Q st0)).Pairwise
          (fun a b ↦ a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 < b.2)) := by
      intro us
      induction us with
      | nil => intro _ _; simp
      | cons u rest ih =>
        intro hmem hpw
        rw [List.pairwise_cons] at hpw
        rw [List.flatMap_cons, List.pairwise_append]
        have hu : u < N := hmem u (List.mem_cons_self ..)
        refine ⟨?_, ih (fun x hx ↦ hmem x (List.mem_cons_of_mem u hx)) hpw.2, ?_⟩
        · exact ((hrow_props u hu).2.2 hso).map (fun y ↦ (u, y)) (fun a b hab ↦ Or.inr ⟨rfl, hab⟩)
        · intro p hp q hq
          simp only [rowEmitPairs, List.mem_map] at hp
          simp only [List.mem_flatMap, rowEmitPairs, List.mem_map] at hq
          rcases hp with ⟨_, _, rfl⟩
          rcases hq with ⟨u', hu', _, _, rfl⟩
          exact Or.inl (hpw.1 u' hu')
    exact hflat _ (fun u hu ↦ by rw [List.mem_range'_1] at hu; omega) hPw_range
/-! ### 4. Cursor Invariant & Stage-by-Stage Specification of `pacedBFSNext` -/
/-- Remaining pairs to be emitted starting from cursor state `st`. -/
@[expose] noncomputable def remPairs (G : CSRGraph) (N Q : ℕ) (st0 st : RAMState) : List (ℕ × ℕ) :=
  let u := st.regs 9
  let mode := st.regs 10
  if mode = 0 then allPairsFrom G N Q st0 u
  else if mode = 1 then
    ((rowZList Q st0 u).drop (st.regs 13)).map (fun y ↦ (u, y)) ++
      allPairsFrom G N Q st0 (u + 1)
  else if mode = 2 then
    (((rowZList Q st0 u).drop (st.regs 13)) ++ rowTailFrom G N Q st0 u 0).map (fun y ↦ (u, y)) ++
      allPairsFrom G N Q st0 (u + 1)
  else
    (rowTailFrom G N Q st0 u (st.regs 19)).map (fun y ↦ (u, y)) ++
      allPairsFrom G N Q st0 (u + 1)
theorem remPairs_eq (G : CSRGraph) (N Q : ℕ) (st0 st : RAMState) :
    remPairs G N Q st0 st =
      let u := st.regs 9
        let mode := st.regs 10
        if mode = 0 then allPairsFrom G N Q st0 u
        else if mode = 1 then
          ((rowZList Q st0 u).drop (st.regs 13)).map (fun y ↦ (u, y)) ++
            allPairsFrom G N Q st0 (u + 1)
        else if mode = 2 then
          (((rowZList Q st0 u).drop (st.regs 13)) ++ rowTailFrom G N Q st0 u 0).map (fun y ↦ (u,
            y)) ++
            allPairsFrom G N Q st0 (u + 1)
        else
          (rowTailFrom G N Q st0 u (st.regs 19)).map (fun y ↦ (u, y)) ++
            allPairsFrom G N Q st0 (u + 1) := rfl
/-- Cursor invariant preserved across every `pacedBFSNext` call. -/
structure PacedEnumInv (G : CSRGraph) (N Q K ℓ : ℕ) (sorted : Bool)
    (st0 st : RAMState) : Prop where
  hData : ValidPacedData G N Q K ℓ sorted st0
  hr0 : st.regs 0 = N
  hr3 : st.regs 3 = Q
  hr4 : st.regs 4 = G.numVerts
  hr5 : st.regs 5 = G.numEdges
  hr6 : st.regs 6 = K
  hr7 : st.regs 7 = ℓ
  hr8 : st.regs 8 = max 1 N
  hRO : ∀ b, b ≠ 28 → b ≠ 29 → b ≠ 30 → b ≠ 31 → ∀ a, st.mem b a = st0.mem b a
  hCurU : st.regs 9 ≤ N
  hMode : st.regs 10 ≤ 3
  hStampsLe : ∀ v < G.numVerts, st.mem 28 v ≤ st.regs 9 + if st.regs 10 = 0 then 0 else 1
  hTLe : ∀ y < N, st.mem 30 y ≤ st.regs 9 + if st.regs 10 = 0 then 0 else 1
  hInZLe : ∀ y < N, st.mem 31 y ≤ st.regs 9 + if st.regs 10 = 0 then 0 else 1
  hMode1 : st.regs 10 = 1 →
    st.regs 9 < N ∧
    let c := st0.mem 19 (st.regs 9 * Q)
    st.regs 11 = st0.mem 26 c ∧
    st.regs 12 = st0.mem 26 (c + 1) - st0.mem 26 c ∧
    st.regs 12 < K ∧ st.regs 13 < st.regs 12
  hMode2 : st.regs 10 = 2 →
    st.regs 9 < N ∧
    let c := st0.mem 19 (st.regs 9 * Q)
    st.regs 11 = st0.mem 26 c ∧
    st.regs 12 = K ∧
    st0.mem 26 (c + 1) - st0.mem 26 c = K ∧
    st.regs 13 < K ∧
    BFSStateInv G N Q (st.regs 9) st ∧
    ((st.regs 16 = G.numVerts ∧ st.regs 14 = st.regs 15) ∨
      st.regs 13 * max 1 N ≤ bfsWork G st) ∧
    (∀ y < N, st.mem 31 y = st.regs 9 + 1 ↔
      ∃ j < st.regs 13, st0.mem 27 (st.regs 11 + j) = y)
  hMode3 : st.regs 10 = 3 →
    st.regs 9 < N ∧
    st.regs 19 ≤ N ∧
    (∀ y < N, st.mem 30 y = st.regs 9 + 1 ↔ G.reaches (st.regs 9 * Q) (y * Q + 1)) ∧
    (∀ y < N, st.mem 31 y = st.regs 9 + 1 ↔ y ∈ rowZList Q st0 (st.regs 9))
private theorem pacedStageABody_spec (inp : RAMInput) (z : RAMState) (N u : ℕ)
    (hu : u < N) (hz9 : z.regs 9 = u) (hlt : z.regs 19 < N)
    (hTle : z.mem 30 (z.regs 19) ≤ u + 1) (hZle : z.mem 31 (z.regs 19) ≤ u + 1) :
    let sc := z.regs 19
    let (zb, sb, mb) := pacedStageABody.exec inp z
    zb = (if z.mem 30 sc = u + 1 ∧ z.mem 31 sc ≠ u + 1 then
        ((((((z.setReg 30 (z.mem 30 sc)).setReg 31 (z.mem 31 sc)).setReg 20 1).setReg
          21 u).setReg 22 sc).setReg 19 (sc + 1))
      else
        ((z.setReg 30 (z.mem 30 sc)).setReg 31 (z.mem 31 sc)).setReg 19 (sc + 1)) ∧
    sb ≤ 15 ∧ mb ≤ max (N + 1) 35 := by
  dsimp only
  simp only [pacedStageABody, RAMProg.seqList_singleton,
    RAMProg.seqList_cons_cons, RAMProg.exec_skip, RAMProg.exec_assign,
    RAMProg.exec_load, RAMProg.exec_seq, RAMProg.exec_ite,
    RAMExpr.eval_lit, RAMExpr.eval_reg,
    RAMExpr.eval_binOp, RAMExpr.ops_lit, RAMExpr.ops_reg,
    RAMExpr.ops_binOp, RAMExpr.maxVal_lit, RAMExpr.maxVal_reg,
    RAMExpr.maxVal_binOp, RAMBinOp.eval_def, RAMState.setReg_regs_self,
    RAMState.setReg_mem, RAMState.setReg_regs_ne _ (by decide : (19 : ℕ) ≠ 30),
    RAMState.setReg_regs_ne _ (by decide : (19 : ℕ) ≠ 31),
    RAMState.setReg_regs_ne _ (by decide : (19 : ℕ) ≠ 20),
    RAMState.setReg_regs_ne _ (by decide : (19 : ℕ) ≠ 21),
    RAMState.setReg_regs_ne _ (by decide : (30 : ℕ) ≠ 31),
    RAMState.setReg_regs_ne _ (by decide : (9 : ℕ) ≠ 30),
    RAMState.setReg_regs_ne _ (by decide : (9 : ℕ) ≠ 31),
    RAMState.setReg_regs_ne _ (by decide : (9 : ℕ) ≠ 20), hz9]
  by_cases hT : z.mem 30 (z.regs 19) = u + 1
  · by_cases hZ : z.mem 31 (z.regs 19) = u + 1
    · simp only [hT, hZ, ne_eq, not_true_eq_false, and_false, ↓reduceIte,
        show ((1 : ℕ) ≠ 0) = True by decide,
        RAMState.setReg_regs_ne _ (by decide : (19 : ℕ) ≠ 30),
        RAMState.setReg_regs_ne _ (by decide : (19 : ℕ) ≠ 31)]
      exact ⟨trivial, by omega, by repeat' first | apply max_le | omega⟩
    · simp only [hT, hZ, ne_eq, not_false_eq_true, and_self, ↓reduceIte,
        show ((1 : ℕ) ≠ 0) = True by decide, show ((0 : ℕ) ≠ 0) = False by decide,
        RAMState.setReg_regs_ne _ (by decide : (19 : ℕ) ≠ 30),
        RAMState.setReg_regs_ne _ (by decide : (19 : ℕ) ≠ 31),
        RAMState.setReg_regs_ne _ (by decide : (19 : ℕ) ≠ 20),
        RAMState.setReg_regs_ne _ (by decide : (19 : ℕ) ≠ 21),
        RAMState.setReg_regs_ne _ (by decide : (19 : ℕ) ≠ 22)]
      exact ⟨trivial, by omega, by repeat' first | apply max_le | omega⟩
  · simp only [hT, false_and, ↓reduceIte, show ((0 : ℕ) ≠ 0) = False by decide,
      RAMState.setReg_regs_ne _ (by decide : (19 : ℕ) ≠ 30),
      RAMState.setReg_regs_ne _ (by decide : (19 : ℕ) ≠ 31)]
    exact ⟨trivial, by omega, by repeat' first | apply max_le | omega⟩
theorem pacedStageA_spec (G : CSRGraph) (N Q K ℓ : ℕ) (sorted : Bool)
    (inp : RAMInput) (st0 st : RAMState)
    (h : PacedEnumInv G N Q K ℓ sorted st0 st) (hr20 : st.regs 20 = 0) :
    let (st', s, m) := pacedStageAProg.exec inp st
    PacedEnumInv G N Q K ℓ sorted st0 st' ∧
    (st'.regs 20 = 0 ∨ st'.regs 20 = 1) ∧
    (st.regs 10 ≠ 3 → st' = st) ∧
    (st.regs 10 = 3 →
      match rowTailFrom G N Q st0 (st.regs 9) (st.regs 19) with
      | [] => st'.regs 20 = 0 ∧ st'.regs 10 = 0 ∧ st'.regs 9 = st.regs 9 + 1
      | y :: _ => st'.regs 20 = 1 ∧ st'.regs 21 = st.regs 9 ∧ st'.regs 22 = y ∧
          remPairs G N Q st0 st = (st.regs 9, y) :: remPairs G N Q st0 st') ∧
    s ≤ 25 * N + 20 ∧
    m ≤ max (N + 1) 35 := by
  dsimp [-ne_eq, pacedStageAProg, RAMProg.exec_ite, -RAMProg.exec_seq]
  by_cases hm3 : st.regs 10 = 3
  · simp only [hm3, ↓reduceIte, show ((1 : ℕ) ≠ 0) = True by decide]
    obtain ⟨hu, hscLe, hTIff, hInZIff⟩ := h.hMode3 hm3
    set u := st.regs 9
    have hseq : ∀ a b s, (RAMProg.seq a b).exec inp s =
        let r1 := a.exec inp s; let r2 := b.exec inp r1.1
        (r2.1, r1.2.1 + r2.2.1, max r1.2.2 r2.2.2) := fun _ _ _ ↦ rfl
    have hwhile : ∀ (fuel : ℕ) (z : RAMState),
        z.regs 0 = N → z.regs 9 = u → z.regs 10 = 3 → z.regs 20 = 0 →
        z.regs 19 ≤ N → N - z.regs 19 ≤ fuel →
        (∀ r, r < 30 → r ≠ 19 → r ≠ 20 → r ≠ 21 → r ≠ 22 → z.regs r = st.regs r) →
        z.mem = st.mem →
        let (z', sw, mw) := RAMProg.execWhile
          (.binOp .and (.binOp .eq (.reg 20) (.lit 0)) (.binOp .lt (.reg 19) (.reg 0)))
          inp (pacedStageABody.exec inp) fuel z
        (∀ r, r < 30 → r ≠ 19 → r ≠ 20 → r ≠ 21 → r ≠ 22 → z'.regs r = st.regs r) ∧
        z'.mem = st.mem ∧ z'.regs 19 ≤ N ∧
        (match rowTailFrom G N Q st0 u (z.regs 19) with
         | [] => z'.regs 20 = 0 ∧ z'.regs 19 = N
         | y :: rest => z'.regs 20 = 1 ∧ z'.regs 21 = u ∧ z'.regs 22 = y ∧
             rowTailFrom G N Q st0 u (z'.regs 19) = rest) ∧
        sw ≤ 22 * (N - z.regs 19) + 6 ∧ mw ≤ max (N + 1) 35 := by
      intro fuel
      induction fuel with
      | zero =>
        intro z hz0 hz9 hz10 hz20 hz19 hrem hzr hzm
        have hz19N : z.regs 19 = N := by omega
        dsimp only [RAMProg.execWhile_zero, RAMProg.execWhile_succ]
        have hnil : rowTailFrom G N Q st0 u (z.regs 19) = [] := by
          simp [rowTailFrom, hz19N]
        rw [hnil]
        exact ⟨hzr, hzm, by omega, ⟨hz20, hz19N⟩, by omega, Nat.zero_le _⟩
      | succ fuel ih =>
        intro z hz0 hz9 hz10 hz20 hz19 hrem hzr hzm
        simp only [RAMProg.execWhile_succ, RAMExpr.eval_lit,
          RAMExpr.eval_reg, RAMExpr.eval_binOp, RAMExpr.ops_lit,
          RAMExpr.ops_reg, RAMExpr.ops_binOp, RAMExpr.maxVal_lit,
          RAMExpr.maxVal_reg, RAMExpr.maxVal_binOp, RAMBinOp.eval_def,
          hz20, hz0]
        by_cases hlt : z.regs 19 < N
        · simp only [hlt, and_self, ↓reduceIte, show ((1 : ℕ) ≠ 0) = True by decide,
            show ((1 : ℕ) = 0) = False by decide]
          set sc := z.regs 19
          have hTle := h.hTLe sc hlt
          have hZle := h.hInZLe sc hlt
          simp only [hm3, show (3 : ℕ) ≠ 0 by decide, ↓reduceIte] at hTle hZle
          have hbd := pacedStageABody_spec inp z N u hu hz9 hlt (by rw [hzm]; exact hTle)
            (by rw [hzm]; exact hZle)
          rcases hbd_eq : pacedStageABody.exec inp z with ⟨zb, sb, mb⟩
          rw [hbd_eq] at hbd; dsimp only at hbd
          obtain ⟨hzb, hsb, hmb⟩ := hbd
          rw [hzm] at hzb
          change zb = if st.mem 30 sc = u + 1 ∧ st.mem 31 sc ≠ u + 1 then
            ((((((z.setReg 30 (st.mem 30 sc)).setReg 31 (st.mem 31 sc)).setReg 20 1).setReg
              21 u).setReg 22 sc).setReg 19 (sc + 1))
            else ((z.setReg 30 (st.mem 30 sc)).setReg 31 (st.mem 31 sc)).setReg 19 (sc + 1) at hzb
          dsimp only; rw [hzb]
          have htail_step : rowTailFrom G N Q st0 u sc =
              if st.mem 30 sc = u + 1 ∧ st.mem 31 sc ≠ u + 1 then
                sc :: rowTailFrom G N Q st0 u (sc + 1)
              else rowTailFrom G N Q st0 u (sc + 1) := by
            have hpred : (G.reaches (u * Q) (sc * Q + 1) ∧ sc ∉ rowZList Q st0 u) ↔
                (st.mem 30 sc = u + 1 ∧ st.mem 31 sc ≠ u + 1) := by
              rw [← hTIff sc hlt, ← hInZIff sc hlt]
            have hrg : List.range' sc (N - sc) = sc :: List.range' (sc + 1) (N - (sc + 1)) := by
              have : N - sc = (N - (sc + 1)) + 1 := by omega
              rw [this, List.range'_succ]
            dsimp only [rowTailFrom]
            rw [hrg, List.filter_cons]
            by_cases hc : st.mem 30 sc = u + 1 ∧ st.mem 31 sc ≠ u + 1
            · simp [hc, hpred.mpr hc]
            · have hnc : ¬ (G.reaches (u * Q) (sc * Q + 1) ∧ sc ∉ rowZList Q st0 u) :=
                fun h2 ↦ hc (hpred.mp h2)
              simp [hc, hnc]
          by_cases hc : st.mem 30 sc = u + 1 ∧ st.mem 31 sc ≠ u + 1
          · simp only [show (st.mem 30 sc = u + 1 ∧ st.mem 31 sc ≠ u + 1) ↔ True from
              iff_true_intro hc, ↓reduceIte] at htail_step ⊢
            set z1 :=
              ((((((z.setReg 30 (st.mem 30 sc)).setReg 31 (st.mem 31 sc)).setReg 20 1).setReg
                21 u).setReg 22 sc).setReg 19 (sc + 1))
            -- Next iteration sees `regs 20 = 1`, so `while` exits immediately!
            have hnext : ∃ sn mn, RAMProg.execWhile
                (.binOp .and (.binOp .eq (.reg 20) (.lit 0)) (.binOp .lt (.reg 19) (.reg 0)))
                inp (pacedStageABody.exec inp) fuel z1 = (z1, sn, mn) ∧
                sn ≤ 5 ∧ mn ≤ max (N + 1) 35 := by
              cases fuel with
              | zero => exact ⟨0, 0, rfl, by omega, Nat.zero_le _⟩
              | succ f' =>
                have hr20_1 : z1.regs 20 = 1 := by simp [z1]
                have hr19_1 : z1.regs 19 = sc + 1 := by simp [z1]
                have hr0_1 : z1.regs 0 = N := by simp [z1, hz0]
                simp only [RAMProg.execWhile_succ, RAMExpr.eval_lit,
                  RAMExpr.eval_reg, RAMExpr.eval_binOp, RAMExpr.ops_lit,
                  RAMExpr.ops_reg, RAMExpr.ops_binOp, RAMExpr.maxVal_lit,
                  RAMExpr.maxVal_reg, RAMExpr.maxVal_binOp,
                  RAMBinOp.eval_def, hr20_1, hr19_1, hr0_1,
                  show ((1 : ℕ) = 0) = False by decide, ↓reduceIte,
                  show ((0 : ℕ) ≠ 0) = False by decide, false_and]
                exact ⟨_, _, rfl, by omega, by split_ifs <;> repeat' first | apply max_le | omega⟩
            rcases hnext with ⟨sn, mn, hnext, hsn, hmn⟩
            rw [hnext, htail_step]; dsimp only
            refine ⟨fun r hr h19 h20 h21 h22 ↦ by
                simp [z1, show r ≠ 30 by omega, show r ≠ 31 by omega, h19, h20, h21, h22,
                  hzr r hr h19 h20 h21 h22],
              by simp [z1, hzm], by simp [z1]; omega,
              ⟨by simp [z1], by simp [z1], by simp [z1], by simp [z1]⟩,
              by omega, by repeat' first | apply max_le | exact hmb | exact hmn | omega⟩
          · simp only [show (st.mem 30 sc = u + 1 ∧ st.mem 31 sc ≠ u + 1) ↔ False from
              iff_false_intro hc, ↓reduceIte] at htail_step ⊢
            set z1 := ((z.setReg 30 (st.mem 30 sc)).setReg 31 (st.mem 31 sc)).setReg 19 (sc + 1)
            have hih := ih z1 (by simp [z1, hz0]) (by simp [z1, hz9]) (by simp [z1, hz10])
              (by simp [z1, hz20]) (by simp [z1]; omega) (by simp [z1]; omega)
              (fun r hr h19 h20 h21 h22 ↦ by
                simp [z1, show r ≠ 30 by omega, show r ≠
                  31 by omega, h19, hzr r hr h19 h20 h21 h22])
              (by simp [z1, hzm])
            rcases hrw : RAMProg.execWhile
                (.binOp .and (.binOp .eq (.reg 20) (.lit 0)) (.binOp .lt (.reg 19) (.reg 0)))
                inp (pacedStageABody.exec inp) fuel z1 with ⟨z', sw', mw'⟩
            rw [hrw] at hih; dsimp only at hih ⊢
            obtain ⟨hwr, hwm, hw19, hwmch, hws, hwmw⟩ := hih
            rw [show z1.regs 19 = sc + 1 from by simp [z1]] at hwmch hws
            rw [htail_step]
            refine ⟨hwr, hwm, hw19, hwmch, by omega,
              by repeat' first | apply max_le | exact hmb | exact hwmw | omega⟩
        · have hscN : z.regs 19 = N := by omega
          simp only [hlt, and_false, ↓reduceIte, show ((0 : ℕ) ≠ 0) = False by decide]
          have hnil : rowTailFrom G N Q st0 u (z.regs 19) = [] := by
            simp [rowTailFrom, hscN]
          rw [hnil]
          exact ⟨hzr, hzm, by omega, ⟨hz20, hscN⟩, by omega,
            by repeat' first | apply max_le | omega⟩
    rw [hseq]; dsimp [-ne_eq, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
    rw [h.hr0]
    have hw := hwhile N st h.hr0 rfl hm3 hr20 hscLe (by omega) (fun _ _ _ _ _ _ ↦ rfl) rfl
    rcases hrw : RAMProg.execWhile
        (.binOp .and (.binOp .eq (.reg 20) (.lit 0)) (.binOp .lt (.reg 19) (.reg 0)))
        inp (pacedStageABody.exec inp) N st with ⟨z1, sw, mw⟩
    rw [hrw] at hw; dsimp only at hw ⊢
    obtain ⟨hwr, hwm, hw19, hwmch, hws, hwmw⟩ := hw
    cases htail : rowTailFrom G N Q st0 u (st.regs 19) with
    | nil =>
      rw [htail] at hwmch
      obtain ⟨hz20, hz19⟩ := hwmch
      simp only [hz20, ↓reduceIte, show ((1 : ℕ) ≠ 0) = True by decide]
      rw [hwr 9 (by omega) (by decide) (by decide) (by decide) (by decide)]
      set st' := (z1.setReg 9 (u + 1)).setReg 10 0
      have hInv' : PacedEnumInv G N Q K ℓ sorted st0 st' :=
        { hData := h.hData,
          hr0 := by simp [st', hwr 0 (by omega) (by decide) (by decide) (by decide) (by decide),
            h.hr0],
          hr3 := by simp [st', hwr 3 (by omega) (by decide) (by decide) (by decide) (by decide),
            h.hr3],
          hr4 := by simp [st', hwr 4 (by omega) (by decide) (by decide) (by decide) (by decide),
            h.hr4],
          hr5 := by simp [st', hwr 5 (by omega) (by decide) (by decide) (by decide) (by decide),
            h.hr5],
          hr6 := by simp [st', hwr 6 (by omega) (by decide) (by decide) (by decide) (by decide),
            h.hr6],
          hr7 := by simp [st', hwr 7 (by omega) (by decide) (by decide) (by decide) (by decide),
            h.hr7],
          hr8 := by simp [st', hwr 8 (by omega) (by decide) (by decide) (by decide) (by decide),
            h.hr8],
          hRO := fun b h28 h29 h30 h31 a ↦ by
            simp only [st', RAMState.setReg_mem, hwm]; exact h.hRO b h28 h29 h30 h31 a,
          hCurU := by simp [st']; omega,
          hMode := by simp [st'],
          hStampsLe := fun v hv ↦ by
            simp only [st', RAMState.setReg_mem, RAMState.setReg_regs_self,
              RAMState.setReg_regs_ne _ (by decide : (9 : ℕ) ≠ 10), ↓reduceIte, add_zero, hwm]
            have := h.hStampsLe v hv; simp only [hm3, show (3 : ℕ) ≠
              0 by decide, ↓reduceIte] at this
            exact this,
          hTLe := fun y hy ↦ by
            simp only [st', RAMState.setReg_mem, RAMState.setReg_regs_self,
              RAMState.setReg_regs_ne _ (by decide : (9 : ℕ) ≠ 10), ↓reduceIte, add_zero, hwm]
            have := h.hTLe y hy; simp only [hm3, show (3 : ℕ) ≠ 0 by decide, ↓reduceIte] at this
            exact this,
          hInZLe := fun y hy ↦ by
            simp only [st', RAMState.setReg_mem, RAMState.setReg_regs_self,
              RAMState.setReg_regs_ne _ (by decide : (9 : ℕ) ≠ 10), ↓reduceIte, add_zero, hwm]
            have := h.hInZLe y hy; simp only [hm3, show (3 : ℕ) ≠ 0 by decide, ↓reduceIte] at this
            exact this,
          hMode1 := fun h1 ↦ by simp [st'] at h1,
          hMode2 := fun h2 ↦ by simp [st'] at h2,
          hMode3 := fun h3 ↦ by simp [st'] at h3 }
      refine ⟨hInv', Or.inl (by simp [st', hz20]), fun hne ↦ absurd rfl hne,
        fun _ ↦ ⟨by simp [st', hz20], by simp [st'], by simp [st']⟩,
        by omega, by repeat' first | apply max_le | exact hwmw | omega⟩
    | cons y rest =>
      rw [htail] at hwmch
      obtain ⟨hz20, hz21, hz22, hzrest⟩ := hwmch
      simp only [hz20, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte,
        show ((0 : ℕ) ≠ 0) = False by decide]
      have hInv' : PacedEnumInv G N Q K ℓ sorted st0 z1 :=
        { hData := h.hData,
          hr0 := (hwr 0 (by omega) (by decide) (by decide) (by decide) (by decide)).trans h.hr0,
          hr3 := (hwr 3 (by omega) (by decide) (by decide) (by decide) (by decide)).trans h.hr3,
          hr4 := (hwr 4 (by omega) (by decide) (by decide) (by decide) (by decide)).trans h.hr4,
          hr5 := (hwr 5 (by omega) (by decide) (by decide) (by decide) (by decide)).trans h.hr5,
          hr6 := (hwr 6 (by omega) (by decide) (by decide) (by decide) (by decide)).trans h.hr6,
          hr7 := (hwr 7 (by omega) (by decide) (by decide) (by decide) (by decide)).trans h.hr7,
          hr8 := (hwr 8 (by omega) (by decide) (by decide) (by decide) (by decide)).trans h.hr8,
          hRO := fun b h28 h29 h30 h31 a ↦ by rw [hwm]; exact h.hRO b h28 h29 h30 h31 a,
          hCurU := by
            rw [hwr 9 (by omega) (by decide) (by decide) (by decide) (by decide)]; exact h.hCurU,
          hMode := by
            rw [hwr 10 (by omega) (by decide) (by decide) (by decide) (by decide)]; exact h.hMode,
          hStampsLe := fun v hv ↦ by
            rw [hwm, hwr 9 (by omega) (by decide) (by decide) (by decide) (by decide),
              hwr 10 (by omega) (by decide) (by decide) (by decide) (by decide)]
            exact h.hStampsLe v hv,
          hTLe := fun y hy ↦ by
            rw [hwm, hwr 9 (by omega) (by decide) (by decide) (by decide) (by decide),
              hwr 10 (by omega) (by decide) (by decide) (by decide) (by decide)]
            exact h.hTLe y hy,
          hInZLe := fun y hy ↦ by
            rw [hwm, hwr 9 (by omega) (by decide) (by decide) (by decide) (by decide),
              hwr 10 (by omega) (by decide) (by decide) (by decide) (by decide)]
            exact h.hInZLe y hy,
          hMode1 := fun h1 ↦ by
            rw [hwr 10 (by omega) (by decide) (by decide) (by decide) (by decide)] at h1; omega,
          hMode2 := fun h2 ↦ by
            rw [hwr 10 (by omega) (by decide) (by decide) (by decide) (by decide)] at h2; omega,
          hMode3 := fun _ ↦ by
            rw [hwm, hwr 9 (by omega) (by decide) (by decide) (by decide) (by decide)]
            exact ⟨hu, hw19, hTIff, hInZIff⟩ }
      have hrem_eq : remPairs G N Q st0 st = (u, y) :: remPairs G N Q st0 z1 := by
        dsimp only [remPairs]
        have hz9' : z1.regs 9 = u :=
          hwr 9 (by omega) (by decide) (by decide) (by decide) (by decide)
        have hz10' : z1.regs 10 = 3 :=
          (hwr 10 (by omega) (by decide) (by decide) (by decide) (by decide)).trans hm3
        simp only [hm3, hz9', hz10', show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide,
          show (3 : ℕ) ≠ 2 by decide, ↓reduceIte, show st.regs 9 = u from rfl, htail, hzrest,
          List.map_cons, List.cons_append]
      refine ⟨hInv', Or.inr trivial, fun hne ↦ absurd rfl hne,
        fun _ ↦ ⟨trivial, hz21, hz22, hrem_eq⟩,
        by omega, by repeat' first | apply max_le | exact hwmw | omega⟩
  · simp only [hm3, ↓reduceIte, show ((0 : ℕ) ≠ 0) = False by decide]
    refine ⟨h, Or.inl hr20, by simp, False.elim, by omega,
      by have := h.hMode; repeat' first | apply max_le | omega⟩
end
end Papers.arxiv_2101_01945
