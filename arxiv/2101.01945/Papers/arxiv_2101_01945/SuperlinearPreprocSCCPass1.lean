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
# Section 7.1 Support: Linear-Time Kosaraju 2-Pass SCC Decomposition on CSR Graphs

Implements a verified, flat iterative Kosaraju 2-pass SCC algorithm (`kosarajuSCCProg`) operating
on an unlabeled CSR graph `G` (banks `1, 2`) and its reversal `GR` (banks `11, 12`) in `O(V + M)`
Word-RAM steps:

1. **Pass 1 (`kosarajuPass1Prog`)**: iterative DFS on `GR` producing a finish-order permutation
   `order` in bank `18` such that whenever `G.hasEdge a b` and `¬ G.reaches b a`, some vertex `y`
   in `b`'s SCC finishes strictly after every vertex reachable from `a` in `GR`.
2. **Pass 2 (`kosarajuPass2Prog`)**: iterative BFS on `G` scanning `order` in reverse, assigning
   SCC IDs `comp[v] ∈ [0 .. ℓ - 1]` (bank `19`) in reverse topological order
   (`G.hasEdge u v → comp[v] ≤ comp[u]`) and simultaneously building flat SCC buckets `sccOff`
   (bank `22`) and `sccVerts` (bank `23`) with zero auxiliary bucket-counting pass.
-/

namespace Papers.arxiv_2101_01945

public section

/-! ### 1. Pure Graph-Theoretic SCC Helpers -/

/-- Mutual reachability (same strongly connected component) in `G`. -/
@[expose] def CSRGraph.SameSCC (G : CSRGraph) (u v : ℕ) : Prop :=
  G.reaches u v ∧ G.reaches v u

theorem CSRGraph.reaches_refl_of_lt {G : CSRGraph} {u : ℕ} (hu : u < G.numVerts) :
    G.reaches u u :=
  ⟨hu, hu, Relation.ReflTransGen.refl⟩

theorem CSRGraph.reaches_single {G : CSRGraph} {u v : ℕ} (h : G.hasEdge u v) :
    G.reaches u v :=
  ⟨h.1, G.hasEdge_snd_lt h, Relation.ReflTransGen.single h⟩

theorem CSRGraph.reaches_trans {G : CSRGraph} {u v w : ℕ}
    (h1 : G.reaches u v) (h2 : G.reaches v w) : G.reaches u w :=
  ⟨h1.1, h2.2.1, h1.2.2.trans h2.2.2⟩

theorem CSRGraph.reaches_rev_iff {G GR : CSRGraph}
    (hV : GR.numVerts = G.numVerts)
    (hrev : ∀ u v, GR.hasEdge u v ↔ G.hasEdge v u)
    (u v : ℕ) : GR.reaches u v ↔ G.reaches v u := by
  constructor
  · rintro ⟨hu, hv, hrt⟩
    refine ⟨hV ▸ hv, hV ▸ hu, ?_⟩
    clear hu hv
    induction hrt with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hstep ih => exact (Relation.ReflTransGen.single ((hrev _ _).mp hstep)).trans ih
  · rintro ⟨hv, hu, hrt⟩
    refine ⟨hV.symm ▸ hu, hV.symm ▸ hv, ?_⟩
    clear hu hv
    induction hrt with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hstep ih => exact (Relation.ReflTransGen.single ((hrev _ _).mpr hstep)).trans ih

/-- Along any `G`-path from `r` to `v` where `¬ G.reaches v r`, there is a first escape edge
`a → b` with `SameSCC G r a`, `G.hasEdge a b`, `¬ G.reaches b r`, and `G.reaches b v`. -/
theorem CSRGraph.exists_scc_escape_edge {G : CSRGraph} {r v : ℕ}
    (hrv : G.reaches r v) (hno : ¬ G.reaches v r) :
    ∃ a b, G.SameSCC r a ∧ G.hasEdge a b ∧ ¬ G.SameSCC a b ∧ G.reaches b v := by
  have hgen : ∀ x, Relation.ReflTransGen G.hasEdge r x →
      x < G.numVerts → ¬ G.reaches x r →
      ∃ a b, G.SameSCC r a ∧ G.hasEdge a b ∧ ¬ G.SameSCC a b ∧ G.reaches b x := by
    intro x hrt
    induction hrt with
    | refl =>
      intro hx hnr; exact (hnr (G.reaches_refl_of_lt hx)).elim
    | @tail y z hry hyz ih =>
      intro hz hnz
      have hy_lt : y < G.numVerts := hyz.1
      by_cases hyr : G.reaches y r
      · refine ⟨y, z, ⟨⟨hrv.1, hy_lt, hry⟩, hyr⟩, hyz, ?_, G.reaches_refl_of_lt hz⟩
        intro hsame
        exact hnz (CSRGraph.reaches_trans hsame.2 hyr)
      · obtain ⟨a, b, hsa, hab, hnab, hby⟩ := ih hy_lt hyr
        exact ⟨a, b, hsa, hab, hnab, CSRGraph.reaches_trans hby (G.reaches_single hyz)⟩
  exact hgen v hrv.2.2 hrv.2.1 hno

/-! ### 2. Word-RAM Programs for Kosaraju Pass 1 & Pass 2 -/

/-- One micro-step of iterative DFS on `GR` (banks `11, 12`), using banks `15..18` (`color`,
`curEdge`, `stack`, `order`) and registers `30..38`. -/
@[expose] def kosarajuPass1Body : RAMProg :=
  .ite (.reg 30)
    (RAMProg.seqList
      [ .load 33 (.lit 17) (.binOp .sub (.reg 30) (.lit 1))
      , .load 34 (.lit 16) (.reg 33)
      , .load 35 (.lit 11) (.binOp .add (.reg 33) (.lit 1))
      , .ite (.binOp .lt (.reg 34) (.reg 35))
          (RAMProg.seqList
            [ .store (.lit 16) (.reg 33) (.binOp .add (.reg 34) (.lit 1))
            , .load 36 (.lit 12) (.reg 34)
            , .load 37 (.lit 15) (.reg 36)
            , .ite (.binOp .eq (.reg 37) (.lit 0))
                (RAMProg.seqList
                  [ .store (.lit 15) (.reg 36) (.lit 1)
                  , .load 38 (.lit 11) (.reg 36)
                  , .store (.lit 16) (.reg 36) (.reg 38)
                  , .store (.lit 17) (.reg 30) (.reg 36)
                  , .assign 30 (.binOp .add (.reg 30) (.lit 1))
                  ])
                .skip
            ])
          (RAMProg.seqList
            [ .assign 30 (.binOp .sub (.reg 30) (.lit 1))
            , .store (.lit 15) (.reg 33) (.lit 2)
            , .store (.lit 18) (.reg 32) (.reg 33)
            , .assign 32 (.binOp .add (.reg 32) (.lit 1))
            ])
      ])
    (RAMProg.seqList
      [ .assign 33 (.reg 31)
      , .assign 31 (.binOp .add (.reg 31) (.lit 1))
      , .load 34 (.lit 15) (.reg 33)
      , .ite (.binOp .eq (.reg 34) (.lit 0))
          (RAMProg.seqList
            [ .store (.lit 15) (.reg 33) (.lit 1)
            , .load 35 (.lit 11) (.reg 33)
            , .store (.lit 16) (.reg 33) (.reg 35)
            , .store (.lit 17) (.lit 0) (.reg 33)
            , .assign 30 (.lit 1)
            ])
          .skip
      ])

/-- Kosaraju Pass 1: flat `O(V + M)` iterative DFS on `GR` (banks `11, 12`) producing finish order
in bank `18`. Expects `r4 = V`, `r5 = M`, and bank `15` zeroed on `0 .. V - 1`. -/
@[expose] def kosarajuPass1Prog : RAMProg :=
  RAMProg.seqList
    [ .assign 30 (.lit 0)
    , .assign 31 (.lit 0)
    , .assign 32 (.lit 0)
    , .whileFuel
        (.binOp .add (.binOp .add (.binOp .mul (.lit 3) (.reg 4)) (.reg 5)) (.lit 2))
        (.binOp .add (.reg 30) (.binOp .lt (.reg 31) (.reg 4)))
        kosarajuPass1Body
    ]

/-- One micro-step of Kosaraju Pass 2 BFS on `G` (banks `1, 2`) in reverse `order` (bank `18`),
writing `comp` (bank `19`), `compSeen` (bank `20`), `sccOff` (bank `22`), `sccVerts` (bank `23`),
and `r7 = ℓ`. -/
@[expose] def kosarajuPass2Body : RAMProg :=
  .ite (.binOp .lt (.reg 31) (.reg 32))
    (.ite (.binOp .lt (.reg 33) (.reg 34))
      (RAMProg.seqList
        [ .load 35 (.lit 2) (.reg 33)
        , .assign 33 (.binOp .add (.reg 33) (.lit 1))
        , .load 36 (.lit 20) (.reg 35)
        , .ite (.binOp .eq (.reg 36) (.lit 0))
            (RAMProg.seqList
              [ .store (.lit 20) (.reg 35) (.lit 1)
              , .store (.lit 19) (.reg 35) (.binOp .sub (.reg 7) (.lit 1))
              , .store (.lit 23) (.reg 32) (.reg 35)
              , .assign 32 (.binOp .add (.reg 32) (.lit 1))
              ])
            .skip
        ])
      (RAMProg.seqList
        [ .assign 31 (.binOp .add (.reg 31) (.lit 1))
        , .ite (.binOp .lt (.reg 31) (.reg 32))
            (RAMProg.seqList
              [ .load 35 (.lit 23) (.reg 31)
              , .load 33 (.lit 1) (.reg 35)
              , .load 34 (.lit 1) (.binOp .add (.reg 35) (.lit 1))
              ])
            .skip
        ]))
    (RAMProg.seqList
      [ .assign 35 (.binOp .sub (.binOp .sub (.reg 4) (.lit 1)) (.reg 30))
      , .assign 30 (.binOp .add (.reg 30) (.lit 1))
      , .load 36 (.lit 18) (.reg 35)
      , .load 37 (.lit 20) (.reg 36)
      , .ite (.binOp .eq (.reg 37) (.lit 0))
          (RAMProg.seqList
            [ .store (.lit 22) (.reg 7) (.reg 32)
            , .store (.lit 20) (.reg 36) (.lit 1)
            , .store (.lit 19) (.reg 36) (.reg 7)
            , .store (.lit 23) (.reg 32) (.reg 36)
            , .assign 32 (.binOp .add (.reg 32) (.lit 1))
            , .load 33 (.lit 1) (.reg 36)
            , .load 34 (.lit 1) (.binOp .add (.reg 36) (.lit 1))
            , .assign 7 (.binOp .add (.reg 7) (.lit 1))
            ])
          .skip
      ])

theorem kosarajuPass2Body_eq :
    kosarajuPass2Body =
      .ite (.binOp .lt (.reg 31) (.reg 32))
        (.ite (.binOp .lt (.reg 33) (.reg 34))
          (RAMProg.seqList
            [ .load 35 (.lit 2) (.reg 33)
            , .assign 33 (.binOp .add (.reg 33) (.lit 1))
            , .load 36 (.lit 20) (.reg 35)
            , .ite (.binOp .eq (.reg 36) (.lit 0))
                (RAMProg.seqList
                  [ .store (.lit 20) (.reg 35) (.lit 1)
                  , .store (.lit 19) (.reg 35) (.binOp .sub (.reg 7) (.lit 1))
                  , .store (.lit 23) (.reg 32) (.reg 35)
                  , .assign 32 (.binOp .add (.reg 32) (.lit 1))
                  ])
                .skip
            ])
          (RAMProg.seqList
            [ .assign 31 (.binOp .add (.reg 31) (.lit 1))
            , .ite (.binOp .lt (.reg 31) (.reg 32))
                (RAMProg.seqList
                  [ .load 35 (.lit 23) (.reg 31)
                  , .load 33 (.lit 1) (.reg 35)
                  , .load 34 (.lit 1) (.binOp .add (.reg 35) (.lit 1))
                  ])
                .skip
            ]))
        (RAMProg.seqList
          [ .assign 35 (.binOp .sub (.binOp .sub (.reg 4) (.lit 1)) (.reg 30))
          , .assign 30 (.binOp .add (.reg 30) (.lit 1))
          , .load 36 (.lit 18) (.reg 35)
          , .load 37 (.lit 20) (.reg 36)
          , .ite (.binOp .eq (.reg 37) (.lit 0))
              (RAMProg.seqList
                [ .store (.lit 22) (.reg 7) (.reg 32)
                , .store (.lit 20) (.reg 36) (.lit 1)
                , .store (.lit 19) (.reg 36) (.reg 7)
                , .store (.lit 23) (.reg 32) (.reg 36)
                , .assign 32 (.binOp .add (.reg 32) (.lit 1))
                , .load 33 (.lit 1) (.reg 36)
                , .load 34 (.lit 1) (.binOp .add (.reg 36) (.lit 1))
                , .assign 7 (.binOp .add (.reg 7) (.lit 1))
                ])
              .skip
          ]) := rfl

/-- Kosaraju Pass 2: flat `O(V + M)` BFS on `G` scanning `order` (bank `18`) in reverse to assign
SCC IDs `comp` (bank `19`), `ℓ` (reg `7`), and flat buckets `sccOff` / `sccVerts` (banks `22, 23`).
Expects `r4 = V`, `r5 = M`, and bank `20` zeroed on `0 .. V - 1`. -/
@[expose] def kosarajuPass2Prog : RAMProg :=
  RAMProg.seqList
    [ .assign 7 (.lit 0)
    , .assign 30 (.lit 0)
    , .assign 31 (.lit 0)
    , .assign 32 (.lit 0)
    , .assign 33 (.lit 0)
    , .assign 34 (.lit 0)
    , .whileFuel
        (.binOp .add (.binOp .add (.binOp .mul (.lit 2) (.reg 4)) (.reg 5)) (.lit 2))
        (.binOp .add (.binOp .lt (.reg 31) (.reg 32)) (.binOp .lt (.reg 30) (.reg 4)))
        kosarajuPass2Body
    , .store (.lit 22) (.reg 7) (.reg 4)
    ]

theorem kosarajuPass2Prog_eq :
    kosarajuPass2Prog =
      RAMProg.seqList
        [ .assign 7 (.lit 0)
        , .assign 30 (.lit 0)
        , .assign 31 (.lit 0)
        , .assign 32 (.lit 0)
        , .assign 33 (.lit 0)
        , .assign 34 (.lit 0)
        , .whileFuel
            (.binOp .add (.binOp .add (.binOp .mul (.lit 2) (.reg 4)) (.reg 5)) (.lit 2))
            (.binOp .add (.binOp .lt (.reg 31) (.reg 32)) (.binOp .lt (.reg 30) (.reg 4)))
            kosarajuPass2Body
        , .store (.lit 22) (.reg 7) (.reg 4)
        ] := rfl

/-- Combined Kosaraju 2-pass SCC decomposition program. -/
@[expose] def kosarajuSCCProg : RAMProg :=
  RAMProg.seq kosarajuPass1Prog kosarajuPass2Prog

theorem kosarajuSCCProg_eq :
    kosarajuSCCProg = RAMProg.seq kosarajuPass1Prog kosarajuPass2Prog := rfl

/-! ### 3. Pass 1 Invariant, Potential, and Correctness -/

/-- Remaining work potential for a single vertex `u` in Pass 1 DFS on `GR`. -/
@[expose] def dfsVertPot (GR : CSRGraph) (st : RAMState) (u : ℕ) : ℕ :=
  if st.mem 15 u = 0 then 2 + (GR.off (u + 1) - GR.off u)
  else if st.mem 15 u = 1 then 1 + (GR.off (u + 1) - st.mem 16 u)
  else 0

/-- Total Pass 1 potential `(V - rPtr) + ∑ u < V, dfsVertPot GR st u`. -/
@[expose] def dfsPot (GR : CSRGraph) (st : RAMState) : ℕ :=
  (GR.numVerts - st.regs 31) + ∑ u ∈ Finset.range GR.numVerts, dfsVertPot GR st u

/-- Four-case single-state Kosaraju ordering invariant for a pair `(a, b)` with `GR.hasEdge b a`
and `¬ GR.reaches a b`: tracks `S_a = {x | GR.reaches a x}` vs `C' = {y | SameSCC GR b y}`. -/
@[expose] def KosarajuPairInv (GR : CSRGraph) (st : RAMState) (a b : ℕ) : Prop :=
  let sp := st.regs 30
  let ordLen := st.regs 32
  -- Case 1: both `S_a` and `C'` are completely white
  ((∀ x, GR.reaches a x → st.mem 15 x = 0) ∧
    (∀ y, GR.SameSCC b y → st.mem 15 y = 0)) ∨
  -- Case 2: some `stack[k] ∈ C'` is gray on stack with no `S_a` below `k`
  (∃ k < sp, GR.SameSCC b (st.mem 17 k) ∧ ∀ i < k, ¬ GR.reaches a (st.mem 17 i)) ∨
  -- Case 3: all `S_a` are black and some `y ∈ C'` already sits in `order` after all of `S_a`
  ((∀ x, GR.reaches a x → st.mem 15 x = 2) ∧
    ∃ idx < ordLen, GR.SameSCC b (st.mem 18 idx) ∧
      ∀ idx_x < ordLen, GR.reaches a (st.mem 18 idx_x) → idx_x < idx) ∨
  -- Case 4: `C'` is still completely white (while some of `S_a` has been touched)
  (∀ y, GR.SameSCC b y → st.mem 15 y = 0)

/-- Full Pass 1 loop invariant for `kosarajuPass1Prog` on `GR`. -/
structure Pass1Inv (GR : CSRGraph) (st0 st : RAMState) : Prop where
  hregs : ∀ r < 30, st.regs r = st0.regs r
  hmems : ∀ b, b ≠ 15 → b ≠ 16 → b ≠ 17 → b ≠ 18 → ∀ a, st.mem b a = st0.mem b a
  hrPtr_le : st.regs 31 ≤ GR.numVerts
  hsp_le : st.regs 30 ≤ GR.numVerts
  hord_le : st.regs 32 ≤ GR.numVerts
  hcol_le : ∀ u < GR.numVerts, st.mem 15 u ≤ 2
  hrPtr_vis : ∀ r < st.regs 31, st.mem 15 r ≠ 0
  hstack_lt : ∀ i < st.regs 30, st.mem 17 i < GR.numVerts
  hstack_gray : ∀ i < st.regs 30, st.mem 15 (st.mem 17 i) = 1
  hstack_inj : ∀ i j, i < st.regs 30 → j < st.regs 30 → st.mem 17 i = st.mem 17 j → i = j
  hgray_on_stack : ∀ u < GR.numVerts, st.mem 15 u = 1 → ∃ i < st.regs 30, st.mem 17 i = u
  hstack_edge : ∀ i, i + 1 < st.regs 30 → GR.hasEdge (st.mem 17 i) (st.mem 17 (i + 1))
  hord_lt : ∀ i < st.regs 32, st.mem 18 i < GR.numVerts
  hord_black : ∀ i < st.regs 32, st.mem 15 (st.mem 18 i) = 2
  hord_inj : ∀ i j, i < st.regs 32 → j < st.regs 32 → st.mem 18 i = st.mem 18 j → i = j
  hblack_in_ord : ∀ u < GR.numVerts, st.mem 15 u = 2 → ∃ i < st.regs 32, st.mem 18 i = u
  hcur_ge : ∀ u < GR.numVerts, st.mem 15 u ≠ 0 → GR.off u ≤ st.mem 16 u
  hcur_le : ∀ u < GR.numVerts, st.mem 15 u ≠ 0 → st.mem 16 u ≤ GR.off (u + 1)
  hcur_black : ∀ u < GR.numVerts, st.mem 15 u = 2 → st.mem 16 u = GR.off (u + 1)
  hscanned : ∀ u < GR.numVerts, st.mem 15 u ≠ 0 →
    ∀ p, GR.off u ≤ p → p < st.mem 16 u → st.mem 15 (GR.dst p) ≠ 0
  hpair : ∀ a b, GR.hasEdge b a → ¬ GR.reaches a b → KosarajuPairInv GR st a b

private theorem Pass1Inv.stack_reaches {GR : CSRGraph} {st0 st : RAMState}
    (h : Pass1Inv GR st0 st) {i j : ℕ} (hij : i ≤ j) (hj : j < st.regs 30) :
    GR.reaches (st.mem 17 i) (st.mem 17 j) := by
  induction j with
  | zero =>
    have hi0 : i = 0 := Nat.eq_zero_of_le_zero hij
    subst hi0; exact GR.reaches_refl_of_lt (h.hstack_lt 0 hj)
  | succ j ih =>
    rcases Nat.eq_or_lt_of_le hij with rfl | hlt
    · exact GR.reaches_refl_of_lt (h.hstack_lt _ hj)
    · exact CSRGraph.reaches_trans (ih (by omega) (by omega))
        (GR.reaches_single (h.hstack_edge j hj))

private theorem Pass1Inv.sp_lt_of_white {GR : CSRGraph} {st0 st : RAMState}
    (h : Pass1Inv GR st0 st) {w : ℕ} (hw : w < GR.numVerts) (hcw : st.mem 15 w = 0) :
    st.regs 30 < GR.numVerts := by
  have hsub : (Finset.range (st.regs 30)).image (fun i ↦ st.mem 17 i) ⊆
      (Finset.range GR.numVerts).erase w := by
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨i, hi, rfl⟩
    have hi' := Finset.mem_range.mp hi
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_range.mpr (h.hstack_lt i hi')⟩
    intro heq
    have hg := h.hstack_gray i hi'
    rw [heq, hcw] at hg; omega
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injOn (fun i hi j hj hij ↦
    h.hstack_inj i j (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) hij),
    Finset.card_range, Finset.card_erase_of_mem (Finset.mem_range.mpr hw),
    Finset.card_range] at hcard
  omega

private theorem Pass1Inv.ord_lt_of_gray {GR : CSRGraph} {st0 st : RAMState}
    (h : Pass1Inv GR st0 st) {u : ℕ} (hu : u < GR.numVerts) (hcu : st.mem 15 u = 1) :
    st.regs 32 < GR.numVerts := by
  have hsub : (Finset.range (st.regs 32)).image (fun i ↦ st.mem 18 i) ⊆
      (Finset.range GR.numVerts).erase u := by
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨i, hi, rfl⟩
    have hi' := Finset.mem_range.mp hi
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_range.mpr (h.hord_lt i hi')⟩
    intro heq
    have hb := h.hord_black i hi'
    rw [heq, hcu] at hb; omega
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injOn (fun i hi j hj hij ↦
    h.hord_inj i j (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) hij),
    Finset.card_range, Finset.card_erase_of_mem (Finset.mem_range.mpr hu),
    Finset.card_range] at hcard
  omega

private theorem Pass1Inv.black_edge_nonwhite {GR : CSRGraph} {st0 st : RAMState}
    (h : Pass1Inv GR st0 st) {u v : ℕ} (hbu : st.mem 15 u = 2) (hed : GR.hasEdge u v) :
    st.mem 15 v ≠ 0 := by
  rcases hed with ⟨hu, p, hp1, hp2, rfl⟩
  have hcur := h.hcur_black u hu hbu
  exact h.hscanned u hu (by omega) p hp1 (by omega)

/-- Key closure lemma when popping `top = stack[k] ∈ C'` with no other `C' ∪ S_a` below `k`:
every vertex in `S_a` is ALREADY black (`color = 2`) before `top` is popped! -/
private theorem Pass1Inv.all_Sa_black_at_pop {GR : CSRGraph} {st0 st : RAMState}
    (h : Pass1Inv GR st0 st) {a b k : ℕ}
    (hba : GR.hasEdge b a) (hno : ¬ GR.reaches a b)
    (hk_top : k + 1 = st.regs 30)
    (hcur_done : st.mem 16 (st.mem 17 k) = GR.off (st.mem 17 k + 1))
    (hkC : GR.SameSCC b (st.mem 17 k))
    (hnoSa_below : ∀ i < k, ¬ GR.reaches a (st.mem 17 i))
    (hnoC_below : ∀ i < k, ¬ GR.SameSCC b (st.mem 17 i)) :
    ∀ x, GR.reaches a x → st.mem 15 x = 2 := by
  set top := st.mem 17 k
  have htop_lt : top < GR.numVerts := h.hstack_lt k (by omega)
  have htop_edge_nw : ∀ v, GR.hasEdge top v → st.mem 15 v ≠ 0 := by
    rintro v ⟨_, p, hp1, hp2, rfl⟩
    exact h.hscanned top htop_lt (by rw [h.hstack_gray k (by omega)]; omega) p hp1 (by omega)
  -- No vertex in `S_a` is gray, and no vertex in `C'` other than `top` is gray
  have hno_gray_Sa : ∀ x, GR.reaches a x → st.mem 15 x ≠ 1 := by
    intro x hax hgx
    obtain ⟨i, hi, hst_i⟩ := h.hgray_on_stack x hax.2.1 hgx
    by_cases hik : i < k
    · exact hnoSa_below i hik (hst_i ▸ hax)
    · have hik_eq : i = k := by omega
      subst hik_eq
      have htop_eq : top = x := hst_i
      exact hno (CSRGraph.reaches_trans hax (htop_eq ▸ hkC.2))
  have hno_gray_C : ∀ y, GR.SameSCC b y → y ≠ top → st.mem 15 y ≠ 1 := by
    intro y hy hne hgy
    obtain ⟨i, hi, hst_i⟩ := h.hgray_on_stack y hy.1.2.1 hgy
    by_cases hik : i < k
    · exact hnoC_below i hik (hst_i ▸ hy)
    · have hik_eq : i = k := by omega
      subst hik_eq; exact hne hst_i.symm
  -- Helper: any vertex reachable from `top` via a path inside `C' ∪ S_a` is `top` or black
  have hwalk : ∀ z, Relation.ReflTransGen
      (fun u v ↦ GR.hasEdge u v ∧ (GR.SameSCC b v ∨ GR.reaches a v)) top z →
      z = top ∨ st.mem 15 z = 2 := by
    intro z hrt
    induction hrt with
    | refl => exact Or.inl rfl
    | @tail u w _ hstep ih =>
      rcases hstep with ⟨huw, hw_in⟩
      have hnw : st.mem 15 w ≠ 0 := by
        rcases ih with rfl | hbu
        · exact htop_edge_nw w huw
        · exact h.black_edge_nonwhite hbu huw
      by_cases hwt : w = top
      · exact Or.inl hwt
      · right
        have hle : st.mem 15 w ≤ 2 := h.hcol_le w (GR.hasEdge_snd_lt huw)
        have hng : st.mem 15 w ≠ 1 := by
          rcases hw_in with hwC | hwSa
          · exact hno_gray_C w hwC hwt
          · exact hno_gray_Sa w hwSa
        omega
  -- Every `x` with `GR.reaches a x` is reachable from `top` staying inside `C' ∪ S_a`
  have htop_b : Relation.ReflTransGen
      (fun u v ↦ GR.hasEdge u v ∧ (GR.SameSCC b v ∨ GR.reaches a v)) top b := by
    have hgen : ∀ u, Relation.ReflTransGen GR.hasEdge top u → GR.reaches u b →
        Relation.ReflTransGen
          (fun p q ↦ GR.hasEdge p q ∧ (GR.SameSCC b q ∨ GR.reaches a q)) top u := by
      intro u hrt
      induction hrt with
      | refl => intro _; exact Relation.ReflTransGen.refl
      | @tail p q htp hpq ih =>
        intro hqb
        have hpb : GR.reaches p b := CSRGraph.reaches_trans (GR.reaches_single hpq) hqb
        have hqC : GR.SameSCC b q := ⟨CSRGraph.reaches_trans hkC.1
          ⟨htop_lt, GR.hasEdge_snd_lt hpq, htp.tail hpq⟩, hqb⟩
        exact (ih hpb).tail ⟨hpq, Or.inl hqC⟩
    exact hgen b hkC.2.2.2 (GR.reaches_refl_of_lt hba.1)
  have hb_a : Relation.ReflTransGen
      (fun u v ↦ GR.hasEdge u v ∧ (GR.SameSCC b v ∨ GR.reaches a v)) b a :=
    Relation.ReflTransGen.single ⟨hba, Or.inr (GR.reaches_refl_of_lt (GR.hasEdge_snd_lt hba))⟩
  intro x hax
  have ha_x : Relation.ReflTransGen
      (fun u v ↦ GR.hasEdge u v ∧ (GR.SameSCC b v ∨ GR.reaches a v)) a x := by
    have hgen : ∀ u, Relation.ReflTransGen GR.hasEdge a u →
        Relation.ReflTransGen
          (fun p q ↦ GR.hasEdge p q ∧ (GR.SameSCC b q ∨ GR.reaches a q)) a u := by
      intro u hrt
      induction hrt with
      | refl => exact Relation.ReflTransGen.refl
      | @tail p q hap hpq ih =>
        exact ih.tail ⟨hpq, Or.inr ⟨hax.1, GR.hasEdge_snd_lt hpq, hap.tail hpq⟩⟩
    exact hgen x hax.2.2
  rcases hwalk x ((htop_b.trans hb_a).trans ha_x) with hxt | hbx
  · exact (hno (CSRGraph.reaches_trans hax (hxt ▸ hkC.2))).elim
  · exact hbx

/-- Helper: updating a single vertex's `dfsVertPot` when `mem 15` / `mem 16` only change at `v`. -/
private theorem sum_dfsVertPot_update (GR : CSRGraph) (st st' : RAMState) (v : ℕ)
    (hv : v < GR.numVerts)
    (hother : ∀ u < GR.numVerts, u ≠ v →
      st'.mem 15 u = st.mem 15 u ∧ st'.mem 16 u = st.mem 16 u) :
    (∑ u ∈ Finset.range GR.numVerts, dfsVertPot GR st' u) + dfsVertPot GR st v =
      (∑ u ∈ Finset.range GR.numVerts, dfsVertPot GR st u) + dfsVertPot GR st' v := by
  have hmem : v ∈ Finset.range GR.numVerts := Finset.mem_range.mpr hv
  rw [← Finset.sum_erase_add _ _ hmem, ← Finset.sum_erase_add _ _ hmem]
  have heq : ∑ u ∈ (Finset.range GR.numVerts).erase v, dfsVertPot GR st' u =
      ∑ u ∈ (Finset.range GR.numVerts).erase v, dfsVertPot GR st u := by
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    have hne : u ≠ v := (Finset.mem_erase.mp hu).1
    have hlt : u < GR.numVerts := Finset.mem_range.mp (Finset.mem_erase.mp hu).2
    have ho := hother u hlt hne
    simp only [dfsVertPot, ho.1, ho.2]
  rw [heq]; omega

/-- Helper: updating two distinct vertices `u ≠ w` in `dfsVertPot`. -/
private theorem sum_dfsVertPot_update2 (GR : CSRGraph) (st st' : RAMState) (u w : ℕ)
    (hu : u < GR.numVerts) (hw : w < GR.numVerts) (hne : u ≠ w)
    (hother : ∀ x < GR.numVerts, x ≠ u → x ≠ w →
      st'.mem 15 x = st.mem 15 x ∧ st'.mem 16 x = st.mem 16 x) :
    (∑ x ∈ Finset.range GR.numVerts, dfsVertPot GR st' x) +
      dfsVertPot GR st u + dfsVertPot GR st w =
      (∑ x ∈ Finset.range GR.numVerts, dfsVertPot GR st x) +
      dfsVertPot GR st' u + dfsVertPot GR st' w := by
  have hmu : u ∈ Finset.range GR.numVerts := Finset.mem_range.mpr hu
  have hmw : w ∈ (Finset.range GR.numVerts).erase u :=
    Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_range.mpr hw⟩
  rw [← Finset.sum_erase_add _ (dfsVertPot GR st') hmu,
    ← Finset.sum_erase_add _ (dfsVertPot GR st') hmw]
  rw [← Finset.sum_erase_add _ (dfsVertPot GR st) hmu,
    ← Finset.sum_erase_add _ (dfsVertPot GR st) hmw]
  have heq : ∑ x ∈ ((Finset.range GR.numVerts).erase u).erase w, dfsVertPot GR st' x =
      ∑ x ∈ ((Finset.range GR.numVerts).erase u).erase w, dfsVertPot GR st x := by
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hnw : x ≠ w := (Finset.mem_erase.mp hx).1
    have hnu : x ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
    have hlt : x < GR.numVerts :=
      Finset.mem_range.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).2
    have ho := hother x hlt hnu hnw
    simp only [dfsVertPot, ho.1, ho.2]
  rw [heq]; omega

-- Verifies one step of `kosarajuPass1Body`: preserves `Pass1Inv`, drops `dfsPot`, bounds
-- steps/word.
private theorem kosarajuPass1Body_step (GR : CSRGraph) (inp : RAMInput) (st0 st : RAMState)
    (hV : st0.regs 4 = GR.numVerts)
    (hGRoff : ∀ i ≤ GR.numVerts, st0.mem 11 i = GR.off i)
    (hGRdst : ∀ p < GR.numEdges, st0.mem 12 p = GR.dst p)
    (hinv : Pass1Inv GR st0 st)
    (hcond : (RAMExpr.binOp .add (.reg 30) (.binOp .lt (.reg 31) (.reg 4))).eval inp st.regs ≠ 0) :
    let (st', s, m) := kosarajuPass1Body.exec inp st
    Pass1Inv GR st0 st' ∧ dfsPot GR st' < dfsPot GR st ∧ s ≤ 25 ∧
      m ≤ max (max GR.numVerts GR.numEdges) 30 := by
  set V := GR.numVerts
  set M := GR.numEdges
  set B := max (max V M) 30
  have hB_V : V ≤ B := (le_max_left _ _).trans (le_max_left _ _)
  have hB_M : M ≤ B := (le_max_right _ _).trans (le_max_left _ _)
  have hB_30 : 30 ≤ B := le_max_right _ _
  have hst4 : st.regs 4 = V := (hinv.hregs 4 (by omega)).trans hV
  have hm11 : ∀ i ≤ V, st.mem 11 i = GR.off i := fun i hi ↦ by
    rw [hinv.hmems 11 (by decide) (by decide) (by decide) (by decide) i]; exact hGRoff i hi
  have hm12 : ∀ p < M, st.mem 12 p = GR.dst p := fun p hp ↦ by
    rw [hinv.hmems 12 (by decide) (by decide) (by decide) (by decide) p]; exact hGRdst p hp
  have hsp_le := hinv.hsp_le
  have hrPtr_le := hinv.hrPtr_le
  have hord_le := hinv.hord_le
  by_cases hsp0 : st.regs 30 = 0
  · -- Branch 1: `sp = 0`, pop next root `r = rPtr < V`
    have hr_lt : st.regs 31 < V := by
      simp only [RAMExpr.eval_reg, RAMExpr.eval_binOp,
        RAMBinOp.eval_def, hsp0, hst4, Nat.zero_add] at hcond
      by_contra hge; simp [hge] at hcond
    set r := st.regs 31
    have hcr_le : st.mem 15 r ≤ 2 := hinv.hcol_le r hr_lt
    dsimp [-ne_eq, kosarajuPass1Body, RAMProg.exec_ite, RAMProg.exec_forRange,
      RAMProg.exec_whileFuel]
    simp only [hsp0, show ((0 : ℕ) ≠ 0) = False by decide, ite_false,
      RAMState.setReg_regs_self,
      RAMState.setReg_regs_ne _ (by decide : (31 : ℕ) ≠ 33),
      RAMState.setReg_regs_ne _ (by decide : (33 : ℕ) ≠ 31),
      show st.regs 31 = r from rfl]
    by_cases hcr0 : st.mem 15 r = 0
    · -- Sub-branch 1a: `color[r] = 0`, push `r` onto stack
      have hGRr : st.mem 11 r = GR.off r := hm11 r (by omega)
      have hoff_r_le : GR.off r ≤ M := GR.off_le_numEdges r (by omega)
      simp only [hcr0, ite_true, show ((1 : ℕ) ≠ 0) = True by decide,
        RAMState.setReg_regs_self, RAMState.setMem_regs, RAMState.setReg_mem,
        RAMState.setReg_regs_ne _ (by decide : (33 : ℕ) ≠ 34),
        RAMState.setReg_regs_ne _ (by decide : (33 : ℕ) ≠ 35),
        RAMState.setReg_regs_ne _ (by decide : (33 : ℕ) ≠ 31),
        RAMState.setMem_mem_of_ne_bank _ (by decide : (11 : ℕ) ≠ 15), hGRr]
      set st' := (((((((((st.setReg 33 r).setReg 31 (r + 1)).setReg 34 0).setMem 15 r 1).setReg
        35 (GR.off r)).setMem 16 r (GR.off r)).setMem 17 0 r).setReg 30 1))
      have hm15' : ∀ x, st'.mem 15 x = if x = r then 1 else st.mem 15 x := fun x ↦ by
        simp [st', RAMState.setMem_eq]
      have hm16' : ∀ x, st'.mem 16 x = if x = r then GR.off r else st.mem 16 x := fun x ↦ by
        simp [st', RAMState.setMem_eq]
      have hm17' : ∀ i, st'.mem 17 i = if i = 0 then r else st.mem 17 i := fun i ↦ by
        simp [st', RAMState.setMem_eq]
      have hm18' : ∀ i, st'.mem 18 i = st.mem 18 i := fun i ↦ by simp [st', RAMState.setMem_eq]
      have hInv' : Pass1Inv GR st0 st' :=
        { hregs := fun j hj ↦ by
            simp [st', show j ≠ 30 by omega, show j ≠ 35 by omega, show j ≠ 34 by omega,
              show j ≠ 31 by omega, show j ≠ 33 by omega, hinv.hregs j hj]
          hmems := fun b hb15 hb16 hb17 hb18 a ↦ by
            simp [st', RAMState.setMem_eq, hb15, hb16, hb17, hinv.hmems b hb15 hb16 hb17 hb18 a]
          hrPtr_le := by simp [st']; omega
          hsp_le := by simp [st']; omega
          hord_le := by simp [st']; omega
          hcol_le := fun u hu ↦ by rw [hm15']; split_ifs <;> [omega; exact hinv.hcol_le u hu]
          hrPtr_vis := fun x hx ↦ by
            simp only [st', RAMState.setReg_regs_ne _ (by decide : (31 : ℕ) ≠ 30),
              RAMState.setMem_regs, RAMState.setReg_regs_ne _ (by decide : (31 : ℕ) ≠ 35),
              RAMState.setReg_regs_ne _ (by decide : (31 : ℕ) ≠ 34),
              RAMState.setReg_regs_self] at hx
            rw [hm15']; split_ifs <;> [omega; exact hinv.hrPtr_vis x (by omega)]
          hstack_lt := fun i hi ↦ by
            simp only [st', RAMState.setReg_regs_self] at hi
            rw [hm17', show i = 0 by omega]; simp only [↓reduceIte]; exact hr_lt
          hstack_gray := fun i hi ↦ by
            simp only [st', RAMState.setReg_regs_self] at hi
            rw [hm17', show i = 0 by omega]; simp [hm15']
          hstack_inj := fun i j hi hj _ ↦ by
            simp only [st', RAMState.setReg_regs_self] at hi hj; omega
          hgray_on_stack := fun u hu hgu ↦ by
            rw [hm15'] at hgu
            by_cases hur : u = r
            · subst hur; exact ⟨0, by simp [st'], by rw [hm17']; simp⟩
            · simp only [hur, ↓reduceIte] at hgu
              obtain ⟨i, hi, _⟩ := hinv.hgray_on_stack u hu hgu; omega
          hstack_edge := fun i hi ↦ by simp only [st', RAMState.setReg_regs_self] at hi; omega
          hord_lt := fun i hi ↦ by
            rw [hm18']; exact hinv.hord_lt i (by simpa [st'] using hi)
          hord_black := fun i hi ↦ by
            have hi' : i < st.regs 32 := by simpa [st'] using hi
            rw [hm18', hm15']
            have hb := hinv.hord_black i hi'
            have hne : st.mem 18 i ≠ r := fun heq ↦ by rw [heq, hcr0] at hb; omega
            simp [hne, hb]
          hord_inj := fun i j hi hj heq ↦ by
            rw [hm18', hm18'] at heq
            exact hinv.hord_inj i j (by simpa [st'] using hi) (by simpa [st'] using hj) heq
          hblack_in_ord := fun u hu hbu ↦ by
            rw [hm15'] at hbu
            have hne : u ≠ r := fun heq ↦ by simp [heq] at hbu
            simp only [hne, ↓reduceIte] at hbu
            obtain ⟨i, hi, hget⟩ := hinv.hblack_in_ord u hu hbu
            exact ⟨i, by simpa [st'] using hi, by rw [hm18']; exact hget⟩
          hcur_ge := fun u hu hcu ↦ by
            rw [hm15'] at hcu; rw [hm16']
            by_cases hur : u = r
            · simp [hur]
            · simp only [hur, ↓reduceIte] at hcu ⊢; exact hinv.hcur_ge u hu hcu
          hcur_le := fun u hu hcu ↦ by
            rw [hm15'] at hcu; rw [hm16']
            by_cases hur : u = r
            · subst hur; simp [GR.hmono r hr_lt]
            · simp only [hur, ↓reduceIte] at hcu ⊢; exact hinv.hcur_le u hu hcu
          hcur_black := fun u hu hbu ↦ by
            rw [hm15'] at hbu; rw [hm16']
            have hne : u ≠ r := fun heq ↦ by simp [heq] at hbu
            simp only [hne, ↓reduceIte] at hbu ⊢; exact hinv.hcur_black u hu hbu
          hscanned := fun u hu hcu p hp1 hp2 ↦ by
            rw [hm15'] at hcu; rw [hm16'] at hp2; rw [hm15']
            by_cases hur : u = r
            · subst hur; simp at hp2; omega
            · simp only [hur, ↓reduceIte] at hcu hp2
              have hnw := hinv.hscanned u hu hcu p hp1 hp2
              split_ifs <;> [omega; exact hnw]
          hpair := fun a b hba hno ↦ by
            rcases hinv.hpair a b hba hno with ⟨hSa0, hC0⟩ | ⟨k, hk, _, _⟩ | ⟨hSa2, hwin⟩ | hC0
            · by_cases hrC : GR.SameSCC b r
              · exact Or.inr (Or.inl ⟨0, by simp [st'], by rw [hm17']; simpa using hrC,
                  fun i hi ↦ (Nat.not_lt_zero _ hi).elim⟩)
              · exact Or.inr (Or.inr (Or.inr fun y hy ↦ by
                  rw [hm15']; simp [show y ≠ r from fun heq ↦ hrC (heq ▸ hy), hC0 y hy]))
            · omega
            · refine Or.inr (Or.inr (Or.inl ⟨fun x hax ↦ ?_, ?_⟩))
              · have hx2 := hSa2 x hax
                rw [hm15']; simp [show x ≠ r from fun heq ↦ by rw [heq, hcr0] at hx2; omega, hx2]
              · rcases hwin with ⟨idx, hidx, hyC, hlt⟩
                exact ⟨idx, by simpa [st'] using hidx, by rw [hm18']; exact hyC,
                  fun ix hix hax ↦ hlt ix (by simpa [st'] using hix) (by rwa [hm18'] at hax)⟩
            · by_cases hrC : GR.SameSCC b r
              · exact Or.inr (Or.inl ⟨0, by simp [st'], by rw [hm17']; simpa using hrC,
                  fun i hi ↦ (Nat.not_lt_zero _ hi).elim⟩)
              · exact Or.inr (Or.inr (Or.inr fun y hy ↦ by
                  rw [hm15']; simp [show y ≠ r from fun heq ↦ hrC (heq ▸ hy), hC0 y hy])) }
      have hpot : dfsPot GR st' < dfsPot GR st := by
        dsimp only [dfsPot]
        have hsum := sum_dfsVertPot_update GR st st' r hr_lt fun u _ hne ↦ by
          rw [hm15', hm16']; simp [hne]
        have hp_st : dfsVertPot GR st r = 2 + (GR.off (r + 1) - GR.off r) := by
          simp [dfsVertPot, hcr0]
        have hp_st' : dfsVertPot GR st' r = 1 + (GR.off (r + 1) - GR.off r) := by
          simp [dfsVertPot, hm15', hm16']
        have hr31' : st'.regs 31 = r + 1 := by simp [st']
        rw [hr31']
        omega
      refine ⟨hInv', hpot, by omega, ?_⟩
      repeat' first | apply max_le | omega
    · -- Sub-branch 1b: `color[r] ≠ 0`, simply advance `rPtr`
      simp only [hcr0, ite_false, show ((0 : ℕ) ≠ 0) = False by decide]
      set st' := ((st.setReg 33 r).setReg 31 (r + 1)).setReg 34 (st.mem 15 r)
      have hInv' : Pass1Inv GR st0 st' :=
        { hregs := fun j hj ↦ by
            simp [st', show j ≠ 34 by omega, show j ≠ 31 by omega, show j ≠ 33 by omega,
              hinv.hregs j hj]
          hmems := fun b hb15 hb16 hb17 hb18 a ↦ hinv.hmems b hb15 hb16 hb17 hb18 a
          hrPtr_le := by simp [st']; omega
          hsp_le := by simp [st']; omega
          hord_le := by simp [st']; omega
          hcol_le := hinv.hcol_le
          hrPtr_vis := fun x hx ↦ by
            simp only [st', RAMState.setReg_regs_ne _ (by decide : (31 : ℕ) ≠ 34),
              RAMState.setReg_regs_self] at hx
            by_cases hxr : x = r
            · subst hxr; exact hcr0
            · exact hinv.hrPtr_vis x (by omega)
          hstack_lt := by simpa [st'] using hinv.hstack_lt
          hstack_gray := by simpa [st'] using hinv.hstack_gray
          hstack_inj := by simpa [st'] using hinv.hstack_inj
          hgray_on_stack := by simpa [st'] using hinv.hgray_on_stack
          hstack_edge := by simpa [st'] using hinv.hstack_edge
          hord_lt := by simpa [st'] using hinv.hord_lt
          hord_black := by simpa [st'] using hinv.hord_black
          hord_inj := by simpa [st'] using hinv.hord_inj
          hblack_in_ord := by simpa [st'] using hinv.hblack_in_ord
          hcur_ge := hinv.hcur_ge
          hcur_le := hinv.hcur_le
          hcur_black := hinv.hcur_black
          hscanned := hinv.hscanned
          hpair := fun a b hba hno ↦ by simpa [KosarajuPairInv, st'] using hinv.hpair a b hba hno }
      have hpot : dfsPot GR st' < dfsPot GR st := by
        dsimp only [dfsPot]
        have hr31' : st'.regs 31 = r + 1 := by simp [st']
        have hsum_eq : ∑ u ∈ Finset.range V, dfsVertPot GR st' u =
            ∑ u ∈ Finset.range V, dfsVertPot GR st u :=
          Finset.sum_congr rfl fun _ _ ↦ rfl
        rw [hr31', hsum_eq]; dsimp only [V, r] at *; omega
      refine ⟨hInv', hpot, by omega, ?_⟩
      repeat' first | apply max_le | omega
  · -- Branch 2: `sp > 0`, inspect top `u = stack[sp - 1]`
    set sp := st.regs 30
    set u := st.mem 17 (sp - 1)
    have hu_lt : u < V := hinv.hstack_lt (sp - 1) (by omega)
    have hcu : st.mem 15 u = 1 := hinv.hstack_gray (sp - 1) (by omega)
    set e := st.mem 16 u
    set eEnd := GR.off (u + 1)
    have he_ge : GR.off u ≤ e := hinv.hcur_ge u hu_lt (by omega)
    have he_le : e ≤ eEnd := hinv.hcur_le u hu_lt (by omega)
    have heEnd_le : eEnd ≤ M := GR.off_le_numEdges (u + 1) hu_lt
    have hm11_u1 : st.mem 11 (u + 1) = eEnd := hm11 (u + 1) hu_lt
    dsimp [-ne_eq, kosarajuPass1Body, RAMProg.exec_ite, RAMProg.exec_forRange,
      RAMProg.exec_whileFuel]
    simp only [eq_true hsp0, ↓reduceIte, RAMState.setReg_regs_self,
      RAMState.setReg_regs_ne _ (by decide : (33 : ℕ) ≠ 34),
      RAMState.setReg_regs_ne _ (by decide : (34 : ℕ) ≠ 35),
      show st.regs 30 = sp from rfl, show st.mem 17 (sp - 1) = u from rfl,
      show st.mem 16 u = e from rfl, hm11_u1]
    by_cases hlt_e : e < eEnd
    · -- Sub-branch 2a: scan edge `e` from `u` to `w = GR.dst e`
      have he_lt_M : e < M := by omega
      set w := GR.dst e
      have hw_lt : w < V := GR.hdst e he_lt_M
      have huw : GR.hasEdge u w := ⟨hu_lt, e, he_ge, hlt_e, rfl⟩
      have hm12_e : st.mem 12 e = w := hm12 e he_lt_M
      have hcw_le : st.mem 15 w ≤ 2 := hinv.hcol_le w hw_lt
      simp only [hlt_e, ite_true, show ((1 : ℕ) ≠ 0) = True by decide,
        RAMState.setReg_regs_self, RAMState.setReg_mem,
        RAMState.setReg_regs_ne _ (by decide : (33 : ℕ) ≠ 35),
        RAMState.setReg_regs_ne _ (by decide : (33 : ℕ) ≠ 34),
        RAMState.setMem_mem_of_ne_bank _ (by decide : (12 : ℕ) ≠ 16),
        RAMState.setMem_mem_of_ne_bank _ (by decide : (15 : ℕ) ≠ 16), hm12_e]
      by_cases hcw0 : st.mem 15 w = 0
      · -- Sub-branch 2a-i: `w` is white, push `w` onto stack
        have hne_uw : u ≠ w := fun heq ↦ by rw [heq, hcw0] at hcu; omega
        have hsp_lt : sp < V := hinv.sp_lt_of_white hw_lt hcw0
        have hm11_w : st.mem 11 w = GR.off w := hm11 w (by omega)
        have hoff_w_le : GR.off w ≤ M := GR.off_le_numEdges w (by omega)
        simp only [hcw0, ite_true, show ((1 : ℕ) ≠ 0) = True by decide,
          RAMState.setReg_regs_self, RAMState.setMem_regs, RAMState.setReg_mem,
          RAMState.setReg_regs_ne _ (by decide : (36 : ℕ) ≠ 37),
          RAMState.setReg_regs_ne _ (by decide : (36 : ℕ) ≠ 38),
          RAMState.setReg_regs_ne _ (by decide : (30 : ℕ) ≠ 38),
          RAMState.setReg_regs_ne _ (by decide : (30 : ℕ) ≠ 37),
          RAMState.setReg_regs_ne _ (by decide : (30 : ℕ) ≠ 36),
          RAMState.setReg_regs_ne _ (by decide : (30 : ℕ) ≠ 35),
          RAMState.setReg_regs_ne _ (by decide : (30 : ℕ) ≠ 34),
          RAMState.setReg_regs_ne _ (by decide : (30 : ℕ) ≠ 33),
          RAMState.setMem_mem_of_ne_bank _ (by decide : (11 : ℕ) ≠ 15),
          RAMState.setMem_mem_of_ne_bank _ (by decide : (11 : ℕ) ≠ 16),
          hm11_w, show st.regs 30 = sp from rfl]
        set st' := ((((((((((st.setReg 33 u).setReg 34 e).setReg 35 eEnd).setMem 16 u
          (e + 1)).setReg 36 w).setReg 37 0).setMem 15 w 1).setReg 38 (GR.off w)).setMem 16 w
          (GR.off w)).setMem 17 sp w).setReg 30 (sp + 1)
        have hm15' : ∀ x, st'.mem 15 x = if x = w then 1 else st.mem 15 x := fun x ↦ by
          simp [st', RAMState.setMem_eq]
        have hm16' : ∀ x, st'.mem 16 x =
            if x = w then GR.off w else if x = u then e + 1 else st.mem 16 x := fun x ↦ by
          simp [st', RAMState.setMem_eq]
        have hm17' : ∀ i, st'.mem 17 i = if i = sp then w else st.mem 17 i := fun i ↦ by
          simp [st', RAMState.setMem_eq]
        have hm18' : ∀ i, st'.mem 18 i = st.mem 18 i := fun i ↦ by simp [st', RAMState.setMem_eq]
        have hInv' : Pass1Inv GR st0 st' :=
          { hregs := fun j hj ↦ by
              simp [st', show j ≠ 30 by omega, show j ≠ 38 by omega, show j ≠ 37 by omega,
                show j ≠ 36 by omega, show j ≠ 35 by omega, show j ≠ 34 by omega,
                show j ≠ 33 by omega, hinv.hregs j hj]
            hmems := fun b hb15 hb16 hb17 hb18 a ↦ by
              simp [st', RAMState.setMem_eq, hb15, hb16, hb17, hinv.hmems b hb15 hb16 hb17 hb18 a]
            hrPtr_le := by simpa [st'] using hrPtr_le
            hsp_le := by simp [st']; omega
            hord_le := by simpa [st'] using hord_le
            hcol_le := fun x hx ↦ by rw [hm15']; split_ifs <;> [omega; exact hinv.hcol_le x hx]
            hrPtr_vis := fun x hx ↦ by
              rw [hm15']; split_ifs <;> [omega; exact hinv.hrPtr_vis x (by simpa [st'] using hx)]
            hstack_lt := fun i hi ↦ by
              simp only [st', RAMState.setReg_regs_self] at hi
              rw [hm17']; split_ifs with his
              · exact hw_lt
              · exact hinv.hstack_lt i (by omega)
            hstack_gray := fun i hi ↦ by
              simp only [st', RAMState.setReg_regs_self] at hi
              rw [hm17', hm15']; split_ifs with h1' h2'
              · rfl
              · exact (h2' rfl).elim
              · rfl
              · exact hinv.hstack_gray i (by omega)
            hstack_inj := fun i j hi hj heq ↦ by
              simp only [st', RAMState.setReg_regs_self] at hi hj
              rw [hm17', hm17'] at heq
              by_cases his : i = sp <;> by_cases hjs : j = sp
              · omega
              · simp only [his, hjs, ↓reduceIte] at heq
                have hg := hinv.hstack_gray j (by omega)
                rw [← heq, hcw0] at hg; omega
              · simp only [his, hjs, ↓reduceIte] at heq
                have hg := hinv.hstack_gray i (by omega)
                rw [heq, hcw0] at hg; omega
              · simp only [his, hjs, ↓reduceIte] at heq
                exact hinv.hstack_inj i j (by omega) (by omega) heq
            hgray_on_stack := fun x hx hgx ↦ by
              rw [hm15'] at hgx
              by_cases hxw : x = w
              · subst hxw; exact ⟨sp, by simp [st'], by rw [hm17']; simp⟩
              · simp only [hxw, ↓reduceIte] at hgx
                obtain ⟨i, hi, hget⟩ := hinv.hgray_on_stack x hx hgx
                exact ⟨i, by simp [st']; omega, by rw [hm17']; simp [show i ≠ sp by omega, hget]⟩
            hstack_edge := fun i hi ↦ by
              simp only [st', RAMState.setReg_regs_self] at hi
              rw [hm17', hm17']
              by_cases his : i + 1 = sp
              · have hi_eq : i = sp - 1 := by omega
                simp only [his, show i ≠ sp by omega, ↓reduceIte]
                rw [hi_eq]; exact huw
              · simp only [his, show i ≠ sp by omega, ↓reduceIte]
                exact hinv.hstack_edge i (by omega)
            hord_lt := fun i hi ↦ by rw [hm18']; exact hinv.hord_lt i (by simpa [st'] using hi)
            hord_black := fun i hi ↦ by
              have hi' : i < st.regs 32 := by simpa [st'] using hi
              rw [hm18', hm15']
              have hb := hinv.hord_black i hi'
              have hne : st.mem 18 i ≠ w := fun heq ↦ by rw [heq, hcw0] at hb; omega
              simp [hne, hb]
            hord_inj := fun i j hi hj heq ↦ by
              rw [hm18', hm18'] at heq
              exact hinv.hord_inj i j (by simpa [st'] using hi) (by simpa [st'] using hj) heq
            hblack_in_ord := fun x hx hbx ↦ by
              rw [hm15'] at hbx
              have hne : x ≠ w := fun heq ↦ by simp [heq] at hbx
              simp only [hne, ↓reduceIte] at hbx
              obtain ⟨i, hi, hget⟩ := hinv.hblack_in_ord x hx hbx
              exact ⟨i, by simpa [st'] using hi, by rw [hm18']; exact hget⟩
            hcur_ge := fun x hx hcx ↦ by
              rw [hm15'] at hcx; rw [hm16']
              by_cases hxw : x = w
              · simp [hxw]
              · by_cases hxu : x = u
                · subst hxu; simp [hne_uw]; omega
                · simp only [hxw, hxu, ↓reduceIte] at hcx ⊢; exact hinv.hcur_ge x hx hcx
            hcur_le := fun x hx hcx ↦ by
              rw [hm15'] at hcx; rw [hm16']
              by_cases hxw : x = w
              · subst hxw; simp [GR.hmono w hw_lt]
              · by_cases hxu : x = u
                · subst hxu; simp [hne_uw]; omega
                · simp only [hxw, hxu, ↓reduceIte] at hcx ⊢; exact hinv.hcur_le x hx hcx
            hcur_black := fun x hx hbx ↦ by
              rw [hm15'] at hbx; rw [hm16']
              have hxw : x ≠ w := fun heq ↦ by simp [heq] at hbx
              simp only [hxw, ↓reduceIte] at hbx ⊢
              have hxu : x ≠ u := fun heq ↦ by rw [heq, hcu] at hbx; omega
              simp only [hxu, ↓reduceIte]; exact hinv.hcur_black x hx hbx
            hscanned := fun x hx hcx p hp1 hp2 ↦ by
              rw [hm15'] at hcx; rw [hm16'] at hp2; rw [hm15']
              by_cases hxw : x = w
              · subst hxw; simp at hp2; omega
              · by_cases hxu : x = u
                · subst hxu; simp only [hne_uw, ↓reduceIte] at hp2
                  by_cases hpe : p = e
                  · subst hpe; simp [w]
                  · have hnw := hinv.hscanned u hu_lt (by omega) p hp1 (by omega)
                    split_ifs <;> [omega; exact hnw]
                · simp only [hxw, hxu, ↓reduceIte] at hcx hp2
                  have hnw := hinv.hscanned x hx hcx p hp1 hp2
                  split_ifs <;> [omega; exact hnw]
            hpair := fun a b hba hno ↦ by
              rcases hinv.hpair a b hba hno with ⟨hSa0, hC0⟩ | ⟨k, hk, hkC, hnoSa⟩ |
                  ⟨hSa2, hwin⟩ | hC0
              · by_cases hwC : GR.SameSCC b w
                · refine Or.inr (Or.inl ⟨sp, by simp [st'], by rw [hm17']; simpa using hwC,
                    fun i hi hSa ↦ ?_⟩)
                  rw [hm17'] at hSa; simp only [show i ≠ sp by omega, ↓reduceIte] at hSa
                  have h0 := hSa0 _ hSa
                  have hg := hinv.hstack_gray i hi; omega
                · exact Or.inr (Or.inr (Or.inr fun y hy ↦ by
                    rw [hm15']; simp [show y ≠ w from fun heq ↦ hwC (heq ▸ hy), hC0 y hy]))
              · refine Or.inr (Or.inl ⟨k, by simp [st']; omega,
                  by rw [hm17']; simp [show k ≠ sp by omega, hkC], fun i hi ↦ ?_⟩)
                rw [hm17']; simp [show i ≠ sp by omega, hnoSa i hi]
              · refine Or.inr (Or.inr (Or.inl ⟨fun x hax ↦ ?_, ?_⟩))
                · have hx2 := hSa2 x hax
                  rw [hm15']; simp [show x ≠ w from fun heq ↦ by rw [heq, hcw0] at hx2; omega, hx2]
                · rcases hwin with ⟨idx, hidx, hyC, hlt⟩
                  exact ⟨idx, by simpa [st'] using hidx, by rw [hm18']; exact hyC,
                    fun ix hix hax ↦ hlt ix (by simpa [st'] using hix) (by rwa [hm18'] at hax)⟩
              · by_cases hwC : GR.SameSCC b w
                · refine Or.inr (Or.inl ⟨sp, by simp [st'], by rw [hm17']; simpa using hwC,
                    fun i hi hSa ↦ ?_⟩)
                  rw [hm17'] at hSa; simp only [show i ≠ sp by omega, ↓reduceIte] at hSa
                  have hreach : GR.reaches (st.mem 17 i) w :=
                    CSRGraph.reaches_trans
                      (hinv.stack_reaches (by omega : i ≤ sp - 1) (by omega))
                      (GR.reaches_single huw)
                  exact hno (CSRGraph.reaches_trans (CSRGraph.reaches_trans hSa hreach) hwC.2)
                · exact Or.inr (Or.inr (Or.inr fun y hy ↦ by
                    rw [hm15']; simp [show y ≠ w from fun heq ↦ hwC (heq ▸ hy), hC0 y hy])) }
        have hpot : dfsPot GR st' < dfsPot GR st := by
          dsimp only [dfsPot]
          have hsum := sum_dfsVertPot_update2 GR st st' u w hu_lt hw_lt hne_uw fun x _ hnu hnw ↦ by
            rw [hm15', hm16']; simp [hnu, hnw]
          have hpu : dfsVertPot GR st u = 1 + (eEnd - e) := by simp [dfsVertPot, hcu, e, eEnd]
          have hpu' : dfsVertPot GR st' u = 1 + (eEnd - (e + 1)) := by
            simp [dfsVertPot, hm15', hm16', hne_uw, hcu, eEnd]
          have hpw : dfsVertPot GR st w = 2 + (GR.off (w + 1) - GR.off w) := by
            simp [dfsVertPot, hcw0]
          have hpw' : dfsVertPot GR st' w = 1 + (GR.off (w + 1) - GR.off w) := by
            simp [dfsVertPot, hm15', hm16']
          have hr31' : st'.regs 31 = st.regs 31 := by simp [st']
          rw [hr31']; omega
        refine ⟨hInv', hpot, by omega, ?_⟩
        repeat' first | apply max_le | omega
      · -- Sub-branch 2a-ii: `w` already visited (`color[w] ≠ 0`), only `curEdge[u]` advances
        simp only [hcw0, ite_false, show ((0 : ℕ) ≠ 0) = False by decide]
        set st' := (((((st.setReg 33 u).setReg 34 e).setReg 35 eEnd).setMem 16 u
          (e + 1)).setReg 36 w).setReg 37 (st.mem 15 w)
        have hm15' : ∀ x, st'.mem 15 x = st.mem 15 x := fun x ↦ by simp [st', RAMState.setMem_eq]
        have hm16' : ∀ x, st'.mem 16 x = if x = u then e + 1 else st.mem 16 x := fun x ↦ by
          simp [st', RAMState.setMem_eq]
        have hm17' : ∀ i, st'.mem 17 i = st.mem 17 i := fun i ↦ by simp [st', RAMState.setMem_eq]
        have hm18' : ∀ i, st'.mem 18 i = st.mem 18 i := fun i ↦ by simp [st', RAMState.setMem_eq]
        have hInv' : Pass1Inv GR st0 st' :=
          { hregs := fun j hj ↦ by
              simp [st', show j ≠ 37 by omega, show j ≠ 36 by omega, show j ≠ 35 by omega,
                show j ≠ 34 by omega, show j ≠ 33 by omega, hinv.hregs j hj]
            hmems := fun b hb15 hb16 hb17 hb18 a ↦ by
              simp [st', RAMState.setMem_eq, hb16, hinv.hmems b hb15 hb16 hb17 hb18 a]
            hrPtr_le := by simpa [st'] using hrPtr_le
            hsp_le := by simpa [st'] using hsp_le
            hord_le := by simpa [st'] using hord_le
            hcol_le := fun x hx ↦ by rw [hm15']; exact hinv.hcol_le x hx
            hrPtr_vis := fun x hx ↦ by rw [hm15']; exact hinv.hrPtr_vis x (by simpa [st'] using hx)
            hstack_lt := fun i hi ↦ by rw [hm17']; exact hinv.hstack_lt i (by simpa [st'] using hi)
            hstack_gray := fun i hi ↦ by
              rw [hm17', hm15']; exact hinv.hstack_gray i (by simpa [st'] using hi)
            hstack_inj := fun i j hi hj heq ↦ by
              rw [hm17', hm17'] at heq
              exact hinv.hstack_inj i j (by simpa [st'] using hi) (by simpa [st'] using hj) heq
            hgray_on_stack := fun x hx hgx ↦ by
              rw [hm15'] at hgx
              obtain ⟨i, hi, hget⟩ := hinv.hgray_on_stack x hx hgx
              exact ⟨i, by simpa [st'] using hi, by rw [hm17']; exact hget⟩
            hstack_edge := fun i hi ↦ by
              rw [hm17', hm17']; exact hinv.hstack_edge i (by simpa [st'] using hi)
            hord_lt := fun i hi ↦ by rw [hm18']; exact hinv.hord_lt i (by simpa [st'] using hi)
            hord_black := fun i hi ↦ by
              rw [hm18', hm15']; exact hinv.hord_black i (by simpa [st'] using hi)
            hord_inj := fun i j hi hj heq ↦ by
              rw [hm18', hm18'] at heq
              exact hinv.hord_inj i j (by simpa [st'] using hi) (by simpa [st'] using hj) heq
            hblack_in_ord := fun x hx hbx ↦ by
              rw [hm15'] at hbx
              obtain ⟨i, hi, hget⟩ := hinv.hblack_in_ord x hx hbx
              exact ⟨i, by simpa [st'] using hi, by rw [hm18']; exact hget⟩
            hcur_ge := fun x hx hcx ↦ by
              rw [hm15'] at hcx; rw [hm16']
              split_ifs with hxu
              · subst hxu; omega
              · exact hinv.hcur_ge x hx hcx
            hcur_le := fun x hx hcx ↦ by
              rw [hm15'] at hcx; rw [hm16']
              by_cases hxu : x = u
              · subst hxu; simp; omega
              · simp [hxu, hinv.hcur_le x hx hcx]
            hcur_black := fun x hx hbx ↦ by
              rw [hm15'] at hbx; rw [hm16']
              have hxu : x ≠ u := fun heq ↦ by rw [heq, hcu] at hbx; omega
              simp [hxu, hinv.hcur_black x hx hbx]
            hscanned := fun x hx hcx p hp1 hp2 ↦ by
              rw [hm15'] at hcx ⊢; rw [hm16'] at hp2
              by_cases hxu : x = u
              · subst hxu; simp only [↓reduceIte] at hp2
                by_cases hpe : p = e
                · subst hpe; exact hcw0
                · exact hinv.hscanned u hu_lt hcx p hp1 (by omega)
              · simp only [hxu, ↓reduceIte] at hp2; exact hinv.hscanned x hx hcx p hp1 hp2
            hpair := fun a b hba hno ↦ by
              simpa [KosarajuPairInv, st', hm15', hm17', hm18'] using hinv.hpair a b hba hno }
        have hpot : dfsPot GR st' < dfsPot GR st := by
          dsimp only [dfsPot]
          have hsum := sum_dfsVertPot_update GR st st' u hu_lt fun x _ hnu ↦ by
            rw [hm15', hm16']; simp [hnu]
          have hpu : dfsVertPot GR st u = 1 + (eEnd - e) := by simp [dfsVertPot, hcu, e, eEnd]
          have hpu' : dfsVertPot GR st' u = 1 + (eEnd - (e + 1)) := by
            simp [dfsVertPot, hm15', hm16', hcu, eEnd]
          have hr31' : st'.regs 31 = st.regs 31 := by simp [st']
          rw [hr31']; omega
        refine ⟨hInv', hpot, by omega, ?_⟩
        repeat' first | apply max_le | omega
    · -- Sub-branch 2b: `e = eEnd`, pop `u`, mark black, append to `order`
      have he_eq : e = eEnd := by omega
      have hord_lt : st.regs 32 < V := hinv.ord_lt_of_gray hu_lt hcu
      set ordLen := st.regs 32
      simp only [hlt_e, ite_false, show ((0 : ℕ) ≠ 0) = False by decide,
        RAMState.setReg_regs_self,
        RAMState.setReg_regs_ne _ (by decide : (30 : ℕ) ≠ 35),
        RAMState.setReg_regs_ne _ (by decide : (30 : ℕ) ≠ 34),
        RAMState.setReg_regs_ne _ (by decide : (30 : ℕ) ≠ 33),
        RAMState.setReg_regs_ne _ (by decide : (33 : ℕ) ≠ 30),
        RAMState.setReg_regs_ne _ (by decide : (33 : ℕ) ≠ 35),
        RAMState.setReg_regs_ne _ (by decide : (33 : ℕ) ≠ 34),
        RAMState.setReg_regs_ne _ (by decide : (32 : ℕ) ≠ 30),
        RAMState.setReg_regs_ne _ (by decide : (32 : ℕ) ≠ 35),
        RAMState.setReg_regs_ne _ (by decide : (32 : ℕ) ≠ 34),
        RAMState.setReg_regs_ne _ (by decide : (32 : ℕ) ≠ 33),
        show st.regs 30 = sp from rfl, show st.regs 32 = ordLen from rfl]
      set st' := ((((((st.setReg 33 u).setReg 34 e).setReg 35 eEnd).setReg 30 (sp - 1)).setMem
        15 u 2).setMem 18 ordLen u).setReg 32 (ordLen + 1)
      have hm15' : ∀ x, st'.mem 15 x = if x = u then 2 else st.mem 15 x := fun x ↦ by
        simp [st', RAMState.setMem_eq]
      have hm16' : ∀ x, st'.mem 16 x = st.mem 16 x := fun x ↦ by simp [st', RAMState.setMem_eq]
      have hm17' : ∀ i, st'.mem 17 i = st.mem 17 i := fun i ↦ by simp [st', RAMState.setMem_eq]
      have hm18' : ∀ i, st'.mem 18 i = if i = ordLen then u else st.mem 18 i := fun i ↦ by
        simp [st', RAMState.setMem_eq]
      have hInv' : Pass1Inv GR st0 st' :=
        { hregs := fun j hj ↦ by
            simp [st', show j ≠ 32 by omega, show j ≠ 30 by omega, show j ≠ 35 by omega,
              show j ≠ 34 by omega, show j ≠ 33 by omega, hinv.hregs j hj]
          hmems := fun b hb15 hb16 hb17 hb18 a ↦ by
            simp [st', RAMState.setMem_eq, hb15, hb18, hinv.hmems b hb15 hb16 hb17 hb18 a]
          hrPtr_le := by simpa [st'] using hrPtr_le
          hsp_le := by simp [st']; omega
          hord_le := by simp [st']; omega
          hcol_le := fun x hx ↦ by rw [hm15']; split_ifs <;> [omega; exact hinv.hcol_le x hx]
          hrPtr_vis := fun x hx ↦ by
            rw [hm15']; split_ifs <;> [omega; exact hinv.hrPtr_vis x (by simpa [st'] using hx)]
          hstack_lt := fun i hi ↦ by
            simp only [st', RAMState.setReg_regs_ne _ (by decide : (30 : ℕ) ≠ 32),
              RAMState.setMem_regs, RAMState.setReg_regs_self] at hi
            rw [hm17']; exact hinv.hstack_lt i (by omega)
          hstack_gray := fun i hi ↦ by
            simp only [st', RAMState.setReg_regs_ne _ (by decide : (30 : ℕ) ≠ 32),
              RAMState.setMem_regs, RAMState.setReg_regs_self] at hi
            rw [hm17', hm15']
            have hne : st.mem 17 i ≠ u := fun heq ↦ by
              have := hinv.hstack_inj i (sp - 1) (by omega) (by omega) heq; omega
            simp [hne, hinv.hstack_gray i (by omega)]
          hstack_inj := fun i j hi hj heq ↦ by
            simp only [st', RAMState.setReg_regs_ne _ (by decide : (30 : ℕ) ≠ 32),
              RAMState.setMem_regs, RAMState.setReg_regs_self] at hi hj
            rw [hm17', hm17'] at heq
            exact hinv.hstack_inj i j (by omega) (by omega) heq
          hgray_on_stack := fun x hx hgx ↦ by
            rw [hm15'] at hgx
            have hxu : x ≠ u := fun heq ↦ by simp [heq] at hgx
            simp only [hxu, ↓reduceIte] at hgx
            obtain ⟨i, hi, hget⟩ := hinv.hgray_on_stack x hx hgx
            have hi_ne : i ≠ sp - 1 := fun heq ↦ hxu (by rw [← hget, heq])
            exact ⟨i, by simp [st']; omega, by rw [hm17']; exact hget⟩
          hstack_edge := fun i hi ↦ by
            simp only [st', RAMState.setReg_regs_ne _ (by decide : (30 : ℕ) ≠ 32),
              RAMState.setMem_regs, RAMState.setReg_regs_self] at hi
            rw [hm17', hm17']; exact hinv.hstack_edge i (by omega)
          hord_lt := fun i hi ↦ by
            simp only [st', RAMState.setReg_regs_self] at hi
            rw [hm18']; split_ifs <;> [exact hu_lt; exact hinv.hord_lt i (by omega)]
          hord_black := fun i hi ↦ by
            simp only [st', RAMState.setReg_regs_self] at hi
            rw [hm18', hm15']; split_ifs with h1' h2'
            · rfl
            · exact (h2' rfl).elim
            · rfl
            · exact hinv.hord_black i (by omega)
          hord_inj := fun i j hi hj heq ↦ by
            simp only [st', RAMState.setReg_regs_self] at hi hj
            rw [hm18', hm18'] at heq
            by_cases hio : i = ordLen <;> by_cases hjo : j = ordLen
            · omega
            · simp only [hio, hjo, ↓reduceIte] at heq
              have hb := hinv.hord_black j (by omega)
              rw [← heq, hcu] at hb; omega
            · simp only [hio, hjo, ↓reduceIte] at heq
              have hb := hinv.hord_black i (by omega)
              rw [heq, hcu] at hb; omega
            · simp only [hio, hjo, ↓reduceIte] at heq
              exact hinv.hord_inj i j (by omega) (by omega) heq
          hblack_in_ord := fun x hx hbx ↦ by
            rw [hm15'] at hbx
            by_cases hxu : x = u
            · subst hxu; exact ⟨ordLen, by simp [st'], by rw [hm18']; simp⟩
            · simp only [hxu, ↓reduceIte] at hbx
              obtain ⟨i, hi, hget⟩ := hinv.hblack_in_ord x hx hbx
              exact ⟨i, by simp [st']; omega, by rw [hm18']; simp [show i ≠ ordLen by omega, hget]⟩
          hcur_ge := fun x hx hcx ↦ by
            rw [hm15'] at hcx; rw [hm16']
            by_cases hxu : x = u
            · subst hxu; exact he_ge
            · simp only [hxu, ↓reduceIte] at hcx; exact hinv.hcur_ge x hx hcx
          hcur_le := fun x hx hcx ↦ by
            rw [hm15'] at hcx; rw [hm16']
            by_cases hxu : x = u
            · subst hxu; exact he_le
            · simp only [hxu, ↓reduceIte] at hcx; exact hinv.hcur_le x hx hcx
          hcur_black := fun x hx hbx ↦ by
            rw [hm15'] at hbx; rw [hm16']
            by_cases hxu : x = u
            · subst hxu; exact he_eq
            · simp only [hxu, ↓reduceIte] at hbx; exact hinv.hcur_black x hx hbx
          hscanned := fun x hx hcx p hp1 hp2 ↦ by
            rw [hm15'] at hcx ⊢; rw [hm16'] at hp2
            have hnw : st.mem 15 (GR.dst p) ≠ 0 := by
              by_cases hxu : x = u
              · subst hxu; exact hinv.hscanned u hu_lt (by omega) p hp1 hp2
              · simp only [hxu, ↓reduceIte] at hcx; exact hinv.hscanned x hx hcx p hp1 hp2
            split_ifs <;> [omega; exact hnw]
          hpair := fun a b hba hno ↦ by
            rcases hinv.hpair a b hba hno with ⟨hSa0, hC0⟩ | ⟨k, hk, hkC, hnoSa⟩ |
                ⟨hSa2, hwin⟩ | hC0
            · refine Or.inl ⟨fun x hax ↦ ?_, fun y hy ↦ ?_⟩
              · rw [hm15']; have h0 := hSa0 x hax
                simp [show x ≠ u from fun heq ↦ by rw [heq, hcu] at h0; omega, h0]
              · rw [hm15']; have h0 := hC0 y hy
                simp [show y ≠ u from fun heq ↦ by rw [heq, hcu] at h0; omega, h0]
            · by_cases hk_lt : k < sp - 1
              · refine Or.inr (Or.inl ⟨k, by simp [st']; omega,
                  by rw [hm17']; exact hkC, fun i hi ↦ by rw [hm17']; exact hnoSa i hi⟩)
              · have hk_eq : k = sp - 1 := by omega
                by_cases hbelow : ∃ k' < k, GR.SameSCC b (st.mem 17 k')
                · rcases hbelow with ⟨k', hk', hk'C⟩
                  refine Or.inr (Or.inl ⟨k', by simp [st']; omega, by rw [hm17']; exact hk'C,
                    fun i hi ↦ by rw [hm17']; exact hnoSa i (by omega)⟩)
                · have hbelow' : ∀ k' < k, ¬ GR.SameSCC b (st.mem 17 k') :=
                    fun k' hk' hc ↦ hbelow ⟨k', hk', hc⟩
                  have hall2 := hinv.all_Sa_black_at_pop hba hno (by omega)
                    (by rw [hk_eq]; exact he_eq) hkC hnoSa hbelow'
                  refine Or.inr (Or.inr (Or.inl ⟨fun x hax ↦ ?_, ordLen, by simp [st'],
                    by rw [hm18']; simp only [↓reduceIte]; rw [hk_eq] at hkC; exact hkC,
                    fun ix hix hax ↦ ?_⟩))
                  · rw [hm15']; split_ifs <;> [rfl; exact hall2 x hax]
                  · simp only [st', RAMState.setReg_regs_self] at hix
                    rw [hm18'] at hax
                    by_cases hixo : ix = ordLen
                    · subst hixo; simp only [↓reduceIte] at hax
                      rw [hk_eq] at hkC
                      exact (hno (CSRGraph.reaches_trans hax hkC.2)).elim
                    · omega
            · refine Or.inr (Or.inr (Or.inl ⟨fun x hax ↦ ?_, ?_⟩))
              · rw [hm15']; split_ifs <;> [rfl; exact hSa2 x hax]
              · rcases hwin with ⟨idx, hidx, hyC, hlt⟩
                refine ⟨idx, by simp [st']; omega,
                  by rw [hm18']; simp [show idx ≠ ordLen by omega, hyC], fun ix hix hax ↦ ?_⟩
                simp only [st', RAMState.setReg_regs_self] at hix
                rw [hm18'] at hax
                by_cases hixo : ix = ordLen
                · subst hixo; simp only [↓reduceIte] at hax
                  have h2 := hSa2 u hax; omega
                · simp only [hixo, ↓reduceIte] at hax
                  exact hlt ix (by omega) hax
            · refine Or.inr (Or.inr (Or.inr fun y hy ↦ ?_))
              rw [hm15']; have h0 := hC0 y hy
              simp [show y ≠ u from fun heq ↦ by rw [heq, hcu] at h0; omega, h0] }
      have hpot : dfsPot GR st' < dfsPot GR st := by
        dsimp only [dfsPot]
        have hsum := sum_dfsVertPot_update GR st st' u hu_lt fun x _ hnu ↦ by
          rw [hm15', hm16']; simp [hnu]
        have hpu : dfsVertPot GR st u = 1 := by
          simp only [dfsVertPot, hcu, show ((1 : ℕ) = 0) = False by decide, ↓reduceIte]
          change 1 + (eEnd - e) = 1; omega
        have hpu' : dfsVertPot GR st' u = 0 := by simp [dfsVertPot, hm15']
        have hr31' : st'.regs 31 = st.regs 31 := by simp [st']
        rw [hr31']; omega
      refine ⟨hInv', hpot, by omega, ?_⟩
      repeat' first | apply max_le | omega

/-- Full specification of Kosaraju Pass 1 (`kosarajuPass1Prog`) on `GR`. -/
theorem kosarajuPass1Prog_spec (GR : CSRGraph) (inp : RAMInput) (st : RAMState)
    (hV : st.regs 4 = GR.numVerts) (hM : st.regs 5 = GR.numEdges)
    (hGRoff : ∀ i ≤ GR.numVerts, st.mem 11 i = GR.off i)
    (hGRdst : ∀ p < GR.numEdges, st.mem 12 p = GR.dst p)
    (hCol0 : ∀ u < GR.numVerts, st.mem 15 u = 0) :
    let (st', s, m) := kosarajuPass1Prog.exec inp st
    (∀ r < 30, st'.regs r = st.regs r) ∧
    (∀ b, b ≠ 15 → b ≠ 16 → b ≠ 17 → b ≠ 18 → ∀ a, st'.mem b a = st.mem b a) ∧
    (∀ i < GR.numVerts, st'.mem 18 i < GR.numVerts) ∧
    (∀ i j, i < GR.numVerts → j < GR.numVerts → st'.mem 18 i = st'.mem 18 j → i = j) ∧
    (∀ u < GR.numVerts, ∃ i < GR.numVerts, st'.mem 18 i = u) ∧
    (∀ a b, GR.hasEdge b a → ¬ GR.reaches a b →
      ∃ idx < GR.numVerts, GR.SameSCC b (st'.mem 18 idx) ∧
        ∀ idx_x < GR.numVerts, GR.reaches a (st'.mem 18 idx_x) → idx_x < idx) ∧
    s ≤ 90 * GR.numVerts + 30 * GR.numEdges + 40 ∧
    m ≤ max (3 * GR.numVerts + GR.numEdges + 2) 30 := by
  set V := GR.numVerts
  set M := GR.numEdges
  set st0 := ((st.setReg 30 0).setReg 31 0).setReg 32 0
  have hInv0 : Pass1Inv GR st st0 :=
    { hregs := fun r hr ↦ by
        simp [st0, show r ≠ 32 by omega, show r ≠ 31 by omega, show r ≠ 30 by omega]
      hmems := fun _ _ _ _ _ _ ↦ rfl
      hrPtr_le := by simp [st0]
      hsp_le := by simp [st0]
      hord_le := by simp [st0]
      hcol_le := fun u hu ↦ by simp [st0, hCol0 u hu]
      hrPtr_vis := fun _ hr ↦ by simp [st0] at hr
      hstack_lt := fun _ hi ↦ by simp [st0] at hi
      hstack_gray := fun _ hi ↦ by simp [st0] at hi
      hstack_inj := fun _ _ hi _ _ ↦ by simp [st0] at hi
      hgray_on_stack := fun u hu hgu ↦ by simp [st0, hCol0 u hu] at hgu
      hstack_edge := fun _ hi ↦ by simp [st0] at hi
      hord_lt := fun _ hi ↦ by simp [st0] at hi
      hord_black := fun _ hi ↦ by simp [st0] at hi
      hord_inj := fun _ _ hi _ _ ↦ by simp [st0] at hi
      hblack_in_ord := fun u hu hbu ↦ by simp [st0, hCol0 u hu] at hbu
      hcur_ge := fun u hu hcu ↦ by simp [st0, hCol0 u hu] at hcu
      hcur_le := fun u hu hcu ↦ by simp [st0, hCol0 u hu] at hcu
      hcur_black := fun u hu hbu ↦ by simp [st0, hCol0 u hu] at hbu
      hscanned := fun u hu hcu ↦ by simp [st0, hCol0 u hu] at hcu
      hpair := fun a b _ _ ↦ Or.inl ⟨fun x hx ↦ hCol0 x hx.2.1, fun y hy ↦ hCol0 y hy.1.2.1⟩ }
  have hpot0 : dfsPot GR st0 = 3 * V + M := by
    dsimp only [dfsPot]
    have hr31 : st0.regs 31 = 0 := by simp [st0]
    have hsum : ∑ u ∈ Finset.range V, dfsVertPot GR st0 u = 2 * V + M := by
      have hcongr : ∑ u ∈ Finset.range V, dfsVertPot GR st0 u =
          ∑ u ∈ Finset.range V, (2 + (GR.off (u + 1) - GR.off u)) := by
        refine Finset.sum_congr rfl fun u hu ↦ ?_
        have hu' : u < V := Finset.mem_range.mp hu
        simp [dfsVertPot, st0, hCol0 u hu']
      rw [hcongr, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul,
        GR.sum_outDeg]
      ring
    rw [hr31, Nat.sub_zero, hsum]; omega
  set cond : RAMExpr := .binOp .add (.reg 30) (.binOp .lt (.reg 31) (.reg 4))
  have hcondMax : ∀ s, Pass1Inv GR st s →
      cond.maxVal inp s.regs ≤ max (max (V + 1) M) 30 := fun s hs ↦ by
    dsimp [-ne_eq, cond]
    have h4 : s.regs 4 = V := (hs.hregs 4 (by omega)).trans hV
    have h30 : s.regs 30 ≤ V := hs.hsp_le
    have h31 : s.regs 31 ≤ V := hs.hrPtr_le
    simp only [h4]; split_ifs <;> repeat' first | apply max_le | omega
  have hW := RAMProg.execWhile_inv cond inp (kosarajuPass1Body.exec inp)
    (Pass1Inv GR st) (dfsPot GR) 25 (max (max (V + 1) M) 30) hcondMax
    (fun s hs hc ↦ by
      have hstep := kosarajuPass1Body_step GR inp st s hV hGRoff hGRdst hs hc
      rcases hstep_eq : kosarajuPass1Body.exec inp s with ⟨s', sc, sm⟩
      rw [hstep_eq] at hstep; dsimp only at hstep
      exact ⟨hstep.1, hstep.2.1, hstep.2.2.1, hstep.2.2.2.trans (by omega)⟩)
    (3 * V + M + 2) st0 hInv0 (by omega)
  dsimp [-ne_eq, kosarajuPass1Prog, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
  simp only [RAMState.setReg_regs_ne _ (by decide : (4 : ℕ) ≠ 32),
    RAMState.setReg_regs_ne _ (by decide : (4 : ℕ) ≠ 31),
    RAMState.setReg_regs_ne _ (by decide : (4 : ℕ) ≠ 30),
    RAMState.setReg_regs_ne _ (by decide : (5 : ℕ) ≠ 32),
    RAMState.setReg_regs_ne _ (by decide : (5 : ℕ) ≠ 31),
    RAMState.setReg_regs_ne _ (by decide : (5 : ℕ) ≠ 30), hV, hM]
  change let (st', s, m) :=
      let r := RAMProg.execWhile cond inp (kosarajuPass1Body.exec inp) (3 * V + M + 2) st0
      (r.1, 1 + 0 + (1 + 0 + (1 + 0 + (1 + 3 + r.2.1))),
        max 0 (max 0 (max 0 (max (max (3 * V + M + 2)
          (max (max (3 * V + M) (max (max (3 * V) (max 3 V)) M)) 2)) r.2.2))))
    _
  rcases hrW : RAMProg.execWhile cond inp (kosarajuPass1Body.exec inp) (3 * V + M + 2) st0
    with ⟨stF, sW, mW⟩
  rw [hrW] at hW; dsimp only at hW ⊢
  obtain ⟨hInvF, hcond0, hsW, hmW⟩ := hW
  have hspF : stF.regs 30 = 0 := by
    dsimp [-ne_eq, cond] at hcond0; omega
  have hrPtrF : stF.regs 31 = V := by
    have h4 : stF.regs 4 = V := (hInvF.hregs 4 (by omega)).trans hV
    dsimp [-ne_eq, cond] at hcond0
    simp only [hspF, h4, Nat.zero_add] at hcond0
    have hle := hInvF.hrPtr_le
    by_contra hne
    have hlt : stF.regs 31 < V := by omega
    simp [hlt] at hcond0
  have hall_black : ∀ u < V, stF.mem 15 u = 2 := by
    intro u hu
    have hnw := hInvF.hrPtr_vis u (by omega)
    have hng : stF.mem 15 u ≠ 1 := fun hg ↦ by
      obtain ⟨i, hi, _⟩ := hInvF.hgray_on_stack u hu hg; omega
    have hle := hInvF.hcol_le u hu
    omega
  have hordF : stF.regs 32 = V := by
    have hsurj : (Finset.range (stF.regs 32)).image (fun i ↦ stF.mem 18 i) = Finset.range V := by
      ext u; simp only [Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨i, hi, rfl⟩; exact hInvF.hord_lt i hi
      · intro hu; exact hInvF.hblack_in_ord u hu (hall_black u hu)
    have hcard := congrArg Finset.card hsurj
    rw [Finset.card_image_of_injOn (fun i hi j hj hij ↦
      hInvF.hord_inj i j (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) hij),
      Finset.card_range, Finset.card_range] at hcard
    exact hcard
  have hcond_ops : cond.ops = 2 := rfl
  rw [hpot0, hcond_ops] at hsW
  refine ⟨hInvF.hregs, hInvF.hmems,
    fun i hi ↦ hInvF.hord_lt i (by omega),
    fun i j hi hj heq ↦ hInvF.hord_inj i j (by omega) (by omega) heq,
    fun u hu ↦ by
      obtain ⟨i, hi, hget⟩ := hInvF.hblack_in_ord u hu (hall_black u hu)
      exact ⟨i, by omega, hget⟩,
    fun a b hba hno ↦ ?_,
    by omega, by repeat' first | apply max_le | omega⟩
  rcases hInvF.hpair a b hba hno with ⟨hSa0, _⟩ | ⟨_, hk, _, _⟩ | ⟨_, hwin⟩ | hC0
  · have ha0 := hSa0 a (GR.reaches_refl_of_lt (GR.hasEdge_snd_lt hba))
    have ha2 := hall_black a (GR.hasEdge_snd_lt hba); omega
  · omega
  · rcases hwin with ⟨idx, hidx, hyC, hlt⟩
    exact ⟨idx, by omega, hyC, fun ix hix hax ↦ hlt ix (by omega) hax⟩
  · have hb0 := hC0 b ⟨GR.reaches_refl_of_lt hba.1, GR.reaches_refl_of_lt hba.1⟩
    have hb2 := hall_black b hba.1; omega


end

end Papers.arxiv_2101_01945
