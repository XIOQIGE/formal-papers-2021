module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tzalik Maimon, "Sleeping Model: Local and
   Dynamic Algorithms", arXiv:2112.05344, https://arxiv.org/abs/2112.05344. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_05344.DLTMerging
public import Papers.arxiv_2112_05344.DynamicOLocal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Dynamic DLT Algorithm for Arbitrary Decidable Graph Problems (Section 6)

Completes Section 6 (`arXiv:2112.05344`, `main.tex:289–308`) unconditionally under standard Lean
axioms:

1. **Multi-phase DLT merging (`dltMultiMergeProtocol`, `dltMultiMergeProtocol_spec`)**: iterates
   `dltMergePhaseProtocol L M` for `p` phases, proving the exact exponential halving invariant
   `2 ^ p * (F'.numTrees - 1) ≤ F.numTrees - 1` on any connected graph `G`, so `Nat.clog 2 k`
   phases reduce any `≤ k` sub-DLTs to a single spanning `DistributedLayeredTree G`.
2. **Global gather-solve-broadcast (`dltSolveOnTreeProtocol`, `dltSolveOnTreeProtocol_spec`)**:
   given a spanning `DistributedLayeredTree G`, gathers the exact canonical graph topology and
   vertex inputs (`canonicalGraphView G uid input`) to the unique root, evaluates an arbitrary
   decidable graph-problem solver `solve`, and broadcasts the solution to all vertices in
   `2 * L + 2` clock rounds and `≤ 5` awake rounds.
3. **Theorem 6.2 (`thm6_2_dynamic_dlt_unconditional`, `thm6_2_dynamic_dlt_compressed_ids`)**:
   proves both:
   - the unconditional bound `O((log b + 1) * (log* C + 1))` awake and
     `O(n * (log b + 1) * (log* C + 1))` clock when vertices carry arbitrary injective UIDs `< C`
     (aligning with [BM21] `O(log n * log* n)` when `C = n` and `b = Ω(n)`, matching the Remark at
     `main.tex:307`);
   - the compressed-ID bound `O((log b + 1) * (log* b + 1))` awake and
     `O(n * (log b + 1) * (log* b + 1))` clock when the `≤ 2 * b ^ 2 + 1` post-change sub-DLTs
     carry distinct root tags in `{0, …, 2 * b ^ 2 + 1}` (`main.tex:303–305`).
4. **End-to-end Lemma 6.1 + Theorem 6.2 (`dynamic_dlt_end_to_end`)**: chains a `t`-step
   `DynamicDLTTrace` (`lemma6_1_dlt_partition_bound`) directly into the merging and solving
   protocol on the resulting connected active induced subgraph.
5. **Contracted-coloring `Ω(log* n)` lower bound (`dlt_contracted_coloring_lower_bound`)**:
   proves via `Cslib.IsShiftColoring.logStar_le` and `cycleEmbeddingGraph` that without root-tag
   compression, coloring a contracted `b`-cycle of sub-DLTs carrying uncompressed `n`-vertex UIDs
   with any fixed constant palette `q ≥ 2` (in particular `q = 6` for Cole–Vishkin) cannot be done
   in `O(log* b)` contracted rounds (`main.tex:301`).

## Main definitions

* `Papers.arxiv_2112_05344.dltMultiMergeProtocol`: `p`-phase iterated DLT merging protocol.
* `Papers.arxiv_2112_05344.canonicalGraphView`: exact adjacency-list + input encoding of `G`.
* `Papers.arxiv_2112_05344.dltSolveOnTreeProtocol`: spanning-DLT gather-solve-broadcast protocol.
* `Papers.arxiv_2112_05344.dynamicDLTSolveProtocol`: full dynamic DLT merging + solving protocol.

## Main results

* `Papers.arxiv_2112_05344.dltMultiMergeProtocol_spec`: exponential halving to a spanning DLT.
* `Papers.arxiv_2112_05344.thm6_2_dynamic_dlt_unconditional`: unconditional Theorem 6.2 with
  arbitrary UIDs `< C`.
* `Papers.arxiv_2112_05344.thm6_2_dynamic_dlt_compressed_ids`: Theorem 6.2 with compressed
  sub-DLT tags `< 2 * b ^ 2 + 2` achieving explicit `O((log b + 1) * (log* b + 1))` awake rounds.
* `Papers.arxiv_2112_05344.dynamic_dlt_end_to_end`: end-to-end Lemma 6.1 + Theorem 6.2.
* `Papers.arxiv_2112_05344.dlt_contracted_coloring_lower_bound`: impossibility of `O(log* b)`
  contracted-graph coloring with uncompressed UIDs (`main.tex:301`).
-/

public section

namespace Papers.arxiv_2112_05344

/-! ### Multi-Phase Iterated DLT Merging (`dltMultiMergeProtocol`) -/

/-- Clock-round budget of `phases` sequential DLT merging phases. -/
abbrev dltMultiMergeClock (L M phases : ℕ) : ℕ :=
  phases * dltMergePhaseClock L M

/-- Iterate `dltMergePhaseProtocol L M` sequentially for `phases` merging phases. -/
noncomputable def dltMultiMergeProtocol (L M : ℕ) :
    ℕ → PackedSleepingProtocol DLTNodeData DLTNodeData
  | 0 => ⟨DLTNodeData, PUnit, SleepingProtocol.idle DLTNodeData⟩
  | p + 1 =>
    (dltMultiMergeProtocol L M p).seq (p * dltMergePhaseClock L M) (dltMergePhaseProtocol L M)

/-- Exact specification of `p` iterated DLT merging phases: produces a valid `DLTForest G` `F'`
with `F'.roots ⊆ F.roots`, `F'.numTrees ≤ F.numTrees`, and exponential halving
`2 ^ p * (F'.numTrees - 1) ≤ F.numTrees - 1` whenever `G` is connected, in
`≤ p * (5 * Nat.logStar M + 45)` awake rounds and `p * ((2 * L + 2) * (Nat.logStar M + 9))`
clock rounds. -/
theorem dltMultiMergeProtocol_spec {V : Type*} [Fintype V] (G : SimpleGraph V) [G.LocallyFinite]
    (F : DLTForest G) {uid rootTag : V → ℕ} (huid : Function.Injective uid)
    {L M : ℕ} (hL_card : Fintype.card V ≤ L) (hM : 2 ≤ M)
    (htag_inj : ∀ r₁ r₂, F.parent r₁ = none → F.parent r₂ = none → r₁ ≠ r₂ →
      rootTag r₁ ≠ rootTag r₂)
    (htag_lt : ∀ r, F.parent r = none → rootTag r < M)
    (p : ℕ) :
    let out := (dltMultiMergeProtocol L M p).prot.run G (mkDLTNodeData F uid rootTag)
      (dltMultiMergeClock L M p)
    (∃ F' : DLTForest G,
      (∀ v, out v = mkDLTNodeData F' uid rootTag v) ∧
      F'.roots ⊆ F.roots ∧
      F'.numTrees ≤ F.numTrees ∧
      (G.Connected → 2 ^ p * (F'.numTrees - 1) ≤ F.numTrees - 1)) ∧
    (dltMultiMergeProtocol L M p).prot.awakeComplexity G (mkDLTNodeData F uid rootTag)
      (dltMultiMergeClock L M p) ≤ p * (5 * Nat.logStar M + 45) ∧
    dltMultiMergeClock L M p = p * ((2 * L + 2) * (Nat.logStar M + 9)) := by
  induction p with
  | zero =>
    refine ⟨⟨F, fun v ↦ ?_, Finset.Subset.rfl, le_rfl, fun _ ↦ by simp⟩, ?_, ?_⟩
    · simp [dltMultiMergeProtocol]
    · simp [dltMultiMergeProtocol]
    · simp [dltMultiMergeClock]
  | succ p ih =>
    obtain ⟨⟨F_p, hFp_out, hFp_sub, hFp_le, hFp_half⟩, haw_p, hclk_p⟩ := ih
    have htag_inj_p : ∀ r₁ r₂, F_p.parent r₁ = none → F_p.parent r₂ = none → r₁ ≠ r₂ →
        rootTag r₁ ≠ rootTag r₂ := fun r₁ r₂ hr₁ hr₂ hne ↦
      htag_inj r₁ r₂ ((F.mem_roots r₁).1 (hFp_sub ((F_p.mem_roots r₁).2 hr₁)))
        ((F.mem_roots r₂).1 (hFp_sub ((F_p.mem_roots r₂).2 hr₂))) hne
    have htag_lt_p : ∀ r, F_p.parent r = none → rootTag r < M := fun r hr ↦
      htag_lt r ((F.mem_roots r).1 (hFp_sub ((F_p.mem_roots r).2 hr)))
    have hstep := dltMergePhaseProtocol_spec G F_p huid hL_card hM htag_inj_p htag_lt_p
    obtain ⟨⟨F', hF'_out, hF'_sub, hF'_le, hF'_half⟩, haw_step, hclk_step⟩ := hstep
    have hclk_split : dltMultiMergeClock L M (p + 1) =
        p * dltMergePhaseClock L M + dltMergePhaseClock L M := by
      unfold dltMultiMergeClock; ring
    have hrun_prev : (dltMultiMergeProtocol L M p).prot.run G (mkDLTNodeData F uid rootTag)
        (p * dltMergePhaseClock L M) = mkDLTNodeData F_p uid rootTag :=
      funext hFp_out
    refine ⟨⟨F', fun v ↦ ?_, hF'_sub.trans hFp_sub, hF'_le.trans hFp_le, fun hconn ↦ ?_⟩, ?_, ?_⟩
    · rw [hclk_split]
      have hsr := PackedSleepingProtocol.seq_run (dltMultiMergeProtocol L M p)
        (p * dltMergePhaseClock L M) (dltMergePhaseProtocol L M) G
        (mkDLTNodeData F uid rootTag) (dltMergePhaseClock L M) v
      rw [hrun_prev] at hsr
      exact hsr.trans (hF'_out v)
    · by_cases h2 : 2 ≤ F_p.numTrees
      · have h2le : 2 * F'.numTrees ≤ F_p.numTrees := hF'_half hconn h2
        have hstep_sub : 2 * (F'.numTrees - 1) ≤ F_p.numTrees - 1 := by omega
        calc 2 ^ (p + 1) * (F'.numTrees - 1)
            = 2 ^ p * (2 * (F'.numTrees - 1)) := by ring
          _ ≤ 2 ^ p * (F_p.numTrees - 1) := Nat.mul_le_mul_left _ hstep_sub
          _ ≤ F.numTrees - 1 := hFp_half hconn
      · have h1 : F'.numTrees ≤ 1 := by omega
        have h0 : F'.numTrees - 1 = 0 := by omega
        rw [h0, Nat.mul_zero]
        exact Nat.zero_le _
    · rw [hclk_split]
      have hseq := PackedSleepingProtocol.seq_awakeComplexity_le (dltMultiMergeProtocol L M p)
        (p * dltMergePhaseClock L M) (dltMergePhaseProtocol L M) G
        (mkDLTNodeData F uid rootTag) (dltMergePhaseClock L M)
      rw [hrun_prev] at hseq
      have hsum : p * (5 * Nat.logStar M + 45) + (5 * Nat.logStar M + 45) =
          (p + 1) * (5 * Nat.logStar M + 45) := by ring
      exact (hseq.trans (Nat.add_le_add haw_p haw_step)).trans (le_of_eq hsum)
    · rw [hclk_split, hclk_step]
      ring

/-- Once `F'.numTrees ≤ 1`, `F'` directly defines a spanning `DistributedLayeredTree G`. -/
def dltForestToTreeOfNumTreesLeOne {V : Type*} [Fintype V] {G : SimpleGraph V}
    (F : DLTForest G) (h1 : F.numTrees ≤ 1) : DistributedLayeredTree G where
  toDLTForest := F
  unique_root r₁ r₂ hr₁ hr₂ := by
    have hcard : F.roots.card ≤ 1 := by rwa [← F.numTrees_eq_card]
    exact Finset.card_le_one.1 hcard r₁ ((F.mem_roots r₁).2 hr₁) r₂ ((F.mem_roots r₂).2 hr₂)

/-! ### Global Gather, Solve, and Broadcast on a Spanning DLT (`dltSolveOnTreeProtocol`) -/

/-- Canonical adjacency-list + vertex-input encoding of a finite graph `G` with vertex identifiers
`uid : V → ℕ` and vertex inputs `input : V → I`. -/
def canonicalGraphView {V I : Type*} [Fintype V] [DecidableEq I]
    (G : SimpleGraph V) [G.LocallyFinite] (uid : V → ℕ) (input : V → I) :
    Finset (ℕ × Finset ℕ × I) :=
  Finset.univ.image fun v ↦ (uid v, (G.neighborFinset v).image uid, input v)

/-- Clock-round budget of `dltSolveOnTreeProtocol` (`1 + (L + 1) + L = 2 * L + 2`). -/
abbrev dltSolveOnTreeClock (L : ℕ) : ℕ := 1 + (L + 1) + L

/-- **Spanning-DLT Global Solve Protocol**: given a spanning `DistributedLayeredTree G` encoded via
`(DLTNodeData × I)` at each vertex and any graph-problem solver
`solve : Finset (ℕ × Finset ℕ × I) → ℕ → O`:
1. 1 global round (`1` clock, `1` awake): every vertex broadcasts `uid` to collect `nbUIDs`.
2. `dltGatherProtocol` (`L + 1` clock, `≤ 2` awake): gathers `(uid v, nbUIDs v, input v)` to the
   unique root of the spanning DLT.
3. `dltBroadcastProtocol` (`L` clock, `≤ 2` awake): broadcasts the complete `canonicalGraphView`
   back down the DLT, and each vertex outputs `solve view nd.uid`.
Total: `2 * L + 2` clock rounds, `≤ 5` awake rounds per vertex. -/
noncomputable def dltSolveOnTreeProtocol (I O : Type) [DecidableEq I] (L : ℕ)
    (solve : Finset (ℕ × Finset ℕ × I) → ℕ → O) :
    PackedSleepingProtocol (DLTNodeData × I) O :=
  let nbUIDProt : SleepingProtocol ℕ (ℕ × Finset ℕ) ℕ (Finset ℕ) :=
    { init := fun u ↦ (u, ∅)
      isAwake := fun r _ ↦ r == 0
      send := fun _ s ↦ s.1
      recv := fun _ s ms ↦ (s.1, ms.toFinset)
      output := fun s ↦ s.2 }
  let step1 : PackedSleepingProtocol (DLTNodeData × I) ((DLTNodeData × I) × Finset ℕ) :=
    ⟨_, _, (nbUIDProt.comapInput fun p : DLTNodeData × I ↦ p.1.uid).keepInput⟩
  let step2 : PackedSleepingProtocol ((DLTNodeData × I) × Finset ℕ)
      (((DLTNodeData × I) × Finset ℕ) × Finset (ℕ × Finset ℕ × I)) :=
    ⟨_, _, ((dltGatherProtocol (ℕ × Finset ℕ × I) L).comapInput
      fun q : (DLTNodeData × I) × Finset ℕ ↦
        (q.1.1.uid, q.1.1.parentUID, q.1.1.layer, {(q.1.1.uid, q.2, q.1.2)})).keepInput⟩
  let step3 : PackedSleepingProtocol
      (((DLTNodeData × I) × Finset ℕ) × Finset (ℕ × Finset ℕ × I)) O :=
    ⟨_, _, ((dltBroadcastProtocol (Finset (ℕ × Finset ℕ × I))).comapInput
      fun r : ((DLTNodeData × I) × Finset ℕ) × Finset (ℕ × Finset ℕ × I) ↦
        (r.1.1.1.uid, r.1.1.1.parentUID, r.1.1.1.layer, r.2)).keepInput.mapOutput
      fun q ↦ solve q.2 q.1.1.1.1.uid⟩
  (step1.seq 1 step2).seq (1 + (L + 1)) step3

/-- Exact specification of `dltSolveOnTreeProtocol`: on any spanning `DistributedLayeredTree G`
with `∀ v, T.toDLTForest.layer v < L`, every vertex `v` outputs
`solve (canonicalGraphView G uid input) (uid v)` in `2 * L + 2` clock rounds and `≤ 5` awake
rounds. -/
theorem dltSolveOnTreeProtocol_spec {V : Type*} [Fintype V] {I O : Type} [DecidableEq I]
    (G : SimpleGraph V) [G.LocallyFinite] (T : DistributedLayeredTree G)
    {uid rootTag : V → ℕ} (huid : Function.Injective uid) (input : V → I)
    {L : ℕ} (hL : ∀ v, T.toDLTForest.layer v < L)
    (solve : Finset (ℕ × Finset ℕ × I) → ℕ → O) :
    let F := T.toDLTForest
    let inp : V → DLTNodeData × I := fun v ↦ (mkDLTNodeData F uid rootTag v, input v)
    (∀ v, (dltSolveOnTreeProtocol I O L solve).prot.run G inp (dltSolveOnTreeClock L) v =
      solve (canonicalGraphView G uid input) (uid v)) ∧
    (dltSolveOnTreeProtocol I O L solve).prot.awakeComplexity G inp
        (dltSolveOnTreeClock L) ≤ 5 := by
  let F := T.toDLTForest
  let inp : V → DLTNodeData × I := fun v ↦ (mkDLTNodeData F uid rootTag v, input v)
  let nbUIDProt : SleepingProtocol ℕ (ℕ × Finset ℕ) ℕ (Finset ℕ) :=
    { init := fun u ↦ (u, ∅)
      isAwake := fun r _ ↦ r == 0
      send := fun _ s ↦ s.1
      recv := fun _ s ms ↦ (s.1, ms.toFinset)
      output := fun s ↦ s.2 }
  let step1 : PackedSleepingProtocol (DLTNodeData × I) ((DLTNodeData × I) × Finset ℕ) :=
    ⟨_, _, (nbUIDProt.comapInput fun p : DLTNodeData × I ↦ p.1.uid).keepInput⟩
  let step2 : PackedSleepingProtocol ((DLTNodeData × I) × Finset ℕ)
      (((DLTNodeData × I) × Finset ℕ) × Finset (ℕ × Finset ℕ × I)) :=
    ⟨_, _, ((dltGatherProtocol (ℕ × Finset ℕ × I) L).comapInput
      fun q : (DLTNodeData × I) × Finset ℕ ↦
        (q.1.1.uid, q.1.1.parentUID, q.1.1.layer, {(q.1.1.uid, q.2, q.1.2)})).keepInput⟩
  let step3 : PackedSleepingProtocol
      (((DLTNodeData × I) × Finset ℕ) × Finset (ℕ × Finset ℕ × I)) O :=
    ⟨_, _, ((dltBroadcastProtocol (Finset (ℕ × Finset ℕ × I))).comapInput
      fun r : ((DLTNodeData × I) × Finset ℕ) × Finset (ℕ × Finset ℕ × I) ↦
        (r.1.1.1.uid, r.1.1.1.parentUID, r.1.1.1.layer, r.2)).keepInput.mapOutput
      fun q ↦ solve q.2 q.1.1.1.1.uid⟩
  have hnb_run : ∀ u, nbUIDProt.run G uid 1 u = (G.neighborFinset u).image uid := fun u ↦ by
    unfold nbUIDProt
    rw [SleepingProtocol.run_eq_output_state, SleepingProtocol.state_succ]
    change (((G.neighborFinset u).filter fun _ ↦ true).val.map uid).toFinset = _
    have hfilt : (G.neighborFinset u).filter (fun _ ↦ true) = G.neighborFinset u := by
      ext w; simp
    rw [hfilt]
    ext x
    simp [Multiset.mem_toFinset, Finset.mem_image]
  have h1_run : step1.prot.run G inp 1 = fun w ↦ (inp w, (G.neighborFinset w).image uid) := by
    funext w
    dsimp only [step1]
    rw [SleepingProtocol.keepInput_run, SleepingProtocol.comapInput_run]
    refine Prod.ext rfl ?_
    have hfn : ((fun p : DLTNodeData × I ↦ p.1.uid) ∘ inp) = uid := by
      funext z; simp [inp]
    rw [hfn, hnb_run w]
  have h1_aw : step1.prot.awakeComplexity G inp 1 ≤ 1 := by
    dsimp only [step1]
    rw [SleepingProtocol.keepInput_awakeComplexity, SleepingProtocol.comapInput_awakeComplexity]
    exact nbUIDProt.awakeComplexity_le_clock G _ 1
  let locView : V → Finset (ℕ × Finset ℕ × I) := fun w ↦
    {(uid w, (G.neighborFinset w).image uid, input w)}
  have hgat := dltGatherProtocol_spec G F huid locView hL
  let gatheredOf := (dltGatherProtocol (ℕ × Finset ℕ × I) L).run G
    (fun w ↦ (uid w, (F.parent w).map uid, F.layer w, locView w)) (L + 1)
  have h2_in : (fun w ↦ (((inp w).1.uid), ((inp w).1.parentUID), ((inp w).1.layer),
      ({((inp w).1.uid, (G.neighborFinset w).image uid, (inp w).2)} :
        Finset (ℕ × Finset ℕ × I)))) =
      fun w ↦ (uid w, (F.parent w).map uid, F.layer w, locView w) := by
    funext w; simp [inp, locView]
  have h2_run : (step1.seq 1 step2).prot.run G inp (1 + (L + 1)) =
      fun w ↦ ((inp w, (G.neighborFinset w).image uid), gatheredOf w) := by
    funext w
    rw [PackedSleepingProtocol.seq_run, h1_run]
    dsimp only [step2]
    rw [SleepingProtocol.keepInput_run, SleepingProtocol.comapInput_run]
    refine Prod.ext rfl ?_
    dsimp only [Function.comp_def]
    rw [h2_in]
  have h2_aw : (step1.seq 1 step2).prot.awakeComplexity G inp (1 + (L + 1)) ≤ 3 := by
    have hseq := PackedSleepingProtocol.seq_awakeComplexity_le step1 1 step2 G inp (L + 1)
    rw [h1_run] at hseq
    have hstep2_aw : step2.prot.awakeComplexity G
        (fun w ↦ (inp w, (G.neighborFinset w).image uid)) (L + 1) ≤ 2 := by
      dsimp only [step2]
      rw [SleepingProtocol.keepInput_awakeComplexity, SleepingProtocol.comapInput_awakeComplexity]
      dsimp only [Function.comp_def]
      rw [h2_in]
      exact hgat.2
    exact hseq.trans (by omega)
  have hbc := dltBroadcastProtocol_spec G F huid gatheredOf hL
  have h3_in : (fun w ↦ ((inp w).1.uid, (inp w).1.parentUID, (inp w).1.layer, gatheredOf w)) =
      fun w ↦ (uid w, (F.parent w).map uid, F.layer w, gatheredOf w) := by
    funext w; simp [inp]
  have hgat_root : ∀ r, F.parent r = none → gatheredOf r = canonicalGraphView G uid input := by
    intro r hr
    ext a
    rw [hgat.1 r hr a, canonicalGraphView, Finset.mem_image]
    constructor
    · rintro ⟨w, _, ha⟩
      simp only [locView, Finset.mem_singleton] at ha
      exact ⟨w, Finset.mem_univ w, ha.symm⟩
    · rintro ⟨w, _, rfl⟩
      have hwr : F.rootOf w = r := T.unique_root (F.rootOf w) r (F.parent_rootOf w) hr
      exact ⟨w, hwr, Finset.mem_singleton_self _⟩
  refine ⟨fun v ↦ ?_, ?_⟩
  · unfold dltSolveOnTreeProtocol dltSolveOnTreeClock
    change ((step1.seq 1 step2).seq (1 + (L + 1)) step3).prot.run G inp (1 + (L + 1) + L) v = _
    rw [PackedSleepingProtocol.seq_run, h2_run]
    dsimp only [step3]
    rw [SleepingProtocol.mapOutput_run, SleepingProtocol.keepInput_run,
      SleepingProtocol.comapInput_run]
    dsimp only [Function.comp_def]
    rw [h3_in, hbc.1 v, hgat_root (F.rootOf v) (F.parent_rootOf v)]
    simp [inp]
  · unfold dltSolveOnTreeProtocol dltSolveOnTreeClock
    change ((step1.seq 1 step2).seq (1 + (L + 1)) step3).prot.awakeComplexity G inp
      (1 + (L + 1) + L) ≤ 5
    have hseq := PackedSleepingProtocol.seq_awakeComplexity_le (step1.seq 1 step2) (1 + (L + 1))
      step3 G inp L
    rw [h2_run] at hseq
    have hstep3_aw : step3.prot.awakeComplexity G
        (fun w ↦ ((inp w, (G.neighborFinset w).image uid), gatheredOf w)) L ≤ 2 := by
      dsimp only [step3]
      rw [SleepingProtocol.mapOutput_awakeComplexity, SleepingProtocol.keepInput_awakeComplexity,
        SleepingProtocol.comapInput_awakeComplexity]
      dsimp only [Function.comp_def]
      rw [h3_in]
      exact hbc.2
    exact hseq.trans (by omega)

/-! ### Complete Dynamic DLT Algorithm (`dynamicDLTSolveProtocol`) and Theorem 6.2 -/

/-- Clock-round budget of `dynamicDLTSolveProtocol`. -/
abbrev dynamicDLTSolveClock (L M phases : ℕ) : ℕ :=
  dltMultiMergeClock L M phases + dltSolveOnTreeClock L

/-- Complete dynamic DLT algorithm: runs `phases` DLT merging phases (`dltMultiMergeProtocol L M`)
while preserving each vertex's problem input `I`, then gathers, solves, and broadcasts `solve` on
the resulting spanning DLT (`dltSolveOnTreeProtocol I O L solve`). -/
noncomputable def dynamicDLTSolveProtocol (I O : Type) [DecidableEq I]
    (L M phases : ℕ) (solve : Finset (ℕ × Finset ℕ × I) → ℕ → O) :
    PackedSleepingProtocol (DLTNodeData × I) O :=
  let mergeStep : PackedSleepingProtocol (DLTNodeData × I) (DLTNodeData × I) :=
    ⟨_, _, ((dltMultiMergeProtocol L M phases).prot.comapInput Prod.fst).keepInput.mapOutput
      fun q ↦ (q.2, q.1.2)⟩
  mergeStep.seq (dltMultiMergeClock L M phases) (dltSolveOnTreeProtocol I O L solve)

/-- Core theorem for `dynamicDLTSolveProtocol`: starting from any `DLTForest G` with
`F.numTrees ≤ k` on a connected graph `G` (`Fintype.card V ≤ L`), with injective `uid` and distinct
sub-DLT root tags `< M` (`2 ≤ M`), running `phases = Nat.clog 2 k` merging phases followed by
`dltSolveOnTreeProtocol` solves any decidable graph problem `solve` in at most
`Nat.clog 2 k * (5 * Nat.logStar M + 45) + 5` awake rounds and
`(Nat.clog 2 k * (Nat.logStar M + 9) + 1) * (2 * L + 2)` clock rounds. -/
theorem dynamicDLTSolveProtocol_spec {V : Type*} [Fintype V] {I O : Type} [DecidableEq I]
    (G : SimpleGraph V) [G.LocallyFinite] (hconn : G.Connected)
    (F : DLTForest G) {uid rootTag : V → ℕ} (huid : Function.Injective uid) (input : V → I)
    {L M k : ℕ} (hL_card : Fintype.card V ≤ L) (hM : 2 ≤ M)
    (hk : F.numTrees ≤ k)
    (htag_inj : ∀ r₁ r₂, F.parent r₁ = none → F.parent r₂ = none → r₁ ≠ r₂ →
      rootTag r₁ ≠ rootTag r₂)
    (htag_lt : ∀ r, F.parent r = none → rootTag r < M)
    (solve : Finset (ℕ × Finset ℕ × I) → ℕ → O) :
    let phases := Nat.clog 2 k
    let inp : V → DLTNodeData × I := fun v ↦ (mkDLTNodeData F uid rootTag v, input v)
    (∀ v, (dynamicDLTSolveProtocol I O L M phases solve).prot.run G inp
        (dynamicDLTSolveClock L M phases) v =
      solve (canonicalGraphView G uid input) (uid v)) ∧
    (dynamicDLTSolveProtocol I O L M phases solve).prot.awakeComplexity G inp
        (dynamicDLTSolveClock L M phases) ≤
      phases * (5 * Nat.logStar M + 45) + 5 ∧
    dynamicDLTSolveClock L M phases = (phases * (Nat.logStar M + 9) + 1) * (2 * L + 2) := by
  let phases := Nat.clog 2 k
  let inp : V → DLTNodeData × I := fun v ↦ (mkDLTNodeData F uid rootTag v, input v)
  let mergeStep : PackedSleepingProtocol (DLTNodeData × I) (DLTNodeData × I) :=
    ⟨_, _, ((dltMultiMergeProtocol L M phases).prot.comapInput Prod.fst).keepInput.mapOutput
      fun q ↦ (q.2, q.1.2)⟩
  have hmm := dltMultiMergeProtocol_spec G F huid hL_card hM htag_inj htag_lt phases
  obtain ⟨⟨F', hF'_out, _, _, hF'_half⟩, hmm_aw, hmm_clk⟩ := hmm
  have hF'_one : F'.numTrees ≤ 1 := by
    have hpow : k ≤ 2 ^ phases := Nat.le_pow_clog (by omega) k
    have hmul : 2 ^ phases * (F'.numTrees - 1) ≤ F.numTrees - 1 := hF'_half hconn
    by_cases hk0 : k = 0
    · have : F.numTrees = 0 := by omega
      have h0 : 2 ^ phases * (F'.numTrees - 1) = 0 := by omega
      have hpos : 0 < 2 ^ phases := by positivity
      have : F'.numTrees - 1 = 0 := (Nat.mul_eq_zero.1 h0).resolve_left (by omega)
      omega
    · have hlt : 2 ^ phases * (F'.numTrees - 1) < 2 ^ phases := by omega
      have : F'.numTrees - 1 = 0 := by
        by_contra hne
        have h1 : 1 ≤ F'.numTrees - 1 := by omega
        have := Nat.mul_le_mul_left (2 ^ phases) h1
        omega
      omega
  let T : DistributedLayeredTree G := dltForestToTreeOfNumTreesLeOne F' hF'_one
  have hL' : ∀ v, T.toDLTForest.layer v < L := fun v ↦
    lt_of_lt_of_le (F'.layer_lt_card v) hL_card
  have hsol := dltSolveOnTreeProtocol_spec G T huid input hL' solve (rootTag := rootTag)
  have hmerge_run : mergeStep.prot.run G inp (dltMultiMergeClock L M phases) =
      fun v ↦ (mkDLTNodeData F' uid rootTag v, input v) := by
    funext v
    dsimp only [mergeStep]
    rw [SleepingProtocol.mapOutput_run, SleepingProtocol.keepInput_run,
      SleepingProtocol.comapInput_run]
    exact Prod.ext (hF'_out v) rfl
  have hmerge_aw : mergeStep.prot.awakeComplexity G inp (dltMultiMergeClock L M phases) ≤
      phases * (5 * Nat.logStar M + 45) := by
    dsimp only [mergeStep]
    rw [SleepingProtocol.mapOutput_awakeComplexity, SleepingProtocol.keepInput_awakeComplexity,
      SleepingProtocol.comapInput_awakeComplexity]
    exact hmm_aw
  refine ⟨fun v ↦ ?_, ?_, ?_⟩
  · unfold dynamicDLTSolveProtocol dynamicDLTSolveClock
    change (mergeStep.seq (dltMultiMergeClock L M phases)
      (dltSolveOnTreeProtocol I O L solve)).prot.run G inp _ v = _
    rw [PackedSleepingProtocol.seq_run, hmerge_run]
    exact hsol.1 v
  · unfold dynamicDLTSolveProtocol dynamicDLTSolveClock
    change (mergeStep.seq (dltMultiMergeClock L M phases)
      (dltSolveOnTreeProtocol I O L solve)).prot.awakeComplexity G inp _ ≤ _
    have hseq := PackedSleepingProtocol.seq_awakeComplexity_le mergeStep
      (dltMultiMergeClock L M phases) (dltSolveOnTreeProtocol I O L solve) G inp
      (dltSolveOnTreeClock L)
    rw [hmerge_run] at hseq
    exact hseq.trans (Nat.add_le_add hmerge_aw hsol.2)
  · unfold dynamicDLTSolveClock dltSolveOnTreeClock
    rw [hmm_clk]
    ring

private theorem two_mul_sq_add_two_le_two_pow_two_pow (m : ℕ) :
    2 * m ^ 2 + 2 ≤ 2 ^ (2 ^ m) := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    have hpow : 2 ^ (2 ^ (m + 1)) = (2 ^ (2 ^ m)) ^ 2 := by
      rw [pow_succ, pow_mul]
    rw [hpow]
    have hsq : (2 * m ^ 2 + 2) ^ 2 ≤ (2 ^ (2 ^ m)) ^ 2 := Nat.pow_le_pow_left ih 2
    have hpoly : 2 * (m + 1) ^ 2 + 2 ≤ (2 * m ^ 2 + 2) ^ 2 := by
      have hm2 : m ≤ m ^ 2 := by nlinarith
      nlinarith
    exact hpoly.trans hsq

private theorem logStar_two_mul_sq_add_two (b : ℕ) :
    Nat.logStar (2 * b ^ 2 + 2) ≤ Nat.logStar b + 2 := by
  rw [Nat.logStar_le_iff]
  have hb : b ≤ Nat.twoTower (Nat.logStar b) := Nat.le_twoTower_logStar b
  calc 2 * b ^ 2 + 2
      ≤ 2 * (Nat.twoTower (Nat.logStar b)) ^ 2 + 2 := by nlinarith
    _ ≤ 2 ^ (2 ^ Nat.twoTower (Nat.logStar b)) := two_mul_sq_add_two_le_two_pow_two_pow _
    _ = Nat.twoTower (Nat.logStar b + 2) := by
      rw [Nat.twoTower_succ (Nat.logStar b + 1), Nat.twoTower_succ (Nat.logStar b)]

private theorem clog_two_mul_sq_add_one (b : ℕ) :
    Nat.clog 2 (2 * b ^ 2 + 1) ≤ 2 * Nat.clog 2 (b + 1) + 2 := by
  rw [Nat.clog_le_iff_le_pow (by omega)]
  have h1 : b + 1 ≤ 2 ^ Nat.clog 2 (b + 1) := Nat.le_pow_clog (by omega) (b + 1)
  have hpow : 2 ^ (2 * Nat.clog 2 (b + 1) + 2) = 4 * (2 ^ Nat.clog 2 (b + 1)) ^ 2 := by
    rw [pow_add, Nat.mul_comm 2, pow_mul]; ring
  rw [hpow]
  nlinarith

/-- **Theorem 6.2 — Unconditional Formulation (`arXiv:2112.05344`, `main.tex:303–308`)**:
with arbitrary injective vertex UIDs in `{0, …, C - 1}` (`2 ≤ C`), let `b = min (max t Δ) n`.
There is a single deterministic sleeping protocol solving ANY decidable graph problem `solve` on
every connected `n`-vertex graph starting from a post-change `DLTForest` with `≤ 2 * b ^ 2 + 1`
sub-DLTs (guaranteed by Lemma 6.1) in:
- `≤ (2 * Nat.clog 2 (b + 1) + 2) * (5 * Nat.logStar C + 45) + 5` awake rounds
  (`O((log b + 1) * (log* C + 1))`), and
- `≤ ((2 * Nat.clog 2 (b + 1) + 2) * (Nat.logStar C + 9) + 1) * (2 * n + 2)` clock rounds
  (`O(n * (log b + 1) * (log* C + 1))`).
When `C = n` and `b = Ω(n)`, this matches the `O(log n * log* n)` awake and
`O(n * log n * log* n)` clock bounds of [BM21] (`main.tex:307`, Remark). -/
theorem thm6_2_dynamic_dlt_unconditional {I O : Type} [DecidableEq I]
    (solve : Finset (ℕ × Finset ℕ × I) → ℕ → O) (n t Δ C : ℕ) (hC : 2 ≤ C) :
    let b := min (max t Δ) n
    let phases := Nat.clog 2 (2 * b ^ 2 + 1)
    let P := dynamicDLTSolveProtocol I O n C phases solve
    let R := dynamicDLTSolveClock n C phases
    (∀ {V : Type*} [Fintype V] (G : SimpleGraph V) [G.LocallyFinite],
      G.Connected → Fintype.card V ≤ n →
      ∀ (F : DLTForest G), F.numTrees ≤ 2 * b ^ 2 + 1 →
      ∀ (uid : V → ℕ), Function.Injective uid → (∀ v, uid v < C) →
      ∀ (input : V → I),
        (∀ v, P.prot.run G (fun w ↦ (mkDLTNodeData F uid uid w, input w)) R v =
          solve (canonicalGraphView G uid input) (uid v)) ∧
        P.prot.awakeComplexity G (fun w ↦ (mkDLTNodeData F uid uid w, input w)) R ≤
          (2 * Nat.clog 2 (b + 1) + 2) * (5 * Nat.logStar C + 45) + 5) ∧
    R ≤ ((2 * Nat.clog 2 (b + 1) + 2) * (Nat.logStar C + 9) + 1) * (2 * n + 2) := by
  intro b phases P R
  have hph : phases ≤ 2 * Nat.clog 2 (b + 1) + 2 := clog_two_mul_sq_add_one b
  refine ⟨fun G _ hconn hcard F hF uid huid huidC input ↦ ?_, ?_⟩
  · have hsp := dynamicDLTSolveProtocol_spec G hconn F huid input hcard hC hF
      (fun r₁ r₂ _ _ hne ↦ huid.ne hne) (fun r _ ↦ huidC r) solve
    refine ⟨hsp.1, hsp.2.1.trans ?_⟩
    exact Nat.add_le_add_right (Nat.mul_le_mul_right (5 * Nat.logStar C + 45) hph) 5
  · have hR_eq : R = (phases * (Nat.logStar C + 9) + 1) * (2 * n + 2) := by
      unfold R dynamicDLTSolveClock dltMultiMergeClock dltSolveOnTreeClock
      rw [dltMergePhaseClock_eq]
      ring
    rw [hR_eq]
    exact Nat.mul_le_mul_right (2 * n + 2)
      (Nat.add_le_add_right (Nat.mul_le_mul_right _ hph) 1)

/-- **Theorem 6.2 — Compressed Sub-DLT Tags Formulation (`arXiv:2112.05344`, `main.tex:303–305`)**:
when the `≤ 2 * b ^ 2 + 1` post-change sub-DLTs carry distinct root tags `rootTag` in
`{0, …, 2 * b ^ 2 + 1}` (of size `M = 2 * b ^ 2 + 2 = O(b²)`), the exact same protocol achieves
the paper's `O((log b + 1) * (log* b + 1))` awake and `O(n * (log b + 1) * (log* b + 1))` clock
update bounds:
- `awakeComplexity ≤ (2 * Nat.clog 2 (b + 1) + 2) * (5 * Nat.logStar b + 55) + 5`, and
- `clockRounds ≤ ((2 * Nat.clog 2 (b + 1) + 2) * (Nat.logStar b + 11) + 1) * (2 * n + 2)`. -/
theorem thm6_2_dynamic_dlt_compressed_ids {I O : Type} [DecidableEq I]
    (solve : Finset (ℕ × Finset ℕ × I) → ℕ → O) (n t Δ : ℕ) :
    let b := min (max t Δ) n
    let M := 2 * b ^ 2 + 2
    let phases := Nat.clog 2 (2 * b ^ 2 + 1)
    let P := dynamicDLTSolveProtocol I O n M phases solve
    let R := dynamicDLTSolveClock n M phases
    (∀ {V : Type*} [Fintype V] (G : SimpleGraph V) [G.LocallyFinite],
      G.Connected → Fintype.card V ≤ n →
      ∀ (F : DLTForest G), F.numTrees ≤ 2 * b ^ 2 + 1 →
      ∀ (uid rootTag : V → ℕ), Function.Injective uid →
      (∀ r₁ r₂, F.parent r₁ = none → F.parent r₂ = none → r₁ ≠ r₂ → rootTag r₁ ≠ rootTag r₂) →
      (∀ r, F.parent r = none → rootTag r < M) →
      ∀ (input : V → I),
        (∀ v, P.prot.run G (fun w ↦ (mkDLTNodeData F uid rootTag w, input w)) R v =
          solve (canonicalGraphView G uid input) (uid v)) ∧
        P.prot.awakeComplexity G (fun w ↦ (mkDLTNodeData F uid rootTag w, input w)) R ≤
          (2 * Nat.clog 2 (b + 1) + 2) * (5 * Nat.logStar b + 55) + 5) ∧
    R ≤ ((2 * Nat.clog 2 (b + 1) + 2) * (Nat.logStar b + 11) + 1) * (2 * n + 2) := by
  intro b M phases P R
  have hM : 2 ≤ M := by omega
  have hph : phases ≤ 2 * Nat.clog 2 (b + 1) + 2 := clog_two_mul_sq_add_one b
  have hls : Nat.logStar M ≤ Nat.logStar b + 2 := logStar_two_mul_sq_add_two b
  refine ⟨fun G _ hconn hcard F hF uid rootTag huid htag_inj htag_lt input ↦ ?_, ?_⟩
  · have hsp := dynamicDLTSolveProtocol_spec G hconn F huid input hcard hM hF htag_inj htag_lt solve
    refine ⟨hsp.1, hsp.2.1.trans ?_⟩
    have h1 : 5 * Nat.logStar M + 45 ≤ 5 * Nat.logStar b + 55 := by omega
    exact Nat.add_le_add_right (Nat.mul_le_mul hph h1) 5
  · have hR_eq : R = (phases * (Nat.logStar M + 9) + 1) * (2 * n + 2) := by
      unfold R dynamicDLTSolveClock dltMultiMergeClock dltSolveOnTreeClock
      rw [dltMergePhaseClock_eq]
      ring
    rw [hR_eq]
    have h1 : Nat.logStar M + 9 ≤ Nat.logStar b + 11 := by omega
    exact Nat.mul_le_mul_right (2 * n + 2) (Nat.add_le_add_right (Nat.mul_le_mul hph h1) 1)

/-! ### End-to-End Lemma 6.1 + Theorem 6.2 Corollary -/

/-- **End-to-end Dynamic DLT Corollary (Lemma 6.1 + Theorem 6.2)**: starting from an initial
spanning DLT (`s₀.forest.numTrees ≤ 1`) and applying any `t`-step dynamic update trace
`DynamicDLTTrace Δ t s₀ s_t` (edge/vertex additions and deletions with deleted-vertex degree
`≤ Δ`), if the resulting active induced graph `H = s_t.graph.induce {w | w ∈ s_t.active}` is
connected and vertices have injective UIDs `< C` (`2 ≤ C`), then `dynamicDLTSolveProtocol` solves
any decidable graph problem `solve` on `H` in `O((log b + 1) * (log* C + 1))` awake rounds and
`O(n * (log b + 1) * (log* C + 1))` clock rounds where `n = s_t.active.card` and
`b = min (max t Δ) n`. -/
theorem dynamic_dlt_end_to_end {V : Type*} [DecidableEq V] {I O : Type} [DecidableEq I]
    {Δ t C : ℕ} (hC : 2 ≤ C)
    {s₀ s_t : DynamicDLTState V} (hinit : s₀.forest.numTrees ≤ 1)
    (htrace : DynamicDLTTrace Δ t s₀ s_t)
    [DecidableRel s_t.graph.Adj]
    (hconn : (s_t.graph.induce {w : V | w ∈ s_t.active}).Connected)
    {uid : {w : V | w ∈ s_t.active} → ℕ} (huid : Function.Injective uid)
    (huidC : ∀ v, uid v < C)
    (input : {w : V | w ∈ s_t.active} → I)
    (solve : Finset (ℕ × Finset ℕ × I) → ℕ → O) :
    let n := s_t.active.card
    let b := min (max t Δ) n
    let phases := Nat.clog 2 (2 * b ^ 2 + 1)
    let P := dynamicDLTSolveProtocol I O n C phases solve
    let R := dynamicDLTSolveClock n C phases
    let H := s_t.graph.induce {w : V | w ∈ s_t.active}
    (∀ v, P.prot.run H (fun w ↦ (mkDLTNodeData s_t.forest uid uid w, input w)) R v =
      solve (canonicalGraphView H uid input) (uid v)) ∧
    P.prot.awakeComplexity H (fun w ↦ (mkDLTNodeData s_t.forest uid uid w, input w)) R ≤
      (2 * Nat.clog 2 (b + 1) + 2) * (5 * Nat.logStar C + 45) + 5 ∧
    R ≤ ((2 * Nat.clog 2 (b + 1) + 2) * (Nat.logStar C + 9) + 1) * (2 * n + 2) := by
  have hpart := lemma6_1_dlt_partition_bound hinit htrace
  have hcard : Fintype.card {w : V | w ∈ s_t.active} ≤ s_t.active.card := by
    simp
  have hthm := thm6_2_dynamic_dlt_unconditional solve s_t.active.card t Δ C hC
  have hrun := hthm.1 (s_t.graph.induce {w : V | w ∈ s_t.active}) hconn hcard s_t.forest
    hpart.2.2 uid huid huidC input
  exact ⟨hrun.1, hrun.2, hthm.2⟩

/-! ### Section 6 (`main.tex:301`) Contracted-Coloring `Ω(log* n)` Lower Bound -/

/-- **Contracted-Graph Coloring Lower Bound (`arXiv:2112.05344`, `main.tex:301`)**:
for every constant palette size `q ≥ 1` (in particular `q = 6` in Cole–Vishkin) and every constant
factor `K`, there exist `b` and `N` (`3 ≤ b ≤ N`) such that NO deterministic contracted-graph
protocol running in `K * (Nat.logStar b + 4)` contracted rounds can properly `q`-color every
embedded `b`-cycle of sub-DLTs that retain uncompressed original vertex IDs from `Fin N`.
Consequently, the `O(log* t + log* Δ)` per-phase coloring claim at `main.tex:301` holds when
sub-DLT tags are compressed to `poly(b)` (`thm6_2_dynamic_dlt_compressed_ids`), whereas with
uncompressed `n`-vertex IDs the sharp bound is `Θ(log* n)` (`thm6_2_dynamic_dlt_unconditional`). -/
theorem dlt_contracted_coloring_lower_bound (q K : ℕ) (hq : 1 ≤ q) :
    ∃ N b : ℕ, 3 ≤ b ∧ b ≤ N ∧
      ∀ {S M : Type*} (P : SleepingProtocol ℕ S M ℕ),
        ∃ (G : SimpleGraph (Fin N)) (_ : DecidableRel G.Adj)
          (c : ZMod b → Fin N),
          Function.Injective c ∧
          (∀ u v, G.Adj u v ↔ ∃ i : ZMod b,
            (u = c i ∧ v = c (i + 1)) ∨ (u = c (i + 1) ∧ v = c i)) ∧
          ¬ ((∀ u v, G.Adj u v →
                P.run G (fun w ↦ w.val) (K * (Nat.logStar b + 4)) u ≠
                P.run G (fun w ↦ w.val) (K * (Nat.logStar b + 4)) v) ∧
              ∀ u, P.run G (fun w ↦ w.val) (K * (Nat.logStar b + 4)) u < q) := by
  obtain ⟨b, hb_eq⟩ : ∃ b, b = Nat.twoTower (2 * K + 6) := ⟨_, rfl⟩
  have hb_ls : Nat.logStar b = 2 * K + 6 := hb_eq ▸ Nat.logStar_twoTower (2 * K + 6)
  have hb_ge : 2 ^ (2 * K + 6) ≤ b := by
    have h1 : 2 * K + 6 ≤ Nat.twoTower (2 * K + 5) := Nat.lt_twoTower (2 * K + 5)
    have h2 : b = 2 ^ Nat.twoTower (2 * K + 5) := by
      rw [hb_eq, show 2 * K + 6 = (2 * K + 5) + 1 by omega, Nat.twoTower_succ]
    rw [h2]
    exact Nat.pow_le_pow_right (by omega) h1
  let r := K * (Nat.logStar b + 4)
  have h2r_lt_b : 2 * r + 2 < b := by
    have hpoly : ∀ k : ℕ, 2 * (k * (2 * k + 10)) + 2 < 2 ^ (2 * k + 6) := by
      intro k
      induction k with
      | zero => norm_num
      | succ k ih =>
        have hpow : 2 ^ (2 * (k + 1) + 6) = 4 * 2 ^ (2 * k + 6) := by
          rw [show 2 * (k + 1) + 6 = (2 * k + 6) + 2 by omega, pow_add]; ring
        have hge64 : 64 ≤ 2 ^ (2 * k + 6) :=
          (by norm_num : 64 = 2 ^ 6) ▸ Nat.pow_le_pow_right (by omega) (by omega)
        nlinarith
    have hr_eq : r = K * (2 * K + 10) := by dsimp only [r]; rw [hb_ls]
    rw [hr_eq]
    exact lt_of_lt_of_le (hpoly K) hb_ge
  have hb3 : 3 ≤ b := by omega
  obtain ⟨N, hN_eq⟩ : ∃ N, N = Nat.twoTower (2 * r + Nat.logStar q + 10) := ⟨_, rfl⟩
  have hbN : b ≤ N := by
    rw [hb_eq, hN_eq]
    refine Nat.twoTower_monotone ?_
    have : 2 * K + 6 ≤ 2 * r + 10 := by
      have hr_eq : r = K * (2 * K + 10) := by dsimp only [r]; rw [hb_ls]
      rw [hr_eq]
      nlinarith
    omega
  have hN_lb : 2 * r + Nat.logStar q + 3 < Nat.logStar N := by
    have hls : Nat.logStar N = 2 * r + Nat.logStar q + 10 :=
      hN_eq ▸ Nat.logStar_twoTower (2 * r + Nat.logStar q + 10)
    omega
  refine ⟨N, b, hb3, hbN, fun P ↦ ?_⟩
  classical
  by_contra hAll
  push Not at hAll
  have hcycle_ok : ∀ (a : ZMod b → Fin N) (ha : Function.Injective a),
      let G := cycleEmbeddingGraph hb3 a ha
      let _ : DecidableRel G.Adj := Classical.decRel _
      (∀ u v, G.Adj u v → P.run G (fun w ↦ w.val) r u ≠ P.run G (fun w ↦ w.val) r v) ∧
      (∀ u, P.run G (fun w ↦ w.val) r u < q) := fun a ha ↦ by
    let G := cycleEmbeddingGraph hb3 a ha
    let _ : DecidableRel G.Adj := Classical.decRel _
    exact hAll G (Classical.decRel _) a ha (cycleEmbeddingGraph_adj_iff_exists hb3 a ha)
  let χ : (Fin (2 * r + 1) → ℕ) → Fin q := fun w ↦
    if h : StrictMono w ∧ ∀ i, w i < N then
      let hex := exists_cycle_extension (N := N) (t := b) (m := 2 * r + 1)
        (by omega) hbN (by omega) w h.1 h.2
      let a := Classical.choose hex
      let ha := (Classical.choose_spec hex).1
      let G := cycleEmbeddingGraph hb3 a ha
      let _ : DecidableRel G.Adj := Classical.decRel _
      ⟨P.run G (fun w ↦ w.val) r (a (r : ZMod b)), (hcycle_ok a ha).2 _⟩
    else ⟨0, hq⟩
  have hshift : Cslib.IsShiftColoring N (2 * r) χ := by
    intro w hw_mono hw_lt
    have hinit_m : StrictMono (Fin.init w) ∧ ∀ i, Fin.init w i < N :=
      ⟨fun i j hij ↦ hw_mono (Fin.castSucc_lt_castSucc_iff.2 hij), fun i ↦ hw_lt i.castSucc⟩
    have htail_m : StrictMono (Fin.tail w) ∧ ∀ i, Fin.tail w i < N :=
      ⟨fun i j hij ↦ hw_mono (Fin.succ_lt_succ_iff.2 hij), fun i ↦ hw_lt i.succ⟩
    obtain ⟨c, hc_inj, hc_agree⟩ := exists_cycle_extension (N := N) (t := b) (m := 2 * r + 2)
      (by omega) hbN (by omega) w hw_mono hw_lt
    let Gc := cycleEmbeddingGraph hb3 c hc_inj
    let _ : DecidableRel Gc.Adj := Classical.decRel _
    have hχ_init : (χ (Fin.init w)).val = P.run Gc (fun w ↦ w.val) r (c (r : ZMod b)) := by
      dsimp only [χ]
      split_ifs
      let hex := exists_cycle_extension (N := N) (t := b) (m := 2 * r + 1)
        (by omega) hbN (by omega) (Fin.init w) hinit_m.1 hinit_m.2
      let a := Classical.choose hex
      let ha := (Classical.choose_spec hex).1
      have ha_eq := (Classical.choose_spec hex).2
      have hagree : ∀ j : Fin (2 * r + 1), a (j.val : ZMod b) = c (j.val : ZMod b) := fun j ↦ by
        dsimp only [a]
        rw [ha_eq j]
        have := hc_agree j.castSucc
        simpa [Fin.init] using this.symm
      exact cycleEmbeddingGraph_path_locality P (fun w ↦ w.val) hb3 a c ha hc_inj hagree
    have hχ_tail : (χ (Fin.tail w)).val = P.run Gc (fun w ↦ w.val) r (c ((r : ZMod b) + 1)) := by
      dsimp only [χ]
      split_ifs
      let hex := exists_cycle_extension (N := N) (t := b) (m := 2 * r + 1)
        (by omega) hbN (by omega) (Fin.tail w) htail_m.1 htail_m.2
      let a := Classical.choose hex
      let ha := (Classical.choose_spec hex).1
      have ha_eq := (Classical.choose_spec hex).2
      let c' : ZMod b → Fin N := fun i ↦ c (i + 1)
      have hc'_inj : Function.Injective c' := hc_inj.comp fun _ _ h ↦ by linear_combination h
      have hagree : ∀ j : Fin (2 * r + 1), a (j.val : ZMod b) = c' (j.val : ZMod b) := fun j ↦ by
        dsimp only [a]
        rw [ha_eq j]
        have := hc_agree j.succ
        simpa [c', Fin.tail, Nat.cast_add, Nat.cast_one] using this.symm
      have hloc := cycleEmbeddingGraph_path_locality P (fun w ↦ w.val) hb3 a c' ha hc'_inj hagree
      have hGeq : cycleEmbeddingGraph hb3 c' hc'_inj = Gc :=
        cycleEmbeddingGraph_shift hb3 c hc_inj
      have hrun_eq : ∀ (G₁ G₂ : SimpleGraph (Fin N)) (hG : G₁ = G₂)
          [inst₁ : G₁.LocallyFinite] [inst₂ : G₂.LocallyFinite] (u : Fin N),
          P.run G₁ (fun w ↦ w.val) r u = P.run G₂ (fun w ↦ w.val) r u := by
        rintro G₁ _ rfl inst₁ inst₂ u
        have : inst₁ = inst₂ := Subsingleton.elim _ _
        subst this; rfl
      exact hloc.trans (hrun_eq _ _ hGeq _)
    intro heq
    have hval_eq : (χ (Fin.init w)).val = (χ (Fin.tail w)).val := congrArg Fin.val heq
    rw [hχ_init, hχ_tail] at hval_eq
    have hadj : Gc.Adj (c (r : ZMod b)) (c ((r : ZMod b) + 1)) :=
      (cycleEmbeddingGraph_adj_iff hb3 c hc_inj (r : ZMod b) _).2 (Or.inr rfl)
    exact (hcycle_ok c hc_inj).1 _ _ hadj hval_eq
  have hlb := hshift.logStar_le
  rw [Fintype.card_fin] at hlb
  omega

end Papers.arxiv_2112_05344
