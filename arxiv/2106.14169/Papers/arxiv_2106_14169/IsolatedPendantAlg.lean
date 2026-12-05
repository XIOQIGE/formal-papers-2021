module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fredrik Manne, Geevarghese Philip, Saket
   Saurabh, Prafullkumar Tale, "$\alpha$-approximate Reductions: a Novel Source of Heuristics
   for Better Approximation Algorithms", arXiv:2106.14169, https://arxiv.org/abs/2106.14169.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.WordRAM.ListOutput
public import Papers.arxiv_2106_14169.WordRAMGraph
import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.Notation
import CslibFrontier.Computability.WordRAM.SymbolicExec
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call

/-!
# Linear-Time Word-RAM Algorithm for Isolated and Pendant Reduction Rules (Lemma 3.3)

This module formalizes **Lemma 3.3 (`lemma:rr-time`, `main.tex:766-769`)** of Manne, Philip,
Saurabh, and Tale (`arXiv:2106.14169`): there exists an algorithm taking a blue-red graph
`G(V_b, V_r)` as input, running in `O(n + m)` time on the standard Word-RAM (`≤ 50 * (n + m + 1)`
instructions), and exhaustively applying Reduction Rules 3.1 (`rr:isolated`) and 3.2
(`rr:pendant`).

## Algorithm and amortized `O(n + m)` analysis

Since neither `rr:isolated` nor `rr:pendant` deletes vertices or edges from `G`, degrees never
change. After copying the initial blue-vertex flags:
1. A linear pass (`isolatedPassCode`) applies `rr:isolated` once: every blue vertex of degree `0`
   is moved to red and added to the lifted set.
2. A second pass (`pendantPassCode`) scans vertices `v = 0, …, n - 1`: whenever `v` is currently
   blue and has degree `1`, it reads the unique neighbor `u = adj[v][0]`, adds `u` to the lifted
   set, and marks `u` and every `w ∈ N(u)` red.

Because marking all of `N[u]` red turns every neighbor of `u` (including every other pendant
neighbor of `u`) red permanently, each vertex `u` has its adjacency list scanned **at most once**.
Hence the total inner-loop work across all iterations is bounded by `∑_u deg(u) = 2m`, yielding
total Word-RAM time `≤ 50 * (n + m + 1)`.

## Main definitions

* `Papers.arxiv_2106_14169.PendantState`, `Papers.arxiv_2106_14169.pendantRun`,
  `Papers.arxiv_2106_14169.isolatedPendantFinal`,
  `Papers.arxiv_2106_14169.isolatedPendantWords`: pure specification and output word list.
* `Papers.arxiv_2106_14169.isolatedPendantCode`,
  `Papers.arxiv_2106_14169.isolatedPendantProgram`: concrete 16-register `.standard` Word-RAM
  program implementing Reduction Rules 3.1 and 3.2 exhaustively.

## Main results

* `Papers.arxiv_2106_14169.isolatedPendantFinal_exhaustive`: no isolated or pendant vertex
  remains blue after `isolatedPendantFinal G`.
* `Papers.arxiv_2106_14169.isolatedPendantFinal_chain`: `isolatedPendantFinal G` is reached by
  applying `rr:isolated` once followed by a valid `IsPendantChain` of `rr:pendant` steps.
* `Papers.arxiv_2106_14169.computesListInTime_isolatedPendantProgram`: Word-RAM `O(n + m)` time
  certificate (`50 * (G.n + G.m + 1)` instructions).
* `Papers.arxiv_2106_14169.lemma_isolated_pendant_time`: complete Lemma 3.3 combining Word-RAM
  `O(n + m)` execution, rule-chain faithfulness, exhaustiveness, and strict `1`-approximation.
-/

public section

namespace Papers.arxiv_2106_14169

open Cslib.WordRAM
open Cslib.Algorithms.WordRAM.DFS

/-! ### Pure Functional Specification and Combinatorial Invariants -/

section Spec

/-- Auxiliary `IsPendantChain` right-extension lemma. -/
theorem IsPendantChain.snoc {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {B B₁ B₂ : BlueRedGraph V} {U : Finset V} {v u : V}
    (h : IsPendantChain G B B₁ U)
    (hv : v ∈ B₁.blue) (hp : IsPendant G v) (hvu : G.Adj v u)
    (hB₂ : B₂ = B₁.moveToRed (closedNeighborFinset G u)) :
    IsPendantChain G B B₂ (insert u U) := by
  induction h with
  | refl B hG =>
    exact IsPendantChain.step hG hv hp hvu hB₂
      (IsPendantChain.refl B₂ (by rw [hB₂, BlueRedGraph.moveToRed_graph, hG]))
  | @step B₀ B₁' B₂' v' u' U' hG hv' hp' hvu' hstep _ ih =>
    have h1 := ih hv hB₂
    have hstep' := IsPendantChain.step hG hv' hp' hvu' hstep h1
    simpa [Finset.insert_comm] using hstep'

/-- Abstract state of the linear-time isolated + pendant reduction pass. -/
structure PendantState (n : ℕ) where
  /-- Current blue-vertex indicator (`true` iff vertex is still in `V_b`). -/
  blue : Fin n → Bool
  /-- Accumulated lifting-set indicator (`true` iff vertex is in `X ∪ U`). -/
  lifted : Fin n → Bool
  /-- Ghost indicator recording which vertices `u` have had `N[u]` scanned and marked red. -/
  processed : Fin n → Bool

/-- State immediately after applying Reduction Rule 3.1 (`rr:isolated`) once. -/
@[expose] def isolatedInitState (G : CSRBlueRedGraph) : PendantState G.n where
  blue v := G.blue v && !(G.adj v).isEmpty
  lifted v := G.blue v && (G.adj v).isEmpty
  processed _ := false

/-- One step of the pendant pass at vertex `v`. -/
@[expose] def pendantStep (G : CSRBlueRedGraph) (st : PendantState G.n) (v : Fin G.n) :
    PendantState G.n :=
  if h : st.blue v = true ∧ (G.adj v).length = 1 then
    let u := (G.adj v)[0]'(by omega)
    { blue := fun w => if w = u ∨ w ∈ G.adj u then false else st.blue w
      lifted := fun w => if w = u then true else st.lifted w
      processed := fun w => if w = u then true else st.processed w }
  else
    st

/-- State after processing vertices `0, …, k - 1` of the pendant pass. -/
@[expose] def pendantRun (G : CSRBlueRedGraph) : ℕ → PendantState G.n
  | 0 => isolatedInitState G
  | k + 1 =>
      if hk : k < G.n then
        pendantStep G (pendantRun G k) ⟨k, hk⟩
      else
        pendantRun G k

/-- Final state after applying Reduction Rule 3.1 once and Reduction Rule 3.2 exhaustively. -/
@[expose] def isolatedPendantFinal (G : CSRBlueRedGraph) : PendantState G.n :=
  pendantRun G G.n

/-- Reduced `BlueRedGraph` produced by `isolatedPendantFinal G`. -/
@[expose] def isolatedPendantGraph (G : CSRBlueRedGraph) : BlueRedGraph (Fin G.n) :=
  BlueRedGraph.ofBlue G.toSimpleGraph
    (Finset.univ.filter fun v => (isolatedPendantFinal G).blue v = true)

/-- Lifting set `X ∪ U` produced by `isolatedPendantFinal G`. -/
@[expose] def isolatedPendantLifted (G : CSRBlueRedGraph) : Finset (Fin G.n) :=
  Finset.univ.filter fun v => (isolatedPendantFinal G).lifted v = true

/-- Output word list `[blue'[0..n-1], lifted[0..n-1]]` of length `2 * G.n`. -/
@[expose] def isolatedPendantWords (G : CSRBlueRedGraph) : List ℕ :=
  (List.finRange G.n).map (fun v => ((isolatedPendantFinal G).blue v).toNat) ++
    (List.finRange G.n).map (fun v => ((isolatedPendantFinal G).lifted v).toNat)

theorem length_isolatedPendantWords (G : CSRBlueRedGraph) :
    (isolatedPendantWords G).length = 2 * G.n := by
  simp [isolatedPendantWords]; omega

theorem mem_isolatedPendantLifted (G : CSRBlueRedGraph) (v : Fin G.n) :
    v ∈ isolatedPendantLifted G ↔ (isolatedPendantFinal G).lifted v = true := by
  simp [isolatedPendantLifted]

theorem isolatedPendantWords_take (G : CSRBlueRedGraph) :
    (isolatedPendantWords G).take G.n =
      (List.finRange G.n).map (fun v => ((isolatedPendantFinal G).blue v).toNat) := by
  simp only [isolatedPendantWords]
  rw [List.take_left' (by simp)]

theorem getElem_isolatedPendantWords_lifted (G : CSRBlueRedGraph) (v : Fin G.n) :
    (isolatedPendantWords G)[G.n + v.val]'(by rw [length_isolatedPendantWords]; omega) =
      ((isolatedPendantFinal G).lifted v).toNat := by
  simp only [isolatedPendantWords]
  rw [List.getElem_append_right (by simp)]
  simp

theorem isolatedInitState_blue_eq (G : CSRBlueRedGraph) :
    BlueRedGraph.ofBlue G.toSimpleGraph
        (Finset.univ.filter fun v => (isolatedInitState G).blue v = true) =
      reduceIsolated G.toBlueRedGraph := by
  have hiso : ∀ v : Fin G.n, G.toSimpleGraph.IsIsolated v ↔ (G.adj v).isEmpty = true := fun v => by
    rw [G.isIsolated_iff, List.isEmpty_iff_length_eq_zero]
  ext v
  · rfl
  · simp only [BlueRedGraph.ofBlue_blue, reduceIsolated_blue, Finset.mem_sdiff,
      mem_isolatedBlue_iff, CSRBlueRedGraph.toBlueRedGraph_graph,
      CSRBlueRedGraph.toBlueRedGraph_blue, Finset.mem_filter,
      Finset.mem_univ, true_and, hiso, isolatedInitState]
    cases hb : G.blue v <;> cases ha : G.adj v <;> simp [hb, ha]
  · simp only [BlueRedGraph.ofBlue_red, reduceIsolated_red, Finset.mem_sdiff, Finset.mem_union,
      mem_isolatedBlue_iff, CSRBlueRedGraph.toBlueRedGraph_graph,
      CSRBlueRedGraph.toBlueRedGraph_red, CSRBlueRedGraph.toBlueRedGraph_blue,
      Finset.mem_filter, Finset.mem_univ, true_and, hiso, isolatedInitState]
    cases hb : G.blue v <;> cases ha : G.adj v <;> simp [hb, ha]

theorem isolatedInitState_lifted_eq (G : CSRBlueRedGraph) :
    (Finset.univ.filter fun v => (isolatedInitState G).lifted v = true) =
      isolatedBlue G.toBlueRedGraph := by
  have hiso : ∀ v : Fin G.n, G.toSimpleGraph.IsIsolated v ↔ (G.adj v).isEmpty = true := fun v => by
    rw [G.isIsolated_iff, List.isEmpty_iff_length_eq_zero]
  ext v
  simp only [mem_isolatedBlue_iff, CSRBlueRedGraph.toBlueRedGraph_graph,
    CSRBlueRedGraph.toBlueRedGraph_blue, Finset.mem_filter, Finset.mem_univ, true_and, hiso,
    isolatedInitState]
  cases hb : G.blue v <;> cases ha : G.adj v <;> simp [hb, ha]

private theorem pendantStep_blue_le (G : CSRBlueRedGraph) (st : PendantState G.n) (v w : Fin G.n)
    (hw : (pendantStep G st v).blue w = true) : st.blue w = true := by
  unfold pendantStep at hw
  split_ifs at hw with hcond
  · dsimp only at hw
    split_ifs at hw
    exact hw
  · exact hw

/-- Key monotonicity: once a vertex `u` is marked `processed`, every `w ∈ G.adj u` is permanently
red (`blue w = false`). -/
theorem pendantRun_blue_false_of_processed (G : CSRBlueRedGraph) (k : ℕ) (u w : Fin G.n)
    (hproc : (pendantRun G k).processed u = true) (hw : w ∈ G.adj u) :
    (pendantRun G k).blue w = false := by
  induction k with
  | zero => simp [pendantRun, isolatedInitState] at hproc
  | succ k ih =>
    simp only [pendantRun] at hproc ⊢
    split_ifs at hproc ⊢ with hk
    · unfold pendantStep at hproc ⊢
      split_ifs at hproc ⊢ with hcond
      · by_cases hu : u = (G.adj ⟨k, hk⟩)[0]'(by omega)
        · subst hu
          simp [hw]
        · simp only [hu, ↓reduceIte] at hproc
          have hprev := ih hproc
          by_cases hwu : w = (G.adj ⟨k, hk⟩)[0]'(by omega) ∨
              w ∈ G.adj ((G.adj ⟨k, hk⟩)[0]'(by omega))
          · simp [hwu]
          · simp [hwu, hprev]
      · exact ih hproc
    · exact ih hproc

private theorem pendantRun_blue_le_init (G : CSRBlueRedGraph) (k : ℕ) (v : Fin G.n)
    (hv : (pendantRun G k).blue v = true) : (isolatedInitState G).blue v = true := by
  induction k with
  | zero => exact hv
  | succ k ih =>
    simp only [pendantRun] at hv
    split_ifs at hv with hk
    · exact ih (pendantStep_blue_le G _ _ _ hv)
    · exact ih hv

/-- After step `k`, no vertex `< k` that remains blue is isolated or pendant. -/
theorem pendantRun_no_isolated_or_pendant (G : CSRBlueRedGraph) (k : ℕ) (v : Fin G.n)
    (hvk : v.val < k) (hblue : (pendantRun G k).blue v = true) :
    ¬ G.toSimpleGraph.IsIsolated v ∧ ¬ IsPendant G.toSimpleGraph v := by
  induction k with
  | zero => omega
  | succ k ih =>
    have hinit := pendantRun_blue_le_init G (k + 1) v hblue
    simp only [isolatedInitState, Bool.and_eq_true, Bool.not_eq_true',
      List.isEmpty_eq_false_iff_exists_mem] at hinit
    have hnotIso : ¬ G.toSimpleGraph.IsIsolated v := by
      rw [G.isIsolated_iff]
      obtain ⟨w, hw⟩ := hinit.2
      exact List.ne_nil_iff_length_pos.mp (List.ne_nil_of_mem hw) |>.ne'
    refine ⟨hnotIso, ?_⟩
    by_cases hlt : v.val < k
    · simp only [pendantRun] at hblue
      split_ifs at hblue with hk
      · exact (ih hlt (pendantStep_blue_le G _ _ _ hblue)).2
      · exact (ih hlt hblue).2
    · have hveq : v.val = k := by omega
      have hk : k < G.n := by omega
      have hv_eq : v = ⟨k, hk⟩ := Fin.ext hveq
      subst hv_eq
      intro hp
      rw [G.isPendant_iff] at hp
      simp only [pendantRun, hk, ↓reduceDIte] at hblue
      have hprev : (pendantRun G k).blue ⟨k, hk⟩ = true := pendantStep_blue_le G _ _ _ hblue
      have hcond : (pendantRun G k).blue ⟨k, hk⟩ = true ∧ (G.adj ⟨k, hk⟩).length = 1 :=
        ⟨hprev, hp⟩
      unfold pendantStep at hblue
      simp only [hcond] at hblue
      have hu_mem : (G.adj ⟨k, hk⟩)[0]'(by omega) ∈ G.adj ⟨k, hk⟩ := List.getElem_mem _
      have hv_mem : ⟨k, hk⟩ ∈ G.adj ((G.adj ⟨k, hk⟩)[0]'(by omega)) := (G.symm _ _).mp hu_mem
      simp [hv_mem] at hblue

/-- **Exhaustiveness**: after `isolatedPendantFinal G`, no blue vertex is isolated or pendant. -/
theorem isolatedPendantFinal_exhaustive (G : CSRBlueRedGraph) (v : Fin G.n)
    (hv : v ∈ (isolatedPendantGraph G).blue) :
    ¬ G.toSimpleGraph.IsIsolated v ∧ ¬ IsPendant G.toSimpleGraph v := by
  simp only [isolatedPendantGraph, BlueRedGraph.ofBlue_blue, Finset.mem_filter, Finset.mem_univ,
    true_and] at hv
  exact pendantRun_no_isolated_or_pendant G G.n v v.isLt hv

/-- **Chain faithfulness**: every step of `pendantRun G` extends an `IsPendantChain` starting from
`reduceIsolated G.toBlueRedGraph`, and tracks the exact lifted set `isolatedBlue ∪ U`. -/
theorem pendantRun_chain (G : CSRBlueRedGraph) (k : ℕ) :
    ∃ U : Finset (Fin G.n),
      IsPendantChain G.toSimpleGraph (reduceIsolated G.toBlueRedGraph)
        (BlueRedGraph.ofBlue G.toSimpleGraph
          (Finset.univ.filter fun v => (pendantRun G k).blue v = true)) U ∧
      isolatedBlue G.toBlueRedGraph ∪ U =
        Finset.univ.filter fun v => (pendantRun G k).lifted v = true := by
  induction k with
  | zero =>
    refine ⟨∅, ?_, ?_⟩
    · rw [pendantRun, isolatedInitState_blue_eq]
      exact IsPendantChain.refl _ rfl
    · rw [Finset.union_empty, pendantRun, isolatedInitState_lifted_eq]
  | succ k ih =>
    obtain ⟨U, hchain, hlift⟩ := ih
    simp only [pendantRun]
    split_ifs with hk
    · unfold pendantStep
      split_ifs with hcond
      · set u : Fin G.n := (G.adj ⟨k, hk⟩)[0]'(by omega)
        have hv_mem : (⟨k, hk⟩ : Fin G.n) ∈
            (BlueRedGraph.ofBlue G.toSimpleGraph
              (Finset.univ.filter fun v => (pendantRun G k).blue v = true)).blue := by
          simp [BlueRedGraph.ofBlue_blue, hcond.1]
        have hp : IsPendant G.toSimpleGraph ⟨k, hk⟩ := (G.isPendant_iff ⟨k, hk⟩).mpr hcond.2
        have hvu : G.toSimpleGraph.Adj ⟨k, hk⟩ u := List.getElem_mem _
        refine ⟨insert u U, ?_, ?_⟩
        · refine hchain.snoc hv_mem hp hvu ?_
          ext w
          · rfl
          · simp only [BlueRedGraph.ofBlue_blue, BlueRedGraph.moveToRed_blue, Finset.mem_filter,
              Finset.mem_univ, true_and, Finset.mem_sdiff, mem_closedNeighborFinset]
            have hadj_iff : G.toSimpleGraph.Adj u w ↔ w ∈ G.adj u := Iff.rfl
            rw [hadj_iff]
            by_cases hwu : w = u ∨ w ∈ G.adj u <;> simp [hwu]
          · simp only [BlueRedGraph.ofBlue_red, BlueRedGraph.moveToRed_red, Finset.mem_sdiff,
              Finset.mem_univ, true_and, Finset.mem_filter, Finset.mem_union,
              mem_closedNeighborFinset]
            have hadj_iff : G.toSimpleGraph.Adj u w ↔ w ∈ G.adj u := Iff.rfl
            rw [hadj_iff]
            by_cases hwu : w = u ∨ w ∈ G.adj u <;> simp [hwu]
        · rw [Finset.union_insert, hlift]
          ext w
          simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases hwu : w = u
          · subst hwu; simp
          · simp [hwu]
      · exact ⟨U, hchain, hlift⟩
    · exact ⟨U, hchain, hlift⟩

/-- `isolatedPendantFinal G` is obtained by applying `rr:isolated` once and `rr:pendant`
exhaustively, with lifted set `isolatedPendantLifted G`. -/
theorem isolatedPendantFinal_chain (G : CSRBlueRedGraph) :
    ∃ U : Finset (Fin G.n),
      IsPendantChain G.toSimpleGraph (reduceIsolated G.toBlueRedGraph)
        (isolatedPendantGraph G) U ∧
      isolatedBlue G.toBlueRedGraph ∪ U = isolatedPendantLifted G :=
  pendantRun_chain G G.n

/-- Strict `1`-approximation safety of `isolatedPendantFinal G` + `isolatedPendantLifted G`. -/
theorem isolatedPendantFinal_strict_one_approx (G : CSRBlueRedGraph) (S' : Finset (Fin G.n)) :
    approxRatio (dsValue G.toBlueRedGraph (S' ∪ isolatedPendantLifted G))
        (dsOpt G.toBlueRedGraph : ENNReal) ≤
      max (approxRatio (dsValue (isolatedPendantGraph G) S')
        (dsOpt (isolatedPendantGraph G) : ENNReal)) 1 := by
  obtain ⟨U, hchain, hlift⟩ := isolatedPendantFinal_chain G
  rw [← hlift]
  exact isolated_then_pendant_strict_one_approx hchain S'

end Spec

/-! ### 16-Register Standard Word-RAM Program (`O(n + m)` Instructions) -/

section WordRAMProgram

namespace IPReg

/-- Constant `0`. -/
abbrev rZero : Fin 16 := 0
/-- Constant `1`. -/
abbrev rOne : Fin 16 := 1
/-- Vertex count `n`. -/
abbrev rN : Fin 16 := 2
/-- Arc count `2m`. -/
abbrev rTwoM : Fin 16 := 3
/-- Offset array base `3`. -/
abbrev rOffB : Fin 16 := 4
/-- Edge array base `4 + n`. -/
abbrev rEdgeB : Fin 16 := 5
/-- Input blue-flag array base `4 + n + 2m`. -/
abbrev rBlueInB : Fin 16 := 6
/-- Output list header pointer `4 + 2n + 2m`. -/
abbrev rOutPtr : Fin 16 := 7
/-- Output blue-flag array base `outPtr + 1`. -/
abbrev rBlueOutB : Fin 16 := 8
/-- Output lifted-set array base `outPtr + 1 + n`. -/
abbrev rLiftOutB : Fin 16 := 9
/-- Outer loop vertex index `v`. -/
abbrev rV : Fin 16 := 10
/-- Unique neighbor `u` of pendant vertex `v`. -/
abbrev rU : Fin 16 := 11
/-- Inner edge cursor `j`. -/
abbrev rJ : Fin 16 := 12
/-- Inner edge end `off[u + 1]` / `off[v + 1]`. -/
abbrev rJEnd : Fin 16 := 13
/-- Memory address temporary. -/
abbrev rAddr : Fin 16 := 14
/-- Value temporary. -/
abbrev rTmp : Fin 16 := 15

end IPReg

open IPReg

/-- Phase 0: read `n` and `2m`, set up base address registers, and write output length `2n`. -/
def ipSetupCode : Code .standard 16 := ram[
  rZero ← #0;
  rOne ← #1;
  rN ← *rOne;
  rAddr ← #2;
  rTwoM ← *rAddr;
  rOffB ← #3;
  rAddr ← #4;
  rEdgeB ← rAddr + rN;
  rBlueInB ← rEdgeB + rTwoM;
  rOutPtr ← rBlueInB + rN;
  rBlueOutB ← rOutPtr + rOne;
  rLiftOutB ← rBlueOutB + rN;
  rTmp ← rN + rN;
  *rOutPtr ← rTmp ]

/-- Phase 1: copy the `n` initial blue flags from `rBlueInB` to `rBlueOutB`. -/
def ipCopyBlueCode : Code .standard 16 := ram[
  rV ← #0;
  while rV < rN do [
    rAddr ← rBlueInB + rV;
    rTmp ← *rAddr;
    rAddr ← rBlueOutB + rV;
    *rAddr ← rTmp;
    rV ← rV + rOne ] ]

/-- One vertex step of Reduction Rule 3.1 (`rr:isolated`). -/
def ipIsolatedBody : Code .standard 16 := ram[
  rAddr ← rBlueOutB + rV;
  rTmp ← *rAddr;
  if rTmp = rOne then [
    rAddr ← rOffB + rV;
    rJ ← *rAddr;
    rAddr ← rAddr + rOne;
    rJEnd ← *rAddr;
    if rJ = rJEnd then [
      rAddr ← rBlueOutB + rV;
      *rAddr ← rZero;
      rAddr ← rLiftOutB + rV;
      *rAddr ← rOne ]
    else [ rTmp ← rTmp ] ]
  else [ rTmp ← rTmp ];
  rV ← rV + rOne ]

/-- Phase 2: apply Reduction Rule 3.1 once across all vertices `0, …, n - 1`. -/
def ipIsolatedPassCode : Code .standard 16 := ram[
  rV ← #0;
  while rV < rN do [ ⟪ipIsolatedBody⟫ ] ]

/-- Inner-loop header of Reduction Rule 3.2: load `off[u]` and `off[u + 1]`. -/
def ipMarkAdjRedInit : Code .standard 16 := ram[
  rAddr ← rOffB + rU;
  rJ ← *rAddr;
  rAddr ← rAddr + rOne;
  rJEnd ← *rAddr ]

/-- Inner loop of Reduction Rule 3.2: mark every neighbor `w ∈ adj[u]` red in `rBlueOutB`. -/
def ipMarkAdjRedLoop : Code .standard 16 := ram[
  while rJ < rJEnd do [
    rAddr ← rEdgeB + rJ;
    rTmp ← *rAddr;
    rAddr ← rBlueOutB + rTmp;
    *rAddr ← rZero;
    rJ ← rJ + rOne ] ]

/-- Inner routine of Reduction Rule 3.2: mark all neighbors of `rU` red in `rBlueOutB`. -/
def ipMarkAdjRedCode : Code .standard 16 :=
  ipMarkAdjRedInit.seq ipMarkAdjRedLoop

/-- One vertex step of Reduction Rule 3.2 (`rr:pendant`). -/
def ipPendantBody : Code .standard 16 := ram[
  rAddr ← rBlueOutB + rV;
  rTmp ← *rAddr;
  if rTmp = rOne then [
    rAddr ← rOffB + rV;
    rJ ← *rAddr;
    rAddr ← rAddr + rOne;
    rJEnd ← *rAddr;
    rTmp ← rJ + rOne;
    if rTmp = rJEnd then [
      rAddr ← rEdgeB + rJ;
      rU ← *rAddr;
      rAddr ← rLiftOutB + rU;
      *rAddr ← rOne;
      rAddr ← rBlueOutB + rU;
      *rAddr ← rZero;
      ⟪ipMarkAdjRedCode⟫ ]
    else [ rTmp ← rTmp ] ]
  else [ rTmp ← rTmp ];
  rV ← rV + rOne ]

/-- Phase 3: exhaustively apply Reduction Rule 3.2 across all vertices `0, …, n - 1`. -/
def ipPendantPassCode : Code .standard 16 := ram[
  rV ← #0;
  while rV < rN do [ ⟪ipPendantBody⟫ ] ]

/-- Complete `O(n + m)` structured Word-RAM code for exhaustive Reduction Rules 3.1 and 3.2. -/
def isolatedPendantCode : Code .standard 16 :=
  ipSetupCode.seq (ipCopyBlueCode.seq (ipIsolatedPassCode.seq ipPendantPassCode))

/-- Flat Word-RAM program returning the pointer `rOutPtr` to `isolatedPendantWords G`. -/
def isolatedPendantProgram : Program .standard 16 :=
  isolatedPendantCode.program rOutPtr

theorem not_readsWidth_isolatedPendantProgram : ¬ isolatedPendantProgram.ReadsWidth := by
  unfold isolatedPendantProgram isolatedPendantCode ipSetupCode ipCopyBlueCode
    ipIsolatedPassCode ipIsolatedBody ipPendantPassCode ipPendantBody
    ipMarkAdjRedCode ipMarkAdjRedInit ipMarkAdjRedLoop
  decide +kernel

theorem isRandFree_isolatedPendantProgram : isolatedPendantProgram.IsRandFree := by
  unfold isolatedPendantProgram isolatedPendantCode ipSetupCode ipCopyBlueCode
    ipIsolatedPassCode ipIsolatedBody ipPendantPassCode ipPendantBody
    ipMarkAdjRedCode ipMarkAdjRedInit ipMarkAdjRedLoop
  decide +kernel

/-- Fixed base-register invariant holding after Phase 0 through Phase 3. -/
private structure IPRegs (G : CSRBlueRedGraph) (x : Data 16) : Prop where
  hZero : x.regs rZero = 0
  hOne : x.regs rOne = 1
  hN : x.regs rN = G.n
  hTwoM : x.regs rTwoM = G.twoM
  hOffB : x.regs rOffB = 3
  hEdgeB : x.regs rEdgeB = 4 + G.n
  hBlueInB : x.regs rBlueInB = 4 + G.n + G.twoM
  hOutPtr : x.regs rOutPtr = 4 + G.n + G.twoM + G.n
  hBlueOutB : x.regs rBlueOutB = 4 + G.n + G.twoM + G.n + 1
  hLiftOutB : x.regs rLiftOutB = 4 + G.n + G.twoM + G.n + 1 + G.n

private theorem IPRegs.of_set {G : CSRBlueRedGraph} {x : Data 16} (h : IPRegs G x) {r : Fin 16}
    (hr : r ≠ rZero ∧ r ≠ rOne ∧ r ≠ rN ∧ r ≠ rTwoM ∧ r ≠ rOffB ∧ r ≠ rEdgeB ∧
      r ≠ rBlueInB ∧ r ≠ rOutPtr ∧ r ≠ rBlueOutB ∧ r ≠ rLiftOutB) (v : ℕ) :
    IPRegs G (x.set r v) :=
  ⟨by wram_simp [hr.1, h.hZero], by wram_simp [hr.2.1, h.hOne], by wram_simp [hr.2.2.1, h.hN],
   by wram_simp [hr.2.2.2.1, h.hTwoM], by wram_simp [hr.2.2.2.2.1, h.hOffB],
   by wram_simp [hr.2.2.2.2.2.1, h.hEdgeB], by wram_simp [hr.2.2.2.2.2.2.1, h.hBlueInB],
   by wram_simp [hr.2.2.2.2.2.2.2.1, h.hOutPtr], by wram_simp [hr.2.2.2.2.2.2.2.2.1, h.hBlueOutB],
   by wram_simp [hr.2.2.2.2.2.2.2.2.2, h.hLiftOutB]⟩

private theorem ipSetupCode_spec (G : CSRBlueRedGraph) {w : ℕ}
    (hfit : Fits w (8 * (G.n + G.m + 2))) :
    ∃ y, ExecWithin w ipSetupCode (Data.init G.encodeCSR) y 14 ∧
      IPRegs G y ∧
      y.mem (4 + G.n + G.twoM + G.n) = 2 * G.n ∧
      (∀ a, a ≠ 4 + G.n + G.twoM + G.n →
        y.mem a = (Data.init G.encodeCSR : Data 16).mem a) := by
  have h2m : G.twoM = 2 * G.m := G.twoM_eq_two_mul_m
  apply WP.exists_execWithin
  unfold ipSetupCode
  have hn := G.init_n (r := 16)
  have hm := G.init_twoM (r := 16)
  wram_exec [hn, hm]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · wram_simp
  · wram_simp
  · wram_simp
  · wram_simp
  · wram_simp
  · wram_simp
  · wram_simp
  · wram_simp
  · wram_simp
  · wram_simp
  · wram_simp [Data.write_mem]
    rw [Function.update_self]; omega
  · intro a ha
    wram_simp [Data.write_mem] at ha ⊢
    rw [Function.update_of_ne ha]

private theorem ipCopyBlueCode_spec (G : CSRBlueRedGraph) {w : ℕ}
    (hfit : Fits w (8 * (G.n + G.m + 2))) {x : Data 16}
    (hregs : IPRegs G x)
    (hblue : ∀ u : Fin G.n, x.mem (4 + G.n + G.twoM + u.val) = (G.blue u).toNat) :
    ∃ y, ExecWithin w ipCopyBlueCode x y (7 * G.n + 3) ∧
      IPRegs G y ∧
      (∀ u : Fin G.n, y.mem (4 + G.n + G.twoM + G.n + 1 + u.val) = (G.blue u).toNat) ∧
      (∀ a, ¬ (4 + G.n + G.twoM + G.n + 1 ≤ a ∧
          a < 4 + G.n + G.twoM + G.n + 1 + G.n) → y.mem a = x.mem a) := by
  have h2m : G.twoM = 2 * G.m := G.twoM_eq_two_mul_m
  let B := 4 + G.n + G.twoM + G.n + 1
  let P (k : ℕ) (y : Data 16) : Prop :=
    IPRegs G y ∧
    (∀ i (_ : i < k) (hiN : i < G.n), y.mem (B + i) = (G.blue ⟨i, hiN⟩).toNat) ∧
    (∀ a, ¬ (B ≤ a ∧ a < B + k) → y.mem a = x.mem a)
  have hbody (y : Data 16) (hy : P (y.regs rV) y) (hlt : y.regs rV < G.n) :
      ∃ z, ExecWithin w (ram[ rAddr ← rBlueInB + rV; rTmp ← *rAddr;
          rAddr ← rBlueOutB + rV; *rAddr ← rTmp; rV ← rV + rOne ]) y z 5 ∧
        P (y.regs rV + 1) z ∧ z.regs rV = y.regs rV + 1 := by
    obtain ⟨hry, hpre, hfr⟩ := hy
    have hmem_in : y.mem (4 + G.n + G.twoM + y.regs rV) =
        (G.blue ⟨y.regs rV, hlt⟩).toNat := by
      rw [hfr _ (by dsimp [B]; omega)]
      exact hblue ⟨y.regs rV, hlt⟩
    apply WP.exists_execWithin
    wram_exec [hry.hBlueInB, hry.hBlueOutB, hry.hOne, hmem_in]
    refine ⟨⟨⟨by wram_simp [hry.hZero], by wram_simp [hry.hOne], by wram_simp [hry.hN],
      by wram_simp [hry.hTwoM], by wram_simp [hry.hOffB], by wram_simp [hry.hEdgeB],
      by wram_simp [hry.hBlueInB], by wram_simp [hry.hOutPtr], by wram_simp [hry.hBlueOutB],
      by wram_simp [hry.hLiftOutB]⟩, ?_, ?_⟩, by wram_simp⟩
    · intro i hi hiN
      wram_simp [Data.write_mem]
      by_cases hieq : i = y.regs rV
      · subst hieq
        simp only [B, Function.update_self]
      · rw [Function.update_of_ne (by dsimp [B]; omega)]
        exact hpre i (by omega) hiN
    · intro a ha
      wram_simp [Data.write_mem]
      rw [Function.update_of_ne (by dsimp [B] at ha ⊢; omega)]
      exact hfr a (by dsimp [B] at ha ⊢; omega)
  let x₀ := x.set rV 0
  have hinit : ExecWithin (B := .standard) w (ram[ rV ← #0 ]) x x₀ 1 := by
    wram_exec
  have hx₀ : P (x₀.regs rV) x₀ :=
    ⟨hregs.of_set (by decide) 0, fun _ hi _ => by simp [x₀] at hi, fun a _ => by simp [x₀]⟩
  obtain ⟨y, hy, ⟨hry, hpre, hfr⟩, _⟩ := ExecWithin.loop_count P
    (fun y hy => hy.1.hN) hbody (by simp [x₀]) hx₀
  refine ⟨y, (hinit.seq hy).mono (by simp [x₀]; omega), hry,
    fun u => hpre u.val u.isLt u.isLt, fun a ha => hfr a ha⟩

private theorem ipIsolatedPassCode_spec (G : CSRBlueRedGraph) {w : ℕ}
    (hfit : Fits w (8 * (G.n + G.m + 2))) {x : Data 16}
    (hregs : IPRegs G x)
    (hcsr : CSRAt G.adj 3 (4 + G.n) x.mem)
    (hblue : ∀ u : Fin G.n, x.mem (4 + G.n + G.twoM + G.n + 1 + u.val) = (G.blue u).toNat)
    (hlift : ∀ u : Fin G.n, x.mem (4 + G.n + G.twoM + G.n + 1 + G.n + u.val) = 0) :
    ∃ y, ExecWithin w ipIsolatedPassCode x y (17 * G.n + 3) ∧
      IPRegs G y ∧
      (∀ u : Fin G.n, y.mem (4 + G.n + G.twoM + G.n + 1 + u.val) =
        ((isolatedInitState G).blue u).toNat) ∧
      (∀ u : Fin G.n, y.mem (4 + G.n + G.twoM + G.n + 1 + G.n + u.val) =
        ((isolatedInitState G).lifted u).toNat) ∧
      (∀ a, ¬ (4 + G.n + G.twoM + G.n + 1 ≤ a ∧
          a < 4 + G.n + G.twoM + G.n + 1 + 2 * G.n) → y.mem a = x.mem a) := by
  have h2m : G.twoM = 2 * G.m := G.twoM_eq_two_mul_m
  let bB := 4 + G.n + G.twoM + G.n + 1
  let lB := bB + G.n
  let P (k : ℕ) (y : Data 16) : Prop :=
    IPRegs G y ∧
    (∀ u : Fin G.n, y.mem (bB + u.val) =
      if u.val < k then ((isolatedInitState G).blue u).toNat else (G.blue u).toNat) ∧
    (∀ u : Fin G.n, y.mem (lB + u.val) =
      if u.val < k then ((isolatedInitState G).lifted u).toNat else 0) ∧
    (∀ a, ¬ (bB ≤ a ∧ a < bB + 2 * G.n) → y.mem a = x.mem a)
  have hbody (y : Data 16) (hy : P (y.regs rV) y) (hlt : y.regs rV < G.n) :
      ∃ z, ExecWithin w ipIsolatedBody y z 15 ∧
        P (y.regs rV + 1) z ∧ z.regs rV = y.regs rV + 1 := by
    obtain ⟨hry, hb, hl, hfr⟩ := hy
    let v : Fin G.n := ⟨y.regs rV, hlt⟩
    have hbv : y.mem (4 + G.n + G.twoM + G.n + 1 + y.regs rV) = (G.blue v).toNat := by
      simpa [v, bB] using hb v
    have hoff0 : y.mem (3 + y.regs rV) = csrOffset G.adj v.val := by
      rw [hfr _ (by dsimp [bB]; omega)]
      exact hcsr.1 v.val (Nat.le_of_lt v.isLt)
    have hoff1 : y.mem (3 + y.regs rV + 1) = csrOffset G.adj (v.val + 1) := by
      have ha : 3 + y.regs rV + 1 = 3 + (v.val + 1) := by dsimp [v]; omega
      rw [ha, hfr _ (by dsimp [bB, v]; omega)]
      exact hcsr.1 (v.val + 1) (show v.val + 1 ≤ G.n by omega)
    have hsucc : csrOffset G.adj (v.val + 1) = csrOffset G.adj v.val + (G.adj v).length :=
      G.csrOffset_succ_eq v
    have hfitOff : Fits w (csrOffset G.adj (v.val + 1)) :=
      hfit.of_le (by have := G.csrOffset_succ_le_twoM v; omega)
    apply WP.exists_execWithin
    unfold ipIsolatedBody
    cases hbv_bool : G.blue v
    · -- Red vertex: skip
      rw [hbv_bool] at hbv
      wram_exec [hry.hBlueOutB, hry.hOne, hbv]
      refine ⟨⟨⟨by wram_simp [hry.hZero], by wram_simp [hry.hOne], by wram_simp [hry.hN],
        by wram_simp [hry.hTwoM], by wram_simp [hry.hOffB], by wram_simp [hry.hEdgeB],
        by wram_simp [hry.hBlueInB], by wram_simp [hry.hOutPtr], by wram_simp [hry.hBlueOutB],
        by wram_simp [hry.hLiftOutB]⟩, ?_, ?_, fun a ha => hfr a ha⟩, by wram_simp⟩
      · intro u
        have hbu := hb u
        by_cases huv : u.val = v.val
        · have hu_eq : u = v := Fin.ext huv
          subst hu_eq
          simpa [v, isolatedInitState, hbv_bool] using hbu
        · have : (u.val < y.regs rV + 1) ↔ (u.val < y.regs rV) := by dsimp [v] at huv; omega
          simp only [this]; exact hbu
      · intro u
        have hlu := hl u
        by_cases huv : u.val = v.val
        · have hu_eq : u = v := Fin.ext huv
          subst hu_eq
          simpa [v, isolatedInitState, hbv_bool] using hlu
        · have : (u.val < y.regs rV + 1) ↔ (u.val < y.regs rV) := by dsimp [v] at huv; omega
          simp only [this]; exact hlu
    · -- Blue vertex: check degree 0
      rw [hbv_bool] at hbv
      by_cases hlen : (G.adj v).length = 0
      · -- Isolated blue vertex!
        have heqOff : csrOffset G.adj (v.val + 1) = csrOffset G.adj v.val := by omega
        wram_exec [hry.hBlueOutB, hry.hOne, hry.hOffB, hry.hZero, hry.hLiftOutB,
          hbv, hoff0, hoff1, heqOff]
        refine ⟨⟨⟨by wram_simp [hry.hZero], by wram_simp [hry.hOne], by wram_simp [hry.hN],
          by wram_simp [hry.hTwoM], by wram_simp [hry.hOffB], by wram_simp [hry.hEdgeB],
          by wram_simp [hry.hBlueInB], by wram_simp [hry.hOutPtr], by wram_simp [hry.hBlueOutB],
          by wram_simp [hry.hLiftOutB]⟩, ?_, ?_, ?_⟩, by wram_simp⟩
        · intro u
          wram_simp [Data.write_mem]
          rw [Function.update_of_ne (by dsimp [bB]; omega)]
          by_cases huv : u.val = v.val
          · have hu_eq : u = v := Fin.ext huv
            subst hu_eq
            have hidx : bB + v.val = 4 + G.n + G.twoM + G.n + 1 + y.regs rV := rfl
            rw [hidx, Function.update_self]
            simp [v, isolatedInitState, hbv_bool, List.isEmpty_iff_length_eq_zero.mpr hlen]
          · rw [Function.update_of_ne (by dsimp [bB, v] at huv ⊢; omega)]
            have : (u.val < y.regs rV + 1) ↔ (u.val < y.regs rV) := by dsimp [v] at huv; omega
            simp only [this]; exact hb u
        · intro u
          wram_simp [Data.write_mem]
          by_cases huv : u.val = v.val
          · have hu_eq : u = v := Fin.ext huv
            subst hu_eq
            have hidx : lB + v.val = 4 + G.n + G.twoM + G.n + 1 + G.n + y.regs rV := rfl
            rw [hidx, Function.update_self]
            simp [v, isolatedInitState, hbv_bool, List.isEmpty_iff_length_eq_zero.mpr hlen]
          · rw [Function.update_of_ne (by dsimp [lB, bB, v] at huv ⊢; omega),
              Function.update_of_ne (by dsimp [lB, bB]; omega)]
            have : (u.val < y.regs rV + 1) ↔ (u.val < y.regs rV) := by dsimp [v] at huv; omega
            simp only [this]; exact hl u
        · intro a ha
          wram_simp [Data.write_mem]
          rw [Function.update_of_ne (by dsimp [bB] at ha ⊢; omega),
            Function.update_of_ne (by dsimp [bB] at ha ⊢; omega)]
          exact hfr a ha
      · -- Non-isolated blue vertex: unchanged
        have hneOff : csrOffset G.adj v.val ≠ csrOffset G.adj (v.val + 1) := by omega
        wram_exec [hry.hBlueOutB, hry.hOne, hry.hOffB, hbv, hoff0, hoff1, hneOff]
        have hisEmp : (G.adj v).isEmpty = false := by
          rw [List.isEmpty_eq_false_iff_exists_mem]
          exact List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos (by omega))
        refine ⟨⟨⟨by wram_simp [hry.hZero], by wram_simp [hry.hOne], by wram_simp [hry.hN],
          by wram_simp [hry.hTwoM], by wram_simp [hry.hOffB], by wram_simp [hry.hEdgeB],
          by wram_simp [hry.hBlueInB], by wram_simp [hry.hOutPtr], by wram_simp [hry.hBlueOutB],
          by wram_simp [hry.hLiftOutB]⟩, ?_, ?_, fun a ha => hfr a ha⟩, by wram_simp⟩
        · intro u
          have hbu := hb u
          by_cases huv : u.val = v.val
          · have hu_eq : u = v := Fin.ext huv
            subst hu_eq
            simpa [v, isolatedInitState, hbv_bool, hisEmp] using hbu
          · have : (u.val < y.regs rV + 1) ↔ (u.val < y.regs rV) := by dsimp [v] at huv; omega
            simp only [this]; exact hbu
        · intro u
          have hlu := hl u
          by_cases huv : u.val = v.val
          · have hu_eq : u = v := Fin.ext huv
            subst hu_eq
            simpa [v, isolatedInitState, hbv_bool, hisEmp] using hlu
          · have : (u.val < y.regs rV + 1) ↔ (u.val < y.regs rV) := by dsimp [v] at huv; omega
            simp only [this]; exact hlu
  let x₀ := x.set rV 0
  have hinit : ExecWithin (B := .standard) w (ram[ rV ← #0 ]) x x₀ 1 := by wram_exec
  have hx₀ : P (x₀.regs rV) x₀ :=
    ⟨hregs.of_set (by decide) 0, fun u => by simpa [x₀, bB] using hblue u,
      fun u => by simpa [x₀, lB, bB] using hlift u, fun a _ => by simp [x₀]⟩
  obtain ⟨y, hy, ⟨hry, hb, hl, hfr⟩, _⟩ := ExecWithin.loop_count P
    (fun y hy => hy.1.hN) hbody (by simp [x₀]) hx₀
  refine ⟨y, (hinit.seq hy).mono (by simp [x₀]; omega), hry,
    fun u => by simpa [bB, u.isLt] using hb u,
    fun u => by simpa [lB, bB, u.isLt] using hl u,
    fun a ha => hfr a ha⟩

private theorem ipMarkAdjRedCode_spec (G : CSRBlueRedGraph) {w : ℕ}
    (hfit : Fits w (8 * (G.n + G.m + 2))) (u : Fin G.n) {x : Data 16}
    (hregs : IPRegs G x) (hU : x.regs rU = u.val)
    (hcsr : CSRAt G.adj 3 (4 + G.n) x.mem) :
    ∃ y, ExecWithin w ipMarkAdjRedCode x y (7 * (G.adj u).length + 6) ∧
      IPRegs G y ∧ y.regs rV = x.regs rV ∧
      (∀ z : Fin G.n, y.mem (4 + G.n + G.twoM + G.n + 1 + z.val) =
        if z ∈ G.adj u then 0 else x.mem (4 + G.n + G.twoM + G.n + 1 + z.val)) ∧
      (∀ a, ¬ (4 + G.n + G.twoM + G.n + 1 ≤ a ∧
          a < 4 + G.n + G.twoM + G.n + 1 + G.n) → y.mem a = x.mem a) := by
  have h2m : G.twoM = 2 * G.m := G.twoM_eq_two_mul_m
  let bB := 4 + G.n + G.twoM + G.n + 1
  let off0 := csrOffset G.adj u.val
  let off1 := csrOffset G.adj (u.val + 1)
  have hsucc : off1 = off0 + (G.adj u).length := G.csrOffset_succ_eq u
  have hfitOff1 : Fits w off1 :=
    hfit.of_le (by have := G.csrOffset_succ_le_twoM u; dsimp [off1]; omega)
  have hpref : ExecWithin w ipMarkAdjRedInit x
      ((((x.set rAddr (3 + u.val)).set rJ off0).set rAddr (3 + u.val + 1)).set rJEnd off1) 4 := by
    have hm0 : x.mem (3 + u.val) = off0 := hcsr.1 u.val (Nat.le_of_lt u.isLt)
    have hm1 : x.mem (3 + u.val + 1) = off1 := by
      have ha : 3 + u.val + 1 = 3 + (u.val + 1) := by omega
      rw [ha]; exact hcsr.1 (u.val + 1) (show u.val + 1 ≤ G.n by omega)
    unfold ipMarkAdjRedInit
    wram_exec [hregs.hOffB, hU, hregs.hOne, hm0, hm1]
  let x₀ := ((((x.set rAddr (3 + u.val)).set rJ off0).set rAddr (3 + u.val + 1)).set rJEnd off1)
  let P (j : ℕ) (y : Data 16) : Prop :=
    IPRegs G y ∧ y.regs rV = x.regs rV ∧ y.regs rJEnd = off1 ∧ off0 ≤ j ∧
    (∀ z : Fin G.n, y.mem (bB + z.val) =
      if z ∈ (G.adj u).take (j - off0) then 0 else x.mem (bB + z.val)) ∧
    (∀ a, ¬ (bB ≤ a ∧ a < bB + G.n) → y.mem a = x.mem a)
  have hbody (y : Data 16) (hy : P (y.regs rJ) y) (hlt : y.regs rJ < off1) :
      ∃ z, ExecWithin w (ram[ rAddr ← rEdgeB + rJ; rTmp ← *rAddr;
          rAddr ← rBlueOutB + rTmp; *rAddr ← rZero; rJ ← rJ + rOne ]) y z 5 ∧
        P (y.regs rJ + 1) z ∧ z.regs rJ = y.regs rJ + 1 := by
    obtain ⟨hry, hrv, hjend, hge, hmemB, hfr⟩ := hy
    let k := y.regs rJ - off0
    have hk : k < (G.adj u).length := by omega
    have hlt2 : y.regs rJ < G.twoM := by
      have := G.csrOffset_succ_le_twoM u; dsimp [off1] at hlt; omega
    have hedge : y.mem (4 + G.n + y.regs rJ) = ((G.adj u)[k]).val := by
      have ha : 4 + G.n + y.regs rJ = 4 + G.n + off0 + k := by omega
      rw [ha, hfr _ (by dsimp [bB]; omega)]
      exact hcsr.2 u k hk
    have hvalLt : ((G.adj u)[k]).val < G.n := ((G.adj u)[k]).isLt
    apply WP.exists_execWithin
    wram_exec [hry.hEdgeB, hry.hBlueOutB, hry.hZero, hry.hOne, hedge]
    refine ⟨⟨⟨by wram_simp [hry.hZero], by wram_simp [hry.hOne], by wram_simp [hry.hN],
      by wram_simp [hry.hTwoM], by wram_simp [hry.hOffB], by wram_simp [hry.hEdgeB],
      by wram_simp [hry.hBlueInB], by wram_simp [hry.hOutPtr], by wram_simp [hry.hBlueOutB],
      by wram_simp [hry.hLiftOutB]⟩, by wram_simp [hrv], by wram_simp [hjend], by omega, ?_, ?_⟩,
      by wram_simp⟩
    · intro z
      wram_simp [Data.write_mem]
      have htake : (G.adj u).take (y.regs rJ + 1 - off0) =
          (G.adj u).take k ++ [(G.adj u)[k]] := by
        have : y.regs rJ + 1 - off0 = k + 1 := by omega
        rw [this, List.take_succ_eq_append_getElem hk]
      simp only [htake, List.mem_append, List.mem_singleton]
      by_cases hz : z = (G.adj u)[k]
      · subst hz
        simp [bB, Function.update_self]
      · have hne : bB + z.val ≠ bB + ((G.adj u)[k]).val := fun h =>
          hz (Fin.ext (by omega))
        rw [Function.update_of_ne hne]
        simpa [hz, k] using hmemB z
    · intro a ha
      wram_simp [Data.write_mem]
      rw [Function.update_of_ne (by dsimp [bB] at ha ⊢; omega)]
      exact hfr a ha
  have hx₀ : P (x₀.regs rJ) x₀ :=
    ⟨hregs.of_set (by decide) _ |>.of_set (by decide) _ |>.of_set (by decide) _
      |>.of_set (by decide) _,
      by wram_simp [x₀], by wram_simp [x₀], by wram_simp [x₀]; exact le_rfl,
      fun z => by wram_simp [x₀]; simp, fun a _ => by simp [x₀]⟩
  obtain ⟨y, hy, ⟨hry, hrv, _, _, hmemB, hfr⟩, _⟩ := ExecWithin.loop_count P
    (fun y hy => hy.2.2.1) hbody (by wram_simp [x₀]; omega) hx₀
  have hsub : off1 - x₀.regs rJ = (G.adj u).length := by wram_simp [x₀]; omega
  refine ⟨y, (hpref.seq hy).mono (by rw [hsub]; omega), hry, hrv, ?_, hfr⟩
  intro z
  have h := hmemB z
  have hdiff : off1 - off0 = (G.adj u).length := by omega
  rw [hdiff, List.take_length] at h
  exact h

/-- Potential function for Phase 3: `26 * (n - k) + 7 * ∑_{u : !processed u} deg(u)`. -/
private def pendantPot (G : CSRBlueRedGraph) (k : ℕ) : ℕ :=
  26 * (G.n - k) +
    7 * ∑ u : Fin G.n, if (pendantRun G k).processed u then 0 else (G.adj u).length

private theorem pendantPot_zero (G : CSRBlueRedGraph) :
    pendantPot G 0 = 26 * G.n + 7 * G.twoM := by
  simp only [pendantPot, Nat.sub_zero, pendantRun, isolatedInitState,
    Bool.false_eq_true, ↓reduceIte]
  rw [G.twoM_eq_sum_lengths]

private theorem ipPendantPassCode_spec (G : CSRBlueRedGraph) {w : ℕ}
    (hfit : Fits w (8 * (G.n + G.m + 2))) {x : Data 16}
    (hregs : IPRegs G x)
    (hcsr : CSRAt G.adj 3 (4 + G.n) x.mem)
    (hblue : ∀ u : Fin G.n, x.mem (4 + G.n + G.twoM + G.n + 1 + u.val) =
      ((isolatedInitState G).blue u).toNat)
    (hlift : ∀ u : Fin G.n, x.mem (4 + G.n + G.twoM + G.n + 1 + G.n + u.val) =
      ((isolatedInitState G).lifted u).toNat) :
    ∃ y, ExecWithin w ipPendantPassCode x y (26 * G.n + 7 * G.twoM + 3) ∧
      IPRegs G y ∧
      (∀ u : Fin G.n, y.mem (4 + G.n + G.twoM + G.n + 1 + u.val) =
        ((isolatedPendantFinal G).blue u).toNat) ∧
      (∀ u : Fin G.n, y.mem (4 + G.n + G.twoM + G.n + 1 + G.n + u.val) =
        ((isolatedPendantFinal G).lifted u).toNat) ∧
      (∀ a, ¬ (4 + G.n + G.twoM + G.n + 1 ≤ a ∧
          a < 4 + G.n + G.twoM + G.n + 1 + 2 * G.n) → y.mem a = x.mem a) := by
  have h2m : G.twoM = 2 * G.m := G.twoM_eq_two_mul_m
  let bB := 4 + G.n + G.twoM + G.n + 1
  let lB := bB + G.n
  let Inv (y : Data 16) : Prop :=
    IPRegs G y ∧ y.regs rV ≤ G.n ∧
    (∀ u : Fin G.n, y.mem (bB + u.val) = ((pendantRun G (y.regs rV)).blue u).toNat) ∧
    (∀ u : Fin G.n, y.mem (lB + u.val) = ((pendantRun G (y.regs rV)).lifted u).toNat) ∧
    (∀ a, ¬ (bB ≤ a ∧ a < bB + 2 * G.n) → y.mem a = x.mem a)
  let Φ (y : Data 16) : ℕ := pendantPot G (y.regs rV)
  have hstep : ∀ y, Inv y → (Cond.lt rV rN).Holds y →
      ∃ z t, ExecWithin w ipPendantBody y z t ∧ Inv z ∧ Φ z + (t + 2) ≤ Φ y := by
    intro y hy hc
    obtain ⟨hry, hle, hb, hl, hfr⟩ := hy
    have hlt : y.regs rV < G.n := by simpa only [Cond.holds_lt, hry.hN] using hc
    let v : Fin G.n := ⟨y.regs rV, hlt⟩
    have hcsr_y : CSRAt G.adj 3 (4 + G.n) y.mem := by
      refine ⟨fun u hu => ?_, fun u k hk => ?_⟩
      · rw [hfr _ (by dsimp [bB]; omega)]
        exact hcsr.1 u hu
      · have hlt2 := G.csrOffset_add_lt_twoM u hk
        rw [hfr _ (by dsimp [bB]; omega)]
        exact hcsr.2 u k hk
    have hbv : y.mem (4 + G.n + G.twoM + G.n + 1 + y.regs rV) =
        ((pendantRun G (y.regs rV)).blue v).toNat := by
      simpa [v, bB] using hb v
    by_cases hcond : (pendantRun G (y.regs rV)).blue v = true ∧ (G.adj v).length = 1
    · -- Blue pendant vertex v with unique neighbor u
      have hcond' : (pendantRun G (y.regs rV)).blue ⟨y.regs rV, hlt⟩ = true ∧
          (G.adj ⟨y.regs rV, hlt⟩).length = 1 := hcond
      let u : Fin G.n := (G.adj v)[0]'(by omega)
      have hoff0 : y.mem (3 + y.regs rV) = csrOffset G.adj v.val :=
        hcsr_y.1 v.val (Nat.le_of_lt v.isLt)
      have hoff1 : y.mem (3 + y.regs rV + 1) = csrOffset G.adj (v.val + 1) := by
        have ha : 3 + y.regs rV + 1 = 3 + (v.val + 1) := by dsimp [v]; omega
        rw [ha]; exact hcsr_y.1 (v.val + 1) (show v.val + 1 ≤ G.n by omega)
      have hsucc : csrOffset G.adj (v.val + 1) = csrOffset G.adj v.val + 1 := by
        rw [G.csrOffset_succ_eq v, hcond.2]
      have hltOff0 : csrOffset G.adj v.val < G.twoM := by
        have := G.csrOffset_succ_le_twoM v; omega
      have hedge0 : y.mem (4 + G.n + csrOffset G.adj v.val) = u.val := by
        simpa [u] using hcsr_y.2 v 0 (by omega)
      have hfitOff : Fits w (csrOffset G.adj v.val + 1) :=
        hfit.of_le (by have := G.csrOffset_succ_le_twoM v; omega)
      have hproc_false : (pendantRun G (y.regs rV)).processed u = false := by
        by_contra htr
        have htr' : (pendantRun G (y.regs rV)).processed u = true := by
          cases h : (pendantRun G (y.regs rV)).processed u <;> simp_all
        have hv_mem : v ∈ G.adj u := (G.symm v u).mp (List.getElem_mem _)
        have hf := pendantRun_blue_false_of_processed G (y.regs rV) u v htr' hv_mem
        rw [hcond.1] at hf; simp at hf
      have hbody_ex : ∃ z, ExecWithin w ipPendantBody y z (7 * (G.adj u).length + 22) ∧
          Inv z ∧ z.regs rV = y.regs rV + 1 := by
        apply WP.exists_execWithin
        unfold ipPendantBody
        rw [hcond.1] at hbv
        wram_exec [hry.hBlueOutB, hry.hOne, hry.hOffB, hry.hEdgeB, hry.hLiftOutB, hry.hZero,
          hbv, hoff0, hoff1, hsucc, hedge0]
        have hcall := ipMarkAdjRedCode_spec G hfit u
          (x := (((((((((((((y.set rAddr (4 + G.n + G.twoM + G.n + 1 + y.regs rV)).set
            rTmp true.toNat).set rAddr (3 + y.regs rV)).set rJ (csrOffset G.adj v.val)).set
            rAddr (3 + y.regs rV + 1)).set rJEnd (csrOffset G.adj v.val + 1)).set
            rTmp (csrOffset G.adj v.val + 1)).set rAddr (4 + G.n + csrOffset G.adj v.val)).set
            rU u.val).set rAddr (4 + G.n + G.twoM + G.n + 1 + G.n + u.val)).write
            (4 + G.n + G.twoM + G.n + 1 + G.n + u.val) 1).set
            rAddr (4 + G.n + G.twoM + G.n + 1 + u.val)).write
            (4 + G.n + G.twoM + G.n + 1 + u.val) 0))
          ⟨by wram_simp [hry.hZero], by wram_simp [hry.hOne], by wram_simp [hry.hN],
            by wram_simp [hry.hTwoM], by wram_simp [hry.hOffB], by wram_simp [hry.hEdgeB],
            by wram_simp [hry.hBlueInB], by wram_simp [hry.hOutPtr], by wram_simp [hry.hBlueOutB],
            by wram_simp [hry.hLiftOutB]⟩
          (by wram_simp)
          ⟨fun a ha => by
            wram_simp [Data.write_mem, Data.set_mem]
            rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
            exact hcsr_y.1 a ha,
           fun a k hk => by
            have hlt2 := G.csrOffset_add_lt_twoM a hk
            wram_simp [Data.write_mem, Data.set_mem]
            rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
            exact hcsr_y.2 a k hk⟩
        wram_call hcall with z ⟨hzr, hzv, hzb, hzfr⟩
        wram_exec [hzr.hOne, hzv]
        refine ⟨⟨⟨by wram_simp [hzr.hZero], by wram_simp [hzr.hOne], by wram_simp [hzr.hN],
          by wram_simp [hzr.hTwoM], by wram_simp [hzr.hOffB], by wram_simp [hzr.hEdgeB],
          by wram_simp [hzr.hBlueInB], by wram_simp [hzr.hOutPtr], by wram_simp [hzr.hBlueOutB],
          by wram_simp [hzr.hLiftOutB]⟩, by wram_simp; omega, ?_, ?_, ?_⟩, by wram_simp⟩
        · intro w'
          wram_simp
          simp only [pendantRun, hlt, pendantStep, hcond']
          have h1 := hzb w'
          simp only [Data.write_mem, Data.set_mem, bB] at h1 ⊢
          rw [h1]
          by_cases hw_adj : w' ∈ G.adj u
          · simp [u, v, hw_adj]
          · simp only [hw_adj, ↓reduceIte]
            by_cases hw_eq : w' = u
            · subst hw_eq
              simp [u, v, Function.update_self]
            · have hne1 : 4 + G.n + G.twoM + G.n + 1 + w'.val ≠
                  4 + G.n + G.twoM + G.n + 1 + u.val := fun h =>
                hw_eq (Fin.ext (by omega))
              have hne2 : 4 + G.n + G.twoM + G.n + 1 + w'.val ≠
                  4 + G.n + G.twoM + G.n + 1 + G.n + u.val := by omega
              rw [Function.update_of_ne hne1, Function.update_of_ne hne2]
              simpa [u, v, hw_eq, hw_adj, bB] using hb w'
        · intro w'
          wram_simp
          simp only [pendantRun, hlt, pendantStep, hcond']
          have h1 := hzfr (lB + w'.val) (by dsimp [lB, bB]; omega)
          simp only [Data.write_mem, Data.set_mem, lB, bB] at h1 ⊢
          rw [h1]
          rw [Function.update_of_ne (by omega)]
          by_cases hw_eq : w' = u
          · subst hw_eq
            simp [u, v, Function.update_self]
          · have hne : 4 + G.n + G.twoM + G.n + 1 + G.n + w'.val ≠
                4 + G.n + G.twoM + G.n + 1 + G.n + u.val := fun h =>
              hw_eq (Fin.ext (by omega))
            rw [Function.update_of_ne hne]
            simpa [u, v, hw_eq, lB, bB] using hl w'
        · intro a ha
          wram_simp
          rw [hzfr a (by dsimp [bB] at ha ⊢; omega)]
          simp only [Data.write_mem, Data.set_mem]
          rw [Function.update_of_ne (by dsimp [bB] at ha ⊢; omega),
            Function.update_of_ne (by dsimp [bB] at ha ⊢; omega)]
          exact hfr a ha
      obtain ⟨z, hz_ex, hz_inv, hz_v⟩ := hbody_ex
      refine ⟨z, 7 * (G.adj u).length + 22, hz_ex, hz_inv, ?_⟩
      dsimp only [Φ, pendantPot]
      rw [hz_v]
      have hsum_drop :
          (∑ w' : Fin G.n, if (pendantRun G (y.regs rV + 1)).processed w' then 0
            else (G.adj w').length) + (G.adj u).length =
          ∑ w' : Fin G.n, if (pendantRun G (y.regs rV)).processed w' then 0
            else (G.adj w').length := by
        have hstep_proc : ∀ w' : Fin G.n,
            (if (pendantRun G (y.regs rV + 1)).processed w' then 0 else (G.adj w').length) +
              (if w' = u then (G.adj u).length else 0) =
            if (pendantRun G (y.regs rV)).processed w' then 0 else (G.adj w').length := by
          intro w'
          simp only [pendantRun, hlt, pendantStep, hcond']
          by_cases hwu : w' = u
          · subst hwu; simp [u, v, hproc_false]
          · simp [u, v, hwu]
        calc (∑ w' : Fin G.n, if (pendantRun G (y.regs rV + 1)).processed w' then 0
                else (G.adj w').length) + (G.adj u).length
            = ∑ w' : Fin G.n,
                ((if (pendantRun G (y.regs rV + 1)).processed w' then 0 else (G.adj w').length) +
                  if w' = u then (G.adj u).length else 0) := by
              rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ u]
              simp
          _ = ∑ w' : Fin G.n, if (pendantRun G (y.regs rV)).processed w' then 0
                else (G.adj w').length :=
              Finset.sum_congr rfl fun w' _ => hstep_proc w'
      omega
    · -- Not a blue pendant vertex: skip in <= 14 instructions
      have hcond' : ¬ ((pendantRun G (y.regs rV)).blue ⟨y.regs rV, hlt⟩ = true ∧
          (G.adj ⟨y.regs rV, hlt⟩).length = 1) := hcond
      have hrun_eq : pendantRun G (y.regs rV + 1) = pendantRun G (y.regs rV) := by
        simp only [pendantRun, hlt, pendantStep, hcond', ↓reduceDIte]
      have hbody_ex : ∃ z, ExecWithin w ipPendantBody y z 14 ∧
          Inv z ∧ z.regs rV = y.regs rV + 1 := by
        apply WP.exists_execWithin
        unfold ipPendantBody
        cases hbv_b : (pendantRun G (y.regs rV)).blue v
        · rw [hbv_b] at hbv
          wram_exec [hry.hBlueOutB, hry.hOne, hbv]
          refine ⟨⟨⟨by wram_simp [hry.hZero], by wram_simp [hry.hOne], by wram_simp [hry.hN],
            by wram_simp [hry.hTwoM], by wram_simp [hry.hOffB], by wram_simp [hry.hEdgeB],
            by wram_simp [hry.hBlueInB], by wram_simp [hry.hOutPtr], by wram_simp [hry.hBlueOutB],
            by wram_simp [hry.hLiftOutB]⟩, by wram_simp; omega,
            fun u => by wram_simp [hrun_eq]; exact hb u,
            fun u => by wram_simp [hrun_eq]; exact hl u,
            fun a ha => hfr a ha⟩, by wram_simp⟩
        · have hne1 : (G.adj v).length ≠ 1 := fun h1 => hcond ⟨hbv_b, h1⟩
          have hoff0 : y.mem (3 + y.regs rV) = csrOffset G.adj v.val :=
            hcsr_y.1 v.val (Nat.le_of_lt v.isLt)
          have hoff1 : y.mem (3 + y.regs rV + 1) = csrOffset G.adj (v.val + 1) := by
            have ha : 3 + y.regs rV + 1 = 3 + (v.val + 1) := by dsimp [v]; omega
            rw [ha]; exact hcsr_y.1 (v.val + 1) (show v.val + 1 ≤ G.n by omega)
          have hsucc : csrOffset G.adj (v.val + 1) = csrOffset G.adj v.val + (G.adj v).length :=
            G.csrOffset_succ_eq v
          have hneOff : csrOffset G.adj v.val + 1 ≠ csrOffset G.adj (v.val + 1) := by omega
          have hfitOff : Fits w (csrOffset G.adj v.val + 1) :=
            hfit.of_le (by
              have := csrOffset_mono G.adj (Nat.le_of_lt v.isLt)
              rw [CSRBlueRedGraph.twoM_eq_csrOffset] at h2m; omega)
          rw [hbv_b] at hbv
          wram_exec [hry.hBlueOutB, hry.hOne, hry.hOffB, hbv, hoff0, hoff1, hneOff]
          refine ⟨⟨⟨by wram_simp [hry.hZero], by wram_simp [hry.hOne], by wram_simp [hry.hN],
            by wram_simp [hry.hTwoM], by wram_simp [hry.hOffB], by wram_simp [hry.hEdgeB],
            by wram_simp [hry.hBlueInB], by wram_simp [hry.hOutPtr], by wram_simp [hry.hBlueOutB],
            by wram_simp [hry.hLiftOutB]⟩, by wram_simp; omega,
            fun u => by wram_simp [hrun_eq]; exact hb u,
            fun u => by wram_simp [hrun_eq]; exact hl u,
            fun a ha => hfr a ha⟩, by wram_simp⟩
      obtain ⟨z, hz_ex, hz_inv, hz_v⟩ := hbody_ex
      refine ⟨z, 14, hz_ex, hz_inv, ?_⟩
      dsimp only [Φ, pendantPot]
      rw [hz_v, hrun_eq]
      omega
  let x₀ := x.set rV 0
  have hinit : ExecWithin (B := .standard) w (ram[ rV ← #0 ]) x x₀ 1 := by wram_exec
  have hx₀ : Inv x₀ :=
    ⟨hregs.of_set (by decide) 0, by simp [x₀],
      fun u => by simpa [x₀, bB, pendantRun] using hblue u,
      fun u => by simpa [x₀, lB, bB, pendantRun] using hlift u,
      fun a _ => by simp [x₀]⟩
  obtain ⟨y, hloop, ⟨hry, hle, hb, hl, hfr⟩, hstop⟩ :=
    execWithin_loop_potential Inv Φ hstep x₀ hx₀
  have hveq : y.regs rV = G.n := by
    simp only [Cond.holds_lt, hry.hN, not_lt] at hstop
    omega
  have hΦ0 : Φ x₀ = 26 * G.n + 7 * G.twoM := by
    simpa [Φ, x₀] using pendantPot_zero G
  refine ⟨y, (hinit.seq hloop).mono (by rw [hΦ0]; omega), hry,
    fun u => by simpa [bB, hveq, isolatedPendantFinal] using hb u,
    fun u => by simpa [lB, bB, hveq, isolatedPendantFinal] using hl u, hfr⟩

/-- End-to-end execution specification of `isolatedPendantCode` in `≤ 50 * (n + m) + 49`
instructions. -/
theorem isolatedPendantCode_spec (G : CSRBlueRedGraph) {w : ℕ}
    (hfit : Fits w (8 * (G.n + G.m + 2))) :
    ∃ y, ExecWithin w isolatedPendantCode (Data.init G.encodeCSR) y (50 * (G.n + G.m) + 49) ∧
      outputList y.mem (y.regs rOutPtr) = isolatedPendantWords G ∧
      Fits w (y.regs rOutPtr + (isolatedPendantWords G).length) := by
  have h2m : G.twoM = 2 * G.m := G.twoM_eq_two_mul_m
  obtain ⟨s0, hs0_ex, hs0_regs, hs0_len, hs0_fr⟩ := ipSetupCode_spec G hfit
  have hs0_blue : ∀ u : Fin G.n,
      s0.mem (4 + G.n + G.twoM + u.val) = (G.blue u).toNat := fun u => by
    rw [hs0_fr _ (by omega)]
    exact G.init_blue u
  obtain ⟨s1, hs1_ex, hs1_regs, hs1_blue, hs1_fr⟩ := ipCopyBlueCode_spec G hfit hs0_regs hs0_blue
  have hs1_csr : CSRAt G.adj 3 (4 + G.n) s1.mem := by
    refine ⟨fun u hu => ?_, fun u k hk => ?_⟩
    · rw [hs1_fr _ (by omega), hs0_fr _ (by omega)]
      exact (G.csrAt_init (r := 16)).1 u hu
    · have hlt2 := G.csrOffset_add_lt_twoM u hk
      rw [hs1_fr _ (by omega), hs0_fr _ (by omega)]
      exact (G.csrAt_init (r := 16)).2 u k hk
  have hs1_lift : ∀ u : Fin G.n,
      s1.mem (4 + G.n + G.twoM + G.n + 1 + G.n + u.val) = 0 := fun u => by
    rw [hs1_fr _ (by omega), hs0_fr _ (by omega)]
    exact G.init_zero_past (by rw [CSRBlueRedGraph.workBase_eq]; omega)
  obtain ⟨s2, hs2_ex, hs2_regs, hs2_blue, hs2_lift, hs2_fr⟩ :=
    ipIsolatedPassCode_spec G hfit hs1_regs hs1_csr hs1_blue hs1_lift
  have hs2_csr : CSRAt G.adj 3 (4 + G.n) s2.mem := by
    refine ⟨fun u hu => ?_, fun u k hk => ?_⟩
    · rw [hs2_fr _ (by omega)]
      exact hs1_csr.1 u hu
    · have hlt2 := G.csrOffset_add_lt_twoM u hk
      rw [hs2_fr _ (by omega)]
      exact hs1_csr.2 u k hk
  obtain ⟨s3, hs3_ex, hs3_regs, hs3_blue, hs3_lift, hs3_fr⟩ :=
    ipPendantPassCode_spec G hfit hs2_regs hs2_csr hs2_blue hs2_lift
  refine ⟨s3, (hs0_ex.seq (hs1_ex.seq (hs2_ex.seq hs3_ex))).mono (by omega), ?_, ?_⟩
  · rw [outputList_eq_iff, hs3_regs.hOutPtr]
    refine ⟨?_, ?_⟩
    · rw [hs3_fr _ (by omega), hs2_fr _ (by omega), hs1_fr _ (by omega), hs0_len,
        length_isolatedPendantWords]
    · intro ⟨i, hi⟩
      change s3.mem (4 + G.n + G.twoM + G.n + 1 + i) = (isolatedPendantWords G)[i]
      have hi2n : i < 2 * G.n := by simpa [length_isolatedPendantWords] using hi
      by_cases hiN : i < G.n
      · have hmem := hs3_blue ⟨i, hiN⟩
        have hget : (isolatedPendantWords G)[i] =
            ((isolatedPendantFinal G).blue ⟨i, hiN⟩).toNat := by
          simp only [isolatedPendantWords]
          rw [List.getElem_append_left (by simp [hiN])]
          simp
        rw [hget]
        exact hmem
      · have hi2 : i - G.n < G.n := by omega
        have hmem := hs3_lift ⟨i - G.n, hi2⟩
        have hget : (isolatedPendantWords G)[i] =
            ((isolatedPendantFinal G).lifted ⟨i - G.n, hi2⟩).toNat := by
          simp only [isolatedPendantWords]
          rw [List.getElem_append_right (by simp; omega)]
          simp
        rw [hget]
        have hadr : 4 + G.n + G.twoM + G.n + 1 + i =
            4 + G.n + G.twoM + G.n + 1 + G.n + (i - G.n) := by omega
        rw [hadr]
        exact hmem
  · rw [hs3_regs.hOutPtr, length_isolatedPendantWords]
    exact hfit.of_le (by omega)

/-- **Word-RAM `O(n + m)` time certificate for Lemma 3.3 (`lemma:rr-time`, `main.tex:766-769`)**:
`isolatedPendantProgram` computes `isolatedPendantWords G` in at most `50 * (n + m + 1)`
instructions. -/
theorem computesListInTime_isolatedPendantProgram :
    isolatedPendantProgram.ComputesListInTime
      (fun _ G => G.encodeCSR)
      (fun G _ => 50 * (G.n + G.m + 1))
      (fun G w => Fits w (8 * (G.n + G.m + 2)))
      isolatedPendantWords := by
  intro G w hfit hinf
  have h := isolatedPendantCode.computesListInTime_program rOutPtr
    (fun G _ hfit _ => isolatedPendantCode_spec G hfit) G w hfit hinf
  obtain ⟨n, hn, hle⟩ := h
  exact ⟨n, hn, by omega⟩

/-- **Lemma 3.3 (`lemma:rr-time`, `main.tex:766-769`)**: there exists a fixed, width-independent,
deterministic Word-RAM algorithm running in `O(n + m)` time (`≤ 50 * (n + m + 1)` instructions)
that takes `G(V_b, V_r)` as input and exhaustively applies Reduction Rules 3.1 (`rr:isolated`) and
3.2 (`rr:pendant`), producing a strict `1`-approximate reduced instance with zero remaining
isolated or pendant blue vertices. -/
theorem lemma_isolated_pendant_time :
    ∃ (r C : ℕ) (p : Program .standard r),
      ¬ p.ReadsWidth ∧ p.IsRandFree ∧
      p.ComputesListInTime
        (fun _ G => G.encodeCSR)
        (fun G _ => C * (G.n + G.m + 1))
        (fun G w => Fits w (8 * (G.n + G.m + 2)))
        isolatedPendantWords ∧
      (∀ G : CSRBlueRedGraph,
        (∃ U : Finset (Fin G.n),
          IsPendantChain G.toSimpleGraph (reduceIsolated G.toBlueRedGraph)
            (isolatedPendantGraph G) U ∧
          isolatedBlue G.toBlueRedGraph ∪ U = isolatedPendantLifted G) ∧
        (∀ v ∈ (isolatedPendantGraph G).blue,
          ¬ G.toSimpleGraph.IsIsolated v ∧ ¬ IsPendant G.toSimpleGraph v) ∧
        (∀ S' : Finset (Fin G.n),
          approxRatio (dsValue G.toBlueRedGraph (S' ∪ isolatedPendantLifted G))
            (dsOpt G.toBlueRedGraph : ENNReal) ≤
            max (approxRatio (dsValue (isolatedPendantGraph G) S')
              (dsOpt (isolatedPendantGraph G) : ENNReal)) 1)) :=
  ⟨16, 50, isolatedPendantProgram,
    not_readsWidth_isolatedPendantProgram, isRandFree_isolatedPendantProgram,
    computesListInTime_isolatedPendantProgram,
    fun G => ⟨isolatedPendantFinal_chain G,
      isolatedPendantFinal_exhaustive G,
      isolatedPendantFinal_strict_one_approx G⟩⟩

end WordRAMProgram

end Papers.arxiv_2106_14169
