module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milena Mihail, Thorben Tröbst, "Online
   Matching with High Probability", arXiv:2112.07228, https://arxiv.org/abs/2112.07228. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Papers.arxiv_2112_07228.McDiarmid
public import Papers.arxiv_2112_07228.OnlineBipartiteMatching
import CslibFrontier.Algorithms.Online.BipartiteMatching.Ranking
import Mathlib.Data.Finset.Sort

/-!
# Fully Online Matching: Model, Algorithm 3, and Structural Bounds

This module formalizes the Fully Online Matching Problem, Algorithm 3 (`alg:ranking_3`,
*Fully Online Ranking*), its matching validity, online admissibility, greedy maximality,
Lemma `lem:ranking_minus_j_2` (`main.tex:267–279`), and Lemma `lem:bounded_diffs_2`
(`main.tex:258–262`) from *Online Matching with High Probability* (`arXiv:2112.07228`).

## Main definitions

* `Papers.arxiv_2112_07228.FOMInstance`: a simple graph `G = (V, E)` with arrival/departure
  timestamps satisfying the active-window overlap condition.
* `Papers.arxiv_2112_07228.fomRankingPairs`, `Papers.arxiv_2112_07228.fomRankingSubgraph`,
  and `Papers.arxiv_2112_07228.fomRankingSize`: Algorithm 3 (`alg:ranking_3`).

## Main results

* `Papers.arxiv_2112_07228.isMatching_fomRankingSubgraph`,
  `Papers.arxiv_2112_07228.fomRankingPairs_online_admissible`, and
  `Papers.arxiv_2112_07228.card_le_two_mul_fomRankingSize`.
* `Papers.arxiv_2112_07228.fom_ranking_minus_j` (Lemma `lem:ranking_minus_j_2`).
* `Papers.arxiv_2112_07228.fom_bounded_diffs` (Lemma `lem:bounded_diffs_2`).
-/

public section

namespace Papers.arxiv_2112_07228

open MeasureTheory Finset
open Cslib.Algorithms.Online.BipartiteMatching

/-! ### Fully Online Matching instances and Algorithm 3 (`alg:ranking_3`) -/

/-- An instance of the Fully Online Matching Problem on vertex set `V`: a simple graph
`G = (V, E)` with arrival times `arrivalTime` and distinct departure times `departureTime`
such that every edge joins vertices with overlapping active intervals. -/
@[ext] structure FOMInstance (V : Type*) where
  /-- Underlying undirected graph `G = (V, E)`. -/
  graph : SimpleGraph V
  /-- Arrival timestamp of each vertex. -/
  arrivalTime : V → ℕ
  /-- Departure timestamp of each vertex. -/
  departureTime : V → ℕ
  /-- Every vertex arrives strictly before it departs. -/
  arrival_lt_departure : ∀ v, arrivalTime v < departureTime v
  /-- Vertices depart one at a time. -/
  departure_injective : Function.Injective departureTime
  /-- Adjacent vertices must have overlapping active windows. -/
  overlap : ∀ ⦃u v⦄, graph.Adj u v → arrivalTime u < departureTime v

/-- The finite set of vertices covered by a subgraph `M` of a finite graph. -/
noncomputable def matchingVerts {V : Type*} [Fintype V] {G : SimpleGraph V}
    (M : G.Subgraph) : Finset V :=
  let : DecidablePred (· ∈ M.verts) := Classical.decPred _
  Finset.univ.filter fun v => v ∈ M.verts

theorem mem_matchingVerts_iff {V : Type*} [Fintype V] {G : SimpleGraph V}
    (M : G.Subgraph) (v : V) : v ∈ matchingVerts M ↔ v ∈ M.verts := by
  classical
  simp [matchingVerts]

namespace FOMInstance

/-- Induced sub-instance on a subset of vertices `T : Finset V`. -/
def induce {V : Type*} (inst : FOMInstance V) (T : Finset V) : FOMInstance T where
  graph := inst.graph.induce (T : Set V)
  arrivalTime v := inst.arrivalTime v.1
  departureTime v := inst.departureTime v.1
  arrival_lt_departure v := inst.arrival_lt_departure v.1
  departure_injective _ _ h := Subtype.ext (inst.departure_injective h)
  overlap _ _ h := inst.overlap h

theorem induce_graph {V : Type*} (inst : FOMInstance V) (T : Finset V) :
    (inst.induce T).graph = inst.graph.comap (Function.Embedding.subtype (· ∈ T)) := by
  rfl

theorem induce_departureTime {V : Type*} (inst : FOMInstance V) (T : Finset V) (u : T) :
    (inst.induce T).departureTime u = inst.departureTime u.1 := by
  rfl

/-- Sub-instance obtained by deleting a vertex `j : V`. -/
def deleteVertex {V : Type*} [Fintype V] [DecidableEq V]
    (inst : FOMInstance V) (j : V) : FOMInstance (Finset.univ.erase j) :=
  inst.induce (Finset.univ.erase j)

/-- Transport an FOM instance along a vertex equivalence `e : V ≃ W`. -/
def mapEquiv {V W : Type*} (inst : FOMInstance V) (e : V ≃ W) : FOMInstance W where
  graph := inst.graph.map e.toEmbedding
  arrivalTime w := inst.arrivalTime (e.symm w)
  departureTime w := inst.departureTime (e.symm w)
  arrival_lt_departure w := inst.arrival_lt_departure (e.symm w)
  departure_injective w₁ w₂ h := e.symm.injective (inst.departure_injective h)
  overlap u v h := by
    obtain ⟨_, u', v', huv', rfl, rfl⟩ := h
    simpa using inst.overlap huv'

theorem mapEquiv_graph_adj {V W : Type*} (inst : FOMInstance V) (e : V ≃ W) (u v : V) :
    (inst.mapEquiv e).graph.Adj (e u) (e v) ↔ inst.graph.Adj u v := by
  simp only [mapEquiv, Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨_, a, b, hab, ha, hb⟩
    rwa [← e.injective ha, ← e.injective hb]
  · intro huv
    exact ⟨e.injective.ne (inst.graph.ne_of_adj huv), u, v, huv, rfl, rfl⟩

theorem mapEquiv_departureTime {V W : Type*} (inst : FOMInstance V) (e : V ≃ W) (u : V) :
    (inst.mapEquiv e).departureTime (e u) = inst.departureTime u := by
  simp [mapEquiv]

private theorem departureTime_antisymm {V : Type*} (inst : FOMInstance V) :
    Std.Antisymm (fun u v => inst.departureTime u ≤ inst.departureTime v) :=
  ⟨fun _ _ h₁ h₂ => inst.departure_injective (le_antisymm h₁ h₂)⟩

/-- The canonical departure order of `V`: all vertices sorted in increasing `departureTime`. -/
noncomputable def departureOrder {V : Type*} [Fintype V] (inst : FOMInstance V) : List V :=
  have : Std.Antisymm (fun u v => inst.departureTime u ≤ inst.departureTime v) :=
    inst.departureTime_antisymm
  Finset.univ.sort (fun u v => inst.departureTime u ≤ inst.departureTime v)

theorem mem_departureOrder {V : Type*} [Fintype V] (inst : FOMInstance V) (v : V) :
    v ∈ inst.departureOrder := by
  have : Std.Antisymm (fun u v => inst.departureTime u ≤ inst.departureTime v) :=
    inst.departureTime_antisymm
  simp [departureOrder]

theorem nodup_departureOrder {V : Type*} [Fintype V] (inst : FOMInstance V) :
    inst.departureOrder.Nodup := by
  have : Std.Antisymm (fun u v => inst.departureTime u ≤ inst.departureTime v) :=
    inst.departureTime_antisymm
  exact Finset.sort_nodup _ _

theorem pairwise_departureOrder {V : Type*} [Fintype V] (inst : FOMInstance V) :
    inst.departureOrder.Pairwise (fun u v => inst.departureTime u < inst.departureTime v) := by
  have : Std.Antisymm (fun u v => inst.departureTime u ≤ inst.departureTime v) :=
    inst.departureTime_antisymm
  have hle : inst.departureOrder.Pairwise
      (fun u v => inst.departureTime u ≤ inst.departureTime v) :=
    Finset.pairwise_sort Finset.univ (fun u v => inst.departureTime u ≤ inst.departureTime v)
  have hnd : inst.departureOrder.Pairwise (· ≠ ·) := inst.nodup_departureOrder
  exact (hle.and hnd).imp fun ⟨h1, h2⟩ =>
    lt_of_le_of_ne h1 (fun heq => h2 (inst.departure_injective heq))

end FOMInstance

section FOMAlgorithm

variable {V : Type*}

/-- One departure step of Fully Online Ranking updating the set `U` of unmatched vertices. -/
noncomputable def fomStep (G : SimpleGraph V)
    (key : V → ℕ) (hkey : Function.Injective key) (U : Finset V) (i : V) : Finset V :=
  let : DecidableEq V := Classical.decEq V
  let : DecidablePred (G.Adj i) := Classical.decPred _
  if i ∈ U then
    match minByKey key hkey (U.filter (G.Adj i)) with
    | none => U
    | some w => (U.erase i).erase w
  else
    U

/-- Execute Fully Online Ranking from unmatched vertex set `U` over departure list `deps`,
returning the list of matched vertex pairs `(departing, partner)`. -/
noncomputable def fomRunPairs (G : SimpleGraph V)
    (key : V → ℕ) (hkey : Function.Injective key) :
    Finset V → List V → List (V × V)
  | _, [] => []
  | U, i :: rest =>
    let : DecidableEq V := Classical.decEq V
    let : DecidablePred (G.Adj i) := Classical.decPred _
    if i ∈ U then
      match minByKey key hkey (U.filter (G.Adj i)) with
      | none => fomRunPairs G key hkey U rest
      | some w => (i, w) :: fomRunPairs G key hkey ((U.erase i).erase w) rest
    else
      fomRunPairs G key hkey U rest

/-- Remaining unmatched vertices after executing Fully Online Ranking from `U` over `deps`. -/
noncomputable def fomUnmatched (G : SimpleGraph V)
    (key : V → ℕ) (hkey : Function.Injective key) :
    Finset V → List V → Finset V
  | U, [] => U
  | U, i :: rest => fomUnmatched G key hkey (fomStep G key hkey U i) rest

theorem fomUnmatched_subset (G : SimpleGraph V)
    (key : V → ℕ) (hkey : Function.Injective key) (U : Finset V) (deps : List V) :
    fomUnmatched G key hkey U deps ⊆ U := by
  classical
  induction deps generalizing U with
  | nil => exact Finset.Subset.rfl
  | cons i rest ih =>
    refine (ih _).trans ?_
    unfold fomStep
    dsimp only
    split_ifs
    · split
      · exact Finset.Subset.rfl
      · exact (Finset.erase_subset _ _).trans (Finset.erase_subset i U)
    · exact Finset.Subset.rfl

/-- Conservation law: each matched pair consumes exactly two unmatched vertices from `U`. -/
theorem two_mul_length_fomRunPairs_add_card_fomUnmatched (G : SimpleGraph V)
    (key : V → ℕ) (hkey : Function.Injective key) (U : Finset V) (deps : List V) :
    2 * (fomRunPairs G key hkey U deps).length +
      (fomUnmatched G key hkey U deps).card = U.card := by
  classical
  induction deps generalizing U with
  | nil => simp [fomRunPairs, fomUnmatched]
  | cons i rest ih =>
    simp only [fomRunPairs, fomUnmatched, fomStep]
    split_ifs with hi
    · cases hm : minByKey key hkey (U.filter (G.Adj i)) with
      | none => exact ih U
      | some w =>
        dsimp only
        obtain ⟨hw, _⟩ := (minByKey_eq_some_iff key hkey (U.filter (G.Adj i)) w).mp hm
        rw [Finset.mem_filter] at hw
        have hwi : w ≠ i := (G.ne_of_adj hw.2).symm
        have hw_er : w ∈ U.erase i := Finset.mem_erase.mpr ⟨hwi, hw.1⟩
        have hcard : ((U.erase i).erase w).card + 2 = U.card := by
          rw [Finset.card_erase_of_mem hw_er, Finset.card_erase_of_mem hi]
          have h1 : 1 ≤ U.card := Finset.card_pos.mpr ⟨i, hi⟩
          have h2 : 1 ≤ (U.erase i).card := Finset.card_pos.mpr ⟨w, hw_er⟩
          rw [Finset.card_erase_of_mem hi] at h2
          omega
        have hrec := ih ((U.erase i).erase w)
        simp only [List.length_cons]
        omega
    · exact ih U

/-- Order-congruence: `fomRunPairs` depends only on the relative order of `key` on `U`. -/
theorem fomRunPairs_congr_order (G : SimpleGraph V)
    {key₁ key₂ : V → ℕ} (h₁ : Function.Injective key₁) (h₂ : Function.Injective key₂)
    (U : Finset V) (deps : List V)
    (hord : ∀ a ∈ U, ∀ b ∈ U, key₁ a ≤ key₁ b ↔ key₂ a ≤ key₂ b) :
    fomRunPairs G key₁ h₁ U deps = fomRunPairs G key₂ h₂ U deps := by
  classical
  induction deps generalizing U with
  | nil => rfl
  | cons i rest ih =>
    simp only [fomRunPairs]
    split_ifs with hi
    · have hmin :
          minByKey key₁ h₁ (U.filter (G.Adj i)) = minByKey key₂ h₂ (U.filter (G.Adj i)) :=
        minByKey_congr_order h₁ h₂ fun a ha b hb =>
          hord a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1
      rw [hmin]
      cases minByKey key₂ h₂ (U.filter (G.Adj i)) with
      | none => exact ih U hord
      | some w =>
        dsimp only
        congr 1
        refine ih ((U.erase i).erase w) fun a ha b hb =>
          hord a (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase ha))
            b (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hb))
    · exact ih U hord

/-- Structural validity of `fomRunPairs`: every emitted pair is a graph edge inside `U`, all
emitted endpoints are disjoint from each other and from the final unmatched set. -/
private theorem fomRunPairs_valid (G : SimpleGraph V)
    (key : V → ℕ) (hkey : Function.Injective key) (U : Finset V) (deps : List V) :
    (∀ p ∈ fomRunPairs G key hkey U deps, G.Adj p.1 p.2 ∧ p.1 ∈ U ∧ p.2 ∈ U) ∧
    (∀ p ∈ fomRunPairs G key hkey U deps,
      p.1 ∉ fomUnmatched G key hkey U deps ∧ p.2 ∉ fomUnmatched G key hkey U deps) ∧
    ((fomRunPairs G key hkey U deps).Pairwise fun p q =>
      p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2) := by
  classical
  induction deps generalizing U with
  | nil => simp [fomRunPairs]
  | cons i rest ih =>
    simp only [fomRunPairs, fomUnmatched, fomStep]
    split_ifs with hi
    · cases hm : minByKey key hkey (U.filter (G.Adj i)) with
      | none => exact ih U
      | some w =>
        dsimp only
        obtain ⟨hw, _⟩ := (minByKey_eq_some_iff key hkey (U.filter (G.Adj i)) w).mp hm
        rw [Finset.mem_filter] at hw
        obtain ⟨hrec_adj, hrec_unm, hrec_disj⟩ := ih ((U.erase i).erase w)
        refine ⟨?_, ?_, ?_⟩
        · intro p hp
          rcases List.mem_cons.mp hp with rfl | hp'
          · exact ⟨hw.2, hi, hw.1⟩
          · obtain ⟨ha, h1, h2⟩ := hrec_adj p hp'
            exact ⟨ha, Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h1),
              Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h2)⟩
        · intro p hp
          rcases List.mem_cons.mp hp with rfl | hp'
          · have hsub := fomUnmatched_subset G key hkey ((U.erase i).erase w) rest
            exact ⟨fun h => (Finset.mem_erase.mp (Finset.mem_of_mem_erase (hsub h))).1 rfl,
              fun h => (Finset.mem_erase.mp (hsub h)).1 rfl⟩
          · exact hrec_unm p hp'
        · refine List.pairwise_cons.mpr ⟨fun q hq => ?_, hrec_disj⟩
          obtain ⟨_, hq1, hq2⟩ := hrec_adj q hq
          have h1w : q.1 ≠ w := (Finset.mem_erase.mp hq1).1
          have h1i : q.1 ≠ i := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hq1)).1
          have h2w : q.2 ≠ w := (Finset.mem_erase.mp hq2).1
          have h2i : q.2 ≠ i := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hq2)).1
          exact ⟨h1i.symm, h2i.symm, h1w.symm, h2w.symm⟩
    · exact ih U

/-- Every edge of `G` with at least one endpoint in `deps` has at least one endpoint matched
when both endpoints start in `U`. -/
private theorem fomUnmatched_no_edge (G : SimpleGraph V)
    (key : V → ℕ) (hkey : Function.Injective key) (U : Finset V) (deps : List V)
    {u v : V} (huv : G.Adj u v) (hu_deps : u ∈ deps)
    (hu : u ∈ fomUnmatched G key hkey U deps) (hv : v ∈ fomUnmatched G key hkey U deps) :
    False := by
  classical
  induction deps generalizing U with
  | nil => simp at hu_deps
  | cons i rest ih =>
    simp only [fomUnmatched] at hu hv
    rcases List.mem_cons.mp hu_deps with rfl | hu_rest
    · have hu_step : u ∈ fomStep G key hkey U u := fomUnmatched_subset G key hkey _ rest hu
      have hv_step : v ∈ fomStep G key hkey U u := fomUnmatched_subset G key hkey _ rest hv
      have huU : u ∈ U := by
        unfold fomStep at hu_step
        split_ifs at hu_step with h
        · exact h
        · exact hu_step
      have hvU : v ∈ U := by
        unfold fomStep at hv_step
        simp only [huU, ↓reduceIte] at hv_step
        cases hm : minByKey key hkey (U.filter (G.Adj u)) with
        | none =>
          simp only [hm] at hv_step
          exact hv_step
        | some w =>
          simp only [hm] at hv_step
          exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hv_step)
      unfold fomStep at hu_step
      simp only [huU, ↓reduceIte] at hu_step
      cases hm : minByKey key hkey (U.filter (G.Adj u)) with
      | none =>
        have hempty := (minByKey_eq_none_iff key hkey _).mp hm
        have hv_mem : v ∈ U.filter (G.Adj u) := Finset.mem_filter.mpr ⟨hvU, huv⟩
        rw [hempty] at hv_mem
        exact Finset.notMem_empty _ hv_mem
      | some w =>
        simp only [hm] at hu_step
        exact (Finset.mem_erase.mp (Finset.mem_of_mem_erase hu_step)).1 rfl
    · exact ih (fomStep G key hkey U i) hu_rest hu hv

/-- The matched pairs produced by Algorithm 3 (`alg:ranking_3`) on `inst` with ranks `x` and
tie-breaker `ord`. -/
noncomputable def fomRankingPairs [Fintype V]
    (inst : FOMInstance V) (ord : V ≃ Fin (Fintype.card V)) (x : V → unitInterval) :
    List (V × V) :=
  fomRunPairs inst.graph (rankKey x ord) (rankKey_injective x ord) Finset.univ inst.departureOrder

/-- The matching subgraph `M : inst.graph.Subgraph` produced by Algorithm 3 (`alg:ranking_3`). -/
noncomputable def fomRankingSubgraph [Fintype V]
    (inst : FOMInstance V) (ord : V ≃ Fin (Fintype.card V)) (x : V → unitInterval) :
    inst.graph.Subgraph where
  verts := {v | ∃ p ∈ fomRankingPairs inst ord x, v = p.1 ∨ v = p.2}
  Adj u v := (u, v) ∈ fomRankingPairs inst ord x ∨ (v, u) ∈ fomRankingPairs inst ord x
  adj_sub := by
    rintro u v (h | h)
    · exact ((fomRunPairs_valid _ _ _ _ _).1 (u, v) h).1
    · exact ((fomRunPairs_valid _ _ _ _ _).1 (v, u) h).1.symm
  edge_vert := by
    rintro u v (h | h)
    · exact ⟨(u, v), h, Or.inl rfl⟩
    · exact ⟨(v, u), h, Or.inr rfl⟩
  symm := ⟨fun _ _ h => h.symm⟩

private theorem pairDisjoint_symm :
    Std.Symm (fun p q : V × V => p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2) :=
  ⟨fun _ _ h => ⟨h.1.symm, h.2.2.1.symm, h.2.1.symm, h.2.2.2.symm⟩⟩

/-- Algorithm 3 (`alg:ranking_3`) always produces a valid matching of `inst.graph`. -/
theorem isMatching_fomRankingSubgraph [Fintype V]
    (inst : FOMInstance V) (ord : V ≃ Fin (Fintype.card V)) (x : V → unitInterval) :
    (fomRankingSubgraph inst ord x).IsMatching := by
  have : Std.Symm (fun p q : V × V => p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2) :=
    pairDisjoint_symm
  obtain ⟨hadj, _, hdisj⟩ := fomRunPairs_valid inst.graph (rankKey x ord)
    (rankKey_injective x ord) Finset.univ inst.departureOrder
  have hsym := hdisj.forall
  intro v hv
  obtain ⟨⟨a, b⟩, hab, hveq⟩ := hv
  have hneq_ab : a ≠ b := inst.graph.ne_of_adj (hadj (a, b) hab).1
  rcases hveq with rfl | rfl
  · refine ⟨b, Or.inl hab, fun w hw => ?_⟩
    rcases hw with hvw | hwv
    · by_contra hne
      have hpneq : (v, b) ≠ (v, w) := fun h => hne (Prod.mk.inj h).2.symm
      exact (hsym hab hvw hpneq).1 rfl
    · have hpneq : (v, b) ≠ (w, v) := fun h => hneq_ab (Prod.mk.inj h).2.symm
      exact False.elim ((hsym hab hwv hpneq).2.1 rfl)
  · refine ⟨a, Or.inr hab, fun w hw => ?_⟩
    rcases hw with hvw | hwv
    · have hpneq : (a, v) ≠ (v, w) := fun h => hneq_ab (Prod.mk.inj h).1
      exact False.elim ((hsym hab hvw hpneq).2.2.1 rfl)
    · by_contra hne
      have hpneq : (a, v) ≠ (w, v) := fun h => hne (Prod.mk.inj h).1.symm
      exact (hsym hab hwv hpneq).2.2.2 rfl

/-- The edge count of `fomRankingSubgraph` equals `(fomRankingPairs inst ord x).length`. -/
theorem ncard_edgeSet_fomRankingSubgraph [Fintype V]
    (inst : FOMInstance V) (ord : V ≃ Fin (Fintype.card V)) (x : V → unitInterval) :
    (fomRankingSubgraph inst ord x).edgeSet.ncard = (fomRankingPairs inst ord x).length := by
  classical
  have : Std.Symm (fun p q : V × V => p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2) :=
    pairDisjoint_symm
  set ps := fomRankingPairs inst ord x
  obtain ⟨_, _, hdisj⟩ := fomRunPairs_valid inst.graph (rankKey x ord)
    (rankKey_injective x ord) Finset.univ inst.departureOrder
  have hsym := hdisj.forall
  have hnodup : (ps.map fun p => s(p.1, p.2)).Nodup := by
    rw [List.nodup_map_iff_inj_on]
    · intro p hp q hq heq
      by_contra hne
      rcases hsym hp hq hne with ⟨h11, h12, _, _⟩
      rcases Sym2.eq_iff.mp heq with ⟨h, _⟩ | ⟨h, _⟩
      · exact h11 h
      · exact h12 h
    · exact hdisj.imp fun h heq => h.1 (congrArg Prod.fst heq)
  have hset : (fomRankingSubgraph inst ord x).edgeSet =
      ((ps.map fun p => s(p.1, p.2)).toFinset : Set (Sym2 V)) := by
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      simp only [SimpleGraph.Subgraph.mem_edgeSet, fomRankingSubgraph, Finset.mem_coe,
        List.mem_toFinset, List.mem_map, Prod.exists, Sym2.eq_iff]
      constructor
      · rintro (h | h)
        · exact ⟨u, v, h, Or.inl ⟨rfl, rfl⟩⟩
        · exact ⟨v, u, h, Or.inr ⟨rfl, rfl⟩⟩
      · rintro ⟨a, b, hab, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · exact Or.inl hab
        · exact Or.inr hab
  rw [hset, Set.ncard_coe_finset, List.toFinset_card_of_nodup hnodup, List.length_map]

/-- Online admissibility of Algorithm 3 (`alg:ranking_3`): whenever `i` matches to `w` upon `i`'s
departure, `w` has already arrived (`arrivalTime w < departureTime i`) and has not yet departed
(`departureTime i < departureTime w`). -/
theorem fomRankingPairs_online_admissible [Fintype V]
    (inst : FOMInstance V) (ord : V ≃ Fin (Fintype.card V)) (x : V → unitInterval)
    {i w : V} (hp : (i, w) ∈ fomRankingPairs inst ord x) :
    inst.arrivalTime w < inst.departureTime i ∧ inst.departureTime i < inst.departureTime w := by
  classical
  have hadj : inst.graph.Adj i w :=
    ((fomRunPairs_valid inst.graph (rankKey x ord) (rankKey_injective x ord) Finset.univ
      inst.departureOrder).1 (i, w) hp).1
  refine ⟨inst.overlap hadj.symm, ?_⟩
  have hnot : ∀ (pref rest : List V) (U : Finset V),
      inst.departureOrder = pref ++ rest →
      (∀ u ∈ pref, ∀ v, inst.graph.Adj u v → u ∈ U → v ∈ U → False) →
      ∀ (a b : V),
        (a, b) ∈ fomRunPairs inst.graph (rankKey x ord) (rankKey_injective x ord) U rest →
        inst.departureTime a < inst.departureTime b := by
    intro pref rest
    induction rest generalizing pref with
    | nil => intro U _ _ a b h; simp [fomRunPairs] at h
    | cons d tail ih =>
      intro U hsplit hinv a b hmem
      have hpw : (pref ++ d :: tail).Pairwise
          (fun u v => inst.departureTime u < inst.departureTime v) :=
        hsplit ▸ inst.pairwise_departureOrder
      simp only [fomRunPairs] at hmem
      split_ifs at hmem with hd
      · cases hm : minByKey (rankKey x ord) (rankKey_injective x ord)
            (U.filter (inst.graph.Adj d)) with
        | none =>
          rw [hm] at hmem
          dsimp only at hmem
          refine ih (pref ++ [d]) U (by simpa [List.append_assoc] using hsplit) ?_ a b hmem
          intro u hu v huv huU hvU
          rcases List.mem_append.mp hu with hup | hud
          · exact hinv u hup v huv huU hvU
          · obtain rfl := List.mem_singleton.mp hud
            have hempty := (minByKey_eq_none_iff _ _ _).mp hm
            have hvmem : v ∈ U.filter (inst.graph.Adj u) := Finset.mem_filter.mpr ⟨hvU, huv⟩
            rw [hempty] at hvmem
            exact Finset.notMem_empty _ hvmem
        | some w' =>
          rw [hm] at hmem
          dsimp only at hmem
          rcases List.mem_cons.mp hmem with hpair | htail
          · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
            obtain ⟨hb, _⟩ := (minByKey_eq_some_iff _ _ _ b).mp hm
            rw [Finset.mem_filter] at hb
            have hb_not_pref : b ∉ pref := fun hbp => hinv b hbp a hb.2.symm hb.1 hd
            have hb_mem_all : b ∈ pref ++ a :: tail := hsplit ▸ inst.mem_departureOrder b
            have hb_ne_a : b ≠ a := (inst.graph.ne_of_adj hb.2).symm
            rcases List.mem_append.mp hb_mem_all with hbp | hbat
            · exact absurd hbp hb_not_pref
            · rcases List.mem_cons.mp hbat with rfl | hbt
              · exact absurd rfl hb_ne_a
              · exact (List.pairwise_cons.mp (List.pairwise_append.mp hpw).2.1).1 b hbt
          · refine ih (pref ++ [d]) ((U.erase d).erase w')
              (by simpa [List.append_assoc] using hsplit) ?_ a b htail
            intro u hu v huv huU hvU
            have huU' : u ∈ U := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase huU)
            have hvU' : v ∈ U := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hvU)
            rcases List.mem_append.mp hu with hup | hud
            · exact hinv u hup v huv huU' hvU'
            · obtain rfl := List.mem_singleton.mp hud
              exact (Finset.mem_erase.mp (Finset.mem_of_mem_erase huU)).1 rfl
      · refine ih (pref ++ [d]) U (by simpa [List.append_assoc] using hsplit) ?_ a b hmem
        intro u hu v huv huU hvU
        rcases List.mem_append.mp hu with hup | hud
        · exact hinv u hup v huv huU hvU
        · obtain rfl := List.mem_singleton.mp hud
          exact hd huU
  exact hnot [] inst.departureOrder Finset.univ rfl (by simp) i w hp

/-- The matching cardinality produced by Algorithm 3 (`alg:ranking_3`) as a real function of `x`. -/
noncomputable def fomRankingSize [Fintype V]
    (inst : FOMInstance V) (ord : V ≃ Fin (Fintype.card V)) (x : V → unitInterval) : ℝ :=
  ((fomRankingPairs inst ord x).length : ℝ)

theorem fomRankingSize_eq_length [Fintype V]
    (inst : FOMInstance V) (ord : V ≃ Fin (Fintype.card V)) (x : V → unitInterval) :
    fomRankingSize inst ord x = ((fomRankingPairs inst ord x).length : ℝ) := by
  rfl

theorem fomRankingSize_nonneg [Fintype V]
    (inst : FOMInstance V) (ord : V ≃ Fin (Fintype.card V)) (x : V → unitInterval) :
    0 ≤ fomRankingSize inst ord x :=
  Nat.cast_nonneg _

theorem two_mul_length_fomRankingPairs_le_card [Fintype V]
    (inst : FOMInstance V) (ord : V ≃ Fin (Fintype.card V)) (x : V → unitInterval) :
    2 * (fomRankingPairs inst ord x).length ≤ Fintype.card V := by
  have hcons := two_mul_length_fomRunPairs_add_card_fomUnmatched inst.graph
    (rankKey x ord) (rankKey_injective x ord) Finset.univ inst.departureOrder
  change 2 * (fomRankingPairs inst ord x).length + _ = Fintype.card V at hcons
  omega

theorem fomRankingPairs_eq_of_congr_order [Fintype V]
    (inst : FOMInstance V) (ord : V ≃ Fin (Fintype.card V)) (x : V → unitInterval)
    {key : V → ℕ} (hkey : Function.Injective key)
    (hord : ∀ a b : V, key a ≤ key b ↔ rankKey x ord a ≤ rankKey x ord b) :
    fomRunPairs inst.graph key hkey Finset.univ inst.departureOrder =
      fomRankingPairs inst ord x :=
  fomRunPairs_congr_order inst.graph hkey (rankKey_injective x ord) Finset.univ inst.departureOrder
    fun a _ b _ => hord a b

theorem fomRankingPairs_congr_ord [Fintype V]
    (inst : FOMInstance V) (ord₁ ord₂ : V ≃ Fin (Fintype.card V)) (x : V → unitInterval)
    (hx : Function.Injective x) :
    fomRankingPairs inst ord₁ x = fomRankingPairs inst ord₂ x := by
  refine fomRankingPairs_eq_of_congr_order inst ord₂ x (rankKey_injective x ord₁) fun a b => ?_
  rw [rankKey_le_iff, rankKey_le_iff, rankLt_iff, rankLt_iff]
  constructor
  · rintro (rfl | hlt)
    · exact Or.inl rfl
    · rcases hlt with h1 | ⟨heq, _⟩
      · exact Or.inr (Or.inl h1)
      · exact Or.inl (hx (Subtype.ext heq))
  · rintro (rfl | hlt)
    · exact Or.inl rfl
    · rcases hlt with h1 | ⟨heq, _⟩
      · exact Or.inr (Or.inl h1)
      · exact Or.inl (hx (Subtype.ext heq))

theorem fomRankingSize_eq_ncard [Fintype V]
    (inst : FOMInstance V) (ord : V ≃ Fin (Fintype.card V)) (x : V → unitInterval) :
    fomRankingSize inst ord x = ((fomRankingSubgraph inst ord x).edgeSet.ncard : ℝ) := by
  rw [fomRankingSize, ncard_edgeSet_fomRankingSubgraph]

theorem measurable_fomRankingSize [Fintype V]
    (inst : FOMInstance V) (ord : V ≃ Fin (Fintype.card V)) :
    Measurable (fomRankingSize inst ord) := by
  refine measurable_of_score_order (fun _ t => (t : ℝ)) (fun _ => measurable_subtype_coe) _ ?_
  intro x y hxy
  have hle : ∀ a b : V, (x a : ℝ) ≤ (x b : ℝ) ↔ (y a : ℝ) ≤ (y b : ℝ) := by
    intro a b
    have h := congrFun hxy (a, b)
    simpa [scoreCmpMatrix_apply] using h
  have hlt : ∀ a b : V, (x a : ℝ) < (x b : ℝ) ↔ (y a : ℝ) < (y b : ℝ) := fun a b => by
    rw [lt_iff_not_ge, lt_iff_not_ge, hle b a]
  have heq : ∀ a b : V, (x a : ℝ) = (x b : ℝ) ↔ (y a : ℝ) = (y b : ℝ) := fun a b => by
    rw [le_antisymm_iff, le_antisymm_iff, hle a b, hle b a]
  have hord : ∀ a ∈ (Finset.univ : Finset V), ∀ b ∈ (Finset.univ : Finset V),
      rankKey x ord a ≤ rankKey x ord b ↔ rankKey y ord a ≤ rankKey y ord b := by
    intro a _ b _
    rw [rankKey_le_iff, rankKey_le_iff, rankLt_iff, rankLt_iff, hlt a b, heq a b]
  simp only [fomRankingSize, fomRankingPairs,
    fomRunPairs_congr_order inst.graph (rankKey_injective x ord) (rankKey_injective y ord)
      Finset.univ inst.departureOrder hord]

/-- Maximality bound: for every matching `M` of `inst.graph`, `|M| ≤ 2 * |M_ranking|`. -/
theorem card_le_two_mul_fomRankingSize [Fintype V]
    (inst : FOMInstance V) (ord : V ≃ Fin (Fintype.card V)) (x : V → unitInterval)
    {M : inst.graph.Subgraph} (hM : M.IsMatching) :
    M.edgeSet.ncard ≤ 2 * (fomRankingPairs inst ord x).length := by
  classical
  set Uend := fomUnmatched inst.graph (rankKey x ord) (rankKey_injective x ord)
    Finset.univ inst.departureOrder
  set S : Finset V := Finset.univ \ Uend
  have hScard : S.card = 2 * (fomRankingPairs inst ord x).length := by
    have hcons := two_mul_length_fomRunPairs_add_card_fomUnmatched inst.graph (rankKey x ord)
      (rankKey_injective x ord) Finset.univ inst.departureOrder
    have hsub : Uend ⊆ Finset.univ := Finset.subset_univ _
    change 2 * (fomRankingPairs inst ord x).length + Uend.card = (Finset.univ : Finset V).card
      at hcons
    have : S.card + Uend.card = (Finset.univ : Finset V).card :=
      Finset.card_sdiff_add_card_eq_card hsub
    omega
  have hhit : ∀ e : M.edgeSet, ∃ v : V, v ∈ S ∧ v ∈ (e.1 : Sym2 V) := by
    rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v =>
      have huv : inst.graph.Adj u v := M.adj_sub he
      by_cases hu : u ∈ Uend
      · by_cases hv : v ∈ Uend
        · exact absurd (fomUnmatched_no_edge inst.graph (rankKey x ord) (rankKey_injective x ord)
            Finset.univ inst.departureOrder huv (inst.mem_departureOrder u) hu hv) id
        · exact ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩, Sym2.mem_mk_right u v⟩
      · exact ⟨u, Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hu⟩, Sym2.mem_mk_left u v⟩
  let f : M.edgeSet → S := fun e => ⟨(hhit e).choose, (hhit e).choose_spec.1⟩
  have hf_inj : Function.Injective f := by
    rintro ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ hfeq
    have hv_eq : (hhit ⟨e₁, he₁⟩).choose = (hhit ⟨e₂, he₂⟩).choose := congrArg Subtype.val hfeq
    set v := (hhit ⟨e₁, he₁⟩).choose
    have hv1 : v ∈ e₁ := (hhit ⟨e₁, he₁⟩).choose_spec.2
    have hv2 : v ∈ e₂ := hv_eq ▸ (hhit ⟨e₂, he₂⟩).choose_spec.2
    obtain ⟨w₁, hw₁⟩ := Sym2.mem_iff_exists.mp hv1
    obtain ⟨w₂, hw₂⟩ := Sym2.mem_iff_exists.mp hv2
    have hvw1 : M.Adj v w₁ := by
      rw [← SimpleGraph.Subgraph.mem_edgeSet, ← hw₁]; exact he₁
    have hvw2 : M.Adj v w₂ := by
      rw [← SimpleGraph.Subgraph.mem_edgeSet, ← hw₂]; exact he₂
    have hw : w₁ = w₂ := hM.eq_of_adj_left hvw1 hvw2
    exact Subtype.ext (hw₁.trans (hw ▸ hw₂.symm))
  have hle : Fintype.card M.edgeSet ≤ Fintype.card S := Fintype.card_le_of_injective f hf_inj
  rw [Fintype.card_coe, hScard] at hle
  rw [Set.ncard_eq_toFinset_card', Set.toFinset_card]
  exact hle

end FOMAlgorithm

/-! ### Lemma `lem:ranking_minus_j_2` and Lemma `lem:bounded_diffs_2` -/

section FOMStructural

variable {V : Type*}

/-- Symmetric two-state invariant relating the unmatched sets `U` (in `G`) and `U'` (in `G_{-j}`)
during Fully Online Ranking. -/
private inductive FOMStepRel : Finset V → Finset V → Prop
  | plus (U' : Finset V) (a : V) (ha : a ∉ U') :
      FOMStepRel (@insert V (Finset V) (@Finset.instInsert V (Classical.decEq V)) a U') U'
  | minus (U : Finset V) (b : V) (hb : b ∉ U) :
      FOMStepRel U (@insert V (Finset V) (@Finset.instInsert V (Classical.decEq V)) b U)

private theorem FOMStepRel.symm {U U' : Finset V} (h : FOMStepRel U U') :
    FOMStepRel U' U := by
  cases h with
  | plus U' a ha => exact FOMStepRel.minus U' a ha
  | minus U b hb => exact FOMStepRel.plus U b hb

private theorem FOMStepRel.card_cases {U U' : Finset V} (h : FOMStepRel U U') :
    U.card = U'.card + 1 ∨ U'.card = U.card + 1 := by
  let : DecidableEq V := Classical.decEq V
  cases h with
  | plus _ _ ha => exact Or.inl (Finset.card_insert_of_notMem ha)
  | minus _ _ hb => exact Or.inr (Finset.card_insert_of_notMem hb)

private theorem fomStepRel_step_plus (G : SimpleGraph V)
    {key : V → ℕ} (hkey : Function.Injective key)
    {U' : Finset V} {a : V} (ha : a ∉ U') (i : V) :
    let : DecidableEq V := Classical.decEq V
    FOMStepRel (fomStep G key hkey (insert a U') i) (fomStep G key hkey U' i) := by
  let : DecidableEq V := Classical.decEq V
  let : DecidablePred (G.Adj i) := Classical.decPred _
  simp only [fomStep]
  by_cases hiU : i ∈ insert a U'
  · simp only [hiU, ↓reduceIte]
    by_cases hia : i = a
    · subst hia
      simp only [ha, ↓reduceIte]
      cases hm : minByKey key hkey ((insert i U').filter (G.Adj i)) with
      | none => exact FOMStepRel.plus U' i ha
      | some w =>
        dsimp only
        obtain ⟨hw, _⟩ := (minByKey_eq_some_iff key hkey _ w).mp hm
        rw [Finset.mem_filter, Finset.mem_insert] at hw
        have hwi : w ≠ i := (G.ne_of_adj hw.2).symm
        have hwU' : w ∈ U' := hw.1.resolve_left hwi
        have heq : ((insert i U').erase i).erase w = U'.erase w := by
          rw [Finset.erase_insert ha]
        rw [heq]
        have hU' : U' = insert w (U'.erase w) := (Finset.insert_erase hwU').symm
        conv_rhs => rw [hU']
        exact FOMStepRel.minus (U'.erase w) w (Finset.notMem_erase w U')
    · have hiU' : i ∈ U' := (Finset.mem_insert.mp hiU).resolve_left hia
      simp only [hiU', ↓reduceIte]
      have hcand : U'.filter (G.Adj i) = ((insert a U').filter (G.Adj i)).erase a := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_insert]
        constructor
        · intro ⟨hxU', hix⟩
          exact ⟨fun h => ha (h ▸ hxU'), Or.inr hxU', hix⟩
        · rintro ⟨hxa, rfl | hxU', hix⟩
          · exact absurd rfl hxa
          · exact ⟨hxU', hix⟩
      cases hm : minByKey key hkey ((insert a U').filter (G.Adj i)) with
      | none =>
        dsimp only
        have hempty := (minByKey_eq_none_iff key hkey _).mp hm
        have hm' : minByKey key hkey (U'.filter (G.Adj i)) = none := by
          rw [hcand, hempty, Finset.erase_empty, minByKey_empty]
        rw [hm']
        exact FOMStepRel.plus U' a ha
      | some w =>
        dsimp only
        obtain ⟨hw, hwmin⟩ := (minByKey_eq_some_iff key hkey _ w).mp hm
        by_cases hwa : w = a
        · subst hwa
          have hL : ((insert w U').erase i).erase w = U'.erase i := by
            ext x
            simp only [Finset.mem_erase, Finset.mem_insert]
            constructor
            · rintro ⟨hxw, hxi, rfl | hxU'⟩
              · exact absurd rfl hxw
              · exact ⟨hxi, hxU'⟩
            · rintro ⟨hxi, hxU'⟩
              exact ⟨fun h => ha (h ▸ hxU'), hxi, Or.inr hxU'⟩
          rw [hL]
          cases hm' : minByKey key hkey (U'.filter (G.Adj i)) with
          | none =>
            dsimp only
            have hU' : U' = insert i (U'.erase i) := (Finset.insert_erase hiU').symm
            conv_rhs => rw [hU']
            exact FOMStepRel.minus (U'.erase i) i (Finset.notMem_erase i U')
          | some w' =>
            dsimp only
            obtain ⟨hw', _⟩ := (minByKey_eq_some_iff key hkey _ w').mp hm'
            rw [Finset.mem_filter] at hw'
            have hw'i : w' ≠ i := (G.ne_of_adj hw'.2).symm
            have hw'_mem : w' ∈ U'.erase i := Finset.mem_erase.mpr ⟨hw'i, hw'.1⟩
            have hL2 : U'.erase i = insert w' ((U'.erase i).erase w') :=
              (Finset.insert_erase hw'_mem).symm
            conv_lhs => rw [hL2]
            exact FOMStepRel.plus ((U'.erase i).erase w') w' (Finset.notMem_erase w' _)
        · have hm' : minByKey key hkey (U'.filter (G.Adj i)) = some w :=
            (minByKey_eq_some_iff key hkey _ w).mpr <| by
              rw [hcand]
              exact ⟨Finset.mem_erase.mpr ⟨hwa, hw⟩,
                fun z hz => hwmin z (Finset.mem_of_mem_erase hz)⟩
          rw [hm']
          dsimp only
          have hL : ((insert a U').erase i).erase w = insert a ((U'.erase i).erase w) := by
            ext x
            simp only [Finset.mem_erase, Finset.mem_insert]
            constructor
            · rintro ⟨hxw, hxi, rfl | hxU'⟩
              · exact Or.inl rfl
              · exact Or.inr ⟨hxw, hxi, hxU'⟩
            · rintro (rfl | ⟨hxw, hxi, hxU'⟩)
              · exact ⟨Ne.symm hwa, Ne.symm hia, Or.inl rfl⟩
              · exact ⟨hxw, hxi, Or.inr hxU'⟩
          rw [hL]
          exact FOMStepRel.plus ((U'.erase i).erase w) a
            (fun h => ha (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h)))
  · have hiU' : i ∉ U' := fun h => hiU (Finset.mem_insert_of_mem h)
    simp only [hiU, hiU', ↓reduceIte]
    exact FOMStepRel.plus U' a ha

private theorem fomStepRel_step (G : SimpleGraph V)
    {key : V → ℕ} (hkey : Function.Injective key)
    {U U' : Finset V} (hrel : FOMStepRel U U') (i : V) :
    FOMStepRel (fomStep G key hkey U i) (fomStep G key hkey U' i) := by
  cases hrel with
  | plus U' a ha => exact fomStepRel_step_plus G hkey ha i
  | minus U b hb => exact (fomStepRel_step_plus G hkey hb i).symm

private theorem fomStepRel_unmatched (G : SimpleGraph V)
    {key : V → ℕ} (hkey : Function.Injective key)
    {U U' : Finset V} (hrel : FOMStepRel U U') (deps : List V) :
    FOMStepRel (fomUnmatched G key hkey U deps) (fomUnmatched G key hkey U' deps) := by
  induction deps generalizing U U' with
  | nil => exact hrel
  | cons i rest ih =>
    simp only [fomUnmatched]
    exact ih (fomStepRel_step G hkey hrel i)

/-- **Lemma `lem:ranking_minus_j_2` (`main.tex:267–279`, vertex deletion bound):**
deleting any vertex `j ∈ U` from a Fully Online Ranking run satisfies
`|M_{-j}| ≤ |M| ≤ |M_{-j}| + 1`. -/
theorem fom_ranking_minus_j_general [DecidableEq V] (G : SimpleGraph V)
    {key : V → ℕ} (hkey : Function.Injective key)
    (U : Finset V) {j : V} (hj : j ∈ U) (deps : List V) :
    (fomRunPairs G key hkey (U.erase j) deps).length ≤ (fomRunPairs G key hkey U deps).length ∧
    (fomRunPairs G key hkey U deps).length ≤
      (fomRunPairs G key hkey (U.erase j) deps).length + 1 := by
  have hrel0 : FOMStepRel U (U.erase j) := by
    convert FOMStepRel.plus (U.erase j) j (Finset.notMem_erase j U)
    ext x
    simp only [Finset.mem_insert, Finset.mem_erase]
    by_cases hxj : x = j
    · subst hxj; exact ⟨fun _ => Or.inl rfl, fun _ => hj⟩
    · simp [hxj]
  have hrel := fomStepRel_unmatched G hkey hrel0 deps
  have hc1 := two_mul_length_fomRunPairs_add_card_fomUnmatched G key hkey U deps
  have hc2 := two_mul_length_fomRunPairs_add_card_fomUnmatched G key hkey (U.erase j) deps
  have hUcard : (U.erase j).card + 1 = U.card := by
    rw [Finset.card_erase_of_mem hj]
    have := Finset.card_pos.mpr ⟨j, hj⟩
    omega
  rcases hrel.card_cases with h | h <;> omega

/-- **Lemma `lem:ranking_minus_j_2` (`main.tex:267–279`):**
for any FOM instance `inst`, fixed ranks `x ∈ [0, 1]^V`, and vertex `j ∈ V`, the matching `M_{-j}`
produced on `G_{-j}` satisfies `|M_{-j}| ≤ |M| ≤ |M_{-j}| + 1`. -/
theorem fom_ranking_minus_j [Fintype V] [DecidableEq V] (inst : FOMInstance V)
    (ord : V ≃ Fin (Fintype.card V)) (x : V → unitInterval) (j : V) :
    (fomRunPairs inst.graph (rankKey x ord) (rankKey_injective x ord)
      (Finset.univ.erase j) inst.departureOrder).length ≤ (fomRankingPairs inst ord x).length ∧
    (fomRankingPairs inst ord x).length ≤
      (fomRunPairs inst.graph (rankKey x ord) (rankKey_injective x ord)
        (Finset.univ.erase j) inst.departureOrder).length + 1 :=
  fom_ranking_minus_j_general inst.graph (rankKey_injective x ord) Finset.univ
    (Finset.mem_univ j) inst.departureOrder

/-- **Lemma `lem:bounded_diffs_2` (`main.tex:258–262`):**
changing a single vertex's rank `x_{i⋆}` to `θ ∈ [0, 1]` changes the matching size produced by
Algorithm 3 (`alg:ranking_3`) by at most `1`. -/
theorem fom_bounded_diffs [Fintype V] [DecidableEq V] (inst : FOMInstance V)
    (ord : V ≃ Fin (Fintype.card V)) (x : V → unitInterval) (iStar : V) (θ : unitInterval) :
    |fomRankingSize inst ord x - fomRankingSize inst ord (Function.update x iStar θ)| ≤ 1 := by
  let x' := Function.update x iStar θ
  have hminus_eq :
      (fomRunPairs inst.graph (rankKey x ord) (rankKey_injective x ord)
        (Finset.univ.erase iStar) inst.departureOrder).length =
      (fomRunPairs inst.graph (rankKey x' ord) (rankKey_injective x' ord)
        (Finset.univ.erase iStar) inst.departureOrder).length := by
    congr 1
    refine fomRunPairs_congr_order inst.graph (rankKey_injective x ord) (rankKey_injective x' ord)
      (Finset.univ.erase iStar) inst.departureOrder ?_
    intro a ha b hb
    have hai : a ≠ iStar := (Finset.mem_erase.mp ha).1
    have hbi : b ≠ iStar := (Finset.mem_erase.mp hb).1
    rw [rankKey_le_iff, rankKey_le_iff, rankLt_iff, rankLt_iff]
    simp [x', Function.update_of_ne hai, Function.update_of_ne hbi]
  have h1 := fom_ranking_minus_j inst ord x iStar
  have h2 := fom_ranking_minus_j inst ord x' iStar
  rw [← hminus_eq] at h2
  have h1_lo : ((fomRunPairs inst.graph (rankKey x ord) (rankKey_injective x ord)
      (Finset.univ.erase iStar) inst.departureOrder).length : ℝ) ≤ fomRankingSize inst ord x := by
    unfold fomRankingSize
    exact_mod_cast h1.1
  have h1_hi : fomRankingSize inst ord x ≤
      ((fomRunPairs inst.graph (rankKey x ord) (rankKey_injective x ord)
        (Finset.univ.erase iStar) inst.departureOrder).length : ℝ) + 1 := by
    unfold fomRankingSize
    exact_mod_cast h1.2
  have h2_lo : ((fomRunPairs inst.graph (rankKey x ord) (rankKey_injective x ord)
      (Finset.univ.erase iStar) inst.departureOrder).length : ℝ) ≤ fomRankingSize inst ord x' := by
    unfold fomRankingSize
    exact_mod_cast h2.1
  have h2_hi : fomRankingSize inst ord x' ≤
      ((fomRunPairs inst.graph (rankKey x ord) (rankKey_injective x ord)
        (Finset.univ.erase iStar) inst.departureOrder).length : ℝ) + 1 := by
    unfold fomRankingSize
    exact_mod_cast h2.2
  rw [abs_le]
  constructor <;> linarith

/-- Iterated vertex deletion monotonicity: restricting the initial vertex set to `T ⊆ Finset.univ`
never increases the matching size of `fomRunPairs`. -/
theorem fom_ranking_subset_le [Fintype V] (G : SimpleGraph V)
    {key : V → ℕ} (hkey : Function.Injective key) (T : Finset V) (deps : List V) :
    (fomRunPairs G key hkey T deps).length ≤ (fomRunPairs G key hkey Finset.univ deps).length := by
  classical
  suffices ∀ (D : Finset V) (U : Finset V),
      (fomRunPairs G key hkey (U \ D) deps).length ≤ (fomRunPairs G key hkey U deps).length by
    have hT : T = Finset.univ \ (Finset.univ \ T) := by ext v; simp
    rw [hT]
    exact this (Finset.univ \ T) Finset.univ
  intro D
  induction D using Finset.induction_on with
  | empty => intro U; simp
  | insert u s hu ih =>
    intro U
    by_cases huU : u ∈ U \ s
    · have heq : U \ insert u s = (U \ s).erase u := by
        ext v; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]; tauto
      rw [heq]
      exact (fom_ranking_minus_j_general G hkey (U \ s) huU deps).1.trans (ih U)
    · have heq : U \ insert u s = U \ s := by
        ext v
        simp only [Finset.mem_sdiff, Finset.mem_insert]
        constructor
        · rintro ⟨hvU, hnot⟩
          exact ⟨hvU, fun hvs => hnot (Or.inr hvs)⟩
        · rintro ⟨hvU, hvs⟩
          refine ⟨hvU, ?_⟩
          rintro (rfl | h)
          · exact huU (Finset.mem_sdiff.mpr ⟨hvU, hvs⟩)
          · exact hvs h
      rw [heq]
      exact ih U

/-- Dropping vertices not in `U` from `deps` does not change `fomRunPairs`. -/
theorem fomRunPairs_filter_deps (G : SimpleGraph V)
    {key : V → ℕ} (hkey : Function.Injective key) (U : Finset V) (deps : List V)
    (P : V → Prop) [DecidablePred P] (hUP : ∀ v ∈ U, P v) :
    fomRunPairs G key hkey U (deps.filter (fun v => decide (P v))) =
      fomRunPairs G key hkey U deps := by
  classical
  induction deps generalizing U with
  | nil => rfl
  | cons i rest ih =>
    by_cases hPi : P i
    · rw [List.filter_cons]
      simp only [decide_eq_true hPi, ↓reduceIte, fomRunPairs]
      split_ifs with hi
      · cases minByKey key hkey (U.filter (G.Adj i)) with
        | none => exact ih U hUP
        | some w =>
          dsimp only
          congr 1
          exact ih ((U.erase i).erase w) fun v hv =>
            hUP v (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hv))
      · exact ih U hUP
    · have hiU : i ∉ U := fun h => hPi (hUP i h)
      rw [List.filter_cons]
      simp only [decide_eq_false hPi, Bool.false_eq_true, ↓reduceIte, fomRunPairs, hiU]
      exact ih U hUP

/-- `fomRunPairs` commutes with transporting along a vertex embedding `f : W ↪ V`. -/
theorem fomRunPairs_map_embedding {W : Type*}
    (G : SimpleGraph V) (f : W ↪ V) {key : V → ℕ} (hkey : Function.Injective key)
    (U : Finset W) (deps : List W) :
    (fomRunPairs (G.comap f) (key ∘ f) (hkey.comp f.injective) U deps).map
        (fun p => (f p.1, f p.2)) =
      fomRunPairs G key hkey (U.map f) (deps.map f) := by
  classical
  induction deps generalizing U with
  | nil => rfl
  | cons i rest ih =>
    simp only [List.map_cons, fomRunPairs]
    have hmem : f i ∈ U.map f ↔ i ∈ U := Finset.mem_map' f
    by_cases hi : i ∈ U
    · have hfi : f i ∈ U.map f := hmem.mpr hi
      simp only [hi, hfi, ↓reduceIte]
      let : DecidableEq V := Classical.decEq V
      let : DecidableEq W := Classical.decEq W
      let : DecidablePred (G.Adj (f i)) := Classical.decPred _
      split
      · rename_i h₂
        have hempty := (minByKey_eq_none_iff _ _ _).mp h₂
        have h1 : (U.map f).filter (G.Adj (f i)) = ∅ := by
          ext v
          simp only [Finset.mem_filter, Finset.mem_map, Finset.notMem_empty, iff_false, not_and]
          rintro ⟨w, hwU, rfl⟩ hadj
          have hcontra := Finset.ext_iff.mp hempty w
          simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and] at hcontra
          exact hcontra hwU hadj
        have hminR : minByKey key hkey ((U.map f).filter (G.Adj (f i))) = none := by
          rw [h1, minByKey_empty]
        rw [hminR]
        exact ih U
      · rename_i w h₂
        obtain ⟨hw, hwmin⟩ := (minByKey_eq_some_iff _ _ _ w).mp h₂
        rw [Finset.mem_filter] at hw
        have hminR : minByKey key hkey ((U.map f).filter (G.Adj (f i))) = some (f w) := by
          rw [minByKey_eq_some_iff]
          refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_map.mpr ⟨w, hw.1, rfl⟩, hw.2⟩, ?_⟩
          intro z hz
          rw [Finset.mem_filter, Finset.mem_map] at hz
          obtain ⟨⟨u, huU, rfl⟩, hadj⟩ := hz
          exact hwmin u (Finset.mem_filter.mpr ⟨huU, hadj⟩)
        rw [hminR]
        simp only [List.map_cons]
        congr 1
        have herase : ((U.map f).erase (f i)).erase (f w) = ((U.erase i).erase w).map f := by
          ext v
          simp only [Finset.mem_erase, Finset.mem_map]
          constructor
          · rintro ⟨hvw, hvi, u, huU, rfl⟩
            exact ⟨u, ⟨fun h => hvw (congrArg f h), fun h => hvi (congrArg f h), huU⟩, rfl⟩
          · rintro ⟨u, ⟨huw, hui, huU⟩, rfl⟩
            exact ⟨fun h => huw (f.injective h), fun h => hui (f.injective h), u, huU, rfl⟩
        rw [herase]
        exact ih ((U.erase i).erase w)
    · have hfi : f i ∉ U.map f := fun h => hi (hmem.mp h)
      simp only [hi, hfi, ↓reduceIte]
      exact ih U

end FOMStructural

end Papers.arxiv_2112_07228
