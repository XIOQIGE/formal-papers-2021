module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ath. Kehagias, A. C. Papazoglou, "An
   Algorithm for Limited Visibility Graph Searching", arXiv:2105.06150,
   https://arxiv.org/abs/2105.06150. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.Dijkstra.Client
public import Papers.arxiv_2105_06150.InfoGraph
import Mathlib.Data.List.MinMax

/-!
# The LVGS Algorithm: Verified Implementation via Dijkstra's Algorithm

This module formalizes the LVGS Algorithm (`main.tex:867–942`) by constructing the unit-weight
information-graph instance `lvgsListInstance` (`Cslib.Algorithms.Dijkstra.ListInstance`), running
`CslibFrontier`'s verified Dijkstra client `Cslib.Algorithms.Lean.Dijkstra.dijkstra` from the
initial state `u = (λ, [1])`, selecting `v̂ = argmin_{v ∈ V_I^c} BestCost(v)`, and reconstructing a
shortest clearing schedule `BestPath(v̂)`.

## Main definitions

- `Papers.arxiv_2105_06150.lvgsListInstance`: adjacency-list representation of the information
  digraph `G_I` as a `Cslib.Algorithms.Dijkstra.ListInstance` with unit edge weights.
- `Papers.arxiv_2105_06150.lvgsBestCost`: shortest-path distance map `BestCost(v)` computed by
  `Cslib.Algorithms.Lean.Dijkstra.dijkstra`.
- `Papers.arxiv_2105_06150.lvgsReconstruct`, `lvgsAlgorithm`: shortest-path reconstruction
  `BestPath(v)` and the complete LVGS algorithm (`main.tex:914–939`), returning
  `some (cost, schedule)` when clearable and `none` when no clear state is reachable.

## Main results

- `Papers.arxiv_2105_06150.lvgsBestCost_eq_some_iff`: exact correctness of the Dijkstra distance
  table on `G_I`, derived from `Cslib.Algorithms.Lean.Dijkstra.dijkstra_correct`.
- `Papers.arxiv_2105_06150.lvgsAlgorithm_sound`: any returned `(cost, schedule)` is a valid
  clearing schedule of length `cost` for both the Preliminary and Main LVGS Problems.
- `Papers.arxiv_2105_06150.lvgsAlgorithm_isSome_iff`, `lvgsAlgorithm_eq_none_iff`: the LVGS
  algorithm returns a solution if and only if the graph is clearable (`main.tex:74–75, 1254–1255`).
- `Papers.arxiv_2105_06150.lvgsAlgorithm_optimal`: the returned schedule achieves the exact
  minimum number of steps `minClearingSteps` (and `minStrictClearingSteps` for `K = 1`).
- `Papers.arxiv_2105_06150.lvgsAlgorithm_dijkstra_opCount_le`: operation-count upper bound for
  the Dijkstra phase in terms of `|V_I|` and `|E_I|`.
-/

public section

namespace Papers.arxiv_2105_06150

open SimpleGraph TauCeti Cslib.Algorithms.Dijkstra Cslib.Algorithms.Lean.Dijkstra

universe u

section LVGSAlgorithm

variable {V : Type u} [Fintype V] (G : SimpleGraph V) (B : Matrix V V Bool) (K : ℕ)

/-- Cardinality of the finite information state space `|V_I|`. -/
noncomputable def infoStateCard : ℕ :=
  @Fintype.card (InfoState G B K) (InfoState.instFintype G B K)

/-- Canonical `Fintype` enumeration of the information state space `V_I = InfoState G B K`. -/
noncomputable def infoEquivFin : InfoState G B K ≃ Fin (infoStateCard G B K) :=
  let _ := InfoState.instFintype G B K
  Fintype.equivFin (InfoState G B K)

/-- Adjacency-list Dijkstra instance for the unit-weight information digraph `G_I = (V_I, E_I)`
with source `init = (λ, [1])` (Lines 3–17 of the LVGS Algorithm, `main.tex:917–931`). -/
@[expose]
noncomputable def lvgsListInstance : ListInstance :=
  let _ : DecidableRel (infoDigraph G B K).Adj := Classical.decRel _
  { n := infoStateCard G B K
    adj := fun i ↦
      (List.finRange (infoStateCard G B K)).filterMap fun j ↦
        if (infoDigraph G B K).Adj
            ((infoEquivFin G B K).symm i) ((infoEquivFin G B K).symm j) then
          some (j, 1)
        else none
    source := infoEquivFin G B K .init }

/-- Vertex index equivalence `InfoState G B K ≃ Fin (lvgsListInstance G B K).n`. -/
noncomputable def lvgsVertEquiv : InfoState G B K ≃ Fin (lvgsListInstance G B K).n :=
  infoEquivFin G B K

theorem lvgsListInstance_n :
    (lvgsListInstance G B K).n = infoStateCard G B K := by rfl

theorem lvgsListInstance_source :
    (lvgsListInstance G B K).source = lvgsVertEquiv G B K .init := by rfl

theorem mem_lvgsListInstance_adj_iff (i j : Fin (lvgsListInstance G B K).n) (c : ℕ) :
    (j, c) ∈ (lvgsListInstance G B K).adj i ↔
      (infoDigraph G B K).Adj ((lvgsVertEquiv G B K).symm i) ((lvgsVertEquiv G B K).symm j) ∧
        c = 1 := by
  let _ : DecidableRel (infoDigraph G B K).Adj := Classical.decRel _
  have hadj_def : (lvgsListInstance G B K).adj i =
      (List.finRange (lvgsListInstance G B K).n).filterMap fun j' ↦
        if (infoDigraph G B K).Adj
            ((lvgsVertEquiv G B K).symm i) ((lvgsVertEquiv G B K).symm j') then
          some (j', 1)
        else none := rfl
  rw [hadj_def, List.mem_filterMap]
  constructor
  · rintro ⟨j', _, hj'⟩
    split_ifs at hj' with hadj
    simp only [Option.some.injEq, Prod.mk.injEq] at hj'
    rcases hj' with ⟨rfl, rfl⟩
    exact ⟨hadj, rfl⟩
  · rintro ⟨hadj, rfl⟩
    refine ⟨j, List.mem_finRange j, ?_⟩
    simp [hadj]

theorem lvgsListInstance_lightest_eq_some_iff (i j : Fin (lvgsListInstance G B K).n) (c : ℕ) :
    (lvgsListInstance G B K).lightest i j = some c ↔
      (infoDigraph G B K).Adj ((lvgsVertEquiv G B K).symm i) ((lvgsVertEquiv G B K).symm j) ∧
        c = 1 := by
  rw [ListInstance.lightest_eq_some_iff]
  constructor
  · rintro ⟨hmem, _⟩
    exact (mem_lvgsListInstance_adj_iff G B K i j c).1 hmem
  · rintro ⟨hadj, rfl⟩
    refine ⟨(mem_lvgsListInstance_adj_iff G B K i j 1).2 ⟨hadj, rfl⟩, fun c' hc' ↦ ?_⟩
    have hc1 := ((mem_lvgsListInstance_adj_iff G B K i j c').1 hc').2
    omega

/-- Every edge of the information digraph `G_I` has unit weight, so `maxWeight ≤ 1`. -/
theorem lvgsListInstance_maxWeight_le_one :
    (lvgsListInstance G B K).maxWeight ≤ 1 := by
  unfold ListInstance.maxWeight
  refine Finset.sup_le fun u _ ↦ ?_
  have hfold : ∀ l : List (Fin (lvgsListInstance G B K).n × ℕ),
      (∀ e ∈ l, e.2 ≤ 1) → (l.map Prod.snd).foldr max 0 ≤ 1 := by
    intro l hl
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons, List.foldr_cons]
      exact max_le (hl a (List.mem_cons_self ..)) (ih fun e he ↦ hl e (List.mem_cons_of_mem a he))
  refine hfold _ fun e he ↦ ?_
  have h1 := ((mem_lvgsListInstance_adj_iff G B K u e.1 e.2).1 he).2
  omega

private theorem arrowWalk_cast_length {α : Type u} {R : α → α → Type}
    {a a' b b' : α} (ha : a = a') (hb : b = b') (w : ArrowWalk R a b) :
    (ha ▸ hb ▸ w : ArrowWalk R a' b').length = w.length := by
  subst ha
  subst hb
  rfl

private theorem lvgs_path_to_infoWalk {u v : (lvgsListInstance G B K).toInstance.Vertex}
    (p : Quiver.Path (V := (lvgsListInstance G B K).toInstance.Vertex) u v) :
    ∃ q : ArrowWalk (infoDigraph G B K).AdjHom
        ((lvgsVertEquiv G B K).symm u) ((lvgsVertEquiv G B K).symm v),
      p.addWeight (lvgsListInstance G B K).toInstance.arrowWeight = (q.length : ℕ∞) := by
  induction p with
  | nil =>
    exact ⟨.nil _, by simp [Quiver.Path.addWeight_nil]⟩
  | @cons w y q e ih =>
    obtain ⟨q', hq'⟩ := ih
    have he : (lvgsListInstance G B K).lightest w y = some e.1 := e.2
    obtain ⟨hadj, hc1⟩ := (lvgsListInstance_lightest_eq_some_iff G B K w y e.1).1 he
    refine ⟨ArrowWalk.cons q' ⟨hadj⟩, ?_⟩
    rw [Quiver.Path.addWeight_cons, hq']
    have haw : (lvgsListInstance G B K).toInstance.arrowWeight e = (1 : ℕ∞) := by
      change (e.1 : ℕ∞) = 1
      rw [hc1]
      rfl
    rw [haw]
    simp [Quiver.Path.length_cons]

private noncomputable def lvgsToVertex (z : InfoState G B K) :
    (lvgsListInstance G B K).toInstance.Vertex :=
  lvgsVertEquiv G B K z

private theorem lvgs_infoWalk_to_path {z₁ z₂ : InfoState G B K}
    (q : ArrowWalk (infoDigraph G B K).AdjHom z₁ z₂) :
    ∃ p : Quiver.Path (V := (lvgsListInstance G B K).toInstance.Vertex)
        (lvgsToVertex G B K z₁) (lvgsToVertex G B K z₂),
      p.addWeight (lvgsListInstance G B K).toInstance.arrowWeight = (q.length : ℕ∞) := by
  induction q with
  | nil =>
    exact ⟨Quiver.Path.nil, by
      rw [Quiver.Path.addWeight_nil]
      rfl⟩
  | @cons y w q' e ih =>
    obtain ⟨p', hp'⟩ := ih
    have hlight : (lvgsListInstance G B K).lightest
        (lvgsVertEquiv G B K y) (lvgsVertEquiv G B K w) = some 1 := by
      rw [lvgsListInstance_lightest_eq_some_iff]
      simpa using e.down
    let arr : Quiver.Hom (V := (lvgsListInstance G B K).toInstance.Vertex)
        (lvgsToVertex G B K y) (lvgsToVertex G B K w) := ⟨1, hlight⟩
    refine ⟨Quiver.Path.cons p' arr, ?_⟩
    rw [Quiver.Path.addWeight_cons, hp']
    have haw : (lvgsListInstance G B K).toInstance.arrowWeight arr = (1 : ℕ∞) := by
      change ((1 : ℕ) : ℕ∞) = 1
      rfl
    rw [haw]
    simp [Quiver.Path.length_cons]

/-- Shortest-path distance in `lvgsListInstance` equals the infimum of directed walk lengths in
the information digraph `G_I`. -/
theorem lvgsListInstance_dist_eq_iInf_infoWalk (z : InfoState G B K) :
    (lvgsListInstance G B K).dist (lvgsListInstance G B K).source (lvgsVertEquiv G B K z) =
      ⨅ q : ArrowWalk (infoDigraph G B K).AdjHom .init z, (q.length : ℕ∞) := by
  rw [lvgsListInstance_source]
  change (⨅ p : Quiver.Path (V := (lvgsListInstance G B K).toInstance.Vertex)
      (lvgsVertEquiv G B K .init) (lvgsVertEquiv G B K z),
      p.addWeight (lvgsListInstance G B K).toInstance.arrowWeight) = _
  refine le_antisymm ?_ ?_
  · refine le_iInf fun q ↦ ?_
    obtain ⟨p, hp⟩ := lvgs_infoWalk_to_path G B K q
    exact hp ▸ iInf_le _ p
  · refine le_iInf fun p ↦ ?_
    obtain ⟨q, hq⟩ := lvgs_path_to_infoWalk G B K p
    have h₁ : (lvgsVertEquiv G B K).symm (lvgsVertEquiv G B K .init) = .init :=
      Equiv.symm_apply_apply _ _
    have h₂ : (lvgsVertEquiv G B K).symm (lvgsVertEquiv G B K z) = z :=
      Equiv.symm_apply_apply _ _
    let q' : ArrowWalk (infoDigraph G B K).AdjHom .init z := h₁ ▸ h₂ ▸ q
    have hlen : q'.length = q.length := arrowWalk_cast_length h₁ h₂ q
    rw [hq, ← hlen]
    exact iInf_le _ q'

/-! ### Running `CslibFrontier` Dijkstra (`main.tex:930–938`) -/

/-- Final state after running `Cslib.Algorithms.Lean.Dijkstra.dijkstra` on the information
digraph `G_I` from `u = (λ, [1])`. -/
noncomputable def lvgsDijkstraFinalState :
    (spec (lvgsListInstance G B K).n (lvgsListInstance G B K).n
      ((lvgsListInstance G B K).n + 1)).State :=
  let I := lvgsListInstance G B K
  (spec I.n I.n (I.n + 1)).clientState (init I) (dijkstra I.source)

/-- `BestCost(v)` computed by running `Cslib.Algorithms.Lean.Dijkstra.dijkstra` on `G_I`
(Line 19 of the LVGS Algorithm, `main.tex:933`). -/
noncomputable def lvgsBestCost (z : InfoState G B K) : Option ℕ :=
  (lvgsDijkstraFinalState G B K).2.1 (lvgsVertEquiv G B K z)

/-- **Correctness of Dijkstra's Distance Table on `G_I`**:
`lvgsBestCost G B K z = some d` iff the shortest directed walk in `G_I` from `init` to `z` has
length `d`, derived directly from `Cslib.Algorithms.Lean.Dijkstra.dijkstra_correct`. -/
theorem lvgsBestCost_eq_some_iff (z : InfoState G B K) (d : ℕ) :
    lvgsBestCost G B K z = some d ↔
      (⨅ q : ArrowWalk (infoDigraph G B K).AdjHom .init z, (q.length : ℕ∞)) = (d : ℕ∞) := by
  let I := lvgsListInstance G B K
  have hmax : I.maxWeight ≤ 1 := lvgsListInstance_maxWeight_le_one G B K
  have hK : I.n * I.maxWeight ≤ I.n := by
    calc I.n * I.maxWeight ≤ I.n * 1 := Nat.mul_le_mul_left _ hmax
      _ = I.n := Nat.mul_one _
  have hV : I.n * I.maxWeight < I.n + 1 := Nat.lt_succ_of_le hK
  obtain ⟨_, dist, hs, hdist⟩ := dijkstra_correct (K := I.n) (V := I.n + 1) I hK hV
  have hmap : (lvgsDijkstraFinalState G B K).2.1 = dist := by
    change ((spec I.n I.n (I.n + 1)).clientState (init I) (dijkstra I.source)).2.1 = dist
    rw [hs]
  rw [lvgsBestCost, hmap, hdist (lvgsVertEquiv G B K z) d,
    lvgsListInstance_dist_eq_iInf_infoWalk G B K z]

theorem lvgsBestCost_init : lvgsBestCost G B K .init = some 0 := by
  rw [lvgsBestCost_eq_some_iff]
  refine le_antisymm ?_ bot_le
  exact iInf_le_of_le (.nil _) (by simp)

/-- **Operation-Count Bound for the LVGS Dijkstra Phase**:
Under any operation cost weighting `rate`, the Dijkstra execution on `G_I` issues operations of
total weight at most `rateBound rate |V_I| |E_I|`. -/
theorem lvgsAlgorithm_dijkstra_opCount_le (rate : OpKind → ℕ) :
    let I := lvgsListInstance G B K
    (((spec I.n I.n (I.n + 1)).clientHistory (init I) (dijkstra I.source)).map
      fun o ↦ rate (kind o)).sum ≤ rateBound rate I.n I.m := by
  dsimp only
  let I := lvgsListInstance G B K
  have hmax : I.maxWeight ≤ 1 := lvgsListInstance_maxWeight_le_one G B K
  have hK : I.n * I.maxWeight ≤ I.n := by
    calc I.n * I.maxWeight ≤ I.n * 1 := Nat.mul_le_mul_left _ hmax
      _ = I.n := Nat.mul_one _
  have hV : I.n * I.maxWeight < I.n + 1 := Nat.lt_succ_of_le hK
  exact sum_rate_dijkstra_le I hK hV rate

/-! ### Shortest-Path Reconstruction (`BestPath`) and the Complete LVGS Algorithm -/

omit [Fintype V] in
private theorem exists_arrowWalk_of_iInf_eq_coe {z : InfoState G B K} {d : ℕ}
    (h : (⨅ q : ArrowWalk (infoDigraph G B K).AdjHom .init z, (q.length : ℕ∞)) = (d : ℕ∞)) :
    ∃ q : ArrowWalk (infoDigraph G B K).AdjHom .init z, q.length = d := by
  classical
  have hne : Nonempty (ArrowWalk (infoDigraph G B K).AdjHom .init z) := by
    by_contra hemp
    have : IsEmpty (ArrowWalk (infoDigraph G B K).AdjHom .init z) := not_nonempty_iff.1 hemp
    have htop : (⨅ q : ArrowWalk (infoDigraph G B K).AdjHom .init z, (q.length : ℕ∞)) = ⊤ :=
      iInf_of_empty _
    exact ENat.natCast_ne_top d (h.symm.trans htop)
  have hex : ∃ n : ℕ, ∃ q : ArrowWalk (infoDigraph G B K).AdjHom .init z, q.length = n := by
    obtain ⟨q⟩ := hne
    exact ⟨q.length, q, rfl⟩
  let m := Nat.find hex
  obtain ⟨q, hq⟩ := Nat.find_spec hex
  have hdm : d ≤ m := by
    have hle : (d : ℕ∞) ≤ (q.length : ℕ∞) := h ▸ iInf_le _ q
    have hle' : d ≤ q.length := Nat.cast_le.1 hle
    omega
  have hmd : m ≤ d := by
    have hle : (m : ℕ∞) ≤ ⨅ r : ArrowWalk (infoDigraph G B K).AdjHom .init z, (r.length : ℕ∞) :=
      le_iInf fun r ↦ Nat.cast_le.2 (Nat.find_min' hex ⟨r, rfl⟩)
    rw [h] at hle
    exact Nat.cast_le.1 hle
  exact ⟨q, by omega⟩

private theorem exists_pred_of_lvgsBestCost_succ {z : InfoState G B K} {k : ℕ}
    (h : lvgsBestCost G B K z = some (k + 1)) :
    ∃ (z' : InfoState G B K) (u : ControlVec V K),
      lvgsBestCost G B K z' = some k ∧ z'.IsLegalMove u ∧ infoStep G B z' u = z := by
  rw [lvgsBestCost_eq_some_iff] at h
  obtain ⟨p, hp⟩ := exists_arrowWalk_of_iInf_eq_coe G B K h
  cases p with
  | nil => simp at hp
  | @cons z' _ q e =>
    obtain ⟨u, hleg, hstep⟩ := (infoDigraph_adj_iff G B K z' z).1 e.down
    have hqlen : ArrowWalk.length q = k := Nat.succ.inj hp
    have hdist_le : (⨅ r : ArrowWalk (infoDigraph G B K).AdjHom .init z', (r.length : ℕ∞)) ≤
        (k : ℕ∞) := hqlen ▸ iInf_le _ q
    have hdist_ge : (k : ℕ∞) ≤
        ⨅ r : ArrowWalk (infoDigraph G B K).AdjHom .init z', (r.length : ℕ∞) := by
      refine le_iInf fun r ↦ ?_
      let re : ArrowWalk (infoDigraph G B K).AdjHom .init z :=
        @Quiver.Path.cons _ ⟨(infoDigraph G B K).AdjHom⟩ _ _ _ r e
      have hle : ((k + 1 : ℕ) : ℕ∞) ≤ (re.length : ℕ∞) := h ▸ iInf_le _ re
      have hle' : k + 1 ≤ ArrowWalk.length r + 1 := by
        simpa [re, Quiver.Path.length_cons] using Nat.cast_le.1 hle
      exact Nat.cast_le.2 (by omega)
    have hcost' : lvgsBestCost G B K z' = some k :=
      (lvgsBestCost_eq_some_iff G B K z' k).2 (le_antisymm hdist_le hdist_ge)
    exact ⟨z', u, hcost', hleg, hstep.symm⟩

/-- Shortest-path reconstruction `BestPath(z)` of length `d` from the Dijkstra distance table
`lvgsBestCost` (Line 19 of the LVGS Algorithm, `main.tex:933`). -/
noncomputable def lvgsReconstruct :
    ℕ → InfoState G B K → Option (List (ControlVec V K))
  | 0, z =>
    let _ : Decidable (z = .init) := Classical.propDecidable _
    if z = .init then some [] else none
  | k + 1, z =>
    let _ : DecidablePred (fun i : Fin (lvgsListInstance G B K).n ↦
        lvgsBestCost G B K ((lvgsVertEquiv G B K).symm i) = some k ∧
          (infoDigraph G B K).Adj ((lvgsVertEquiv G B K).symm i) z) :=
      Classical.decPred _
    let _ : DecidableRel (infoDigraph G B K).Adj := Classical.decRel _
    match (List.finRange (lvgsListInstance G B K).n).find? fun i ↦
        decide (lvgsBestCost G B K ((lvgsVertEquiv G B K).symm i) = some k ∧
          (infoDigraph G B K).Adj ((lvgsVertEquiv G B K).symm i) z) with
    | none => none
    | some i =>
      if h : (infoDigraph G B K).Adj ((lvgsVertEquiv G B K).symm i) z then
        let u : ControlVec V K := Classical.choose ((infoDigraph_adj_iff G B K _ _).1 h)
        (lvgsReconstruct k ((lvgsVertEquiv G B K).symm i)).map fun sched ↦ sched ++ [u]
      else none

private theorem lvgsReconstruct_spec (d : ℕ) (z : InfoState G B K)
    (hcost : lvgsBestCost G B K z = some d) :
    ∃ sched : List (ControlVec V K),
      lvgsReconstruct G B K d z = some sched ∧
      sched.length = d ∧
      IsLegalSchedule G sched ∧
      runInfoSchedule G B .init sched = z := by
  classical
  induction d generalizing z with
  | zero =>
    rw [lvgsBestCost_eq_some_iff] at hcost
    obtain ⟨p, hp⟩ := exists_arrowWalk_of_iInf_eq_coe G B K hcost
    cases p with
    | nil =>
      refine ⟨[], ?_, rfl, isLegalSchedule_nil G, runInfoSchedule_nil G B .init⟩
      simp [lvgsReconstruct]
    | cons _ _ => simp at hp
  | succ k ih =>
    obtain ⟨z', u₀, hcost', hleg', hstep'⟩ := exists_pred_of_lvgsBestCost_succ G B K hcost
    let pred : Fin (lvgsListInstance G B K).n → Bool := fun i ↦
      @decide (lvgsBestCost G B K ((lvgsVertEquiv G B K).symm i) = some k ∧
        (infoDigraph G B K).Adj ((lvgsVertEquiv G B K).symm i) z)
        (Classical.propDecidable _)
    have hex : ∃ i ∈ List.finRange (lvgsListInstance G B K).n, pred i = true := by
      refine ⟨lvgsVertEquiv G B K z', List.mem_finRange _, ?_⟩
      refine @decide_eq_true _ (Classical.propDecidable _) ⟨?_, ?_⟩
      · simpa using hcost'
      · have hadj : (infoDigraph G B K).Adj z' z :=
          (infoDigraph_adj_iff G B K z' z).2 ⟨u₀, hleg', hstep'.symm⟩
        simpa using hadj
    obtain ⟨i, hfind⟩ := Option.isSome_iff_exists.1 (List.find?_isSome.2 hex)
    have hfind_some := List.find?_some hfind
    have hpred : lvgsBestCost G B K ((lvgsVertEquiv G B K).symm i) = some k ∧
        (infoDigraph G B K).Adj ((lvgsVertEquiv G B K).symm i) z :=
      @of_decide_eq_true _ (Classical.propDecidable _) hfind_some
    rcases hpred with ⟨hcost_i, hadj_i⟩
    obtain ⟨sched, hrec_i, hlen_i, hleg_i, hrun_i⟩ := ih ((lvgsVertEquiv G B K).symm i) hcost_i
    have hadj_ex := (infoDigraph_adj_iff G B K ((lvgsVertEquiv G B K).symm i) z).1 hadj_i
    let u : ControlVec V K := Classical.choose hadj_ex
    have hu_spec : ((lvgsVertEquiv G B K).symm i).IsLegalMove u ∧
        z = infoStep G B ((lvgsVertEquiv G B K).symm i) u :=
      Classical.choose_spec hadj_ex
    refine ⟨sched ++ [u], ?_, by simp [hlen_i], ?_, ?_⟩
    · change (match (List.finRange (lvgsListInstance G B K).n).find? pred with
        | none => none
        | some i =>
          if h : (infoDigraph G B K).Adj ((lvgsVertEquiv G B K).symm i) z then
            let u := Classical.choose ((infoDigraph_adj_iff G B K _ _).1 h)
            (lvgsReconstruct G B K k ((lvgsVertEquiv G B K).symm i)).map fun s ↦ s ++ [u]
          else none) = some (sched ++ [u])
      rw [hfind]
      simp only [dite_eq_left hadj_i, hrec_i, Option.map_some]
      rfl
    · cases sched with
      | nil => exact isLegalSchedule_singleton G u
      | cons a as =>
        have hpos : ∀ (l : List (ControlVec V K)) (z₀ : InfoState G B K) (h : l ≠ []),
            ∃ c, runInfoSchedule G B z₀ l = .placed (l.getLast h) c := by
          intro l
          induction l with
          | nil => intro _ h; exact absurd rfl h
          | cons x xs ihx =>
            intro z₀ _
            cases xs with
            | nil =>
              exact ⟨newInfoCompDirty G B z₀ x, by
                simp [runInfoSchedule_cons, runInfoSchedule_nil, infoStep_eq]⟩
            | cons x' xs' =>
              rw [runInfoSchedule_cons]
              simpa using ihx (infoStep G B z₀ x) (List.cons_ne_nil x' xs')
        obtain ⟨c, hc⟩ := hpos (a :: as) .init (List.cons_ne_nil a as)
        rw [hrun_i] at hc
        have hu_leg := hu_spec.1
        rw [hc, InfoState.isLegalMove_placed_iff] at hu_leg
        rw [isLegalSchedule_iff] at hleg_i ⊢
        exact List.isChain_append.2 ⟨hleg_i, List.isChain_singleton u, by
          intro x hx y hy
          simp only [List.getLast?_eq_some_getLast (List.cons_ne_nil a as), Option.mem_def,
            Option.some.injEq] at hx
          simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
          subst hx; subst hy
          exact hu_leg⟩
    · rw [runInfoSchedule_append, runInfoSchedule_cons, runInfoSchedule_nil, hrun_i, ← hu_spec.2]

/-- Reachable clear information states paired with their Dijkstra distance `BestCost(z)`. -/
noncomputable def lvgsClearEntries : List (ℕ × InfoState G B K) :=
  let _ : DecidablePred (InfoState.IsClear (G := G) (B := B) (K := K)) := Classical.decPred _
  (List.finRange (lvgsListInstance G B K).n).filterMap fun i ↦
    let z := (lvgsVertEquiv G B K).symm i
    if z.IsClear then
      match lvgsBestCost G B K z with
      | none => none
      | some d => some (d, z)
    else none

private theorem mem_lvgsClearEntries_iff (d : ℕ) (z : InfoState G B K) :
    (d, z) ∈ lvgsClearEntries G B K ↔ z.IsClear ∧ lvgsBestCost G B K z = some d := by
  let _ : DecidablePred (InfoState.IsClear (G := G) (B := B) (K := K)) := Classical.decPred _
  unfold lvgsClearEntries
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨i, _, hi⟩
    dsimp only at hi
    split_ifs at hi with hcl
    cases hbc : lvgsBestCost G B K ((lvgsVertEquiv G B K).symm i) with
    | none => simp [hbc] at hi
    | some di =>
      simp only [hbc, Option.some.injEq, Prod.mk.injEq] at hi
      rcases hi with ⟨rfl, rfl⟩
      exact ⟨hcl, hbc⟩
  · rintro ⟨hcl, hbc⟩
    refine ⟨lvgsVertEquiv G B K z, List.mem_finRange _, ?_⟩
    dsimp only
    simp [hcl, hbc]

/-- Selection of a clear information state minimizing `BestCost(v)` over `v ∈ V_I^c`
(Lines 18–21 of the LVGS Algorithm, `main.tex:931–936`). -/
noncomputable def lvgsMinClearState : Option (ℕ × InfoState G B K) :=
  let entries := lvgsClearEntries G B K
  match (entries.map Prod.fst).min? with
  | none => none
  | some dmin => entries.find? fun p ↦ decide (p.1 = dmin)

/-- **The LVGS Algorithm** (`main.tex:914–939`):
Constructs the information digraph `G_I`, runs Dijkstra's algorithm
(`Cslib.Algorithms.Lean.Dijkstra.dijkstra`) from `(λ, [1])`, selects a clear state
`v̂ ∈ V_I^c` of minimum `BestCost(v)`, and returns `some (BestCost(v̂), BestPath(v̂))` (or `none`
when no clear state is reachable). -/
noncomputable def lvgsAlgorithm : Option (ℕ × List (ControlVec V K)) :=
  match lvgsMinClearState G B K with
  | none => none
  | some (d, z) => (lvgsReconstruct G B K d z).map fun sched ↦ (d, sched)

private theorem lvgsMinClearState_eq_some_iff (d : ℕ) (z : InfoState G B K) :
    lvgsMinClearState G B K = some (d, z) →
      z.IsClear ∧ lvgsBestCost G B K z = some d ∧
      ∀ z' : InfoState G B K, z'.IsClear → ∀ d' : ℕ, lvgsBestCost G B K z' = some d' → d ≤ d' := by
  intro h
  unfold lvgsMinClearState at h
  cases hmin : ((lvgsClearEntries G B K).map Prod.fst).min? with
  | none => simp [hmin] at h
  | some dmin =>
    simp only [hmin] at h
    have hmem : (d, z) ∈ lvgsClearEntries G B K := List.mem_of_find?_eq_some h
    have hp := List.find?_some h
    dsimp only at hp
    have hdeq : d = dmin := of_decide_eq_true hp
    obtain ⟨hcl, hbc⟩ := (mem_lvgsClearEntries_iff G B K d z).1 hmem
    refine ⟨hcl, hbc, fun z' hz' d' hd' ↦ ?_⟩
    have hmem' : (d', z') ∈ lvgsClearEntries G B K :=
      (mem_lvgsClearEntries_iff G B K d' z').2 ⟨hz', hd'⟩
    have hd'_mem : d' ∈ (lvgsClearEntries G B K).map Prod.fst := List.mem_map_of_mem hmem'
    have hle := (List.min?_eq_some_iff.1 hmin).2 d' hd'_mem
    omega

private theorem lvgsMinClearState_eq_none_iff :
    lvgsMinClearState G B K = none ↔
      ∀ z : InfoState G B K, z.IsClear → ∀ d : ℕ, lvgsBestCost G B K z ≠ some d := by
  unfold lvgsMinClearState
  constructor
  · intro h z hz d hd
    have hmem : (d, z) ∈ lvgsClearEntries G B K :=
      (mem_lvgsClearEntries_iff G B K d z).2 ⟨hz, hd⟩
    have hne : (lvgsClearEntries G B K).map Prod.fst ≠ [] :=
      List.ne_nil_of_mem (List.mem_map_of_mem hmem)
    cases hdmin : ((lvgsClearEntries G B K).map Prod.fst).min? with
    | none => exact hne (List.min?_eq_none_iff.1 hdmin)
    | some dmin =>
      simp only [hdmin] at h
      have hdmin_mem : dmin ∈ (lvgsClearEntries G B K).map Prod.fst := List.min?_mem hdmin
      rw [List.mem_map] at hdmin_mem
      obtain ⟨p, hp_mem, hp_fst⟩ := hdmin_mem
      have hsome : ((lvgsClearEntries G B K).find? fun p ↦ decide (p.1 = dmin)).isSome = true :=
        List.find?_isSome.2 ⟨p, hp_mem, decide_eq_true hp_fst⟩
      rw [h] at hsome
      simp at hsome
  · intro hall
    have hemp : lvgsClearEntries G B K = [] := by
      rw [List.eq_nil_iff_forall_not_mem]
      rintro ⟨d, z⟩ hp
      obtain ⟨hcl, hbc⟩ := (mem_lvgsClearEntries_iff G B K d z).1 hp
      exact hall z hcl d hbc
    simp [hemp]

/-! ### Main Verification Theorems for the LVGS Algorithm (`main.tex:74–75, 96–98, 1254–1255`) -/

/-- **Soundness of the LVGS Algorithm**:
Whenever `lvgsAlgorithm G B K` returns `some (cost, sched)`, `sched` is a legal clearing search
schedule of length `cost` solving both the Main and Preliminary LVGS Problems. -/
theorem lvgsAlgorithm_sound {cost : ℕ} {sched : List (ControlVec V K)}
    (h : lvgsAlgorithm G B K = some (cost, sched)) :
    IsClearingSchedule G B sched ∧ IsInfoClearingSchedule G B sched ∧ sched.length = cost := by
  unfold lvgsAlgorithm at h
  cases hmin : lvgsMinClearState G B K with
  | none => simp [hmin] at h
  | some p =>
    rcases p with ⟨d, z⟩
    simp only [hmin] at h
    obtain ⟨hcl, hcost, _⟩ := lvgsMinClearState_eq_some_iff G B K d z hmin
    obtain ⟨sched', hrec, hlen, hleg, hrun⟩ := lvgsReconstruct_spec G B K d z hcost
    simp only [hrec, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    have hinfo : IsInfoClearingSchedule G B sched' :=
      (isInfoClearingSchedule_iff G B sched').2 ⟨hleg, hrun.symm ▸ hcl⟩
    exact ⟨(isInfoClearingSchedule_iff_isClearingSchedule G B sched').1 hinfo, hinfo, hlen⟩

/-- **Completeness of the LVGS Algorithm (`main.tex:1254–1255`)**:
`lvgsAlgorithm G B K` returns `some _` if and only if `(G, B)` admits a clearing search schedule
for `K` searchers. -/
theorem lvgsAlgorithm_isSome_iff :
    (lvgsAlgorithm G B K).isSome ↔ IsClearable G B K := by
  rw [isClearable_iff]
  constructor
  · intro h
    obtain ⟨⟨cost, sched⟩, hval⟩ := Option.isSome_iff_exists.1 h
    exact ⟨sched, (lvgsAlgorithm_sound G B K hval).1⟩
  · rintro ⟨u, hu⟩
    obtain ⟨z, hz, p, _⟩ :=
      (exists_infoWalk_iff_exists_isClearingSchedule G B u.length).2 ⟨u, hu, rfl⟩
    have hfin : (⨅ q : ArrowWalk (infoDigraph G B K).AdjHom .init z, (q.length : ℕ∞)) ≠ ⊤ :=
      ne_top_of_le_ne_top (ENat.natCast_ne_top p.length) (iInf_le _ p)
    obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.1 hfin
    have hcost : lvgsBestCost G B K z = some d :=
      (lvgsBestCost_eq_some_iff G B K z d).2 hd.symm
    have hmin_ne : lvgsMinClearState G B K ≠ none := by
      intro hnone
      exact (lvgsMinClearState_eq_none_iff G B K).1 hnone z hz d hcost
    obtain ⟨⟨d₀, z₀⟩, hmin⟩ := Option.ne_none_iff_exists'.1 hmin_ne
    obtain ⟨_, hcost₀, _⟩ := lvgsMinClearState_eq_some_iff G B K d₀ z₀ hmin
    obtain ⟨sched₀, hrec₀, _, _, _⟩ := lvgsReconstruct_spec G B K d₀ z₀ hcost₀
    unfold lvgsAlgorithm
    simp [hmin, hrec₀]

/-- `lvgsAlgorithm G B K` returns `none` iff `(G, B)` is not clearable by `K` searchers. -/
theorem lvgsAlgorithm_eq_none_iff :
    lvgsAlgorithm G B K = none ↔ ¬ IsClearable G B K := by
  rw [← lvgsAlgorithm_isSome_iff G B K]
  cases lvgsAlgorithm G B K <;> simp

/-- **Optimality of the LVGS Algorithm (`main.tex:74–75, 96–98`)**:
Whenever `lvgsAlgorithm G B K` returns `some (cost, sched)`, `cost` equals the exact minimum
clearing length `minClearingSteps G B K` (so `cost ≤ sched'.length` for every clearing schedule
`sched'`), and `cost - 1` equals `minClearingMoves G B K`. -/
theorem lvgsAlgorithm_optimal {cost : ℕ} {sched : List (ControlVec V K)}
    (h : lvgsAlgorithm G B K = some (cost, sched)) :
    minClearingSteps G B K = (cost : ℕ∞) ∧
      minClearingMoves G B K = ((cost - 1 : ℕ) : ℕ∞) ∧
      ∀ sched' : List (ControlVec V K), IsClearingSchedule G B sched' → cost ≤ sched'.length := by
  have hsound := lvgsAlgorithm_sound G B K h
  have hlb : ∀ sched' : List (ControlVec V K),
      IsClearingSchedule G B sched' → cost ≤ sched'.length := by
    intro sched' hsched'
    unfold lvgsAlgorithm at h
    cases hmin : lvgsMinClearState G B K with
    | none => simp [hmin] at h
    | some p =>
      rcases p with ⟨d, z⟩
      simp only [hmin] at h
      obtain ⟨_, hcost, hle_all⟩ := lvgsMinClearState_eq_some_iff G B K d z hmin
      obtain ⟨_, hrec, _, _, _⟩ := lvgsReconstruct_spec G B K d z hcost
      simp only [hrec, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, _⟩
      obtain ⟨z', hz', p', hp'⟩ :=
        (exists_infoWalk_iff_exists_isClearingSchedule G B sched'.length).2 ⟨sched', hsched', rfl⟩
      have hfin : (⨅ q : ArrowWalk (infoDigraph G B K).AdjHom .init z', (q.length : ℕ∞)) ≠ ⊤ :=
        ne_top_of_le_ne_top (ENat.natCast_ne_top p'.length) (iInf_le _ p')
      obtain ⟨d', hd'⟩ := ENat.ne_top_iff_exists.1 hfin
      have hcost' : lvgsBestCost G B K z' = some d' :=
        (lvgsBestCost_eq_some_iff G B K z' d').2 hd'.symm
      have hd_le_d' : d ≤ d' := hle_all z' hz' d' hcost'
      have hd'_le_len : d' ≤ sched'.length := by
        have hle : (d' : ℕ∞) ≤ (p'.length : ℕ∞) := hd' ▸ iInf_le _ p'
        have := Nat.cast_le.1 hle
        omega
      omega
  have hsteps : minClearingSteps G B K = (cost : ℕ∞) :=
    (minClearingSteps_eq_coe_iff G B K cost).2 ⟨⟨sched, hsound.1, hsound.2.2⟩, hlb⟩
  have hpos : 0 < cost := hsound.2.2 ▸ length_pos_of_isClearingSchedule hsound.1
  have hmoves : minClearingMoves G B K = ((cost - 1 : ℕ) : ℕ∞) := by
    rw [minClearingMoves_eq_coe_iff]
    exact ⟨⟨sched, hsound.1, by omega⟩, fun s hs ↦ by have := hlb s hs; omega⟩
  exact ⟨hsteps, hmoves, hlb⟩

/-- For a single searcher (`K = 1`), the LVGS Algorithm is simultaneously optimal over strict
edge-only schedules (``) and closed-neighborhood schedules (`main.tex:923`). -/
theorem lvgsAlgorithm_optimal_strict_one {cost : ℕ} {sched : List (ControlVec V 1)}
    (h : lvgsAlgorithm G B 1 = some (cost, sched)) :
    minStrictClearingSteps G B 1 = (cost : ℕ∞) := by
  rw [minStrictClearingSteps_one_eq_minClearingSteps]
  exact (lvgsAlgorithm_optimal G B 1 h).1

end LVGSAlgorithm

end Papers.arxiv_2105_06150
