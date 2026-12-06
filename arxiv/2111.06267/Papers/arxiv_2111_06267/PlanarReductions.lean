module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ajinkya Gaikwad, Soumen Maity, "The
   Harmless Set Problem", arXiv:2111.06267, https://arxiv.org/abs/2111.06267. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_06267.Defs

import CslibFrontier.Computability.Complexity.Problems.Graph
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Tactic.EncLen
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Section 7 (Reductions): Planar Graph Reduction Rules 1 & 2 and BFS Diameter Check

This module formalizes the Section 7 preprocessing reductions (`main.tex:1632–1668`) for
**Harmless Set** on planar graphs:

* `naiveReduction1_counterexample`: concrete 8-vertex tree (hence planar) with valid thresholds
  showing that naive deletion `(G - v, t)` of a red vertex whose closed neighborhood is all red
  can turn a `no` instance into a `yes` instance when `t(v) = 1`.
* `HasAllowedHarmlessSet`, `redStep`, `reduceActive`, `reduceActive_iff`, and
  `every_active_green_or_adj_green`: repaired Reduction Rule 1 freezing the red/green partition
  `allowed` before deleting vertices, proved 100% sound and complete (`≤ n` sweeps), running in
  polynomial time.
* `bfsDistFrom`, `bfsDistFrom_spec`, `hasFarActivePair`: polynomial-time all-pairs shortest-path
  distance matrix on active vertices via `n`-step distance relaxation.
* `reduction2_yes_of_dist_ge`: Reduction Rule 2 (`main.tex:1651–1664`) constructing an explicit
  `k`-element harmless set whenever two active vertices lie at distance at least `6 * k` (`1 ≤ k`).
-/

public section

namespace Papers.arxiv_2111_06267

open SimpleGraph Turing.MultiTapeTM ComputableInPolyTime Cslib.Complexity

/-! ### Part 1: Counterexample to Naive Vertex Deletion Without Frozen Red Constraints -/

section NaiveReductionCounterexample

/-- Boolean adjacency predicate for the 8-vertex naive-reduction counterexample `red1ExGraph`. -/
@[expose] def red1ExAdj (u v : Fin 8) : Bool :=
  match u.val, v.val with
  | 0, 1 | 1, 0 | 1, 2 | 2, 1 | 2, 3 | 3, 2 | 3, 4 | 4, 3
  | 4, 5 | 5, 4 | 5, 6 | 6, 5 | 5, 7 | 7, 5 => true
  | _, _ => false

/-- Concrete 8-vertex tree (`0 - 1 - 2 - 3 - 4 - 5 - {6, 7}`) witnessing that deleting a vertex
whose closed neighborhood is red (`v = 2`) without recording that neighbor `3` cannot enter `S`
breaks equivalence (`HasHarmlessSet` jumps from `< 3` to `3`). -/
def red1ExGraph : SimpleGraph (Fin 8) where
  Adj u v := red1ExAdj u v = true
  symm := ⟨fun u v h ↦ by revert h; fin_cases u <;> fin_cases v <;> decide⟩
  loopless := ⟨fun u h ↦ by revert h; fin_cases u <;> decide⟩

instance : DecidableRel red1ExGraph.Adj := fun u v ↦
  inferInstanceAs (Decidable (red1ExAdj u v = true))

/-- Thresholds `[1, 1, 1, 2, 2, 3, 1, 1]` on `red1ExGraph`. -/
def red1ExThresh : Fin 8 → ℕ
  | 0 => 1
  | 1 => 1
  | 2 => 1
  | 3 => 2
  | 4 => 2
  | 5 => 3
  | 6 => 1
  | 7 => 1

/-- Counterexample to naive Reduction 1 without frozen red vertices (`main.tex:1645–1650`):
on the 8-vertex tree `red1ExGraph` with valid thresholds `red1ExThresh`, vertex `2` and all its
neighbors (`1, 2, 3`) are red, `red1ExGraph` has no harmless set of size `3`, yet deleting `2`
produces `{3, 4, 6}` as a harmless set of size `3`. -/
theorem naiveReduction1_counterexample :
    (∀ v : Fin 8, 1 ≤ red1ExThresh v ∧ red1ExThresh v ≤ red1ExGraph.degree v) ∧
    (∀ w : Fin 8, w = 2 ∨ red1ExGraph.Adj 2 w →
      ∃ y : Fin 8, red1ExGraph.Adj w y ∧ red1ExThresh y ≤ 1) ∧
    ¬ HasHarmlessSet red1ExGraph red1ExThresh 3 ∧
    HasHarmlessSet (red1ExGraph.induce ({(2 : Fin 8)}ᶜ : Set (Fin 8)))
      (red1ExThresh ∘ Subtype.val) 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro v; fin_cases v <;> decide
  · intro w hw
    fin_cases w
    all_goals first
      | exact ⟨1, by decide, by decide⟩
      | exact ⟨0, by decide, by decide⟩
      | exact ⟨2, by decide, by decide⟩
      | (exfalso; revert hw; decide)
  · rintro ⟨S, hS, hcard⟩
    have h0 : (0 : Fin 8) ∉ S := fun h ↦ by
      have h1 := hS 1; rw [degIn_eq_card_filter] at h1
      have hm : (0 : Fin 8) ∈ S.filter (red1ExGraph.Adj 1) := by
        simp [h, show red1ExGraph.Adj 1 0 by decide]
      have := Finset.card_pos.mpr ⟨0, hm⟩
      change (S.filter (red1ExGraph.Adj 1)).card < 1 at h1
      omega
    have h1 : (1 : Fin 8) ∉ S := fun h ↦ by
      have h0' := hS 0; rw [degIn_eq_card_filter] at h0'
      have hm : (1 : Fin 8) ∈ S.filter (red1ExGraph.Adj 0) := by
        simp [h, show red1ExGraph.Adj 0 1 by decide]
      have := Finset.card_pos.mpr ⟨1, hm⟩
      change (S.filter (red1ExGraph.Adj 0)).card < 1 at h0'
      omega
    have h2 : (2 : Fin 8) ∉ S := fun h ↦ by
      have h1' := hS 1; rw [degIn_eq_card_filter] at h1'
      have hm : (2 : Fin 8) ∈ S.filter (red1ExGraph.Adj 1) := by
        simp [h, show red1ExGraph.Adj 1 2 by decide]
      have := Finset.card_pos.mpr ⟨2, hm⟩
      change (S.filter (red1ExGraph.Adj 1)).card < 1 at h1'
      omega
    have h3 : (3 : Fin 8) ∉ S := fun h ↦ by
      have h2' := hS 2; rw [degIn_eq_card_filter] at h2'
      have hm : (3 : Fin 8) ∈ S.filter (red1ExGraph.Adj 2) := by
        simp [h, show red1ExGraph.Adj 2 3 by decide]
      have := Finset.card_pos.mpr ⟨3, hm⟩
      change (S.filter (red1ExGraph.Adj 2)).card < 1 at h2'
      omega
    have h5 : (5 : Fin 8) ∉ S := fun h ↦ by
      have h6 := hS 6; rw [degIn_eq_card_filter] at h6
      have hm : (5 : Fin 8) ∈ S.filter (red1ExGraph.Adj 6) := by
        simp [h, show red1ExGraph.Adj 6 5 by decide]
      have := Finset.card_pos.mpr ⟨5, hm⟩
      change (S.filter (red1ExGraph.Adj 6)).card < 1 at h6
      omega
    have hsub : S ⊆ {4, 6, 7} := fun x hx ↦ by
      fin_cases x <;> simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
      · exact absurd hx h0
      · exact absurd hx h1
      · exact absurd hx h2
      · exact absurd hx h3
      · simp
      · exact absurd hx h5
      · simp
      · simp
    have hcard_eq : S = {4, 6, 7} := by
      apply Finset.eq_of_subset_of_card_le hsub
      have h3c : ({4, 6, 7} : Finset (Fin 8)).card = 3 := by decide
      omega
    have h5s := hS 5
    rw [degIn_eq_card_filter, hcard_eq] at h5s
    have hc : (({4, 6, 7} : Finset (Fin 8)).filter (red1ExGraph.Adj 5)).card = 3 := by decide
    change (({4, 6, 7} : Finset (Fin 8)).filter (red1ExGraph.Adj 5)).card < 3 at h5s
    omega
  · let S : Finset (({(2 : Fin 8)}ᶜ : Set (Fin 8))) :=
      {⟨(3 : Fin 8), by decide⟩, ⟨(4 : Fin 8), by decide⟩, ⟨(6 : Fin 8), by decide⟩}
    refine ⟨S, ?_, by decide⟩
    rintro ⟨v, hv⟩
    rw [degIn_eq_card_filter]
    fin_cases v
    all_goals first
      | exact absurd rfl hv
      | decide +revert

end NaiveReductionCounterexample

/-! ### Part 2: Adjacency Tables, Frozen Allowed Masks, and Repaired Reduction 1 -/

section RepairedReduction1

/-- Extract the adjacency entry `(i, j)` from a Boolean matrix `adj : List (List Bool)`. -/
@[expose] def adjAt (adj : List (List Bool)) (i j : ℕ) : Bool :=
  (adj.getD i []).getD j false

/-- Build the `n × n` Boolean adjacency matrix on `distinctVertices` of `G : Graph`. -/
@[expose] def buildAdjMat (G : Cslib.Complexity.Graph) : List (List Bool) :=
  let vs := G.distinctVertices
  vs.map fun u ↦ vs.map fun v ↦ G.adjBool u v

theorem adjAt_buildAdjMat (x : HarmlessSetInstance)
    (i j : Fin x.graph.distinctVertices.length) :
    adjAt (buildAdjMat x.graph) i.val j.val = decide (x.finGraph.Adj i j) := by
  simp only [adjAt, buildAdjMat, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem i.isLt, List.getElem?_eq_getElem j.isLt, Option.map_some,
    Option.getD_some]
  rw [Bool.eq_iff_iff, decide_eq_true_eq]
  simp only [HarmlessSetInstance.finGraph_def, comap_adj, Cslib.Complexity.Graph.induced_adj,
    Cslib.Complexity.Graph.vertexEquiv_apply, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem i.isLt, List.getElem?_eq_getElem j.isLt, Option.getD_some]
  exact Cslib.Complexity.Graph.adjBool_eq_true_iff _ _ _

/-- Compute the frozen green/allowed vector: `allowed[i] = true` iff no neighbor `j` has
`thresh[j] ≤ 1`. -/
@[expose] def computeAllowed (n : ℕ) (adj : List (List Bool)) (thresh : List ℕ) : List Bool :=
  (List.range n).map fun i ↦
    (List.range n).all fun j ↦ !adjAt adj i j || decide (2 ≤ thresh.getD j 0)

/-- Compute the degree of `i` in `adj`. -/
@[expose] def listDegree (n : ℕ) (adj : List (List Bool)) (i : ℕ) : ℕ :=
  (List.range n).countP fun j ↦ adjAt adj i j

theorem listDegree_buildAdjMat (x : HarmlessSetInstance)
    (i : Fin x.graph.distinctVertices.length) :
    listDegree x.graph.distinctVertices.length (buildAdjMat x.graph) i.val =
      x.finGraph.degree i := by
  unfold listDegree
  rw [← x.finGraph.card_neighborFinset_eq_degree]
  let n := x.graph.distinctVertices.length
  have h1 : (List.range n).countP (fun j ↦ adjAt (buildAdjMat x.graph) i.val j) =
      ((List.range n).filter (fun j ↦ adjAt (buildAdjMat x.graph) i.val j)).length :=
    List.countP_eq_length_filter
  rw [h1]
  have hnodup : ((List.range n).filter (fun j ↦ adjAt (buildAdjMat x.graph) i.val j)).Nodup :=
    List.nodup_range.filter _
  rw [← List.toFinset_card_of_nodup hnodup]
  refine Finset.card_bij (fun j hj ↦ ⟨j, by
    rw [List.mem_toFinset, List.mem_filter, List.mem_range] at hj; exact hj.1⟩) ?_ ?_ ?_
  · intro j hj
    rw [List.mem_toFinset, List.mem_filter, List.mem_range] at hj
    rw [mem_neighborFinset]
    have hlt : j < n := hj.1
    have hadj := adjAt_buildAdjMat x i ⟨j, hlt⟩
    rw [hj.2] at hadj
    exact of_decide_eq_true hadj.symm
  · intro j₁ _ j₂ _ h; exact congrArg Fin.val h
  · intro j hj
    rw [mem_neighborFinset] at hj
    refine ⟨j.val, ?_, Fin.ext rfl⟩
    rw [List.mem_toFinset, List.mem_filter, List.mem_range]
    exact ⟨j.isLt, (adjAt_buildAdjMat x i j).trans (decide_eq_true hj)⟩

/-- Boolean check for `ValidThresholds` on `(n, adj, thresh)`. -/
@[expose] def planarValidThresholdsBool (n : ℕ) (adj : List (List Bool)) (thresh : List ℕ) : Bool :=
  (List.range n).all fun i ↦
    let ti := thresh.getD i 0
    decide (1 ≤ ti) && decide (ti ≤ listDegree n adj i)

theorem planarValidThresholdsBool_iff (x : HarmlessSetInstance) :
    planarValidThresholdsBool x.graph.distinctVertices.length
      (buildAdjMat x.graph) x.thresholds = true ↔
      (∀ i : Fin x.graph.distinctVertices.length,
        1 ≤ x.finThreshold i ∧ x.finThreshold i ≤ x.finGraph.degree i) := by
  simp only [planarValidThresholdsBool, List.all_eq_true, List.mem_range, Bool.and_eq_true,
    decide_eq_true_eq]
  constructor
  · intro h i
    have hi := h i.val i.isLt
    rw [listDegree_buildAdjMat x i] at hi
    exact hi
  · intro h i hi
    have h' := h ⟨i, hi⟩
    rw [← listDegree_buildAdjMat x ⟨i, hi⟩] at h'
    exact h'

/-- One sweep of repaired Reduction Rule 1: deactivate any vertex `i` whose closed neighborhood
in `active` has `allowed = false` throughout. -/
@[expose] def redStep (n : ℕ) (adj : List (List Bool)) (allowed active : List Bool) : List Bool :=
  (List.range n).map fun i ↦
    active.getD i false &&
      (allowed.getD i false ||
        (List.range n).any fun j ↦ active.getD j false && adjAt adj i j && allowed.getD j false)

/-- Exhaustively apply `redStep` `n` times starting from `List.replicate n true`. -/
@[expose] def reduceActive (n : ℕ) (adj : List (List Bool)) (allowed : List Bool) : List Bool :=
  (List.range n).foldl (fun act _ ↦ redStep n adj allowed act) (List.replicate n true)

lemma redStep_length (n : ℕ) (adj : List (List Bool)) (allowed active : List Bool) :
    (redStep n adj allowed active).length = n := by
  simp [redStep]

lemma reduceActive_length (n : ℕ) (adj : List (List Bool)) (allowed : List Bool) :
    (reduceActive n adj allowed).length = n := by
  unfold reduceActive
  have h : ∀ (l : List ℕ) (init : List Bool), init.length = n →
      (l.foldl (fun act _ ↦ redStep n adj allowed act) init).length = n := by
    intro l
    induction l with
    | nil => intro _ hi; exact hi
    | cons _ t ih => intro _ _; exact ih _ (redStep_length _ _ _ _)
  exact h _ _ (List.length_replicate)

lemma redStep_subset {n : ℕ} (adj : List (List Bool)) (allowed active : List Bool) (i : Fin n) :
    (redStep n adj allowed active).getD i.val false = true → active.getD i.val false = true := by
  simp only [redStep, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range i.isLt, Option.map_some, Option.getD_some, Bool.and_eq_true]
  exact And.left

/-- Harmless set restricted to active vertices (`active[i] = true`), allowing only `allowed[i] =
true`, and satisfying `degIn G S v < caps v` for every active vertex `v`. -/
@[expose] def HasAllowedHarmlessSet {n : ℕ} (G : SimpleGraph (Fin n)) (allowed active : List Bool)
    (caps : Fin n → ℕ) (k : ℕ) : Prop :=
  ∃ S : Finset (Fin n),
    (∀ i ∈ S, active.getD i.val false = true ∧ allowed.getD i.val false = true) ∧
    (∀ v : Fin n, active.getD v.val false = true → degIn G S v < caps v) ∧
    k ≤ S.card

lemma hasHarmlessSet_iff_hasAllowedHarmlessSet (x : HarmlessSetInstance)
    (hvalid : ∀ i : Fin x.graph.distinctVertices.length,
      1 ≤ x.finThreshold i ∧ x.finThreshold i ≤ x.finGraph.degree i) :
    let n := x.graph.distinctVertices.length
    let adj := buildAdjMat x.graph
    let allowed := computeAllowed n adj x.thresholds
    let caps : Fin n → ℕ := fun i ↦ min (x.finThreshold i) (x.k + 1)
    HasHarmlessSet x.finGraph x.finThreshold x.k ↔
      HasAllowedHarmlessSet x.finGraph allowed (List.replicate n true) caps x.k := by
  classical
  intro n adj allowed caps
  have hall_eq : ∀ i : Fin n, allowed.getD i.val false = true ↔
      ∀ j : Fin n, x.finGraph.Adj i j → 2 ≤ x.finThreshold j := by
    intro i
    simp only [allowed, computeAllowed, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range i.isLt, Option.map_some, Option.getD_some, List.all_eq_true,
      List.mem_range, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq]
    constructor
    · intro h j hadj
      have hj := h j.val j.isLt
      rw [adjAt_buildAdjMat x i j, decide_eq_true hadj] at hj
      rcases hj with hfalse | hge
      · contradiction
      · exact hge
    · intro h j hj
      rw [adjAt_buildAdjMat x i ⟨j, hj⟩]
      by_cases hadj : x.finGraph.Adj i ⟨j, hj⟩
      · exact Or.inr (h ⟨j, hj⟩ hadj)
      · exact Or.inl (decide_eq_false hadj)
  constructor
  · rintro ⟨S, hS, hcard⟩
    by_cases hk : S.card ≤ x.k
    · refine ⟨S, fun i hi ↦ ⟨by
          simp only [List.getD_eq_getElem?_getD, List.getElem?_replicate]
          split_ifs with hlt
          · rfl
          · exact absurd i.isLt hlt, ?_⟩, fun v _ ↦ ?_, hcard⟩
      · rw [hall_eq]
        intro j hadj
        by_contra hlt
        have h1 := (hvalid j).1
        have hlt2 : x.finThreshold j = 1 := by omega
        have hj := hS j
        rw [degIn_eq_card_filter, hlt2] at hj
        have hmem : i ∈ S.filter (x.finGraph.Adj j) := Finset.mem_filter.mpr ⟨hi, hadj.symm⟩
        have hpos := Finset.card_pos.mpr ⟨i, hmem⟩
        omega
      · simp only [caps]
        have hdeg : degIn x.finGraph S v ≤ S.card := by
          rw [degIn_eq_card_filter]
          exact Finset.card_filter_le _ _
        have hlt1 := hS v
        omega
    · obtain ⟨S', hS'_sub, hS'_card⟩ := Finset.exists_subset_card_eq (by omega : x.k ≤ S.card)
      have hS' : IsHarmlessSet x.finGraph x.finThreshold S' := hS.subset hS'_sub
      refine ⟨S', fun i hi ↦ ⟨by
          simp only [List.getD_eq_getElem?_getD, List.getElem?_replicate]
          split_ifs with hlt
          · rfl
          · exact absurd i.isLt hlt, ?_⟩,
        fun v _ ↦ ?_, hS'_card.ge⟩
      · rw [hall_eq]
        intro j hadj
        by_contra hlt
        have h1 := (hvalid j).1
        have hlt2 : x.finThreshold j = 1 := by omega
        have hj := hS' j
        rw [degIn_eq_card_filter, hlt2] at hj
        have hmem : i ∈ S'.filter (x.finGraph.Adj j) := Finset.mem_filter.mpr ⟨hi, hadj.symm⟩
        have hpos := Finset.card_pos.mpr ⟨i, hmem⟩
        omega
      · simp only [caps]
        have hdeg : degIn x.finGraph S' v ≤ S'.card := by
          rw [degIn_eq_card_filter]
          exact Finset.card_filter_le _ _
        have hlt1 := hS' v
        omega
  · rintro ⟨S, _, hdeg, hcard⟩
    refine ⟨S, fun v ↦ ?_, hcard⟩
    have hv := hdeg v (by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_replicate]
      split_ifs with hlt
      · rfl
      · exact absurd v.isLt hlt)
    exact lt_of_lt_of_le hv (min_le_left _ _)

lemma redStep_iff {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (adj : List (List Bool)) (hadj : ∀ i j : Fin n, adjAt adj i.val j.val = decide (G.Adj i j))
    (allowed active : List Bool) (caps : Fin n → ℕ) (hcaps : ∀ i : Fin n, 1 ≤ caps i) (k : ℕ) :
    HasAllowedHarmlessSet G allowed active caps k ↔
      HasAllowedHarmlessSet G allowed (redStep n adj allowed active) caps k := by
  have hstep_eq : ∀ i : Fin n, (redStep n adj allowed active).getD i.val false = true ↔
      active.getD i.val false = true ∧
        (allowed.getD i.val false = true ∨
          ∃ j : Fin n, active.getD j.val false = true ∧ G.Adj i j ∧
            allowed.getD j.val false = true) := by
    intro i
    simp only [redStep, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range i.isLt, Option.map_some, Option.getD_some, Bool.and_eq_true,
      Bool.or_eq_true, List.any_eq_true, List.mem_range]
    constructor
    · rintro ⟨ha, hal | ⟨j, hj, hb1, hb2⟩⟩
      · exact ⟨ha, Or.inl hal⟩
      · rw [hadj i ⟨j, hj⟩, decide_eq_true_eq] at hb1
        exact ⟨ha, Or.inr ⟨⟨j, hj⟩, hb1.1, hb1.2, hb2⟩⟩
    · rintro ⟨ha, hal | ⟨j, hj, hij, halj⟩⟩
      · exact ⟨ha, Or.inl hal⟩
      · refine ⟨ha, Or.inr ⟨j.val, j.isLt, ⟨⟨hj, ?_⟩, halj⟩⟩⟩
        rw [hadj i j, decide_eq_true hij]
  constructor
  · rintro ⟨S, hS, hdeg, hcard⟩
    refine ⟨S, fun i hi ↦ ⟨(hstep_eq i).mpr ⟨(hS i hi).1, Or.inl (hS i hi).2⟩, (hS i hi).2⟩,
      fun v hv ↦ hdeg v (redStep_subset adj allowed active v hv), hcard⟩
  · rintro ⟨S, hS, hdeg, hcard⟩
    refine ⟨S, fun i hi ↦ ?_, fun v hv ↦ ?_, hcard⟩
    · have h1 := hS i hi
      exact ⟨redStep_subset adj allowed active i h1.1, h1.2⟩
    · by_cases hv' : (redStep n adj allowed active).getD v.val false = true
      · exact hdeg v hv'
      · have hnot : ¬ (allowed.getD v.val false = true ∨
            ∃ j : Fin n, active.getD j.val false = true ∧ G.Adj v j ∧
              allowed.getD j.val false = true) := by
          intro hor; exact hv' ((hstep_eq v).mpr ⟨hv, hor⟩)
        have hzero : degIn G S v = 0 := by
          rw [degIn_eq_card_filter, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro j hj hvj
          apply hnot
          right
          have h1 := hS j hj
          exact ⟨j, redStep_subset adj allowed active j h1.1, hvj, h1.2⟩
        rw [hzero]
        exact hcaps v

theorem reduceActive_iff {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (adj : List (List Bool)) (hadj : ∀ i j : Fin n, adjAt adj i.val j.val = decide (G.Adj i j))
    (allowed : List Bool) (caps : Fin n → ℕ) (hcaps : ∀ i : Fin n, 1 ≤ caps i) (k : ℕ) :
    HasAllowedHarmlessSet G allowed (List.replicate n true) caps k ↔
      HasAllowedHarmlessSet G allowed (reduceActive n adj allowed) caps k := by
  unfold reduceActive
  suffices h : ∀ (l : List ℕ) (init : List Bool),
      HasAllowedHarmlessSet G allowed init caps k ↔
        HasAllowedHarmlessSet G allowed (l.foldl (fun act _ ↦ redStep n adj allowed act) init)
          caps k from
    h (List.range n) (List.replicate n true)
  intro l
  induction l with
  | nil => intro init; rfl
  | cons _ t ih =>
    intro init
    exact (redStep_iff G adj hadj allowed init caps hcaps k).trans (ih _)

private lemma count_true_redStep_le (n : ℕ) (adj : List (List Bool)) (allowed act : List Bool) :
    (List.range n).countP (fun i ↦ (redStep n adj allowed act).getD i false) ≤
      (List.range n).countP (fun i ↦ act.getD i false) := by
  rw [List.countP_eq_length_filter, List.countP_eq_length_filter]
  have hsub : (List.range n).filter (fun i ↦ (redStep n adj allowed act).getD i false) ⊆
      (List.range n).filter (fun i ↦ act.getD i false) := by
    intro i hi
    rw [List.mem_filter, List.mem_range] at hi ⊢
    exact ⟨hi.1, redStep_subset adj allowed act ⟨i, hi.1⟩ hi.2⟩
  exact (List.Nodup.filter _ List.nodup_range).length_le_of_subset hsub

lemma redStep_reduceActive_eq (n : ℕ) (adj : List (List Bool)) (allowed : List Bool) :
    redStep n adj allowed (reduceActive n adj allowed) = reduceActive n adj allowed := by
  let f := redStep n adj allowed
  let act0 := List.replicate n true
  have hfold_eq : ∀ (l : List ℕ) (init : List Bool),
      l.foldl (fun act _ ↦ f act) init = f^[l.length] init := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons _ t ih =>
      intro init
      simp only [List.foldl_cons, List.length_cons, Function.iterate_succ_apply]
      exact ih (f init)
  have hred : reduceActive n adj allowed = f^[n] act0 := by
    unfold reduceActive
    rw [hfold_eq, List.length_range]
  have hcnt0 : (List.range n).countP (fun i ↦ act0.getD i false) = n := by
    rw [List.countP_eq_length_filter]
    have hf : (List.range n).filter (fun i ↦ act0.getD i false) = List.range n := by
      rw [List.filter_eq_self]
      intro i hi
      rw [List.mem_range] at hi
      simp [act0, List.getD_eq_getElem?_getD, hi]
    rw [hf, List.length_range]
  have hstable : ∃ m ≤ n, f (f^[m] act0) = f^[m] act0 := by
    by_contra hno
    push Not at hno
    have hdec : ∀ m ≤ n, (List.range n).countP (fun i ↦ (f^[m] act0).getD i false) ≤ n - m := by
      intro m hm
      induction m with
      | zero => rw [Function.iterate_zero_apply, hcnt0]; omega
      | succ m ih =>
        have hlt_step : (List.range n).countP (fun i ↦ (f^[m + 1] act0).getD i false) <
            (List.range n).countP (fun i ↦ (f^[m] act0).getD i false) := by
          rw [Function.iterate_succ_apply', List.countP_eq_length_filter,
            List.countP_eq_length_filter,
            ← List.toFinset_card_of_nodup (List.nodup_range.filter _),
            ← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
          have hsub : ((List.range n).filter (fun i ↦ (f (f^[m] act0)).getD i false)).toFinset ⊆
              ((List.range n).filter (fun i ↦ (f^[m] act0).getD i false)).toFinset := by
            intro i hi
            rw [List.mem_toFinset, List.mem_filter, List.mem_range] at hi ⊢
            exact ⟨hi.1, redStep_subset adj allowed (f^[m] act0) ⟨i, hi.1⟩ hi.2⟩
          have hneq : ((List.range n).filter (fun i ↦ (f (f^[m] act0)).getD i false)).toFinset ≠
              ((List.range n).filter (fun i ↦ (f^[m] act0).getD i false)).toFinset := by
            intro heq
            apply hno m (by omega)
            refine List.ext_getElem ?_ fun i hi1 hi2 ↦ ?_
            · have hlm : (f^[m] act0).length = n := by
                cases m with
                | zero => simp [act0]
                | succ m' => rw [Function.iterate_succ_apply']; exact redStep_length _ _ _ _
              rw [redStep_length, hlm]
            · have hi_lt : i < n := by rwa [redStep_length] at hi1
              have hmem_iff : (f (f^[m] act0))[i] = true ↔ (f^[m] act0)[i] = true := by
                have hm1 := Finset.ext_iff.mp heq i
                simp only [List.mem_toFinset, List.mem_filter, List.mem_range, hi_lt, true_and,
                  List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi1,
                  List.getElem?_eq_getElem hi2, Option.getD_some] at hm1
                exact hm1
              cases h1 : (f (f^[m] act0))[i] <;> cases h2 : (f^[m] act0)[i] <;> simp_all
          exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hneq⟩)
        have ih' := ih (by omega)
        omega
    have hm := hdec n le_rfl
    rw [Nat.sub_self] at hm
    have hneq_n : f (f^[n] act0) ≠ f^[n] act0 := hno n le_rfl
    have hcnt0' : (List.range n).countP (fun i ↦ (f^[n] act0).getD i false) = 0 := by omega
    have hall_f : ∀ i ∈ List.range n, (f^[n] act0).getD i false = false := by
      intro i hi
      by_contra hne
      have ht : (f^[n] act0).getD i false = true := Bool.eq_true_of_not_eq_false hne
      have hpos : 0 < (List.range n).countP (fun j ↦ (f^[n] act0).getD j false) := by
        rw [List.countP_pos_iff]
        exact ⟨i, hi, ht⟩
      omega
    apply hneq_n
    refine List.ext_getElem ?_ fun i hi1 hi2 ↦ ?_
    · rw [redStep_length, ← hred, reduceActive_length]
    · have hi_lt : i < n := by rwa [redStep_length] at hi1
      have hfalse2 : (f^[n] act0)[i] = false := by
        have := hall_f i (List.mem_range.mpr hi_lt)
        simpa [List.getD_eq_getElem?_getD, hi2] using this
      have hfalse1 : (f (f^[n] act0))[i] = false := by
        by_contra ht1
        have ht1' : (f (f^[n] act0)).getD i false = true := by
          simpa [List.getD_eq_getElem?_getD, hi1] using Bool.eq_true_of_not_eq_false ht1
        have hsub := redStep_subset adj allowed (f^[n] act0) ⟨i, hi_lt⟩ ht1'
        have ht2 : (f^[n] act0)[i] = true := by
          simpa [List.getD_eq_getElem?_getD, hi2] using hsub
        rw [hfalse2] at ht2; contradiction
      rw [hfalse1, hfalse2]
  obtain ⟨m, hm, hfix⟩ := hstable
  have hadd : ∀ r : ℕ, f^[m + r] act0 = f^[m] act0 := fun r ↦ by
    induction r with
    | zero => rfl
    | succ r ih => rw [← Nat.add_assoc, Function.iterate_succ_apply', ih, hfix]
  have hn_eq : n = m + (n - m) := by omega
  conv_rhs => rw [hred, hn_eq, hadd]
  conv_lhs => arg 4; rw [hred, hn_eq, hadd]
  exact hfix

theorem every_active_green_or_adj_green {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (adj : List (List Bool)) (hadj : ∀ i j : Fin n, adjAt adj i.val j.val = decide (G.Adj i j))
    (allowed : List Bool) :
    let act := reduceActive n adj allowed
    ∀ v : Fin n, act.getD v.val false = true →
      allowed.getD v.val false = true ∨
        ∃ u : Fin n, act.getD u.val false = true ∧ G.Adj v u ∧ allowed.getD u.val false = true := by
  intro act v hv
  have hfix := redStep_reduceActive_eq n adj allowed
  have hv' : (redStep n adj allowed act).getD v.val false = true := by rwa [hfix]
  simp only [redStep, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range v.isLt, Option.map_some, Option.getD_some, Bool.and_eq_true,
    Bool.or_eq_true, List.any_eq_true, List.mem_range] at hv'
  rcases hv'.2 with hal | ⟨j, hj, hb1, hb2⟩
  · exact Or.inl hal
  · rw [hadj v ⟨j, hj⟩, decide_eq_true_eq] at hb1
    exact Or.inr ⟨⟨j, hj⟩, hb1.1, hb1.2, hb2⟩

end RepairedReduction1

/-! ### Part 3: BFS Distance Matrix and Reduction Rule 2 -/

section BFSDistanceAndReduction2

/-- One relaxation round updating shortest distances on active vertices. -/
@[expose] def relaxDistStep (n : ℕ) (adj : List (List Bool)) (active : List Bool)
    (d : List ℕ) : List ℕ :=
  (List.range n).map fun v ↦
    if !active.getD v false then n + 1
    else
      let cur := d.getD v (n + 1)
      (List.range n).foldl (fun best u ↦
        if active.getD u false && adjAt adj u v then min best (d.getD u (n + 1) + 1) else best)
        cur

/-- Distance array from source `s` in the active subgraph via `n` relaxation steps (unweighted BFS
depth `≤ n`, or `n + 1` if unreachable). -/
@[expose] def bfsDistFrom (n : ℕ) (adj : List (List Bool)) (active : List Bool) (s : ℕ) :
    List ℕ :=
  let init := (List.range n).map fun i ↦ if i == s then 0 else n + 1
  (List.range n).foldl (fun d _ ↦ relaxDistStep n adj active d) init

/-- Check whether any pair `(s, t)` of active vertices satisfies `6 * k ≤ dist(s, t) ≤ n`. -/
@[expose] def hasFarActivePair (n : ℕ) (adj : List (List Bool)) (active : List Bool)
    (k : ℕ) : Bool :=
  (List.range n).any fun s ↦
    active.getD s false &&
      let ds := bfsDistFrom n adj active s
      (List.range n).any fun t ↦
        active.getD t false &&
          let dist_st := ds.getD t (n + 1)
          decide (dist_st ≤ n) && decide (6 * k ≤ dist_st)

private lemma foldl_min_step_le {l : List ℕ} {f : ℕ → Bool} {g : ℕ → ℕ} {init : ℕ} :
    l.foldl (fun best u ↦ if f u then min best (g u) else best) init ≤ init ∧
    ∀ u ∈ l, f u = true →
      l.foldl (fun best u ↦ if f u then min best (g u) else best) init ≤ g u := by
  induction l generalizing init with
  | nil => exact ⟨le_rfl, fun _ h ↦ by simp at h⟩
  | cons a t ih =>
    simp only [List.foldl_cons, List.mem_cons]
    by_cases ha : f a = true
    · simp only [ha, ↓reduceIte]
      have iht := @ih (min init (g a))
      refine ⟨iht.1.trans (min_le_left _ _), ?_⟩
      rintro u (rfl | hu) hfu
      · exact iht.1.trans (min_le_right _ _)
      · exact iht.2 u hu hfu
    · have haf : f a = false := Bool.eq_false_of_not_eq_true ha
      simp only [haf, Bool.false_eq_true, ↓reduceIte]
      have iht := @ih init
      refine ⟨iht.1, ?_⟩
      rintro u (rfl | hu) hfu
      · exact absurd hfu ha
      · exact iht.2 u hu hfu

private lemma foldl_min_step_eq_or {l : List ℕ} {f : ℕ → Bool} {g : ℕ → ℕ} {init : ℕ} :
    l.foldl (fun best u ↦ if f u then min best (g u) else best) init = init ∨
      ∃ u ∈ l, f u = true ∧
        l.foldl (fun best u ↦ if f u then min best (g u) else best) init = g u := by
  induction l generalizing init with
  | nil => left; rfl
  | cons a t ih =>
    simp only [List.foldl_cons, List.mem_cons]
    by_cases ha : f a = true
    · simp only [ha, ↓reduceIte]
      rcases @ih (min init (g a)) with h | ⟨u, hu, hfu, heq⟩
      · rw [h]
        rcases min_cases init (g a) with ⟨hm, _⟩ | ⟨hm, _⟩
        · left; exact hm
        · right; exact ⟨a, Or.inl rfl, ha, hm⟩
      · right; exact ⟨u, Or.inr hu, hfu, heq⟩
    · have haf : f a = false := Bool.eq_false_of_not_eq_true ha
      simp only [haf, Bool.false_eq_true, ↓reduceIte]
      rcases @ih init with h | ⟨u, hu, hfu, heq⟩
      · left; exact h
      · right; exact ⟨u, Or.inr hu, hfu, heq⟩

theorem bfsDistFrom_spec {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (adj : List (List Bool)) (hadj : ∀ i j : Fin n, adjAt adj i.val j.val = decide (G.Adj i j))
    (active : List Bool) (s : {i : Fin n // active.getD i.val false = true}) :
    let GS := G.induce {i : Fin n | active.getD i.val false = true}
    ∀ (t : {i : Fin n // active.getD i.val false = true}),
      ((bfsDistFrom n adj active s.1.val).getD t.1.val (n + 1) ≤ n ↔ GS.Reachable s t) ∧
      (GS.Reachable s t →
        (bfsDistFrom n adj active s.1.val).getD t.1.val (n + 1) = GS.dist s t) := by
  classical
  intro GS
  have hfold_eq : ∀ (l : List ℕ) (init : List ℕ),
      l.foldl (fun d _ ↦ relaxDistStep n adj active d) init =
        (relaxDistStep n adj active)^[l.length] init := by
    intro l; induction l with
    | nil => intro _; rfl
    | cons _ t ih =>
      intro init; simp only [List.foldl_cons, List.length_cons, Function.iterate_succ_apply]
      exact ih _
  let step := relaxDistStep n adj active
  let d0 := (List.range n).map fun i ↦ if i == s.1.val then 0 else n + 1
  have hbfs_eq : bfsDistFrom n adj active s.1.val = step^[n] d0 := by
    unfold bfsDistFrom; rw [hfold_eq, List.length_range]
  have hinv : ∀ (m : ℕ) (t : {i : Fin n // active.getD i.val false = true}),
      ((step^[m] d0).getD t.1.val (n + 1) ≤ n + 1) ∧
      (∀ len ≤ m, ∀ w : GS.Walk s t, w.length = len →
        (step^[m] d0).getD t.1.val (n + 1) ≤ len) ∧
      ((step^[m] d0).getD t.1.val (n + 1) ≤ n →
        ∃ w : GS.Walk s t, w.length ≤ (step^[m] d0).getD t.1.val (n + 1)) := by
    intro m
    induction m with
    | zero =>
      intro t
      have hget : (step^[0] d0).getD t.1.val (n + 1) =
          if t.1.val == s.1.val then 0 else n + 1 := by
        simp [d0, List.getD_eq_getElem?_getD, t.1.isLt]
      refine ⟨by rw [hget]; split_ifs <;> omega, ?_, ?_⟩
      · intro len hlen w hw_len
        have hl0 : len = 0 := by omega
        subst hl0
        have hw0 : w.length = 0 := hw_len
        cases w with
        | nil => rw [hget]; simp
        | cons _ _ => simp at hw0
      · intro hle
        rw [hget] at hle
        by_cases hts : t.1.val = s.1.val
        · have heq : s = t := Subtype.ext (Fin.ext hts.symm)
          subst heq
          exact ⟨.nil, by simp⟩
        · have hb : (t.1.val == s.1.val) = false := beq_false_of_ne hts
          simp [hb] at hle
    | succ m ih =>
      intro t
      have ht_act : active.getD t.1.val false = true := t.2
      have hstep_val : (step^[m + 1] d0).getD t.1.val (n + 1) =
          (List.range n).foldl (fun best u ↦
            if active.getD u false && adjAt adj u t.1.val then
              min best ((step^[m] d0).getD u (n + 1) + 1)
            else best) ((step^[m] d0).getD t.1.val (n + 1)) := by
        rw [Function.iterate_succ_apply']
        simp only [step, relaxDistStep, List.getD_eq_getElem?_getD, List.getElem?_map,
          List.getElem?_range t.1.isLt, Option.map_some, Option.getD_some]
        rw [List.getD_eq_getElem?_getD] at ht_act
        rw [ht_act]
        rfl
      refine ⟨hstep_val ▸ (foldl_min_step_le.1).trans (ih t).1, ?_, ?_⟩
      · intro len hlen w hw_len
        rw [hstep_val]
        by_cases hlen_m : len ≤ m
        · exact foldl_min_step_le.1.trans ((ih t).2.1 len hlen_m w hw_len)
        · have hlen_eq : len = m + 1 := by omega
          cases hw_rev : w.reverse with
          | nil =>
            have : w.length = 0 := by rw [← Walk.length_reverse, hw_rev, Walk.length_nil]
            omega
          | @cons _ u _ htu qrev =>
            have hq_len : qrev.reverse.length = m := by
              have h1 := Walk.length_reverse w
              rw [hw_rev, Walk.length_cons] at h1
              rw [Walk.length_reverse]
              omega
            have hu_lt : u.1.val ∈ List.range n := List.mem_range.mpr u.1.isLt
            have hf_u : (active.getD u.1.val false && adjAt adj u.1.val t.1.val) = true := by
              have hadj_ut : G.Adj u.1 t.1 := htu.symm
              rw [Bool.and_eq_true, hadj u.1 t.1]
              exact ⟨u.2, decide_eq_true hadj_ut⟩
            have hstep_u :=
              (foldl_min_step_le (l := List.range n)
                (f := fun u ↦ active.getD u false && adjAt adj u t.1.val)
                (g := fun u ↦ (step^[m] d0).getD u (n + 1) + 1)
                (init := (step^[m] d0).getD t.1.val (n + 1))).2
                u.1.val hu_lt hf_u
            have ihu := (ih u).2.1 m le_rfl qrev.reverse hq_len
            omega
      · intro hle
        rw [hstep_val] at hle ⊢
        rcases foldl_min_step_eq_or with heq | ⟨u, hu_mem, hfu, heq⟩
        · rw [heq] at hle ⊢
          exact (ih t).2.2 hle
        · rw [heq] at hle ⊢
          rw [List.mem_range] at hu_mem
          rw [Bool.and_eq_true] at hfu
          obtain ⟨hu_act, hu_adj⟩ := hfu
          let u' : {i : Fin n // active.getD i.val false = true} := ⟨⟨u, hu_mem⟩, hu_act⟩
          have hadj_ut : GS.Adj u' t := by
            rw [hadj u'.1 t.1, decide_eq_true_eq] at hu_adj; exact hu_adj
          have hu_le : (step^[m] d0).getD u'.1.val (n + 1) ≤ n := by
            change (step^[m] d0).getD u (n + 1) ≤ n; omega
          obtain ⟨q, hq_len⟩ := (ih u').2.2 hu_le
          exact ⟨q.concat hadj_ut, by simpa using Nat.succ_le_succ hq_len⟩
  intro t
  rw [hbfs_eq]
  have hn_inv := hinv n t
  constructor
  · constructor
    · intro hle
      obtain ⟨w, _⟩ := hn_inv.2.2 hle
      exact ⟨w⟩
    · intro hreach
      obtain ⟨p, hp, hplen⟩ := hreach.exists_path_of_dist
      have hlen_lt : p.length + 1 ≤ n := by
        have hnd : p.support.Nodup := hp.support_nodup
        have hcard : p.support.length ≤ Fintype.card {i : Fin n // active.getD i.val false =
          true} :=
          hnd.length_le_card
        have hsub : Fintype.card {i : Fin n // active.getD i.val false = true} ≤ n :=
          (Fintype.card_subtype_le _).trans (by simp)
        rw [Walk.length_support] at hcard
        omega
      have hle_len := hn_inv.2.1 p.length (by omega) p rfl
      omega
  · intro hreach
    obtain ⟨p, hp, hplen⟩ := hreach.exists_path_of_dist
    have hlen_lt : p.length + 1 ≤ n := by
      have hnd : p.support.Nodup := hp.support_nodup
      have hcard : p.support.length ≤ Fintype.card {i : Fin n // active.getD i.val false = true} :=
        hnd.length_le_card
      have hsub : Fintype.card {i : Fin n // active.getD i.val false = true} ≤ n :=
        (Fintype.card_subtype_le _).trans (by simp)
      rw [Walk.length_support] at hcard
      omega
    have hle1 : (step^[n] d0).getD t.1.val (n + 1) ≤ GS.dist s t := by
      rw [← hplen]; exact hn_inv.2.1 p.length (by omega) p rfl
    have hle2 : GS.dist s t ≤ (step^[n] d0).getD t.1.val (n + 1) := by
      obtain ⟨w, hw⟩ := hn_inv.2.2 (by omega)
      exact (GS.dist_le w).trans hw
    omega

theorem hasFarActivePair_iff {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (adj : List (List Bool)) (hadj : ∀ i j : Fin n, adjAt adj i.val j.val = decide (G.Adj i j))
    (active : List Bool) (k : ℕ) :
    let GS := G.induce {i : Fin n | active.getD i.val false = true}
    hasFarActivePair n adj active k = true ↔
      ∃ s t : {i : Fin n // active.getD i.val false = true},
        GS.Reachable s t ∧ 6 * k ≤ GS.dist s t := by
  intro GS
  simp only [hasFarActivePair, List.any_eq_true, List.mem_range, Bool.and_eq_true,
    decide_eq_true_eq]
  constructor
  · rintro ⟨s, hs, hs_act, t, ht, ht_act, hle, hfar⟩
    let s' : {i : Fin n // active.getD i.val false = true} := ⟨⟨s, hs⟩, hs_act⟩
    let t' : {i : Fin n // active.getD i.val false = true} := ⟨⟨t, ht⟩, ht_act⟩
    have hsp := bfsDistFrom_spec G adj hadj active s' t'
    have hreach : GS.Reachable s' t' := hsp.1.mp hle
    exact ⟨s', t', hreach, (hsp.2 hreach) ▸ hfar⟩
  · rintro ⟨s', t', hreach, hfar⟩
    have hsp := bfsDistFrom_spec G adj hadj active s' t'
    refine ⟨s'.1.val, s'.1.isLt, s'.2, t'.1.val, t'.1.isLt, t'.2,
      hsp.1.mpr hreach, (hsp.2 hreach).symm ▸ hfar⟩

/-- **Reduction Rule 2** (`main.tex:1651–1664`): in the reduced active graph `GS` where every
active vertex is either green (`allowed = true`) or adjacent to an active green vertex, if any
reachable pair `(s, t)` has `GS.dist s t ≥ 6 * k` (`1 ≤ k`), then a harmless set of size `k`
exists. -/
theorem reduction2_yes_of_dist_ge {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (adj : List (List Bool)) (hadj : ∀ i j : Fin n, adjAt adj i.val j.val = decide (G.Adj i j))
    (allowed : List Bool) (caps : Fin n → ℕ)
    (hcaps : ∀ i : Fin n, 1 ≤ caps i)
    (hred : ∀ u v : Fin n, G.Adj u v → caps u ≤ 1 → allowed.getD v.val false = false)
    (k : ℕ) (_hk : 1 ≤ k) :
    let act := reduceActive n adj allowed
    let GS := G.induce {i : Fin n | act.getD i.val false = true}
    (∃ s t : {i : Fin n // act.getD i.val false = true}, GS.Reachable s t ∧ 6 * k ≤ GS.dist s t) →
      HasAllowedHarmlessSet G allowed act caps k := by
  classical
  intro act GS ⟨s, t, hreach, hdist⟩
  obtain ⟨p, _, hp_len⟩ := hreach.exists_path_of_dist
  have hall_green := every_active_green_or_adj_green G adj hadj allowed
  let v_of : Fin k → {i : Fin n // act.getD i.val false = true} := fun i ↦
    p.getVert (6 * i.val)
  have hv_reach : ∀ {u v : {i : Fin n // act.getD i.val false = true}}
      (q : GS.Walk u v) (a : ℕ), GS.Reachable u (q.getVert a) := by
    intro u v q
    induction q with
    | nil => intro _; exact .refl _
    | @cons u w v huw q' ih =>
      intro a
      cases a with
      | zero => exact .refl _
      | succ a => exact huw.reachable.trans (ih a)
  let pick : Fin k → {i : Fin n // act.getD i.val false = true} := fun i ↦
    if h : allowed.getD (v_of i).1.val false = true then v_of i
    else
      let hex : ∃ u : {j : Fin n // act.getD j.val false = true},
          GS.Adj (v_of i) u ∧ allowed.getD u.1.val false = true := by
        obtain ⟨u, hu_act, hu_adj, hu_al⟩ := (hall_green (v_of i).1 (v_of i).2).resolve_left h
        exact ⟨⟨u, hu_act⟩, hu_adj, hu_al⟩
      hex.choose
  have hpick_al : ∀ i : Fin k, allowed.getD (pick i).1.val false = true := fun i ↦ by
    dsimp only [pick]
    split_ifs with h
    · exact h
    · have hex : ∃ u : {j : Fin n // act.getD j.val false = true},
          GS.Adj (v_of i) u ∧ allowed.getD u.1.val false = true := by
        obtain ⟨u, hu1, hu2, hu3⟩ := (hall_green (v_of i).1 (v_of i).2).resolve_left h
        exact ⟨⟨u, hu1⟩, hu2, hu3⟩
      exact hex.choose_spec.2
  have hpick_reach : ∀ i : Fin k, GS.Reachable (v_of i) (pick i) := fun i ↦ by
    dsimp only [pick]
    split_ifs with h
    · exact .refl _
    · have hex : ∃ u : {j : Fin n // act.getD j.val false = true},
          GS.Adj (v_of i) u ∧ allowed.getD u.1.val false = true := by
        obtain ⟨u, hu1, hu2, hu3⟩ := (hall_green (v_of i).1 (v_of i).2).resolve_left h
        exact ⟨⟨u, hu1⟩, hu2, hu3⟩
      exact hex.choose_spec.1.reachable
  have hpick_dist1 : ∀ i : Fin k, GS.dist (v_of i) (pick i) ≤ 1 := fun i ↦ by
    dsimp only [pick]
    split_ifs with h
    · simp
    · have hex : ∃ u : {j : Fin n // act.getD j.val false = true},
          GS.Adj (v_of i) u ∧ allowed.getD u.1.val false = true := by
        obtain ⟨u, hu1, hu2, hu3⟩ := (hall_green (v_of i).1 (v_of i).2).resolve_left h
        exact ⟨⟨u, hu1⟩, hu2, hu3⟩
      have hadj_g : GS.Adj (v_of i) hex.choose := hex.choose_spec.1
      rw [GS.dist_eq_one_iff_adj.mpr hadj_g]
  have hgetVert_dist_start : ∀ {u v : {i : Fin n // act.getD i.val false = true}}
      (q : GS.Walk u v) (a : ℕ), GS.dist u (q.getVert a) ≤ a := by
    intro u v q
    induction q with
    | nil => intro a; simp
    | @cons u w v huw q' ih =>
      intro a
      cases a with
      | zero => simp
      | succ a =>
        change GS.dist u (q'.getVert a) ≤ a + 1
        have h1 : GS.dist u w ≤ 1 := by rw [GS.dist_eq_one_iff_adj.mpr huw]
        have htri := huw.reachable.dist_triangle_left (q'.getVert a)
        exact htri.trans ((Nat.add_le_add h1 (ih a)).trans_eq (Nat.add_comm 1 a))
  have hgetVert_dist_end : ∀ {u v : {i : Fin n // act.getD i.val false = true}}
      (q : GS.Walk u v) (a : ℕ), a ≤ q.length → GS.dist (q.getVert a) v ≤ q.length - a := by
    intro u v q
    induction q with
    | nil => intro a ha; simp only [Walk.length_nil, Nat.le_zero] at ha; subst ha; simp
    | @cons u w v huw q' ih =>
      intro a ha
      cases a with
      | zero =>
        simp only [Walk.getVert_zero, Nat.sub_zero]
        exact GS.dist_le (Walk.cons huw q')
      | succ a =>
        simp only [Walk.length_cons] at ha ⊢
        simpa [Nat.succ_sub_succ_eq_sub] using ih a (by omega)
  have hv_dist : ∀ i j : Fin k, i.val < j.val →
      6 * (j.val - i.val) ≤ GS.dist (v_of i) (v_of j) := by
    intro i j hij
    have hjl : 6 * j.val ≤ p.length := by have := j.isLt; omega
    have h1 : GS.dist s (v_of i) ≤ 6 * i.val := hgetVert_dist_start p (6 * i.val)
    have h2 : GS.dist (v_of j) t ≤ p.length - 6 * j.val := hgetVert_dist_end p (6 * j.val) hjl
    have htri1 := (hv_reach p (6 * i.val)).dist_triangle_left t
    have htri2 :=
      ((hv_reach p (6 * i.val)).symm.trans (hv_reach p (6 * j.val))).dist_triangle_left t
    change GS.dist s t ≤ GS.dist s (v_of i) + GS.dist (v_of i) t at htri1
    change GS.dist (v_of i) t ≤ GS.dist (v_of i) (v_of j) + GS.dist (v_of j) t at htri2
    omega
  have hpick_dist : ∀ i j : Fin k, i ≠ j → 4 ≤ GS.dist (pick i) (pick j) := by
    intro i j hne
    have hval_ne : i.val ≠ j.val := fun h ↦ hne (Fin.ext h)
    rcases lt_or_gt_of_ne hval_ne with hij | hji
    · have hvij := hv_dist i j hij
      have htri1 := (hpick_reach i).dist_triangle_left (v_of j)
      have htri2 := ((hpick_reach i).symm.trans
        ((hv_reach p (6 * i.val)).symm.trans (hv_reach p (6 * j.val)))).dist_triangle_left
        (pick j)
      have htri3 := (hpick_reach j).symm.dist_triangle_right (pick i)
      have hd1 := hpick_dist1 i
      have hd2 := hpick_dist1 j
      rw [SimpleGraph.dist_comm (G := GS) (u := pick j) (v := v_of j)] at htri3
      omega
    · have hvji := hv_dist j i hji
      have htri1 := (hpick_reach j).dist_triangle_left (v_of i)
      have htri2 := ((hpick_reach j).symm.trans
        ((hv_reach p (6 * j.val)).symm.trans (hv_reach p (6 * i.val)))).dist_triangle_left
        (pick i)
      have htri3 := (hpick_reach i).symm.dist_triangle_right (pick j)
      have hd1 := hpick_dist1 i
      have hd2 := hpick_dist1 j
      rw [SimpleGraph.dist_comm (G := GS) (u := pick i) (v := v_of i)] at htri3
      rw [SimpleGraph.dist_comm (G := GS) (u := pick j) (v := pick i)] at htri2 htri3
      omega
  have hpick_inj : Function.Injective pick := by
    intro i j heq
    by_contra hne
    have h4 := hpick_dist i j hne
    rw [heq, GS.dist_self] at h4
    omega
  let S : Finset (Fin n) := Finset.univ.image (fun i : Fin k ↦ (pick i).1)
  refine ⟨S, fun v hv ↦ ?_, fun v hv_act ↦ ?_, ?_⟩
  · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
    exact ⟨(pick i).2, hpick_al i⟩
  · by_cases hcap1 : caps v ≤ 1
    · have hzero : degIn G S v = 0 := by
        rw [degIn_eq_card_filter, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro w hw hadj_vw
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hw
        have hfalse := hred v (pick i).1 hadj_vw hcap1
        have htrue := hpick_al i
        rw [hfalse] at htrue
        contradiction
      rw [hzero]
      exact hcaps v
    · have hle1 : degIn G S v ≤ 1 := by
        rw [degIn_eq_card_filter]
        by_contra hgt
        have h2 : 1 < (S.filter (G.Adj v)).card := by omega
        obtain ⟨w₁, hw1, w₂, hw2, hne_w⟩ := Finset.one_lt_card.mp h2
        rw [Finset.mem_filter, Finset.mem_image] at hw1 hw2
        obtain ⟨⟨i₁, _, rfl⟩, hadj1⟩ := hw1
        obtain ⟨⟨i₂, _, rfl⟩, hadj2⟩ := hw2
        have hne_i : i₁ ≠ i₂ := fun h ↦ hne_w (by subst h; rfl)
        let v' : {i : Fin n // act.getD i.val false = true} := ⟨v, hv_act⟩
        have hadj1' : GS.Adj (pick i₁) v' := hadj1.symm
        have hadj2' : GS.Adj v' (pick i₂) := hadj2
        have hd1 : GS.dist (pick i₁) v' ≤ 1 := by rw [GS.dist_eq_one_iff_adj.mpr hadj1']
        have hd2 : GS.dist v' (pick i₂) ≤ 1 := by rw [GS.dist_eq_one_iff_adj.mpr hadj2']
        have htri := hadj1'.reachable.dist_triangle_left (pick i₂)
        have h4 := hpick_dist i₁ i₂ hne_i
        omega
      omega
  · rw [Finset.card_image_of_injective _ (fun i j h ↦ hpick_inj (Subtype.ext h)), Finset.card_fin]

end BFSDistanceAndReduction2

/-! ### Part 4: Polynomial-Time Computability of Reduction 1 and BFS Distance Checks -/

section PolyTimeReductions

theorem computableInPolyTime_adjAt :
    ComputableInPolyTime (fun p : (List (List Bool) × ℕ) × ℕ ↦ adjAt p.1.1 p.1.2 p.2)
      (encPair (encPair (encList (encList encBool)) encUnary) encUnary) encBool := by
  unfold adjAt
  let encP := encPair (encList (encList encBool)) encUnary
  have hrows := (fst (encList (encList encBool)) encUnary).comp (fst encP encUnary)
  have hi := (snd (encList (encList encBool)) encUnary).comp (fst encP encUnary)
  have hj := snd encP encUnary
  exact (listGetDWithInput (listGetDWithInput hrows hi []) hj false).of_enc_eq fun _ ↦ rfl

theorem computableInPolyTime_buildAdjMat :
    ComputableInPolyTime buildAdjMat encGraph (encList (encList encBool)) := by
  unfold buildAdjMat
  refine mapWithInput Graph.computableInPolyTime_distinctVertices ?_
  refine mapWithInput (Graph.computableInPolyTime_distinctVertices.comp (fst _ _)) ?_
  have hg := (fst encGraph encNat).comp (fst (encPair encGraph encNat) encNat)
  have hu := (snd encGraph encNat).comp (fst (encPair encGraph encNat) encNat)
  have hv := snd (encPair encGraph encNat) encNat
  exact (Graph.computableInPolyTime_adjBool_comp hg hu hv).of_enc_eq fun _ ↦ rfl

theorem computableInPolyTime_computeAllowed :
    ComputableInPolyTime
      (fun p : (ℕ × List (List Bool)) × List ℕ ↦ computeAllowed p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary (encList (encList encBool))) (encList encNat))
      (encList encBool) := by
  unfold computeAllowed
  let encIn := encPair (encPair encUnary (encList (encList encBool))) (encList encNat)
  have hn : ComputableInPolyTime (fun p : (ℕ × List (List Bool)) × List ℕ ↦ p.1.1)
      encIn encUnary := (fst _ _).comp (fst _ _)
  refine mapWithInput (range.comp hn) ?_
  have houter := fst encIn encUnary
  refine allWithInput (range.comp (hn.comp houter)) ?_
  have hp := fst (encPair encIn encUnary) encUnary
  have hq := (fst encIn encUnary).comp hp
  have hadj : ComputableInPolyTime
      (fun q : (((ℕ × List (List Bool)) × List ℕ) × ℕ) × ℕ ↦
        adjAt q.1.1.1.2 q.1.2 q.2)
      (encPair (encPair encIn encUnary) encUnary) encBool := by
    have hmat := (snd encUnary (encList (encList encBool))).comp
      ((fst (encPair encUnary (encList (encList encBool))) (encList encNat)).comp hq)
    have hi := (snd encIn encUnary).comp hp
    have hj := snd (encPair encIn encUnary) encUnary
    exact computableInPolyTime_adjAt.comp ((hmat.prod hi).prod hj)
  have ht : ComputableInPolyTime
      (fun q : (((ℕ × List (List Bool)) × List ℕ) × ℕ) × ℕ ↦
        decide (2 ≤ q.1.1.2.getD q.2 0))
      (encPair (encPair encIn encUnary) encUnary) encBool := by
    have hths := (snd (encPair encUnary (encList (encList encBool))) (encList encNat)).comp hq
    have hj := snd (encPair encIn encUnary) encUnary
    have htval := listGetDWithInput hths hj 0
    exact (binary_le' (const 2) htval).of_enc_eq fun _ ↦ rfl
  exact (bool_or' (bool_not.comp hadj) ht).of_enc_eq fun _ ↦ rfl

theorem computableInPolyTime_listDegree :
    ComputableInPolyTime
      (fun p : (ℕ × List (List Bool)) × ℕ ↦ listDegree p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary (encList (encList encBool))) encUnary) encUnary := by
  unfold listDegree
  let encIn := encPair (encPair encUnary (encList (encList encBool))) encUnary
  have hn : ComputableInPolyTime (fun p : (ℕ × List (List Bool)) × ℕ ↦ p.1.1)
      encIn encUnary := (fst _ _).comp (fst _ _)
  refine countPWithInput (range.comp hn) ?_
  have hmat :=
    ((snd encUnary (encList (encList encBool))).comp (fst _ _)).comp (fst encIn encUnary)
  have hi := (snd _ _).comp (fst encIn encUnary)
  have hj := snd encIn encUnary
  exact computableInPolyTime_adjAt.comp ((hmat.prod hi).prod hj)

theorem computableInPolyTime_planarValidThresholdsBool :
    ComputableInPolyTime
      (fun p : (ℕ × List (List Bool)) × List ℕ ↦ planarValidThresholdsBool p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary (encList (encList encBool))) (encList encNat)) encBool := by
  unfold planarValidThresholdsBool
  let encIn := encPair (encPair encUnary (encList (encList encBool))) (encList encNat)
  have hn : ComputableInPolyTime (fun p : (ℕ × List (List Bool)) × List ℕ ↦ p.1.1)
      encIn encUnary := (fst _ _).comp (fst _ _)
  refine allWithInput (range.comp hn) ?_
  have hths := (snd (encPair encUnary (encList (encList encBool))) (encList encNat)).comp
    (fst encIn encUnary)
  have hi := snd encIn encUnary
  have hti := listGetDWithInput hths hi 0
  have h1 := (binary_le' (const 1) hti).of_enc_eq fun _ ↦ rfl
  have hd := computableInPolyTime_listDegree.comp
    (((fst (encPair encUnary (encList (encList encBool))) (encList encNat)).comp
      (fst encIn encUnary)).prod hi)
  have h2 := (binary_le' hti (unary_to_binary.comp hd)).of_enc_eq fun _ ↦ rfl
  exact (bool_and' h1 h2).of_enc_eq fun _ ↦ rfl

theorem computableInPolyTime_redStep :
    ComputableInPolyTime
      (fun p : ((ℕ × List (List Bool)) × List Bool) × List Bool ↦
        redStep p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encUnary (encList (encList encBool))) (encList encBool))
        (encList encBool))
      (encList encBool) := by
  unfold redStep
  let encIn :=
    encPair (encPair (encPair encUnary (encList (encList encBool))) (encList encBool))
      (encList encBool)
  have hn : ComputableInPolyTime
      (fun p : ((ℕ × List (List Bool)) × List Bool) × List Bool ↦ p.1.1.1) encIn encUnary :=
    (fst _ _).comp ((fst _ _).comp (fst _ _))
  refine mapWithInput (range.comp hn) ?_
  have hp := fst encIn encUnary
  have hi := snd encIn encUnary
  have hact_i := listGetDWithInput ((snd _ _).comp hp) hi false
  have hal_i := listGetDWithInput ((snd _ _).comp ((fst _ _).comp hp)) hi false
  have hany : ComputableInPolyTime
      (fun q : (((ℕ × List (List Bool)) × List Bool) × List Bool) × ℕ ↦
        (List.range q.1.1.1.1).any fun j ↦
          q.1.2.getD j false && adjAt q.1.1.1.2 q.2 j && q.1.1.2.getD j false)
      (encPair encIn encUnary) encBool := by
    refine anyWithInput (range.comp (hn.comp hp)) ?_
    have hq := fst (encPair encIn encUnary) encUnary
    have hj := snd (encPair encIn encUnary) encUnary
    have hact_j := listGetDWithInput ((snd _ _).comp (hp.comp hq)) hj false
    have hmat := (snd _ _).comp ((fst _ _).comp ((fst _ _).comp (hp.comp hq)))
    have hij := computableInPolyTime_adjAt.comp ((hmat.prod (hi.comp hq)).prod hj)
    have hal_j := listGetDWithInput
      ((snd _ _).comp ((fst _ _).comp (hp.comp hq))) hj false
    exact (bool_and' (bool_and' hact_j hij) hal_j).of_enc_eq fun _ ↦ rfl
  exact (bool_and' hact_i (bool_or' hal_i hany)).of_enc_eq fun _ ↦ rfl

private lemma length_encList_le_const {α : Type} (encA : α ↪ List Bool) (B : ℕ)
    (hB : ∀ a : α, (encA a).length ≤ B) :
    ∀ l : List α, (encList encA l).length ≤ (2 * B + 2) * l.length + 2
  | [] => by simp
  | a :: t => by
    have ih := length_encList_le_const encA B hB t
    have ha := hB a
    rw [encList_cons, List.length_append, length_frame, List.length_cons]
    nlinarith

private lemma length_encList_bool_le (l : List Bool) :
    (encList encBool l).length ≤ 4 * l.length + 2 :=
  length_encList_le_const encBool 1 (fun b ↦ by cases b <;> simp) l

private lemma length_encList_unary_le (l : List ℕ) (B : ℕ) (hB : ∀ a ∈ l, a ≤ B) :
    (encList encUnary l).length ≤ (2 * B + 2) * l.length + 2 := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have hat := ih (fun x hx ↦ hB x (List.mem_cons_of_mem _ hx))
    have ha : a ≤ B := hB a (List.mem_cons_self)
    rw [encList_cons, List.length_append, length_frame, encUnary_apply, List.length_replicate,
      List.length_cons]
    nlinarith

private lemma length_elem_le_encList {α : Type} (encA : α ↪ List Bool) :
    ∀ {l : List α} {i : ℕ} (hi : i < l.length), (encA l[i]).length ≤ (encList encA l).length
  | _ :: _, 0, _ => by
    rw [List.getElem_cons_zero, encList_cons, List.length_append, length_frame]; omega
  | _ :: t, i + 1, hi => by
    have ih := length_elem_le_encList encA (l := t) (i := i) (Nat.lt_of_succ_lt_succ hi)
    rw [List.getElem_cons_succ, encList_cons, List.length_append]; omega

private lemma polyTime_listGetD_unary {γ : Type} {encIn : γ ↪ List Bool}
    {l : γ → List ℕ} {idx fallback : γ → ℕ}
    (hl : ComputableInPolyTime l encIn (encList encUnary))
    (hi : ComputableInPolyTime idx encIn encUnary)
    (hf : ComputableInPolyTime fallback encIn encUnary) :
    ComputableInPolyTime (fun x ↦ (l x).getD (idx x) (fallback x)) encIn encUnary := by
  have hlt := unary_lt' hi ((length_list encUnary).comp hl)
  refine (hlt.ite' (listGetDWithInput hl hi 0) hf).of_enc_eq fun x ↦ ?_
  simp only [Function.comp_def, List.getD_eq_getElem?_getD, decide_eq_true_eq]
  split_ifs with h
  · rw [List.getElem?_eq_getElem h]; rfl
  · rw [List.getElem?_eq_none (by omega)]; rfl

theorem computableInPolyTime_reduceActive :
    ComputableInPolyTime
      (fun p : (ℕ × List (List Bool)) × List Bool ↦ reduceActive p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary (encList (encList encBool))) (encList encBool))
      (encList encBool) := by
  unfold reduceActive
  let encIn := encPair (encPair encUnary (encList (encList encBool))) (encList encBool)
  have hn : ComputableInPolyTime (fun p : (ℕ × List (List Bool)) × List Bool ↦ p.1.1)
      encIn encUnary := (fst _ _).comp (fst _ _)
  have hinit := replicate hn (const (encOut := encBool) true)
  have hS : PolyBounded (fun x : (ℕ × List (List Bool)) × List Bool ↦ (encIn x).length)
      (fun x ↦ (encIn x).length) := PolyBounded.self
  have hbound : PolyBounded (fun x : (ℕ × List (List Bool)) × List Bool ↦ (encIn x).length)
      (fun x ↦ 4 * (encIn x).length + 2) :=
    ((PolyBounded.const 4).mul hS).add (PolyBounded.const 2)
  have hstep : ComputableInPolyTime
      (fun p : (((ℕ × List (List Bool)) × List Bool) × List Bool) × ℕ ↦
        redStep p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2)
      (encPair (encPair encIn (encList encBool)) encUnary) (encList encBool) :=
    computableInPolyTime_redStep.comp (fst _ _)
  refine (foldlWith_spec id' (range.comp hn) hinit hstep
    (fun x _ state ↦ state.length = x.1.1) (fun x ↦ by simp)
    (fun x _ _ _ _ _ ↦ redStep_length _ _ _ _) hbound (fun x _ state _ hlen ↦ by
      refine (length_encList_bool_le state).trans ?_
      have hn_le : x.1.1 ≤ (encIn x).length := by enc_len [encIn]
      omega)).1

theorem computableInPolyTime_relaxDistStep :
    ComputableInPolyTime
      (fun p : ((ℕ × List (List Bool)) × List Bool) × List ℕ ↦
        relaxDistStep p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encUnary (encList (encList encBool))) (encList encBool))
        (encList encUnary))
      (encList encUnary) := by
  unfold relaxDistStep
  let encIn :=
    encPair (encPair (encPair encUnary (encList (encList encBool))) (encList encBool))
      (encList encUnary)
  have hn : ComputableInPolyTime
      (fun p : ((ℕ × List (List Bool)) × List Bool) × List ℕ ↦ p.1.1.1) encIn encUnary :=
    (fst _ _).comp ((fst _ _).comp (fst _ _))
  refine mapWithInput (range.comp hn) ?_
  have hp := fst encIn encUnary
  have hv := snd encIn encUnary
  have hn' := hn.comp hp
  have hn1 := unary_add' hn' (const 1)
  have hact_v := listGetDWithInput ((snd _ _).comp ((fst _ _).comp hp)) hv false
  have hcur := polyTime_listGetD_unary ((snd _ _).comp hp) hv hn1
  let encQ := encPair encIn encUnary
  let encStep := encPair (encPair encQ encUnary) encUnary
  have hstep' : ComputableInPolyTime
      (fun p : (((((ℕ × List (List Bool)) × List Bool) × List ℕ) × ℕ) × ℕ) × ℕ ↦
        if p.1.1.1.1.2.getD p.2 false && adjAt p.1.1.1.1.1.2 p.2 p.1.1.2 then
          min p.1.2 (p.1.1.1.2.getD p.2 (p.1.1.1.1.1.1 + 1) + 1)
        else p.1.2)
      encStep encUnary := by
    have hpar := (fst encQ encUnary).comp (fst (encPair encQ encUnary) encUnary)
    have hbest := (snd encQ encUnary).comp (fst (encPair encQ encUnary) encUnary)
    have hu := snd (encPair encQ encUnary) encUnary
    have hpar_in := (fst encIn encUnary).comp hpar
    have hv_in := (snd encIn encUnary).comp hpar
    have hmat := (snd _ _).comp ((fst _ _).comp ((fst _ _).comp hpar_in))
    have hact_u := listGetDWithInput ((snd _ _).comp ((fst _ _).comp hpar_in)) hu false
    have hadj_uv := computableInPolyTime_adjAt.comp ((hmat.prod hu).prod hv_in)
    have hcond := bool_and' hact_u hadj_uv
    have hdu := polyTime_listGetD_unary ((snd _ _).comp hpar_in) hu (unary_add' (hn.comp hpar_in)
      (const 1))
    exact hcond.ite' (unary_min.comp (hbest.prod (unary_add' hdu (const 1)))) hbest
  have hS : PolyBounded (fun q : (((ℕ × List (List Bool)) × List Bool) × List ℕ) × ℕ ↦
      (encPair encIn encUnary q).length)
      (fun q ↦ (encPair encIn encUnary q).length) := PolyBounded.self
  have hbound : PolyBounded (fun q ↦ (encPair encIn encUnary q).length)
      (fun q ↦ (encPair encIn encUnary q).length + 1) := hS.add (PolyBounded.const 1)
  have hfold := (foldlWith_spec
    (step := fun q best u ↦
      if q.1.1.2.getD u false && adjAt q.1.1.1.2 u q.2 then
        min best (q.1.2.getD u (q.1.1.1.1 + 1) + 1)
      else best)
    id' (range.comp hn') hcur hstep'
    (fun q _ best ↦ best ≤ max (q.1.2.getD q.2 (q.1.1.1.1 + 1)) (q.1.1.1.1 + 1))
    (fun _ ↦ le_max_left _ _)
    (fun q _ best u _ hle ↦ by
      split_ifs
      · exact (min_le_left _ _).trans hle
      · exact hle)
    hbound
    (fun q _ best _ hle ↦ by
      simp only [encUnary_apply, List.length_replicate]
      have hq_le : q.1.1.1.1 ≤ (encPair encIn encUnary q).length := by enc_len [encIn]
      have hd_le : q.1.2.getD q.2 (q.1.1.1.1 + 1) ≤ (encPair encIn encUnary q).length + 1 := by
        have hlen_d : q.1.2.getD q.2 (q.1.1.1.1 + 1) ≤
            max (encList encUnary q.1.2).length (q.1.1.1.1 + 1) := by
          by_cases hlt : q.2 < q.1.2.length
          · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
            have h1 := length_elem_le_encList encUnary hlt
            simp only [encUnary_apply, List.length_replicate] at h1
            exact h1.trans (le_max_left _ _)
          · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]
            exact le_max_right _ _
        have : (encList encUnary q.1.2).length ≤ (encPair encIn encUnary q).length := by
          enc_len [encIn]
        omega
      omega)).1
  exact ((bool_not.comp hact_v).ite' hn1 hfold).of_enc_eq fun _ ↦ rfl

private lemma relaxDistStep_bound (n : ℕ) (adj : List (List Bool)) (active : List Bool)
    (d : List ℕ) (hd : ∀ x ∈ d, x ≤ n + 1) :
    (relaxDistStep n adj active d).length = n ∧ ∀ x ∈ relaxDistStep n adj active d, x ≤ n + 1 := by
  refine ⟨by simp [relaxDistStep], fun x hx ↦ ?_⟩
  simp only [relaxDistStep, List.mem_map, List.mem_range] at hx
  obtain ⟨v, _, rfl⟩ := hx
  split_ifs
  · exact le_rfl
  · refine foldl_min_step_le.1.trans ?_
    by_cases hlt : v < d.length
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
      exact hd _ (List.getElem_mem hlt)
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]

theorem computableInPolyTime_bfsDistFrom :
    ComputableInPolyTime
      (fun p : ((ℕ × List (List Bool)) × List Bool) × ℕ ↦ bfsDistFrom p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encUnary (encList (encList encBool))) (encList encBool)) encUnary)
      (encList encUnary) := by
  unfold bfsDistFrom
  let encIn :=
    encPair (encPair (encPair encUnary (encList (encList encBool))) (encList encBool)) encUnary
  have hn : ComputableInPolyTime
      (fun p : ((ℕ × List (List Bool)) × List Bool) × ℕ ↦ p.1.1.1) encIn encUnary :=
    (fst _ _).comp ((fst _ _).comp (fst _ _))
  have hs : ComputableInPolyTime
      (fun p : ((ℕ × List (List Bool)) × List Bool) × ℕ ↦ p.2) encIn encUnary :=
    snd (encPair (encPair encUnary (encList (encList encBool))) (encList encBool)) encUnary
  have hinit : ComputableInPolyTime
      (fun p : ((ℕ × List (List Bool)) × List Bool) × ℕ ↦
        (List.range p.1.1.1).map fun i ↦ if (i == p.2) = true then 0 else p.1.1.1 + 1)
      encIn (encList encUnary) := by
    refine mapWithInput (range.comp hn) ?_
    have hi := snd encIn encUnary
    have hp := fst encIn encUnary
    have heq := unary_beq hi (hs.comp hp)
    exact (heq.ite' (const 0) (unary_add' (hn.comp hp) (const 1))).of_enc_eq fun _ ↦ rfl
  have hstep : ComputableInPolyTime
      (fun q : ((((ℕ × List (List Bool)) × List Bool) × ℕ) × List ℕ) × ℕ ↦
        relaxDistStep q.1.1.1.1.1 q.1.1.1.1.2 q.1.1.1.2 q.1.2)
      (encPair (encPair encIn (encList encUnary)) encUnary) (encList encUnary) := by
    have hq := (fst encIn (encList encUnary)).comp (fst (encPair encIn (encList encUnary)) encUnary)
    have hd := (snd encIn (encList encUnary)).comp (fst (encPair encIn (encList encUnary)) encUnary)
    exact computableInPolyTime_relaxDistStep.comp (((fst _ _).comp hq).prod hd)
  have hS : PolyBounded (fun x ↦ (encIn x).length) (fun x ↦ (encIn x).length) := PolyBounded.self
  have hbound : PolyBounded (fun x ↦ (encIn x).length)
      (fun x ↦ (2 * (encIn x).length + 4) * (encIn x).length + 2) :=
    (((PolyBounded.const 2).mul hS |>.add (PolyBounded.const 4)).mul hS).add (PolyBounded.const 2)
  refine (foldlWith_spec id' (range.comp hn) hinit hstep
    (fun x _ st ↦ st.length = x.1.1.1 ∧ ∀ a ∈ st, a ≤ x.1.1.1 + 1)
    (fun x ↦ ⟨by simp, fun a ha ↦ by
      simp only [List.mem_map, List.mem_range] at ha
      obtain ⟨i, _, rfl⟩ := ha; split_ifs <;> omega⟩)
    (fun x _ st _ _ hinv ↦ relaxDistStep_bound x.1.1.1 x.1.1.2 x.1.2 st hinv.2)
    hbound (fun x _ st _ hinv ↦ by
      refine (length_encList_unary_le st (x.1.1.1 + 1) hinv.2).trans ?_
      have hn_le : x.1.1.1 ≤ (encIn x).length := by enc_len [encIn]
      rw [hinv.1]
      nlinarith)).1

theorem computableInPolyTime_hasFarActivePair :
    ComputableInPolyTime
      (fun p : ((ℕ × List (List Bool)) × List Bool) × ℕ ↦
        hasFarActivePair p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encUnary (encList (encList encBool))) (encList encBool)) encUnary)
      encBool := by
  unfold hasFarActivePair
  let encIn :=
    encPair (encPair (encPair encUnary (encList (encList encBool))) (encList encBool)) encUnary
  have hn : ComputableInPolyTime
      (fun p : ((ℕ × List (List Bool)) × List Bool) × ℕ ↦ p.1.1.1) encIn encUnary :=
    (fst _ _).comp ((fst _ _).comp (fst _ _))
  refine anyWithInput (range.comp hn) ?_
  have hp := fst encIn encUnary
  have hs := snd encIn encUnary
  have hact_s := listGetDWithInput ((snd _ _).comp ((fst _ _).comp hp)) hs false
  have hds := computableInPolyTime_bfsDistFrom.comp (((fst _ _).comp hp).prod hs)
  have hany2 : ComputableInPolyTime
      (fun q : (((ℕ × List (List Bool)) × List Bool) × ℕ) × ℕ ↦
        (List.range q.1.1.1.1).any fun t ↦
          q.1.1.2.getD t false &&
            (decide ((bfsDistFrom q.1.1.1.1 q.1.1.1.2 q.1.1.2 q.2).getD t (q.1.1.1.1 + 1) ≤
              q.1.1.1.1) &&
            decide (6 * q.1.2 ≤
              (bfsDistFrom q.1.1.1.1 q.1.1.1.2 q.1.1.2 q.2).getD t (q.1.1.1.1 + 1))))
      (encPair encIn encUnary) encBool := by
    refine anyWithInput (range.comp (hn.comp hp)) ?_
    have hq := fst (encPair encIn encUnary) encUnary
    have ht := snd (encPair encIn encUnary) encUnary
    have hpq := hp.comp hq
    have hact_t := listGetDWithInput ((snd _ _).comp ((fst _ _).comp hpq)) ht false
    have hn1 := unary_add' (hn.comp hpq) (const 1)
    have hdist_st := polyTime_listGetD_unary (hds.comp hq) ht hn1
    have hle_n := (unary_le' hdist_st (hn.comp hpq)).of_enc_eq fun _ ↦ rfl
    have h6k := unary_mul.comp ((const 6).prod ((snd _ _).comp hpq))
    have hfar := (unary_le' h6k hdist_st).of_enc_eq fun _ ↦ rfl
    exact (bool_and' hact_t (bool_and' hle_n hfar)).of_enc_eq fun _ ↦ rfl
  exact (bool_and' hact_s hany2).of_enc_eq fun _ ↦ rfl

end PolyTimeReductions

/-- Equation lemma for `adjAt`. -/
theorem adjAt_def (adj : List (List Bool)) (i j : ℕ) :
    adjAt adj i j = (adj.getD i []).getD j false := rfl

/-- Equation lemma for `computeAllowed`. -/
theorem computeAllowed_def (n : ℕ) (adj : List (List Bool)) (thresh : List ℕ) :
    computeAllowed n adj thresh =
      (List.range n).map fun i ↦
        (List.range n).all fun j ↦ !adjAt adj i j || decide (2 ≤ thresh.getD j 0) := rfl

end Papers.arxiv_2111_06267
