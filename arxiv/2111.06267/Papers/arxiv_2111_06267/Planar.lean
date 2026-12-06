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

public import Papers.arxiv_2111_06267.PlanarTreewidth
public import Papers.arxiv_2111_06267.PlanarReductions
public import Papers.arxiv_2111_06267.PlanarDecompPoly
public import Papers.arxiv_2111_06267.PlanarDPProof
public import Papers.arxiv_2111_06267.PlanarDPPoly
public import Papers.arxiv_2111_06267.ProximityILPSolver

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Tactic.EncLen
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# Section 7 (Main Result): Planar Harmless Set is Fixed-Parameter Tractable (Theorem 7)

This module assembles the Section 7 planar algorithm (`main.tex:1625–1691`):

1. **Active-vertex compression** (`actVerts`, `actAdj`, `actAllowed`, `actCaps`, `actGraph`):
   projects the active subgraph of `(G, allowed, caps)` after repaired Reduction Rule 1 onto
   `Fin (actVerts n act).length`, preserving Wagner planarity, `HasAllowedHarmlessSet`, and
   exact shortest-path distances.
2. **Padded polynomial-time decider** (`decidePlanarHarmlessPadded`, `planarExp`): checks threshold
   validity, handles `k = 0` and `k > n`, runs repaired Reduction Rule 1 (`reduceActive`) and
   Reduction Rule 2 (`hasFarActivePair`), builds a tree decomposition of width `≤ 72 * k + 3` via
   `buildTD`, and executes the bounded-treewidth dynamic program `solveTDHarmless`.
3. **Theorem 7 (`planarHarmlessSet_in_FPT`)** and **`planarHarmlessSet_nonvacuity_witness`**.
-/

public section

namespace Papers.arxiv_2111_06267

open SimpleGraph Turing.MultiTapeTM ComputableInPolyTime Cslib.Complexity

/-! ### Part 1: Active-Vertex Compression and Distance/Harmlessness Equivalence -/

section ActiveCompression

/-- Sorted list of active vertex indices `< n` where `act.getD u false = true`. -/
@[expose] def actVerts (n : ℕ) (act : List Bool) : List ℕ :=
  (List.range n).filter fun u ↦ act.getD u false

/-- Compressed Boolean adjacency matrix restricted to `vs`. -/
@[expose] def actAdj (vs : List ℕ) (adj : List (List Bool)) : List (List Bool) :=
  vs.map fun u ↦ vs.map fun v ↦ adjAt adj u v

/-- Compressed frozen allowed mask restricted to `vs`. -/
@[expose] def actAllowed (vs : List ℕ) (allowed : List Bool) : List Bool :=
  vs.map fun u ↦ allowed.getD u false

/-- Compressed threshold-cap list restricted to `vs`. -/
@[expose] def actCaps (vs : List ℕ) (capsList : List ℕ) : List ℕ :=
  vs.map fun u ↦ capsList.getD u 0

lemma actVerts_nodup (n : ℕ) (act : List Bool) : (actVerts n act).Nodup :=
  List.nodup_range.filter _

lemma mem_actVerts_iff (n : ℕ) (act : List Bool) (u : ℕ) :
    u ∈ actVerts n act ↔ u < n ∧ act.getD u false = true := by
  simp [actVerts, List.mem_filter, List.mem_range]

/-- Canonical embedding of `Fin (actVerts n act).length` into `{v : Fin n // act.getD v.val false
= true}`. -/
@[expose] def actEmbed (n : ℕ) (act : List Bool) (i : Fin (actVerts n act).length) :
    {v : Fin n // act.getD v.val false = true} :=
  let u := (actVerts n act)[i]
  have hu : u ∈ actVerts n act := List.getElem_mem i.isLt
  have hmem := (mem_actVerts_iff n act u).mp hu
  ⟨⟨u, hmem.1⟩, hmem.2⟩

lemma actEmbed_injective (n : ℕ) (act : List Bool) : Function.Injective (actEmbed n act) := by
  intro i j hij
  have hval : (actVerts n act)[i.val] = (actVerts n act)[j.val] :=
    congrArg (fun z : {v : Fin n // act.getD v.val false = true} ↦ z.1.val) hij
  exact Fin.ext ((actVerts_nodup n act).getElem_inj_iff.mp hval)

lemma actEmbed_surjective (n : ℕ) (act : List Bool) : Function.Surjective (actEmbed n act) := by
  rintro ⟨⟨u, hu_lt⟩, hu_act⟩
  have hu_mem : u ∈ actVerts n act := (mem_actVerts_iff n act u).mpr ⟨hu_lt, hu_act⟩
  obtain ⟨i, hi_lt, hi_eq⟩ := List.mem_iff_getElem.mp hu_mem
  refine ⟨⟨i, hi_lt⟩, ?_⟩
  ext
  exact hi_eq

/-- Compressed active subgraph on `Fin (actVerts n act).length`. -/
@[expose] def actGraph {n : ℕ} (G : SimpleGraph (Fin n)) (act : List Bool) :
    SimpleGraph (Fin (actVerts n act).length) :=
  G.comap fun i ↦ (actEmbed n act i).1

instance instDecidableRelActGraphAdj {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (act : List Bool) : DecidableRel (actGraph G act).Adj := fun i j ↦
  inferInstanceAs (Decidable (G.Adj (actEmbed n act i).1 (actEmbed n act j).1))

/-- Graph isomorphism between `actGraph G act` and the induced active subgraph of `G`. -/
noncomputable def actGraphIso {n : ℕ} (G : SimpleGraph (Fin n)) (act : List Bool) :
    actGraph G act ≃g G.induce {v : Fin n | act.getD v.val false = true} where
  toEquiv := Equiv.ofBijective (actEmbed n act) ⟨actEmbed_injective n act,
    actEmbed_surjective n act⟩
  map_rel_iff' := Iff.rfl

lemma actGraph_adj_iff {n : ℕ} (G : SimpleGraph (Fin n)) (act : List Bool)
    (i j : Fin (actVerts n act).length) :
    (actGraph G act).Adj i j ↔ G.Adj (actEmbed n act i).1 (actEmbed n act j).1 :=
  Iff.rfl

lemma adjAt_actAdj {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (adj : List (List Bool)) (hadj : ∀ i j : Fin n, adjAt adj i.val j.val = decide (G.Adj i j))
    (act : List Bool) (i j : Fin (actVerts n act).length) :
    adjAt (actAdj (actVerts n act) adj) i.val j.val = decide ((actGraph G act).Adj i j) := by
  simp only [adjAt_def, actAdj, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem i.isLt, List.getElem?_eq_getElem j.isLt, Option.map_some,
    Option.getD_some]
  have heq : adjAt adj (actVerts n act)[i.val] (actVerts n act)[j.val] =
      decide (G.Adj (actEmbed n act i).1 (actEmbed n act j).1) :=
    hadj (actEmbed n act i).1 (actEmbed n act j).1
  simpa [adjAt_def, List.getD_eq_getElem?_getD, actGraph_adj_iff] using heq

lemma actGraph_isWagnerPlanar {n : ℕ} {G : SimpleGraph (Fin n)} (hplan : G.IsWagnerPlanar)
    (act : List Bool) : (actGraph G act).IsWagnerPlanar :=
  hplan.of_isMinor
    (SimpleGraph.IsMinor.of_injective_of_adj
      (f := fun i ↦ (actEmbed n act i).1)
      (fun _ _ h ↦ actEmbed_injective n act (Subtype.ext h))
      fun _ _ hadj ↦ hadj)

lemma actGraph_dist_lt_of_not_far {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (adj : List (List Bool)) (hadj : ∀ i j : Fin n, adjAt adj i.val j.val = decide (G.Adj i j))
    (act : List Bool) (k : ℕ) (hfar : hasFarActivePair n adj act k = false) :
    ∀ u v : Fin (actVerts n act).length,
      (actGraph G act).Reachable u v → (actGraph G act).dist u v < 6 * k := by
  intro u v hreach
  let iso := actGraphIso G act
  have hreach' : (G.induce {v : Fin n | act.getD v.val false = true}).Reachable (iso u) (iso v) :=
    hreach.map iso.toHom
  by_contra hge
  have hfar_true : hasFarActivePair n adj act k = true :=
    (hasFarActivePair_iff G adj hadj act k).mpr
      ⟨iso u, iso v, hreach', by rw [iso.dist_eq u v]; omega⟩
  rw [hfar] at hfar_true
  contradiction

lemma hasAllowedHarmlessSet_actGraph_iff {n : ℕ} (G : SimpleGraph (Fin n))
    (allowed act : List Bool) (caps : Fin n → ℕ) (k : ℕ) :
    HasAllowedHarmlessSet G allowed act caps k ↔
      HasAllowedHarmlessSet (actGraph G act) (actAllowed (actVerts n act) allowed)
        (List.replicate (actVerts n act).length true)
        (fun i ↦ caps (actEmbed n act i).1) k := by
  classical
  let vs := actVerts n act
  let emb : Fin vs.length → Fin n := fun i ↦ (actEmbed n act i).1
  have hemb_inj : Function.Injective emb := fun _ _ h ↦
    actEmbed_injective n act (Subtype.ext h)
  have hemb_act : ∀ i : Fin vs.length, act.getD (emb i).val false = true :=
    fun i ↦ (actEmbed n act i).2
  have hall_i : ∀ i : Fin vs.length,
      (actAllowed vs allowed).getD i.val false = allowed.getD (emb i).val false := fun i ↦ by
    simp [actAllowed, vs, emb, actEmbed, List.getD_eq_getElem?_getD, i.isLt]
  have hrep : ∀ i : Fin vs.length,
      (List.replicate vs.length true).getD i.val false = true := fun i ↦ by
    simp [List.getD_eq_getElem?_getD, i.isLt]
  constructor
  · rintro ⟨S, hS, hdeg, hcard⟩
    let S' : Finset (Fin vs.length) := Finset.univ.filter fun i ↦ emb i ∈ S
    have hbij : S'.image emb = S := by
      ext v
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, S']
      constructor
      · rintro ⟨i, hi, rfl⟩; exact hi
      · intro hv
        obtain ⟨i, hi⟩ := actEmbed_surjective n act ⟨v, (hS v hv).1⟩
        exact ⟨i, by simpa [emb, hi] using hv, congrArg Subtype.val hi⟩
    refine ⟨S', fun i hi ↦ ?_, fun i _ ↦ ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, S'] at hi
      exact ⟨hrep i, by rw [hall_i i]; exact (hS (emb i) hi).2⟩
    · have hdeg_eq : degIn (actGraph G act) S' i = degIn G S (emb i) := by
        rw [degIn_eq_card_filter, degIn_eq_card_filter]
        refine Finset.card_bij (fun j _ ↦ emb j) ?_ (fun _ _ _ _ h ↦ hemb_inj h) ?_
        · intro j hj
          simp only [Finset.mem_filter, S', Finset.mem_univ, true_and] at hj
          exact Finset.mem_filter.mpr ⟨hj.1, by simpa [actGraph_adj_iff] using hj.2⟩
        · intro w hw
          rw [Finset.mem_filter] at hw
          obtain ⟨j, hj⟩ := actEmbed_surjective n act ⟨w, (hS w hw.1).1⟩
          refine ⟨j, ?_, congrArg Subtype.val hj⟩
          have hjw : emb j = w := congrArg Subtype.val hj
          refine Finset.mem_filter.mpr ⟨?_, ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and, S', hjw]
            exact hw.1
          · rw [actGraph_adj_iff]
            simpa [emb, hjw] using hw.2
      rw [hdeg_eq]
      exact hdeg (emb i) (hemb_act i)
    · rw [← hbij] at hcard
      exact hcard.trans (Finset.card_image_le)
  · rintro ⟨S', hS', hdeg', hcard'⟩
    let S : Finset (Fin n) := S'.image emb
    refine ⟨S, fun v hv ↦ ?_, fun v hv_act ↦ ?_, ?_⟩
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv
      exact ⟨hemb_act i, by rw [← hall_i i]; exact (hS' i hi).2⟩
    · obtain ⟨i, hi⟩ := actEmbed_surjective n act ⟨v, hv_act⟩
      have hvi : emb i = v := congrArg Subtype.val hi
      have hdeg_eq : degIn G S v = degIn (actGraph G act) S' i := by
        rw [degIn_eq_card_filter, degIn_eq_card_filter, ← hvi]
        refine Finset.card_bij
          (fun w hw ↦ Classical.choose (Finset.mem_image.mp (Finset.mem_filter.mp hw).1))
          ?_ ?_ ?_
        · intro w hw
          have hw' := Finset.mem_filter.mp hw
          have hmem := Finset.mem_image.mp hw'.1
          have hs := (Classical.choose_spec hmem).1
          have heq := (Classical.choose_spec hmem).2
          refine Finset.mem_filter.mpr ⟨hs, ?_⟩
          rw [actGraph_adj_iff]
          simpa [emb, heq] using hw'.2
        · intro w₁ hw₁ w₂ hw₂ heq
          have hm1 := Classical.choose_spec (Finset.mem_image.mp (Finset.mem_filter.mp hw₁).1)
          have hm2 := Classical.choose_spec (Finset.mem_image.mp (Finset.mem_filter.mp hw₂).1)
          rw [← hm1.2, ← hm2.2, heq]
        · intro j hj
          have hj' := Finset.mem_filter.mp hj
          refine ⟨emb j, Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hj'.1, hj'.2⟩, ?_⟩
          have hm := Classical.choose_spec
            (Finset.mem_image.mp (Finset.mem_image_of_mem emb hj'.1))
          exact hemb_inj hm.2
      rw [hdeg_eq, ← hvi]
      exact hdeg' i (hrep i)
    · rwa [Finset.card_image_of_injective _ hemb_inj]

end ActiveCompression

/-! ### Part 2: Padded Decider, Polynomial-Time Proof, and Theorem 7 (`PlanarHarmlessSet ∈ FPT`) -/

section PlanarFPT

/-- Exponential budget exponent sufficient for both `buildTD` (`3 ^ (54 * k' + 3)`) and
`solveTDHarmless` (`2 ^ dpBudgetExp k' (72 * k' + 3)`), where `k' = min n x.val.k`. -/
@[expose] def planarExp (x : PlanarHarmlessSetInstance) : ℕ :=
  let n := x.val.graph.distinctVertices.length
  let k' := min n x.val.k
  max (2 * (3 * (18 * k') + 3)) (dpBudgetExp k' (4 * (18 * k') + 3))

/-- Parameter upper bound function `F k` bounding `planarExp x ≤ F x.val.k`. -/
@[expose] def planarParamExp (k : ℕ) : ℕ :=
  max (2 * (3 * (18 * k) + 3)) (dpBudgetExp k (4 * (18 * k) + 3))

lemma planarExp_le_planarParamExp (x : PlanarHarmlessSetInstance) :
    planarExp x ≤ planarParamExp x.val.k := by
  dsimp only [planarExp, planarParamExp]
  rw [dpBudgetExp_def, dpBudgetExp_def]
  have hk : min x.val.graph.distinctVertices.length x.val.k ≤ x.val.k := min_le_right _ _
  refine max_le_max (by omega) ?_
  have h1 : min x.val.graph.distinctVertices.length x.val.k + 1 ≤ x.val.k + 1 := by omega
  have h2 : 4 * (18 * min x.val.graph.distinctVertices.length x.val.k) + 3 + 2 ≤
      4 * (18 * x.val.k) + 3 + 2 := by omega
  have hm := Nat.mul_le_mul h1 h2
  omega

/-- Padded decider for `PlanarHarmlessSet` taking `(x, budget)` with `budget` in unary. -/
@[expose] def decidePlanarHarmlessPadded (p : PlanarHarmlessSetInstance × ℕ) : Bool :=
  let x := p.1.val
  let budget := p.2
  let n := x.graph.distinctVertices.length
  let adj := buildAdjMat x.graph
  if !planarValidThresholdsBool n adj x.thresholds then false
  else if decide (x.k ≤ 0) then true
  else if !decide (x.k ≤ n) then false
  else
    let k' := min n x.k
    let capsList := (List.range n).map fun i ↦ min (k' + 1) (x.thresholds.getD i 0)
    let allowed := computeAllowed n adj x.thresholds
    let act := reduceActive n adj allowed
    if hasFarActivePair n adj act k' then true
    else
      let vs := actVerts n act
      let m := vs.length
      let adj' := actAdj vs adj
      let allowed' := actAllowed vs allowed
      let caps' := actCaps vs capsList
      let nodes := buildTD m (18 * k') adj' budget
      solveTDHarmless m adj' allowed' caps' k' nodes budget

theorem decidePlanarHarmlessPadded_eq_true_iff (x : PlanarHarmlessSetInstance) :
    decidePlanarHarmlessPadded (x, 2 ^ planarExp x) = true ↔ x ∈ PlanarHarmlessSet := by
  change decidePlanarHarmlessPadded (x, 2 ^ planarExp x) = true ↔ x.val ∈ HarmlessSet
  rw [mem_HarmlessSet_iff_finGraph]
  dsimp only [decidePlanarHarmlessPadded]
  set n := x.val.graph.distinctVertices.length
  set adj := buildAdjMat x.val.graph
  by_cases hval : planarValidThresholdsBool n adj x.val.thresholds = true
  · have hvalid : ∀ i : Fin n,
        1 ≤ x.val.finThreshold i ∧ x.val.finThreshold i ≤ x.val.finGraph.degree i :=
      (planarValidThresholdsBool_iff x.val).mp hval
    have hval' : planarValidThresholdsBool x.val.graph.distinctVertices.length
        (buildAdjMat x.val.graph) x.val.thresholds = true := hval
    rw [hval']
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    by_cases hk0 : x.val.k ≤ 0
    · have hk_zero : x.val.k = 0 := by omega
      simp only [decide_eq_true hk0, ↓reduceIte, true_iff]
      refine ⟨hvalid, ∅, fun v ↦ ?_, by simp [hk_zero]⟩
      rw [degIn_eq_card_filter]
      simp only [Finset.filter_empty, Finset.card_empty]
      exact (hvalid v).1
    · have hk0_f : decide (x.val.k ≤ 0) = false := decide_eq_false hk0
      simp only [hk0_f, Bool.false_eq_true, ↓reduceIte]
      have hk1 : 1 ≤ x.val.k := by omega
      by_cases hkn : x.val.k ≤ n
      · have hkn' : decide (x.val.k ≤ x.val.graph.distinctVertices.length) = true :=
          decide_eq_true hkn
        rw [hkn']
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        have hk'_eq : min n x.val.k = x.val.k := min_eq_right hkn
        set k' := min n x.val.k
        set capsList := (List.range n).map fun i ↦ min (k' + 1) (x.val.thresholds.getD i 0)
        set allowed := computeAllowed n adj x.val.thresholds
        set act := reduceActive n adj allowed
        let caps : Fin n → ℕ := fun i ↦ min (x.val.finThreshold i) (x.val.k + 1)
        have hcaps_pos : ∀ i : Fin n, 1 ≤ caps i := fun i ↦
          le_min (hvalid i).1 (by omega)
        have hcapsList_eq : ∀ i : Fin n, capsList.getD i.val 0 = caps i := fun i ↦ by
          dsimp only [capsList, caps]
          rw [HarmlessSetInstance.finThreshold_def]
          rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range i.isLt,
            Option.map_some, Option.getD_some, hk'_eq, min_comm]
        have heq_main : (HasAllowedHarmlessSet x.val.finGraph allowed act caps x.val.k) ↔
            (∀ i : Fin n,
              1 ≤ x.val.finThreshold i ∧ x.val.finThreshold i ≤ x.val.finGraph.degree i) ∧
            HasHarmlessSet x.val.finGraph x.val.finThreshold x.val.k := by
          have hha := hasHarmlessSet_iff_hasAllowedHarmlessSet x.val hvalid
          dsimp only at hha
          rw [← reduceActive_iff x.val.finGraph adj (adjAt_buildAdjMat x.val) allowed caps
              hcaps_pos x.val.k,
            ← hha]
          exact ⟨fun h ↦ ⟨hvalid, h⟩, fun h ↦ h.2⟩
        rw [← heq_main]
        by_cases hfar : hasFarActivePair n adj act k' = true
        · have hfar' : hasFarActivePair x.val.graph.distinctVertices.length
              (buildAdjMat x.val.graph)
              (reduceActive x.val.graph.distinctVertices.length (buildAdjMat x.val.graph)
                (computeAllowed x.val.graph.distinctVertices.length (buildAdjMat x.val.graph)
                  x.val.thresholds))
              (min x.val.graph.distinctVertices.length x.val.k) = true := hfar
          rw [hfar']
          simp only [↓reduceIte, true_iff]
          have hfar_spec := (hasFarActivePair_iff x.val.finGraph adj (adjAt_buildAdjMat x.val) act
            k').mp hfar
          have hred : ∀ u v : Fin n, x.val.finGraph.Adj u v → caps u ≤ 1 →
              allowed.getD v.val false = false := by
            intro u v huv hcap1
            have hu1 : x.val.thresholds.getD u.val 0 ≤ 1 := by
              have hlt1 : min (x.val.finThreshold u) (x.val.k + 1) ≤ 1 := hcap1
              have h2 : ¬ (x.val.k + 1 ≤ 1) := by omega
              rcases min_cases (x.val.finThreshold u) (x.val.k + 1) with ⟨hm, _⟩ | ⟨hm, _⟩
              · rw [hm] at hlt1; exact hlt1
              · rw [hm] at hlt1; omega
            dsimp only [allowed]
            rw [computeAllowed_def]
            rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range v.isLt,
              Option.map_some, Option.getD_some]
            rw [List.all_eq_false]
            refine ⟨u.val, List.mem_range.mpr u.isLt, ?_⟩
            rw [adjAt_buildAdjMat x.val v u, decide_eq_true huv.symm]
            simp only [Bool.not_true, Bool.false_or, decide_eq_true_eq]
            omega
          rw [← hk'_eq]
          exact reduction2_yes_of_dist_ge x.val.finGraph adj (adjAt_buildAdjMat x.val) allowed
            caps hcaps_pos hred k' (by omega) hfar_spec
        · have hfar_f : hasFarActivePair n adj act k' = false := Bool.eq_false_of_not_eq_true hfar
          have hfar_f' : hasFarActivePair x.val.graph.distinctVertices.length
              (buildAdjMat x.val.graph)
              (reduceActive x.val.graph.distinctVertices.length (buildAdjMat x.val.graph)
                (computeAllowed x.val.graph.distinctVertices.length (buildAdjMat x.val.graph)
                  x.val.thresholds))
              (min x.val.graph.distinctVertices.length x.val.k) = false := hfar_f
          rw [hfar_f']
          simp only [Bool.false_eq_true, ↓reduceIte]
          set vs := actVerts n act
          set m := vs.length
          set adj' := actAdj vs adj
          set allowed' := actAllowed vs allowed
          set caps' := actCaps vs capsList
          set G' := actGraph x.val.finGraph act
          let capsFin' : Fin m → ℕ := fun i ↦ caps (actEmbed n act i).1
          rw [hasAllowedHarmlessSet_actGraph_iff x.val.finGraph allowed act caps x.val.k]
          rw [← hk'_eq]
          by_cases hm0 : m = 0
          · have hsolve_f : solveTDHarmless m adj' allowed' caps' k'
                (buildTD m (18 * k') adj' (2 ^ planarExp x)) (2 ^ planarExp x) = false := by
              simp [hm0, buildTD_def, solveTDHarmless_def]
            rw [hsolve_f]
            constructor
            · intro h; exact absurd h Bool.false_ne_true
            · rintro ⟨S', _, _, hcard'⟩
              have hle : S'.card ≤ m := (Finset.card_le_univ S').trans_eq (Finset.card_fin _)
              omega
          · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
            have hplan_fin : x.val.finGraph.IsWagnerPlanar :=
              (x.val.finGraphIso.isWagnerPlanar_iff).mpr x.2
            have hplan' : G'.IsWagnerPlanar := actGraph_isWagnerPlanar hplan_fin act
            have hdist' : ∀ u v : Fin m, G'.Reachable u v → G'.dist u v < 6 * k' :=
              actGraph_dist_lt_of_not_far x.val.finGraph adj (adjAt_buildAdjMat x.val) act k'
                hfar_f
            have htw' : G'.HasTreewidthLe (18 * k') :=
              Papers.arxiv_2111_06267.IsWagnerPlanar.hasTreewidthLe_eighteen_mul hplan'
                (by omega) hdist'
            have hbudget_td : 3 ^ (3 * (18 * k') + 3) ≤ 2 ^ planarExp x := by
              have hpow1 : 3 ^ (3 * (18 * k') + 3) ≤ 4 ^ (3 * (18 * k') + 3) :=
                Nat.pow_le_pow_left (by omega) _
              have hpow2 : 4 ^ (3 * (18 * k') + 3) = 2 ^ (2 * (3 * (18 * k') + 3)) := by
                rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← Nat.pow_mul, mul_comm 2 _]
              have hle_exp : 2 * (3 * (18 * k') + 3) ≤ planarExp x := le_max_left _ _
              exact hpow1.trans (hpow2 ▸ Nat.pow_le_pow_right (by omega) hle_exp)
            have hspec := buildTD_spec (w := 18 * k') hm_pos G' adj'
              (adjAt_actAdj x.val.finGraph adj (adjAt_buildAdjMat x.val) act) htw'
              hbudget_td
            obtain ⟨hnd_pos, _, h0_map, hnd_props, htd⟩ := hspec
            have h0_eq : ∀ _ : 0 < (buildTD m (18 * k') adj' (2 ^ planarExp x)).length,
                (buildTD m (18 * k') adj' (2 ^ planarExp x))[0].2 = 0 := fun hlt ↦ by
              rw [List.getElem?_eq_getElem hlt, Option.map_some] at h0_map
              exact Option.some.inj h0_map
            have hbudget_dp : 2 ^ dpBudgetExp k' (4 * (18 * k') + 3) ≤ 2 ^ planarExp x :=
              Nat.pow_le_pow_right (by omega) (le_max_right _ _)
            have hcaps'_eq : ∀ v : Fin m, caps'.getD v.val 0 = capsFin' v := fun v ↦ by
              dsimp only [caps', actCaps, capsFin', vs]
              rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem v.isLt,
                Option.map_some, Option.getD_some]
              exact hcapsList_eq (actEmbed n act v).1
            exact solveTDHarmless_iff G' adj'
              (adjAt_actAdj x.val.finGraph adj (adjAt_buildAdjMat x.val) act)
              allowed' capsFin' caps' hcaps'_eq k'
              (buildTD m (18 * k') adj' (2 ^ planarExp x)) hnd_pos h0_eq
              (fun i hi ↦ (hnd_props i).2 hi) htd hbudget_dp
      · have hkn_f' : decide (x.val.k ≤ x.val.graph.distinctVertices.length) = false :=
          decide_eq_false hkn
        rw [hkn_f']
        simp only [Bool.not_false, ↓reduceIte, Bool.false_eq_true, false_iff, not_and]
        rintro _ ⟨S, _, hcard⟩
        have hle : S.card ≤ n := by simpa [n] using Finset.card_le_univ S
        omega
  · have hval_f : planarValidThresholdsBool n adj x.val.thresholds = false :=
      Bool.eq_false_of_not_eq_true hval
    have hval_f' : planarValidThresholdsBool x.val.graph.distinctVertices.length
        (buildAdjMat x.val.graph) x.val.thresholds = false := hval_f
    rw [hval_f']
    simp only [Bool.not_false, ↓reduceIte, Bool.false_eq_true, false_iff, not_and]
    intro hv _
    exact hval ((planarValidThresholdsBool_iff x.val).mpr hv)

/-! ### Polynomial-Time Bounds for `planarExp` and `decidePlanarHarmlessPadded` -/

private theorem computableInPolyTime_actVerts :
    ComputableInPolyTime (fun p : ℕ × List Bool ↦ actVerts p.1 p.2)
      (encPair encUnary (encList encBool)) (encList encUnary) := by
  unfold actVerts
  let encIn := encPair encUnary (encList encBool)
  refine filterWithInput (range.comp (fst encUnary (encList encBool))) ?_
  have hact := (snd encUnary (encList encBool)).comp (fst encIn encUnary)
  exact listGetDWithInput hact (snd encIn encUnary) false

private theorem computableInPolyTime_actAdj :
    ComputableInPolyTime (fun p : List ℕ × List (List Bool) ↦ actAdj p.1 p.2)
      (encPair (encList encUnary) (encList (encList encBool))) (encList (encList encBool)) := by
  unfold actAdj
  let encIn := encPair (encList encUnary) (encList (encList encBool))
  refine mapWithInput (fst (encList encUnary) (encList (encList encBool))) ?_
  let encQ := encPair encIn encUnary
  refine mapWithInput ((fst (encList encUnary) (encList (encList encBool))).comp
    (fst encIn encUnary)) ?_
  have hq := fst encQ encUnary
  have hadj := (snd (encList encUnary) (encList (encList encBool))).comp
    ((fst encIn encUnary).comp hq)
  have hu := (snd encIn encUnary).comp hq
  have hv := snd encQ encUnary
  exact computableInPolyTime_adjAt.comp ((hadj.prod hu).prod hv)

private theorem computableInPolyTime_actAllowed :
    ComputableInPolyTime (fun p : List ℕ × List Bool ↦ actAllowed p.1 p.2)
      (encPair (encList encUnary) (encList encBool)) (encList encBool) := by
  unfold actAllowed
  let encIn := encPair (encList encUnary) (encList encBool)
  refine mapWithInput (fst (encList encUnary) (encList encBool)) ?_
  exact listGetDWithInput ((snd (encList encUnary) (encList encBool)).comp (fst encIn encUnary))
    (snd encIn encUnary) false

private theorem computableInPolyTime_actCaps :
    ComputableInPolyTime (fun p : List ℕ × List ℕ ↦ actCaps p.1 p.2)
      (encPair (encList encUnary) (encList encUnary)) (encList encUnary) := by
  unfold actCaps
  let encIn := encPair (encList encUnary) (encList encUnary)
  refine mapWithInput (fst (encList encUnary) (encList encUnary)) ?_
  exact listGetDWithInput ((snd (encList encUnary) (encList encUnary)).comp (fst encIn encUnary))
    (snd encIn encUnary) 0

private theorem computableInPolyTime_cappedThresholds :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List ℕ ↦
        (List.range p.1.1).map fun i ↦ min (p.1.2 + 1) (p.2.getD i 0))
      (encPair (encPair encUnary encUnary) (encList encNat)) (encList encUnary) := by
  let encIn := encPair (encPair encUnary encUnary) (encList encNat)
  have hn := (fst encUnary encUnary).comp (fst (encPair encUnary encUnary) (encList encNat))
  refine mapWithInput (range.comp hn) ?_
  have hp := fst encIn encUnary
  have hi := snd encIn encUnary
  have hk1 := unary_add' ((snd encUnary encUnary).comp
    ((fst (encPair encUnary encUnary) (encList encNat)).comp hp)) (const 1)
  have hths := (snd (encPair encUnary encUnary) (encList encNat)).comp hp
  exact binary_min_unary' hk1 (listGetDWithInput hths hi 0)

theorem computableInPolyTime_planarExp :
    ComputableInPolyTime planarExp encPlanarHarmlessSetInstance encUnary := by
  unfold planarExp
  simp only [dpBudgetExp_def]
  have hx : ComputableInPolyTime (fun x : PlanarHarmlessSetInstance ↦ x.val)
      encPlanarHarmlessSetInstance encHarmlessSetInstance :=
    (id' (encIn := encPlanarHarmlessSetInstance)).of_enc_eq fun _ ↦ rfl
  have hg := encHarmlessSetInstance_graph_polyTime hx
  have hn := (length_list encNat).comp (Graph.computableInPolyTime_distinctVertices.comp hg)
  have hk' := binary_min_unary' hn (encHarmlessSetInstance_k_polyTime hx)
  have h18 := unary_mul.comp ((const 18).prod hk')
  have hb1 := unary_mul.comp ((const 2).prod
    (unary_add' (unary_mul.comp ((const 3).prod h18)) (const 3)))
  have hw := unary_add' (unary_mul.comp ((const 4).prod h18)) (const 3)
  have hb2 := unary_add'
    (unary_mul.comp ((unary_add' hk' (const 1)).prod (unary_add' hw (const 2))))
    (unary_add' hw (const 1))
  exact unary_max.comp (hb1.prod hb2)

theorem computableInPolyTime_decidePlanarHarmlessPadded :
    ComputableInPolyTime decidePlanarHarmlessPadded
      (encPair encPlanarHarmlessSetInstance encUnary) encBool := by
  unfold decidePlanarHarmlessPadded
  let encIn := encPair encPlanarHarmlessSetInstance encUnary
  have hx_val : ComputableInPolyTime (fun x : PlanarHarmlessSetInstance ↦ x.val)
      encPlanarHarmlessSetInstance encHarmlessSetInstance :=
    (id' (encIn := encPlanarHarmlessSetInstance)).of_enc_eq fun _ ↦ rfl
  have hx := hx_val.comp (fst encPlanarHarmlessSetInstance encUnary)
  have hbud := snd encPlanarHarmlessSetInstance encUnary
  have hg := encHarmlessSetInstance_graph_polyTime hx
  have hths := encHarmlessSetInstance_thresholds_polyTime hx
  have hkBin := encHarmlessSetInstance_k_polyTime hx
  have hn := (length_list encNat).comp (Graph.computableInPolyTime_distinctVertices.comp hg)
  have hadj := computableInPolyTime_buildAdjMat.comp hg
  have hvalid := computableInPolyTime_planarValidThresholdsBool.comp ((hn.prod hadj).prod hths)
  have hk0 := (binary_le' hkBin (const 0)).of_enc_eq fun _ ↦ rfl
  have hkn := (binary_le' hkBin (unary_to_binary.comp hn)).of_enc_eq fun _ ↦ rfl
  have hk' := binary_min_unary' hn hkBin
  have hcapsList := computableInPolyTime_cappedThresholds.comp ((hn.prod hk').prod hths)
  have hall := computableInPolyTime_computeAllowed.comp ((hn.prod hadj).prod hths)
  have hact := computableInPolyTime_reduceActive.comp ((hn.prod hadj).prod hall)
  have hfar := computableInPolyTime_hasFarActivePair.comp (((hn.prod hadj).prod hact).prod hk')
  have hvs := computableInPolyTime_actVerts.comp (hn.prod hact)
  have hm := (length_list encUnary).comp hvs
  have hadj' := computableInPolyTime_actAdj.comp (hvs.prod hadj)
  have hall' := computableInPolyTime_actAllowed.comp (hvs.prod hall)
  have hcaps' := computableInPolyTime_actCaps.comp (hvs.prod hcapsList)
  have h18 := unary_mul.comp ((const 18).prod hk')
  have hnodes := computableInPolyTime_buildTD.comp (((hm.prod h18).prod hadj').prod hbud)
  have hsolve := computableInPolyTime_solveTDHarmless.comp
    ((((((hm.prod hadj').prod hall').prod hcaps').prod hk').prod hnodes).prod hbud)
  have hbrFar := hfar.ite' (const true) hsolve
  have hbrK := (bool_not.comp hkn).ite' (const false) hbrFar
  have hbr0 := hk0.ite' (const true) hbrK
  exact ((bool_not.comp hvalid).ite' (const false) hbr0).of_enc_eq fun _ ↦ rfl

/-- **Theorem 7** (`main.tex:1625–1691`): **Harmless Set** restricted to Wagner-planar graphs is
fixed-parameter tractable (`FPT`) parameterized by the solution size `k`. -/
theorem planarHarmlessSet_in_FPT :
    PlanarHarmlessSet ∈ FPT encPlanarHarmlessSetInstance (fun x ↦ x.val.k) :=
  mem_FPT_of_padded_decider planarParamExp computableInPolyTime_decidePlanarHarmlessPadded
    computableInPolyTime_planarExp planarExp_le_planarParamExp
    decidePlanarHarmlessPadded_eq_true_iff

end PlanarFPT

/-! ### Part 3: Joint Non-Vacuity Witness for Theorem 7 -/

section NonVacuityPlanar

/-- Concrete triangle graph `K_3` on `[0, 1, 2]`. -/
@[expose] def k3Graph : Cslib.Complexity.Graph where
  vertices := [0, 1, 2]
  edges := [(0, 1), (1, 2), (0, 2)]

lemma k3Graph_isWagnerPlanar : k3Graph.induced.IsWagnerPlanar := by
  apply SimpleGraph.isWagnerPlanar_of_card_le_four
  have hcard : Fintype.card {v // v ∈ k3Graph.vertices} ≤ k3Graph.vertices.length := by
    calc Fintype.card {v // v ∈ k3Graph.vertices}
        ≤ Fintype.card k3Graph.vertices.toFinset := by
          refine Fintype.card_le_of_injective
            (fun v ↦ ⟨v.1, List.mem_toFinset.mpr v.2⟩) ?_
          intro a b hab
          exact Subtype.ext (congrArg Subtype.val hab)
      _ = k3Graph.vertices.toFinset.card := Fintype.card_coe _
      _ ≤ k3Graph.vertices.length := List.toFinset_card_le _
  exact hcard.trans (by decide : k3Graph.vertices.length ≤ 4)

/-- Joint non-vacuity witness for **Theorem 7**: `K_3` is Wagner-planar, admits a harmless set of
size `1` under thresholds `[2, 2, 2]` (`yes` instance), and admits no harmless set of size `1`
under thresholds `[1, 1, 1]` (`no` instance). -/
theorem planarHarmlessSet_nonvacuity_witness :
    (⟨{ graph := k3Graph, thresholds := [2, 2, 2], k := 1 }, k3Graph_isWagnerPlanar⟩ :
      PlanarHarmlessSetInstance) ∈ PlanarHarmlessSet ∧
    (⟨{ graph := k3Graph, thresholds := [1, 1, 1], k := 1 }, k3Graph_isWagnerPlanar⟩ :
      PlanarHarmlessSetInstance) ∉ PlanarHarmlessSet := by
  let xYes : HarmlessSetInstance := { graph := k3Graph, thresholds := [2, 2, 2], k := 1 }
  let xNo : HarmlessSetInstance := { graph := k3Graph, thresholds := [1, 1, 1], k := 1 }
  change xYes ∈ HarmlessSet ∧ xNo ∉ HarmlessSet
  rw [mem_HarmlessSet_iff_finGraph, mem_HarmlessSet_iff_finGraph]
  have hlen : k3Graph.distinctVertices.length = 3 := by decide
  have hlenYes : xYes.graph.distinctVertices.length = 3 := hlen
  have hlenNo : xNo.graph.distinctVertices.length = 3 := hlen
  have hkYes : xYes.k = 1 := rfl
  have hkNo : xNo.k = 1 := rfl
  have hvalYes : ∀ i : Fin xYes.graph.distinctVertices.length,
      1 ≤ xYes.finThreshold i ∧ xYes.finThreshold i ≤ xYes.finGraph.degree i :=
    (planarValidThresholdsBool_iff xYes).mp (by decide)
  constructor
  · refine ⟨hvalYes, ⟨{⟨0, by omega⟩}, fun v ↦ ?_, by simp [hkYes]⟩⟩
    have hdeg : degIn xYes.finGraph ({⟨0, by omega⟩} :
        Finset (Fin xYes.graph.distinctVertices.length)) v ≤ 1 := by
      rw [degIn_eq_card_filter]
      exact (Finset.card_filter_le _ _).trans (by simp)
    have htv : xYes.finThreshold v = 2 := by
      rcases (show v.val = 0 ∨ v.val = 1 ∨ v.val = 2 by omega) with h | h | h <;>
        simp [HarmlessSetInstance.finThreshold_def, xYes, h]
    omega
  · rintro ⟨_, ⟨S, hS, hcard⟩⟩
    obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    have hadj_mat : ∀ a b : Fin xNo.graph.distinctVertices.length, a.val ≠ b.val →
        xNo.finGraph.Adj a b := fun a b hne ↦ by
      have hadj := adjAt_buildAdjMat xNo a b
      have ha_cases : a.val = 0 ∨ a.val = 1 ∨ a.val = 2 := by omega
      have hb_cases : b.val = 0 ∨ b.val = 1 ∨ b.val = 2 := by omega
      have ht : adjAt (buildAdjMat k3Graph) a.val b.val = true := by
        rcases ha_cases with h | h | h <;> rcases hb_cases with k | k | k <;>
          simp only [h, k] <;> first | omega | decide
      change adjAt (buildAdjMat k3Graph) a.val b.val = decide (xNo.finGraph.Adj a b) at hadj
      rw [ht] at hadj
      exact of_decide_eq_true hadj.symm
    let v : Fin xNo.graph.distinctVertices.length :=
      if u.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
    have hne : v.val ≠ u.val := by
      dsimp only [v]
      split_ifs with h <;> simp <;> omega
    have hv_lt := hS v
    rw [degIn_eq_card_filter] at hv_lt
    have hpos : 0 < (S.filter (xNo.finGraph.Adj v)).card :=
      Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨hu, hadj_mat v u hne⟩⟩
    have htv : xNo.finThreshold v = 1 := by
      rcases (show v.val = 0 ∨ v.val = 1 ∨ v.val = 2 by omega) with h | h | h <;>
        simp [HarmlessSetInstance.finThreshold_def, xNo, h]
    omega

end NonVacuityPlanar

end Papers.arxiv_2111_06267
