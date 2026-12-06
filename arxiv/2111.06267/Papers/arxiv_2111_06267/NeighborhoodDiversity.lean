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

public import Papers.arxiv_2111_06267.NeighborhoodDiversityTheory
public import Papers.arxiv_2111_06267.ProximityILPSolver
import CslibFrontier.Computability.Complexity.Problems.Graph
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv

/-!
# Section 2 (Algorithm): FPT Algorithm Parameterized by Neighborhood Diversity

This module completes Section 2 (`main.tex:308–541`) of Gaikwad & Maity, *The Harmless Set
Problem*, by building on `NeighborhoodDiversityTheory.lean` and `ProximityILPSolver.lean`:

* Polynomial-time computation of the exact twin-equivalence partition (`ndReps`, `ndClasses`)
  matching `SimpleGraph.neighborhoodDiversity` (`ndReps_length_eq_neighborhoodDiversity`).
* Construction of the `k`-variable, `3 * k`-constraint `{-1, 0, 1}` ILP `buildNDILP` for each
  clique-regime bitmask `maskCode < 2 ^ k` and proof of exactness (`decideND_eq_true_iff`).
* **Theorem 1** (`theoremnd1`): `HarmlessSet ∈ FPT encHarmlessSetInstance (fun x =>
  x.toSimpleGraph.neighborhoodDiversity)`, proved unconditionally under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2111_06267

open SimpleGraph BigOperators Turing.MultiTapeTM Cslib.Complexity

/-! ### Exact polynomial-time twin partition and FPT algorithm (Theorem 1) -/

section NDAlgorithm

/-- Executable adjacency on vertex indices `0, ..., n - 1` of `x.graph.distinctVertices`. -/
@[expose] def finAdjBool (x : HarmlessSetInstance) (u v : ℕ) : Bool :=
  x.graph.adjBool (x.graph.distinctVertices.getD u 0) (x.graph.distinctVertices.getD v 0)

theorem finAdjBool_eq_true_iff (x : HarmlessSetInstance)
    (u v : Fin x.graph.distinctVertices.length) :
    finAdjBool x u.val v.val = true ↔ x.finGraph.Adj u v := by
  unfold finAdjBool
  rw [HarmlessSetInstance.finGraph_def]
  simp only [SimpleGraph.comap_adj, Cslib.Complexity.Graph.induced_adj,
    Cslib.Complexity.Graph.vertexEquiv_apply, Cslib.Complexity.Graph.adjBool_eq_true_iff]

/-- Executable valid-threshold check `1 ≤ t(u) ≤ deg(u)` for all `u < n`. -/
@[expose] def validThresholdsBool (x : HarmlessSetInstance) : Bool :=
  let n := x.graph.distinctVertices.length
  (List.range n).all fun u =>
    let tv := x.thresholds.getD u 0
    let deg := ((List.range n).filter fun v => finAdjBool x u v).length
    decide (1 ≤ tv) && decide (tv ≤ deg)

/-- Executable twin equivalence test `u = v ∨ AreTwins u v` on `0, ..., n - 1`. -/
@[expose] def twinEquivBool (x : HarmlessSetInstance) (u v : ℕ) : Bool :=
  let n := x.graph.distinctVertices.length
  (List.range n).all fun w =>
    decide (w = u) || decide (w = v) || (finAdjBool x u w == finAdjBool x v w)

/-- Canonical first representatives of the twin equivalence classes of `x.finGraph`. -/
def ndReps (x : HarmlessSetInstance) : List ℕ :=
  let n := x.graph.distinctVertices.length
  (List.range n).filter fun u => (List.range u).all fun v => !twinEquivBool x u v

/-- The twin equivalence classes of `x.finGraph`, one per representative in `ndReps x`. -/
def ndClasses (x : HarmlessSetInstance) : List (List ℕ) :=
  let n := x.graph.distinctVertices.length
  (ndReps x).map fun r => (List.range n).filter fun u => twinEquivBool x r u

/-- Capped threshold `min n (t u)` in unary, matching `t u` on all valid instances. -/
@[expose] def tCap (x : HarmlessSetInstance) (u : ℕ) : ℕ :=
  min x.graph.distinctVertices.length (x.thresholds.getD u 0)

/-- Minimum capped threshold of a vertex list `C` (computed in unary via `find?`). -/
@[expose] def classMinThrList (x : HarmlessSetInstance) (C : List ℕ) : ℕ :=
  let n := x.graph.distinctVertices.length
  ((List.range (n + 1)).find? fun thr => C.any fun u => decide (tCap x u = thr)).getD 0

/-- Multiplicity of `classMinThrList x C` inside `C`. -/
@[expose] def classAlphaList (x : HarmlessSetInstance) (C : List ℕ) : ℕ :=
  let thr := classMinThrList x C
  (C.filter fun u => decide (tCap x u = thr)).length

/-- Whether class `C` is a nontrivial clique (contains two adjacent vertices). -/
def classIsCliqueBool (x : HarmlessSetInstance) (C : List ℕ) : Bool :=
  C.any fun u => C.any fun v => finAdjBool x u v

/-- Build the `SmallILP` for `x` and clique-regime bitmask `maskCode` (`k = (ndReps x).length`
variables, `3 * k` constraints). -/
def buildNDILP (x : HarmlessSetInstance) (maskCode : ℕ) : SmallILP :=
  let reps := ndReps x
  let classes := ndClasses x
  let k := reps.length
  let lowerRows : List (List ℤ) :=
    (List.range k).map fun i => (List.range k).map fun j => if decide (j = i) then (-1 : ℤ) else 0
  let upperRows : List (List ℤ) :=
    (List.range k).map fun i => (List.range k).map fun j => if decide (j = i) then (1 : ℤ) else 0
  let thrRows : List (List ℤ) :=
    (List.range k).map fun i =>
      let ci := classes.getD i []
      let ri := reps.getD i 0
      let isClq := classIsCliqueBool x ci
      (List.range k).map fun j =>
        if decide (j = i) then (if isClq then (1 : ℤ) else 0)
        else if finAdjBool x ri (reps.getD j 0) then (1 : ℤ) else 0
  let lowerB : List ℤ :=
    (List.range k).map fun i =>
      let ci := classes.getD i []
      if classIsCliqueBool x ci && decide (digit 2 maskCode i = 1) then
        -(classAlphaList x ci : ℤ)
      else 0
  let upperB : List ℤ :=
    (List.range k).map fun i =>
      let ci := classes.getD i []
      if classIsCliqueBool x ci && decide (digit 2 maskCode i = 0) then
        (classAlphaList x ci : ℤ) - 1
      else (ci.length : ℤ)
  let thrB : List ℤ :=
    (List.range k).map fun i =>
      let ci := classes.getD i []
      let thr := (classMinThrList x ci : ℤ)
      if classIsCliqueBool x ci && decide (digit 2 maskCode i = 1) then thr
      else thr - 1
  { p := k
    A := lowerRows ++ upperRows ++ thrRows
    b := lowerB ++ upperB ++ thrB
    c := (List.range k).map fun _ => (1 : ℤ)
    target := (x.k : ℤ) }

/-- Padded FPT decider for `HarmlessSet` parameterized by neighborhood diversity. -/
def decideND (x : HarmlessSetInstance) (N : ℕ) : Bool :=
  validThresholdsBool x &&
  (List.range N).any fun maskCode =>
    decide (maskCode < 2 ^ (ndReps x).length) && solveSmallILP (buildNDILP x maskCode) N

/-- Unary padding exponent `smallILPExp k (3 * k)` where `k = (ndReps x).length`. -/
def ndExp (x : HarmlessSetInstance) : ℕ :=
  let k := (ndReps x).length
  smallILPExp k (3 * k)

/-! ### Equivalence relation property of twins and exactness of `ndReps` -/

private lemma twinEquiv_trans {W : Type*} {G : SimpleGraph W} {u v w : W}
    (huv : u = v ∨ G.AreTwins u v) (hvw : v = w ∨ G.AreTwins v w) :
    u = w ∨ G.AreTwins u w := by
  rcases huv with rfl | huv
  · exact hvw
  rcases hvw with rfl | hvw
  · exact Or.inr huv
  rcases eq_or_ne u w with rfl | huw
  · exact Or.inl rfl
  right
  refine ⟨huw, fun z hzu hzw => ?_⟩
  by_cases hzv : z = v
  · rw [hzv]
    by_cases hadj_uv : G.Adj u v
    · have hwu : G.Adj w u := (hvw.adj_iff huv.ne huw).mp hadj_uv.symm
      have hvw_adj : G.Adj v w := (huv.adj_iff huw.symm hvw.ne.symm).mp hwu.symm
      exact iff_of_true hadj_uv hvw_adj.symm
    · have hwu : ¬ G.Adj w u := fun h => hadj_uv ((hvw.adj_iff huv.ne huw).mpr h).symm
      have hvw_nadj : ¬ G.Adj v w := fun h => hwu ((huv.adj_iff huw.symm hvw.ne.symm).mpr h).symm
      exact iff_of_false hadj_uv (fun h => hvw_nadj h.symm)
  · exact (huv.adj_iff hzu hzv).trans (hvw.adj_iff hzv hzw)

theorem twinEquivBool_eq_true_iff (x : HarmlessSetInstance)
    (u v : Fin x.graph.distinctVertices.length) :
    twinEquivBool x u.val v.val = true ↔ u = v ∨ x.finGraph.AreTwins u v := by
  unfold twinEquivBool
  simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq]
  constructor
  · intro hall
    rcases eq_or_ne u v with rfl | huv
    · exact Or.inl rfl
    right
    refine ⟨huv, fun w hwu hwv => ?_⟩
    have hw := hall w.val w.isLt
    have hwu' : w.val ≠ u.val := fun h => hwu (Fin.ext h)
    have hwv' : w.val ≠ v.val := fun h => hwv (Fin.ext h)
    rcases hw with (h | h) | heq
    · exact (hwu' h).elim
    · exact (hwv' h).elim
    · rw [← finAdjBool_eq_true_iff, ← finAdjBool_eq_true_iff, heq]
  · intro h w hw
    rcases h with rfl | htw
    · exact Or.inr rfl
    · by_cases hwu : w = u.val
      · exact Or.inl (Or.inl hwu)
      · by_cases hwv : w = v.val
        · exact Or.inl (Or.inr hwv)
        · right
          have hiff := htw.adj_iff (w := ⟨w, hw⟩) (fun h => hwu (congrArg Fin.val h))
            (fun h => hwv (congrArg Fin.val h))
          rw [← finAdjBool_eq_true_iff, ← finAdjBool_eq_true_iff] at hiff
          cases h1 : finAdjBool x u.val w <;> cases h2 : finAdjBool x v.val w <;> simp_all

theorem validThresholdsBool_eq_true_iff (x : HarmlessSetInstance) :
    validThresholdsBool x = true ↔
      ∀ i : Fin x.graph.distinctVertices.length,
        1 ≤ x.finThreshold i ∧ x.finThreshold i ≤ x.finGraph.degree i := by
  unfold validThresholdsBool
  simp only [HarmlessSetInstance.finThreshold_def, List.all_eq_true, List.mem_range,
    Bool.and_eq_true, decide_eq_true_eq]
  have hdeg : ∀ i : Fin x.graph.distinctVertices.length,
      ((List.range x.graph.distinctVertices.length).filter (fun v => finAdjBool x i.val v)).length =
        x.finGraph.degree i := by
    intro i
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hnodup : ((List.range x.graph.distinctVertices.length).filter
        (fun v => finAdjBool x i.val v)).Nodup :=
      List.Nodup.filter _ List.nodup_range
    rw [← List.toFinset_card_of_nodup hnodup]
    refine Finset.card_bij (fun (v : ℕ) (hv : v ∈ _) =>
        (⟨v, List.mem_range.mp (List.mem_filter.mp (List.mem_toFinset.mp hv)).1⟩ :
          Fin x.graph.distinctVertices.length))
      (fun v hv => ?_) (fun a _ b _ h => congrArg Fin.val h) (fun w hw => ?_)
    · rw [SimpleGraph.mem_neighborFinset, ← finAdjBool_eq_true_iff]
      exact (List.mem_filter.mp (List.mem_toFinset.mp hv)).2
    · refine ⟨w.val, List.mem_toFinset.mpr (List.mem_filter.mpr
        ⟨List.mem_range.mpr w.isLt, ?_⟩), rfl⟩
      rw [finAdjBool_eq_true_iff]
      exact (SimpleGraph.mem_neighborFinset x.finGraph i w).mp hw
  constructor
  · intro h i
    have hi := h i.val i.isLt
    rwa [hdeg i] at hi
  · intro h u hu
    have hi := h ⟨u, hu⟩
    rwa [← hdeg ⟨u, hu⟩] at hi

private lemma list_getD_eq_getElem_nd {α : Type*} (l : List α) (i : ℕ) (d : α) (h : i < l.length) :
    l.getD i d = l[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]

/-- The `FinTwinPartition` of `x.finGraph` constructed by `ndReps x` and `ndClasses x`. -/
noncomputable def ndFinTwinPartition (x : HarmlessSetInstance) :
    FinTwinPartition x.finGraph (ndReps x).length where
  cls i :=
    let r : Fin x.graph.distinctVertices.length :=
      ⟨(ndReps x)[i.val], List.mem_range.mp (List.mem_filter.mp (List.getElem_mem i.isLt)).1⟩
    Finset.univ.filter fun u => u = r ∨ x.finGraph.AreTwins r u
  nonempty i := by
    let r : Fin x.graph.distinctVertices.length :=
      ⟨(ndReps x)[i.val], List.mem_range.mp (List.mem_filter.mp (List.getElem_mem i.isLt)).1⟩
    exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, Or.inl rfl⟩⟩
  disjoint i j hij := by
    rw [Finset.disjoint_left]
    intro u hui huj
    have hri_mem := List.mem_filter.mp (List.getElem_mem i.isLt)
    have hrj_mem := List.mem_filter.mp (List.getElem_mem j.isLt)
    let ri : Fin x.graph.distinctVertices.length := ⟨(ndReps x)[i.val], List.mem_range.mp hri_mem.1⟩
    let rj : Fin x.graph.distinctVertices.length := ⟨(ndReps x)[j.val], List.mem_range.mp hrj_mem.1⟩
    have h1 : ri = u ∨ x.finGraph.AreTwins ri u := by
      have := (Finset.mem_filter.mp hui).2; exact this.imp Eq.symm id
    have h2 : u = rj ∨ x.finGraph.AreTwins u rj := by
      have := (Finset.mem_filter.mp huj).2
      exact this.imp id (fun h => h.symm)
    have h12 : ri = rj ∨ x.finGraph.AreTwins ri rj := twinEquiv_trans h1 h2
    have hne_val : ri.val ≠ rj.val := by
      intro heq
      have hnd : (ndReps x).Nodup := List.Nodup.filter _ List.nodup_range
      have hidx := (List.Nodup.getElem_inj_iff hnd).mp heq
      exact hij (Fin.ext hidx)
    rcases lt_or_gt_of_ne hne_val with hlt | hgt
    · have hnot := List.all_eq_true.mp hrj_mem.2 ri.val (List.mem_range.mpr hlt)
      have htb : twinEquivBool x (ndReps x)[j.val] (ndReps x)[i.val] = true :=
        (twinEquivBool_eq_true_iff x rj ri).mpr (h12.imp Eq.symm (fun h => h.symm))
      rw [htb] at hnot
      exact absurd hnot (by decide)
    · have hnot := List.all_eq_true.mp hri_mem.2 rj.val (List.mem_range.mpr hgt)
      have htb : twinEquivBool x (ndReps x)[i.val] (ndReps x)[j.val] = true :=
        (twinEquivBool_eq_true_iff x ri rj).mpr h12
      rw [htb] at hnot
      exact absurd hnot (by decide)
  cover u := by
    let n := x.graph.distinctVertices.length
    let S := (List.range n).filter fun v => twinEquivBool x u.val v
    have hu_mem : u.val ∈ S :=
      List.mem_filter.mpr ⟨List.mem_range.mpr u.isLt,
        (twinEquivBool_eq_true_iff x u u).mpr (Or.inl rfl)⟩
    have hne : S.toFinset.Nonempty := ⟨u.val, List.mem_toFinset.mpr hu_mem⟩
    let r := S.toFinset.min' hne
    have hr_mem : r ∈ S := List.mem_toFinset.mp (Finset.min'_mem _ hne)
    have hr_lt : r < n := List.mem_range.mp (List.mem_filter.mp hr_mem).1
    have hr_tw : twinEquivBool x u.val r = true := (List.mem_filter.mp hr_mem).2
    have hr_rep : r ∈ ndReps x := by
      unfold ndReps
      rw [List.mem_filter]
      refine ⟨List.mem_range.mpr hr_lt, List.all_eq_true.mpr fun v hv => ?_⟩
      rw [List.mem_range] at hv
      have hv_lt : v < n := lt_trans hv hr_lt
      rw [Bool.not_eq_true']
      by_contra htv
      have htv' : twinEquivBool x r v = true := by
        cases h : twinEquivBool x r v <;> simp_all
      have huv : u = ⟨v, hv_lt⟩ ∨ x.finGraph.AreTwins u ⟨v, hv_lt⟩ :=
        twinEquiv_trans ((twinEquivBool_eq_true_iff x u ⟨r, hr_lt⟩).mp hr_tw)
          ((twinEquivBool_eq_true_iff x ⟨r, hr_lt⟩ ⟨v, hv_lt⟩).mp htv')
      have hvS : v ∈ S.toFinset := List.mem_toFinset.mpr
        (List.mem_filter.mpr ⟨List.mem_range.mpr hv_lt,
          (twinEquivBool_eq_true_iff x u ⟨v, hv_lt⟩).mpr huv⟩)
      have hle : r ≤ v := Finset.min'_le _ v hvS
      omega
    obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.getElem_of_mem hr_rep
    refine ⟨⟨idx, hidx_lt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ u, ?_⟩⟩
    have htw' := (twinEquivBool_eq_true_iff x u ⟨r, hr_lt⟩).mp hr_tw
    have hsym : ⟨r, hr_lt⟩ = u ∨ x.finGraph.AreTwins ⟨r, hr_lt⟩ u :=
      htw'.imp Eq.symm (fun h => h.symm)
    simpa [hidx_eq] using hsym.imp Eq.symm id
  isTwin i := by
    rw [SimpleGraph.isTwinClass_iff]
    intro u v hu hv huv
    have hri_mem := List.mem_filter.mp (List.getElem_mem i.isLt)
    let ri : Fin x.graph.distinctVertices.length := ⟨(ndReps x)[i.val], List.mem_range.mp hri_mem.1⟩
    have h1 : u = ri ∨ x.finGraph.AreTwins u ri :=
      (Finset.mem_filter.mp hu).2.imp id (fun h => h.symm)
    have h2 : ri = v ∨ x.finGraph.AreTwins ri v :=
      (Finset.mem_filter.mp hv).2.imp Eq.symm id
    exact (twinEquiv_trans h1 h2).resolve_left huv

/-- The number of canonical twin representatives `(ndReps x).length` equals the exact neighborhood
diversity `x.toSimpleGraph.neighborhoodDiversity`. -/
theorem ndReps_length_eq_neighborhoodDiversity (x : HarmlessSetInstance) :
    (ndReps x).length = x.toSimpleGraph.neighborhoodDiversity := by
  have hiso : x.finGraph.neighborhoodDiversity = x.toSimpleGraph.neighborhoodDiversity :=
    x.finGraphIso.neighborhoodDiversity_eq
  rw [← hiso]
  let P := ndFinTwinPartition x
  apply le_antisymm
  · obtain ⟨C, hpart, _⟩ := x.finGraph.exists_isTwinPartition_neighborhoodDiversity
    obtain ⟨_, hunion, htw_cls⟩ := SimpleGraph.isTwinPartition_iff.mp hpart
    have hex : ∀ i : Fin (ndReps x).length, ∃ j : Fin x.finGraph.neighborhoodDiversity,
        (⟨(ndReps x)[i.val],
          List.mem_range.mp (List.mem_filter.mp (List.getElem_mem i.isLt)).1⟩ :
          Fin x.graph.distinctVertices.length) ∈ C j := by
      intro i
      have hmem : (⟨(ndReps x)[i.val],
          List.mem_range.mp (List.mem_filter.mp (List.getElem_mem i.isLt)).1⟩ :
          Fin x.graph.distinctVertices.length) ∈ ⋃ j, C j := by
        rw [hunion]; trivial
      exact Set.mem_iUnion.mp hmem
    choose f hf using hex
    have hf_inj : Function.Injective f := by
      intro i₁ i₂ hfeq
      by_contra hne
      let r₁ : Fin x.graph.distinctVertices.length :=
        ⟨(ndReps x)[i₁.val], List.mem_range.mp (List.mem_filter.mp (List.getElem_mem i₁.isLt)).1⟩
      let r₂ : Fin x.graph.distinctVertices.length :=
        ⟨(ndReps x)[i₂.val], List.mem_range.mp (List.mem_filter.mp (List.getElem_mem i₂.isLt)).1⟩
      have hnd : (ndReps x).Nodup := List.Nodup.filter _ List.nodup_range
      have hr_ne : r₁ ≠ r₂ := fun h =>
        hne (Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp (congrArg Fin.val h)))
      have htw : x.finGraph.AreTwins r₁ r₂ :=
        (SimpleGraph.isTwinClass_iff.mp (htw_cls (f i₁))) (hf i₁) (hfeq ▸ hf i₂) hr_ne
      have hr₁_mem : r₁ ∈ P.cls i₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩
      have hr₁_mem2 : r₁ ∈ P.cls i₂ :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr htw.symm⟩
      exact Finset.disjoint_left.mp (P.disjoint i₁ i₂ hne) hr₁_mem hr₁_mem2
    have hcard := Fintype.card_le_of_injective f hf_inj
    simpa using hcard
  · have hhas : x.finGraph.HasNeighborhoodDiversity (ndReps x).length := by
      rw [SimpleGraph.hasNeighborhoodDiversity_iff]
      refine ⟨fun i => (P.cls i : Set _), SimpleGraph.isTwinPartition_iff.mpr
        ⟨fun i j hij => Finset.disjoint_coe.mpr (P.disjoint i j hij), ?_, fun i => P.isTwin i⟩⟩
      ext v
      simp only [Set.mem_iUnion, Finset.mem_coe, Set.mem_univ, iff_true]
      exact P.cover v
    exact hhas.neighborhoodDiversity_le

/-! ### Correctness of `buildNDILP` and `decideND` -/

private lemma ndClasses_getD_mem_iff (x : HarmlessSetInstance)
    (i : Fin (ndReps x).length) (u : Fin x.graph.distinctVertices.length) :
    u.val ∈ (ndClasses x).getD i.val [] ↔ u ∈ (ndFinTwinPartition x).cls i := by
  have hi : i.val < (ndClasses x).length := by simp [ndClasses]
  rw [list_getD_eq_getElem_nd _ _ _ hi]
  simp only [ndClasses, List.getElem_map, List.mem_filter, List.mem_range, u.isLt, true_and]
  have hri : (ndReps x)[i.val] < x.graph.distinctVertices.length :=
    List.mem_range.mp (List.mem_filter.mp (List.getElem_mem i.isLt)).1
  rw [twinEquivBool_eq_true_iff x ⟨(ndReps x)[i.val], hri⟩ u]
  simp only [ndFinTwinPartition, Finset.mem_filter, Finset.mem_univ, true_and]
  exact or_congr eq_comm Iff.rfl

private lemma ndClasses_getD_length (x : HarmlessSetInstance) (i : Fin (ndReps x).length) :
    ((ndClasses x).getD i.val []).length = ((ndFinTwinPartition x).cls i).card := by
  have hi : i.val < (ndClasses x).length := by simp [ndClasses]
  rw [list_getD_eq_getElem_nd _ _ _ hi]
  have hnd : ((ndClasses x)[i.val]).Nodup := by
    simp only [ndClasses, List.getElem_map]
    exact List.Nodup.filter _ List.nodup_range
  rw [← List.toFinset_card_of_nodup hnd]
  refine Finset.card_bij (fun (u : ℕ) (hu : u ∈ _) =>
      (⟨u, by
        have hm := List.mem_toFinset.mp hu
        simp only [ndClasses, List.getElem_map, List.mem_filter, List.mem_range] at hm
        exact hm.1⟩ : Fin x.graph.distinctVertices.length))
    (fun u hu => ?_) (fun a _ b _ h => congrArg Fin.val h) (fun u hu => ?_)
  · have hm := List.mem_toFinset.mp hu
    rw [← list_getD_eq_getElem_nd _ _ _ hi] at hm
    exact (ndClasses_getD_mem_iff x i _).mp hm
  · refine ⟨u.val, List.mem_toFinset.mpr ?_, rfl⟩
    rw [← list_getD_eq_getElem_nd _ _ _ hi]
    exact (ndClasses_getD_mem_iff x i u).mpr hu

private lemma classIsCliqueBool_iff (x : HarmlessSetInstance) (i : Fin (ndReps x).length) :
    classIsCliqueBool x ((ndClasses x).getD i.val []) = true ↔
      (ndFinTwinPartition x).isCliqueClass i := by
  unfold classIsCliqueBool
  rw [FinTwinPartition.isCliqueClass_def]
  simp only [List.any_eq_true]
  have hi : i.val < (ndClasses x).length := by simp [ndClasses]
  have hlt : ∀ u ∈ (ndClasses x).getD i.val [], u < x.graph.distinctVertices.length := by
    intro u hu
    rw [list_getD_eq_getElem_nd _ _ _ hi] at hu
    simp only [ndClasses, List.getElem_map, List.mem_filter, List.mem_range] at hu
    exact hu.1
  constructor
  · rintro ⟨u, hu, v, hv, hadj⟩
    refine ⟨⟨u, hlt u hu⟩, (ndClasses_getD_mem_iff x i _).mp hu,
      ⟨v, hlt v hv⟩, (ndClasses_getD_mem_iff x i _).mp hv, (finAdjBool_eq_true_iff x _ _).mp hadj⟩
  · rintro ⟨u, hu, v, hv, hadj⟩
    exact ⟨u.val, (ndClasses_getD_mem_iff x i u).mpr hu,
      v.val, (ndClasses_getD_mem_iff x i v).mpr hv, (finAdjBool_eq_true_iff x u v).mpr hadj⟩

theorem tCap_eq_finThreshold (x : HarmlessSetInstance)
    (hvalid : ∀ i : Fin x.graph.distinctVertices.length,
      1 ≤ x.finThreshold i ∧ x.finThreshold i ≤ x.finGraph.degree i)
    (u : Fin x.graph.distinctVertices.length) :
    tCap x u.val = x.finThreshold u := by
  unfold tCap
  rw [HarmlessSetInstance.finThreshold_def]
  have hle : x.finThreshold u ≤ x.graph.distinctVertices.length := by
    have h1 := (hvalid u).2
    have h2 : x.finGraph.degree u ≤ Fintype.card (Fin x.graph.distinctVertices.length) := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      exact Finset.card_le_univ _
    simpa [Fintype.card_fin] using h1.trans h2
  exact Nat.min_eq_right hle

private lemma classMinThrList_eq (x : HarmlessSetInstance)
    (hvalid : ∀ i : Fin x.graph.distinctVertices.length,
      1 ≤ x.finThreshold i ∧ x.finThreshold i ≤ x.finGraph.degree i)
    (i : Fin (ndReps x).length) :
    classMinThrList x ((ndClasses x).getD i.val []) =
      classThreshold x.finThreshold ((ndFinTwinPartition x).cls i)
        ((ndFinTwinPartition x).nonempty i) := by
  let P := ndFinTwinPartition x
  let C := (ndClasses x).getD i.val []
  let thr := classThreshold x.finThreshold (P.cls i) (P.nonempty i)
  have hi : i.val < (ndClasses x).length := by simp [ndClasses]
  have hlt : ∀ u ∈ C, u < x.graph.distinctVertices.length := by
    intro u hu
    dsimp only [C] at hu
    rw [list_getD_eq_getElem_nd _ _ _ hi] at hu
    simp only [ndClasses, List.getElem_map, List.mem_filter, List.mem_range] at hu
    exact hu.1
  have hex_thr : ∃ u ∈ C, tCap x u = thr := by
    obtain ⟨u, huC, htu⟩ := exists_mem_classThreshold x.finThreshold (P.cls i) (P.nonempty i)
    exact ⟨u.val, (ndClasses_getD_mem_iff x i u).mpr huC,
      (tCap_eq_finThreshold x hvalid u).trans htu⟩
  have hthr_le : thr ≤ x.graph.distinctVertices.length := by
    obtain ⟨u, _, htu⟩ := hex_thr
    rw [← htu]; exact Nat.min_le_left _ _
  have hpred_iff : ∀ k : ℕ, (C.any fun u => decide (tCap x u = k)) = true ↔
    ∃ u ∈ C, tCap x u = k := by
    intro k; simp [List.any_eq_true]
  have hnone_lt : ∀ k < thr, (C.any fun u => decide (tCap x u = k)) = false := by
    intro k hk
    rw [Bool.eq_false_iff]
    intro htrue
    obtain ⟨u, huC, htu⟩ := (hpred_iff k).mp htrue
    let uf : Fin x.graph.distinctVertices.length := ⟨u, hlt u huC⟩
    have hufC : uf ∈ P.cls i := (ndClasses_getD_mem_iff x i uf).mp huC
    have hge : thr ≤ x.finThreshold uf :=
      classThreshold_le x.finThreshold (P.cls i) (P.nonempty i) hufC
    rw [← tCap_eq_finThreshold x hvalid uf] at hge
    change thr ≤ tCap x u at hge
    omega
  have hfind : ((List.range (x.graph.distinctVertices.length + 1)).find?
      fun k => C.any fun u => decide (tCap x u = k)) = some thr := by
    rw [List.find?_eq_some_iff_append]
    refine ⟨(hpred_iff thr).mpr hex_thr, List.range thr,
      (List.range (x.graph.distinctVertices.length + 1 - (thr + 1))).map (fun j => thr + 1 + j),
      ?_, fun k hk => ?_⟩
    · apply List.ext_getElem
      · simp; omega
      · intro idx h1 h2
        simp only [List.length_range] at h1
        by_cases hlt' : idx < thr
        · rw [List.getElem_range, List.getElem_append_left (by simp [hlt']), List.getElem_range]
        · by_cases heq : idx = thr
          · subst heq
            rw [List.getElem_range, List.getElem_append_right (by simp)]
            simp
          · have hgt : thr + 1 ≤ idx := by omega
            rw [List.getElem_range, List.getElem_append_right (by simp; omega)]
            simp only [List.length_range]
            rw [List.getElem_cons]
            split_ifs
            · omega
            · simp only [List.getElem_map, List.getElem_range]; omega
    · have hfalse := hnone_lt k (List.mem_range.mp hk)
      simp [hfalse]
  unfold classMinThrList
  dsimp only
  rw [show (List.find? (fun thr => ((ndClasses x).getD i.val []).any fun u => decide (tCap x u =
    thr))
      (List.range (x.graph.distinctVertices.length + 1))) = some thr from hfind]
  rfl

private lemma classAlphaList_eq (x : HarmlessSetInstance)
    (hvalid : ∀ i : Fin x.graph.distinctVertices.length,
      1 ≤ x.finThreshold i ∧ x.finThreshold i ≤ x.finGraph.degree i)
    (i : Fin (ndReps x).length) :
    classAlphaList x ((ndClasses x).getD i.val []) =
      classMinCount x.finThreshold ((ndFinTwinPartition x).cls i)
        ((ndFinTwinPartition x).nonempty i) := by
  unfold classAlphaList
  rw [classMinCount_def]
  rw [classMinThrList_eq x hvalid i]
  have hi : i.val < (ndClasses x).length := by simp [ndClasses]
  have hnd : (((ndClasses x).getD i.val []).filter fun u =>
      decide (tCap x u = classThreshold x.finThreshold ((ndFinTwinPartition x).cls i)
        ((ndFinTwinPartition x).nonempty i))).Nodup := by
    rw [list_getD_eq_getElem_nd _ _ _ hi]
    simp only [ndClasses, List.getElem_map]
    exact List.Nodup.filter _ (List.Nodup.filter _ List.nodup_range)
  rw [← List.toFinset_card_of_nodup hnd]
  refine Finset.card_bij (fun (u : ℕ) (hu : u ∈ _) =>
      (⟨u, by
        have hm := (List.mem_filter.mp (List.mem_toFinset.mp hu)).1
        rw [list_getD_eq_getElem_nd _ _ _ hi] at hm
        simp only [ndClasses, List.getElem_map, List.mem_filter, List.mem_range] at hm
        exact hm.1⟩ : Fin x.graph.distinctVertices.length))
    (fun u hu => ?_) (fun a _ b _ h => congrArg Fin.val h) (fun u hu => ?_)
  · obtain ⟨huC, htu⟩ := List.mem_filter.mp (List.mem_toFinset.mp hu)
    rw [decide_eq_true_eq] at htu
    refine Finset.mem_filter.mpr ⟨(ndClasses_getD_mem_iff x i _).mp huC, ?_⟩
    rwa [← tCap_eq_finThreshold x hvalid]
  · obtain ⟨huC, htu⟩ := Finset.mem_filter.mp hu
    refine ⟨u.val, List.mem_toFinset.mpr (List.mem_filter.mpr
      ⟨(ndClasses_getD_mem_iff x i u).mpr huC, decide_eq_true ?_⟩), rfl⟩
    rwa [tCap_eq_finThreshold x hvalid u]

private lemma typeAdj_iff_reps_adj (x : HarmlessSetInstance)
    (i j : Fin (ndReps x).length) (hij : i ≠ j) :
    (ndFinTwinPartition x).typeAdj i j ↔
      finAdjBool x ((ndReps x).getD i.val 0) ((ndReps x).getD j.val 0) = true := by
  let P := ndFinTwinPartition x
  have hri_lt : (ndReps x)[i.val] < x.graph.distinctVertices.length :=
    List.mem_range.mp (List.mem_filter.mp (List.getElem_mem i.isLt)).1
  have hrj_lt : (ndReps x)[j.val] < x.graph.distinctVertices.length :=
    List.mem_range.mp (List.mem_filter.mp (List.getElem_mem j.isLt)).1
  let ri : Fin x.graph.distinctVertices.length := ⟨(ndReps x)[i.val], hri_lt⟩
  let rj : Fin x.graph.distinctVertices.length := ⟨(ndReps x)[j.val], hrj_lt⟩
  have hri_mem : ri ∈ P.cls i := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩
  have hrj_mem : rj ∈ P.cls j := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩
  rw [list_getD_eq_getElem_nd _ _ _ i.isLt, list_getD_eq_getElem_nd _ _ _ j.isLt]
  rw [← P.adj_between_iff hij hri_mem hrj_mem, ← finAdjBool_eq_true_iff x ri rj]

private lemma buildNDILP_valid_and_recession (x : HarmlessSetInstance) (maskCode : ℕ) :
    let inst := buildNDILP x maskCode
    inst.p = (ndReps x).length ∧
    inst.A.length = 3 * (ndReps x).length ∧
    inst.IsValid ∧
    inst.HasBoundedRecession := by
  intro inst
  have hp : inst.p = (ndReps x).length := rfl
  have hAlen : inst.A.length = 3 * (ndReps x).length := by
    simp only [inst, buildNDILP, List.length_append, List.length_map, List.length_range]
    omega
  have hblen : inst.b.length = inst.A.length := by
    simp only [inst, buildNDILP, List.length_append, List.length_map, List.length_range]
  have hclen : inst.c.length = inst.p := by
    simp [inst, buildNDILP]
  have hrows : ∀ r ∈ inst.A, r.length = inst.p ∧ ∀ a ∈ r, |a| ≤ 1 := by
    intro r hr
    simp only [inst, buildNDILP, List.mem_append, List.mem_map, List.mem_range] at hr
    rcases hr with (⟨i, _, rfl⟩ | ⟨i, _, rfl⟩) | ⟨i, _, rfl⟩
    · refine ⟨by simp [hp], fun a ha => ?_⟩
      simp only [List.mem_map, List.mem_range] at ha
      obtain ⟨j, _, rfl⟩ := ha; split_ifs <;> decide
    · refine ⟨by simp [hp], fun a ha => ?_⟩
      simp only [List.mem_map, List.mem_range] at ha
      obtain ⟨j, _, rfl⟩ := ha; split_ifs <;> decide
    · refine ⟨by simp [hp], fun a ha => ?_⟩
      simp only [List.mem_map, List.mem_range] at ha
      obtain ⟨j, _, rfl⟩ := ha; split_ifs <;> decide
  have hrec : inst.HasBoundedRecession := by
    refine inst.hasBoundedRecession_of_unit_rows ?_ ?_
    · intro j
      refine ⟨⟨(ndReps x).length + j.val, by rw [hAlen]; have := j.isLt; omega⟩, fun k => ?_⟩
      rw [SmallILP.toMatrix_def]
      have hk_lt : k.val < (ndReps x).length := hp ▸ k.isLt
      have hrow_eq : inst.A.getD ((ndReps x).length + j.val) [] =
          (List.range (ndReps x).length).map fun j' =>
            if decide (j' = j.val) then (1 : ℤ) else 0 := by
        rw [list_getD_eq_getElem_nd _ _ _ (by rw [hAlen]; have := j.isLt; omega)]
        simp only [inst, buildNDILP]
        rw [List.getElem_append_left (by simp; have := j.isLt; omega)]
        rw [List.getElem_append_right (by simp)]
        simp [List.getElem_map, List.getElem_range]
      rw [hrow_eq, list_getD_eq_getElem_nd _ _ _ (by simp [hk_lt]), List.getElem_map,
        List.getElem_range]
      by_cases hkj : k = j
      · subst hkj; simp
      · have hne : k.val ≠ j.val := fun h => hkj (Fin.ext h)
        simp [hkj, hne]
    · intro j
      refine ⟨⟨j.val, by rw [hAlen]; have := j.isLt; omega⟩, fun k => ?_⟩
      rw [SmallILP.toMatrix_def]
      have hk_lt : k.val < (ndReps x).length := hp ▸ k.isLt
      have hrow_eq : inst.A.getD j.val [] =
          (List.range (ndReps x).length).map fun j' =>
            if decide (j' = j.val) then (-1 : ℤ) else 0 := by
        rw [list_getD_eq_getElem_nd _ _ _ (by rw [hAlen]; have := j.isLt; omega)]
        simp only [inst, buildNDILP]
        rw [List.getElem_append_left (by simp; have := j.isLt; omega)]
        rw [List.getElem_append_left
          (by simp only [List.length_map, List.length_range]; exact j.isLt)]
        simp [List.getElem_map, List.getElem_range]
      rw [hrow_eq, list_getD_eq_getElem_nd _ _ _ (by simp [hk_lt]), List.getElem_map,
        List.getElem_range]
      by_cases hkj : k = j
      · subst hkj; simp
      · have hne : k.val ≠ j.val := fun h => hkj (Fin.ext h)
        simp [hkj, hne]
  exact ⟨hp, hAlen, ⟨hblen, hclen, hrows⟩, hrec⟩

private lemma buildNDILP_feasible_iff (x : HarmlessSetInstance)
    (hvalid : ∀ i : Fin x.graph.distinctVertices.length,
      1 ≤ x.finThreshold i ∧ x.finThreshold i ≤ x.finGraph.degree i)
    (maskCode : ℕ) (z : Fin (ndReps x).length → ℤ) :
    let _ := Classical.propDecidable
    (buildNDILP x maskCode).IsFeasibleInt z ↔
      (∀ i : Fin (ndReps x).length, 0 ≤ z i) ∧
      (∀ i : Fin (ndReps x).length, z i ≤ (((ndFinTwinPartition x).cls i).card : ℤ)) ∧
      (∀ i : Fin (ndReps x).length, (ndFinTwinPartition x).isCliqueClass i →
        if decide (digit 2 maskCode i.val = 1) then
          (classMinCount x.finThreshold ((ndFinTwinPartition x).cls i)
            ((ndFinTwinPartition x).nonempty i) : ℤ) ≤ z i
        else
          z i < (classMinCount x.finThreshold ((ndFinTwinPartition x).cls i)
            ((ndFinTwinPartition x).nonempty i) : ℤ)) ∧
      (∀ i : Fin (ndReps x).length,
        let extSum : ℤ := ∑ j ∈ Finset.univ.filter
            (fun j => (ndFinTwinPartition x).typeAdj i j), z j
        if (ndFinTwinPartition x).isCliqueClass i then
          if decide (digit 2 maskCode i.val = 1) then
            (z i - 1) + extSum < (classThreshold x.finThreshold ((ndFinTwinPartition x).cls i)
              ((ndFinTwinPartition x).nonempty i) : ℤ)
          else
            z i + extSum < (classThreshold x.finThreshold ((ndFinTwinPartition x).cls i)
              ((ndFinTwinPartition x).nonempty i) : ℤ)
        else
          extSum < (classThreshold x.finThreshold ((ndFinTwinPartition x).cls i)
            ((ndFinTwinPartition x).nonempty i) : ℤ)) ∧
      (x.k : ℤ) ≤ ∑ i : Fin (ndReps x).length, z i := by
  classical
  have hAlen : (buildNDILP x maskCode).A.length = 3 * (ndReps x).length :=
    (buildNDILP_valid_and_recession x maskCode).2.1
  have hdigit01 : ∀ i : ℕ, digit 2 maskCode i = 0 ∨ digit 2 maskCode i = 1 := by
    intro i; rw [digit_eq (by omega : 0 < 2)]; omega
  have hobj_eq : ∑ j : Fin (ndReps x).length, (buildNDILP x maskCode).toC j * z j =
      ∑ i : Fin (ndReps x).length, z i := by
    refine Finset.sum_congr rfl fun j _ => ?_
    erw [SmallILP.toC_def]
    rw [list_getD_eq_getElem_nd _ _ _ (by simp [buildNDILP, j.isLt])]
    simp [buildNDILP]
  have hrow_lower : ∀ i : Fin (ndReps x).length,
      (∑ j : Fin (ndReps x).length,
        (buildNDILP x maskCode).toMatrix ⟨i.val, by rw [hAlen]; omega⟩ j * z j ≤
        (buildNDILP x maskCode).toB ⟨i.val, by rw [hAlen]; omega⟩) ↔
      (if (ndFinTwinPartition x).isCliqueClass i ∧ digit 2 maskCode i.val = 1 then
        (classMinCount x.finThreshold ((ndFinTwinPartition x).cls i)
          ((ndFinTwinPartition x).nonempty i) : ℤ) ≤ z i
      else 0 ≤ z i) := by
    intro i
    have hrow_i : (buildNDILP x maskCode).A.getD i.val [] =
        (List.range (ndReps x).length).map fun j' =>
          if decide (j' = i.val) then (-1 : ℤ) else 0 := by
      rw [list_getD_eq_getElem_nd _ _ _ (by rw [hAlen]; omega)]
      simp only [buildNDILP]
      rw [List.getElem_append_left (by simp; omega)]
      rw [List.getElem_append_left (by simp [i.isLt])]
      simp [List.getElem_map, List.getElem_range]
    have hA : ∑ j : Fin (ndReps x).length,
        (buildNDILP x maskCode).toMatrix ⟨i.val, by rw [hAlen]; omega⟩ j * z j = -z i := by
      rw [Finset.sum_eq_single i]
      · erw [SmallILP.toMatrix_def]
        rw [hrow_i, list_getD_eq_getElem_nd _ _ _ (by simp [i.isLt]), List.getElem_map,
          List.getElem_range]; simp
      · intro j _ hji
        erw [SmallILP.toMatrix_def]
        have hne : j.val ≠ i.val := fun h => hji (Fin.ext h)
        rw [hrow_i, list_getD_eq_getElem_nd _ _ _ (by simp [j.isLt]), List.getElem_map,
          List.getElem_range]; simp [hne]
      · intro h; exact (h (Finset.mem_univ i)).elim
    have hB : (buildNDILP x maskCode).toB ⟨i.val, by rw [hAlen]; omega⟩ =
        if (ndFinTwinPartition x).isCliqueClass i ∧ digit 2 maskCode i.val = 1 then
          -(classMinCount x.finThreshold ((ndFinTwinPartition x).cls i)
            ((ndFinTwinPartition x).nonempty i) : ℤ)
        else 0 := by
      rw [SmallILP.toB_def]; dsimp only
      rw [list_getD_eq_getElem_nd _ _ _ (by simp [buildNDILP]; omega)]
      simp only [buildNDILP]
      rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp [i.isLt])]
      simp only [List.getElem_map, List.getElem_range]
      rw [classAlphaList_eq x hvalid i]
      by_cases hc : (ndFinTwinPartition x).isCliqueClass i
      · have hcb : classIsCliqueBool x ((ndClasses x).getD i.val []) = true :=
          (classIsCliqueBool_iff x i).mpr hc
        rw [hcb]; by_cases hd : digit 2 maskCode i.val = 1 <;> simp [hc, hd]
      · have hcb : classIsCliqueBool x ((ndClasses x).getD i.val []) = false :=
          Bool.eq_false_iff.mpr (fun h => hc ((classIsCliqueBool_iff x i).mp h))
        rw [hcb]; simp [hc]
    rw [hA, hB]; split_ifs <;> omega
  have hrow_upper : ∀ i : Fin (ndReps x).length,
      (∑ j : Fin (ndReps x).length,
        (buildNDILP x maskCode).toMatrix ⟨(ndReps x).length + i.val, by rw [hAlen]; omega⟩ j * z j ≤
        (buildNDILP x maskCode).toB ⟨(ndReps x).length + i.val, by rw [hAlen]; omega⟩) ↔
      (if (ndFinTwinPartition x).isCliqueClass i ∧ digit 2 maskCode i.val = 0 then
        z i < (classMinCount x.finThreshold ((ndFinTwinPartition x).cls i)
          ((ndFinTwinPartition x).nonempty i) : ℤ)
      else z i ≤ (((ndFinTwinPartition x).cls i).card : ℤ)) := by
    intro i
    have hrow_i : (buildNDILP x maskCode).A.getD ((ndReps x).length + i.val) [] =
        (List.range (ndReps x).length).map fun j' =>
          if decide (j' = i.val) then (1 : ℤ) else 0 := by
      rw [list_getD_eq_getElem_nd _ _ _ (by rw [hAlen]; omega)]
      simp only [buildNDILP]
      rw [List.getElem_append_left (by simp), List.getElem_append_right (by simp)]
      simp [List.getElem_map, List.getElem_range]
    have hA : ∑ j : Fin (ndReps x).length,
        (buildNDILP x maskCode).toMatrix ⟨(ndReps x).length + i.val, by rw [hAlen]; omega⟩ j * z j =
        z i := by
      rw [Finset.sum_eq_single i]
      · erw [SmallILP.toMatrix_def]
        rw [hrow_i, list_getD_eq_getElem_nd _ _ _ (by simp [i.isLt]), List.getElem_map,
          List.getElem_range]; simp
      · intro j _ hji
        erw [SmallILP.toMatrix_def]
        have hne : j.val ≠ i.val := fun h => hji (Fin.ext h)
        rw [hrow_i, list_getD_eq_getElem_nd _ _ _ (by simp [j.isLt]), List.getElem_map,
          List.getElem_range]; simp [hne]
      · intro h; exact (h (Finset.mem_univ i)).elim
    have hB : (buildNDILP x maskCode).toB ⟨(ndReps x).length + i.val, by rw [hAlen]; omega⟩ =
        if (ndFinTwinPartition x).isCliqueClass i ∧ digit 2 maskCode i.val = 0 then
          (classMinCount x.finThreshold ((ndFinTwinPartition x).cls i)
            ((ndFinTwinPartition x).nonempty i) : ℤ) - 1
        else (((ndFinTwinPartition x).cls i).card : ℤ) := by
      rw [SmallILP.toB_def]
      dsimp only
      rw [list_getD_eq_getElem_nd _ _ _ (by simp [buildNDILP]; omega)]
      simp only [buildNDILP]
      rw [List.getElem_append_left (by simp)]
      rw [List.getElem_append_right (by simp)]
      simp only [List.length_map, List.length_range, Nat.add_sub_cancel_left, List.getElem_map,
        List.getElem_range]
      rw [classAlphaList_eq x hvalid i, ndClasses_getD_length x i]
      by_cases hc : (ndFinTwinPartition x).isCliqueClass i
      · have hcb : classIsCliqueBool x ((ndClasses x).getD i.val []) = true :=
          (classIsCliqueBool_iff x i).mpr hc
        rw [hcb]
        by_cases hd : digit 2 maskCode i.val = 0 <;> simp [hc, hd]
      · have hcb : classIsCliqueBool x ((ndClasses x).getD i.val []) = false :=
          Bool.eq_false_iff.mpr (fun h => hc ((classIsCliqueBool_iff x i).mp h))
        rw [hcb]
        simp [hc]
    rw [hA, hB]
    split_ifs <;> omega
  have hrow_thr : ∀ i : Fin (ndReps x).length,
      (∑ j : Fin (ndReps x).length,
        (buildNDILP x maskCode).toMatrix ⟨2 * (ndReps x).length +
          i.val, by rw [hAlen]; omega⟩ j * z j ≤
        (buildNDILP x maskCode).toB ⟨2 * (ndReps x).length + i.val, by rw [hAlen]; omega⟩) ↔
      (let extSum : ℤ := ∑ j ∈ Finset.univ.filter
          (fun j => (ndFinTwinPartition x).typeAdj i j), z j
       if (ndFinTwinPartition x).isCliqueClass i then
         if decide (digit 2 maskCode i.val = 1) then
           (z i - 1) + extSum < (classThreshold x.finThreshold ((ndFinTwinPartition x).cls i)
             ((ndFinTwinPartition x).nonempty i) : ℤ)
         else
           z i + extSum < (classThreshold x.finThreshold ((ndFinTwinPartition x).cls i)
             ((ndFinTwinPartition x).nonempty i) : ℤ)
       else
         extSum < (classThreshold x.finThreshold ((ndFinTwinPartition x).cls i)
           ((ndFinTwinPartition x).nonempty i) : ℤ)) := by
    intro i
    have hrow_i : (buildNDILP x maskCode).A.getD (2 * (ndReps x).length + i.val) [] =
        (List.range (ndReps x).length).map fun j' =>
          if decide (j' = i.val) then
            if classIsCliqueBool x ((ndClasses x).getD i.val []) then (1 : ℤ) else 0
          else if finAdjBool x ((ndReps x).getD i.val 0) ((ndReps x).getD j' 0) then 1 else 0 := by
      rw [list_getD_eq_getElem_nd _ _ _ (by rw [hAlen]; omega)]
      simp only [buildNDILP]
      rw [List.getElem_append_right (by simp; omega)]
      have hidx : 2 * (ndReps x).length + i.val -
          ((ndReps x).length + (ndReps x).length) = i.val := by omega
      simp only [List.length_append, List.length_map, List.length_range, hidx,
        List.getElem_map, List.getElem_range]
    have hA_entry : ∀ j : Fin (ndReps x).length,
        (buildNDILP x maskCode).toMatrix ⟨2 * (ndReps x).length + i.val, by rw [hAlen]; omega⟩ j =
          if j = i then (if (ndFinTwinPartition x).isCliqueClass i then 1 else 0)
          else if (ndFinTwinPartition x).typeAdj i j then 1 else 0 := by
      intro j
      erw [SmallILP.toMatrix_def]
      dsimp only
      rw [hrow_i, list_getD_eq_getElem_nd _ _ _ (by simp [j.isLt]), List.getElem_map,
        List.getElem_range]
      by_cases hji : j = i
      · subst hji
        simp only [decide_true, ↓reduceIte]
        by_cases hc : (ndFinTwinPartition x).isCliqueClass j
        · rw [(classIsCliqueBool_iff x j).mpr hc]; simp [hc]
        · have hcb : classIsCliqueBool x ((ndClasses x).getD j.val []) = false :=
            Bool.eq_false_iff.mpr (fun h => hc ((classIsCliqueBool_iff x j).mp h))
          rw [hcb]; simp [hc]
      · have hne : j.val ≠ i.val := fun h => hji (Fin.ext h)
        simp only [hji, hne, decide_false, Bool.false_eq_true, ↓reduceIte]
        by_cases ht : (ndFinTwinPartition x).typeAdj i j
        · rw [(typeAdj_iff_reps_adj x i j (Ne.symm hji)).mp ht]; simp [ht]
        · have hfb : finAdjBool x ((ndReps x).getD i.val 0) ((ndReps x).getD j.val 0) = false :=
            Bool.eq_false_iff.mpr (fun h => ht ((typeAdj_iff_reps_adj x i j (Ne.symm hji)).mpr h))
          rw [hfb]; simp [ht]
    have hA : ∑ j : Fin (ndReps x).length,
        (buildNDILP x maskCode).toMatrix ⟨2 * (ndReps x).length +
          i.val, by rw [hAlen]; omega⟩ j * z j =
        (if (ndFinTwinPartition x).isCliqueClass i then z i else 0) +
          ∑ j ∈ Finset.univ.filter (fun j => (ndFinTwinPartition x).typeAdj i j), z j := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      congr 1
      · rw [hA_entry i]; simp
      · have hsub : Finset.univ.filter (fun j => (ndFinTwinPartition x).typeAdj i j) ⊆
            Finset.univ.erase i :=
          fun j hj => Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hj).2.1.symm, Finset.mem_univ _⟩
        rw [← Finset.sum_subset hsub]
        · refine Finset.sum_congr rfl fun j hj => ?_
          have ht := (Finset.mem_filter.mp hj).2
          rw [hA_entry j]
          simp only [ht.1.symm, ht, ↓reduceIte, one_mul]
        · intro j hj hnot
          have hji : j ≠ i := (Finset.mem_erase.mp hj).1
          have hnt : ¬ (ndFinTwinPartition x).typeAdj i j :=
            fun h => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          rw [hA_entry j]
          simp only [hji, hnt, ↓reduceIte, zero_mul]
    have hB : (buildNDILP x maskCode).toB ⟨2 * (ndReps x).length + i.val, by rw [hAlen]; omega⟩ =
        if (ndFinTwinPartition x).isCliqueClass i ∧ digit 2 maskCode i.val = 1 then
          (classThreshold x.finThreshold ((ndFinTwinPartition x).cls i)
            ((ndFinTwinPartition x).nonempty i) : ℤ)
        else (classThreshold x.finThreshold ((ndFinTwinPartition x).cls i)
          ((ndFinTwinPartition x).nonempty i) : ℤ) - 1 := by
      rw [SmallILP.toB_def]
      dsimp only
      rw [list_getD_eq_getElem_nd _ _ _ (by simp [buildNDILP]; omega)]
      simp only [buildNDILP]
      rw [List.getElem_append_right (by simp; omega)]
      have hidx : 2 * (ndReps x).length + i.val -
          ((ndReps x).length + (ndReps x).length) = i.val := by omega
      simp only [List.length_append, List.length_map, List.length_range, hidx,
        List.getElem_map, List.getElem_range]
      rw [classMinThrList_eq x hvalid i]
      by_cases hc : (ndFinTwinPartition x).isCliqueClass i
      · have hcb : classIsCliqueBool x ((ndClasses x).getD i.val []) = true :=
          (classIsCliqueBool_iff x i).mpr hc
        rw [hcb]
        by_cases hd : digit 2 maskCode i.val = 1 <;> simp [hc, hd]
      · have hcb : classIsCliqueBool x ((ndClasses x).getD i.val []) = false :=
          Bool.eq_false_iff.mpr (fun h => hc ((classIsCliqueBool_iff x i).mp h))
        rw [hcb]
        simp [hc]
    rw [hA, hB]
    dsimp only
    by_cases hc : (ndFinTwinPartition x).isCliqueClass i
    · by_cases hd : digit 2 maskCode i.val = 1 <;> simp [hc, hd]; omega
    · simp [hc]
  erw [SmallILP.IsFeasibleInt_def]
  constructor
  · rintro ⟨hrows, hobj⟩
    have hobj_eq' : ∑ j : Fin (buildNDILP x maskCode).p, (buildNDILP x maskCode).toC j * z j =
        ∑ i : Fin (ndReps x).length, z i := hobj_eq
    have hobj' : (x.k : ℤ) ≤ ∑ i : Fin (ndReps x).length, z i := by
      have ht : (buildNDILP x maskCode).target = (x.k : ℤ) := rfl
      rw [ht, hobj_eq'] at hobj
      exact hobj
    refine ⟨fun i => ?_, fun i => ?_, fun i hc => ?_, fun i => ?_, hobj'⟩
    · have hl := (hrow_lower i).mp (hrows ⟨i.val, by rw [hAlen]; omega⟩)
      split_ifs at hl
      · exact le_trans (Nat.cast_nonneg _) hl
      · exact hl
    · have hu := (hrow_upper i).mp (hrows ⟨(ndReps x).length + i.val, by rw [hAlen]; omega⟩)
      split_ifs at hu
      · have hle := classMinCount_le_card x.finThreshold ((ndFinTwinPartition x).cls i)
          ((ndFinTwinPartition x).nonempty i)
        omega
      · exact hu
    · by_cases hd : digit 2 maskCode i.val = 1
      · simp only [hd, decide_true, ↓reduceIte]
        have hl := (hrow_lower i).mp (hrows ⟨i.val, by rw [hAlen]; omega⟩)
        simpa [hc, hd] using hl
      · have hd0 : digit 2 maskCode i.val = 0 := (hdigit01 i.val).resolve_right hd
        simp only [hd, decide_false, Bool.false_eq_true, ↓reduceIte]
        have hu := (hrow_upper i).mp (hrows ⟨(ndReps x).length + i.val, by rw [hAlen]; omega⟩)
        simpa [hc, hd0] using hu
    · have hr := (hrow_thr i).mp (hrows ⟨2 * (ndReps x).length + i.val, by rw [hAlen]; omega⟩)
      convert hr
      simp only [decide_eq_true_eq]
  · rintro ⟨h0, hle, hmask, hthr, hobj⟩
    have hobj_eq' : ∑ j : Fin (buildNDILP x maskCode).p, (buildNDILP x maskCode).toC j * z j =
        ∑ i : Fin (ndReps x).length, z i := hobj_eq
    refine ⟨fun idx => ?_, ?_⟩
    swap
    · have ht : (buildNDILP x maskCode).target = (x.k : ℤ) := rfl
      rw [ht, hobj_eq']
      exact hobj
    have hidx_lt : idx.val < 3 * (ndReps x).length := hAlen ▸ idx.isLt
    by_cases h1 : idx.val < (ndReps x).length
    · refine (hrow_lower ⟨idx.val, h1⟩).mpr ?_
      by_cases hc : (ndFinTwinPartition x).isCliqueClass ⟨idx.val, h1⟩ ∧
          digit 2 maskCode idx.val = 1
      · simp only [hc]
        simpa [hc.2] using hmask ⟨idx.val, h1⟩ hc.1
      · simp only [hc]
        exact h0 ⟨idx.val, h1⟩
    · by_cases h2 : idx.val < 2 * (ndReps x).length
      · let i : Fin (ndReps x).length := ⟨idx.val - (ndReps x).length, by omega⟩
        have heq : idx = ⟨(ndReps x).length + i.val, by rw [hAlen]; omega⟩ :=
          Fin.ext (by simp [i]; omega)
        rw [heq]
        refine (hrow_upper i).mpr ?_
        by_cases hc : (ndFinTwinPartition x).isCliqueClass i ∧ digit 2 maskCode i.val = 0
        · simp only [hc]
          have hne1 : digit 2 maskCode i.val ≠ 1 := by omega
          simpa [hne1] using hmask i hc.1
        · simp only [hc]
          exact hle i
      · let i : Fin (ndReps x).length := ⟨idx.val - 2 * (ndReps x).length, by omega⟩
        have heq : idx = ⟨2 * (ndReps x).length + i.val, by rw [hAlen]; omega⟩ :=
          Fin.ext (by simp [i]; omega)
        rw [heq]
        refine (hrow_thr i).mpr ?_
        convert hthr i
        simp only [decide_eq_true_eq]

/-- Exact correctness of the padded neighborhood-diversity decider `decideND`. -/
theorem decideND_eq_true_iff (x : HarmlessSetInstance) :
    decideND x (2 ^ ndExp x) = true ↔ x ∈ HarmlessSet := by
  classical
  rw [mem_HarmlessSet_iff_finGraph]
  unfold decideND
  rw [Bool.and_eq_true, validThresholdsBool_eq_true_iff]
  refine and_congr_right fun hvalid => ?_
  rw [nd_ilp_characterization (ndFinTwinPartition x) x.finThreshold x.k, List.any_eq_true]
  have hpow_le : 2 ^ (ndReps x).length ≤ 2 ^ ndExp x := by
    apply Nat.pow_le_pow_right (by omega)
    unfold ndExp
    rw [smallILPExp_def]
    omega
  constructor
  · rintro ⟨maskCode, _, hstep⟩
    rw [Bool.and_eq_true, decide_eq_true_eq] at hstep
    have hprops := buildNDILP_valid_and_recession x maskCode
    have hm : (buildNDILP x maskCode).p = 0 ∨ 1 ≤ (buildNDILP x maskCode).A.length := by
      rw [hprops.1, hprops.2.1]; omega
    have hN : 2 ^ smallILPExp (buildNDILP x maskCode).p (buildNDILP x maskCode).A.length ≤
        2 ^ ndExp x := by
      rw [hprops.1, hprops.2.1]; rfl
    obtain ⟨z, hz⟩ :=
      (solveSmallILP_eq_true_iff (buildNDILP x maskCode) (2 ^ ndExp x)
        hprops.2.2.1 hprops.2.2.2 hm hN).mp hstep.2
    obtain ⟨h0, hle, hmask, hthr, hobj⟩ := (buildNDILP_feasible_iff x hvalid maskCode z).mp hz
    refine ⟨fun i => decide (digit 2 maskCode i.val = 1), fun i => (z i).toNat,
      fun i => ?_, fun i hc => ?_, fun i => ?_, ?_⟩
    · have h0i := h0 i; have hlei := hle i; dsimp only; omega
    · have hm := hmask i hc; have h0i := h0 i
      dsimp only
      by_cases hd : digit 2 maskCode i.val = 1 <;> simp [hd] at hm ⊢ <;> omega
    · have ht := hthr i
      dsimp only at ht ⊢
      have hsum_cast : ((∑ j ∈ Finset.univ.filter
          (fun j => (ndFinTwinPartition x).typeAdj i j), (z j).toNat : ℕ) : ℤ) =
          ∑ j ∈ Finset.univ.filter (fun j => (ndFinTwinPartition x).typeAdj i j), z j := by
        push_cast
        exact Finset.sum_congr rfl fun j _ => Int.toNat_of_nonneg (h0 j)
      have hz_i : ((z i).toNat : ℤ) = z i := Int.toNat_of_nonneg (h0 i)
      rw [← hsum_cast] at ht
      by_cases hc : (ndFinTwinPartition x).isCliqueClass i
      · by_cases hd : digit 2 maskCode i.val = 1
        · simp only [hc, hd, decide_true, ↓reduceIte] at ht ⊢
          have hm := hmask i hc; simp only [hd, decide_true, ↓reduceIte] at hm
          have h1 : 1 ≤ classMinCount x.finThreshold ((ndFinTwinPartition x).cls i)
              ((ndFinTwinPartition x).nonempty i) := one_le_classMinCount _ _ _
          omega
        · simp only [hc, hd, decide_false, Bool.false_eq_true, ↓reduceIte] at ht ⊢
          omega
      · simp only [hc, ↓reduceIte] at ht ⊢
        omega
    · have hsum_cast : ((∑ i : Fin (ndReps x).length, (z i).toNat : ℕ) : ℤ) =
          ∑ i : Fin (ndReps x).length, z i := by
        push_cast
        exact Finset.sum_congr rfl fun i _ => Int.toNat_of_nonneg (h0 i)
      rw [← hsum_cast] at hobj
      exact Int.ofNat_le.mp hobj
  · rintro ⟨mask, xv, hle, hmask, hthr, hobj⟩
    let bits : List ℕ := List.ofFn fun i : Fin (ndReps x).length => if mask i then 1 else 0
    have hbits_lt : ∀ d ∈ bits, d < 2 := by
      intro d hd; obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hd; split_ifs <;> omega
    let maskCode : ℕ := encodeDigitsList 2 bits
    have hcode_lt : maskCode < 2 ^ (ndReps x).length := by
      have h := encodeDigitsList_lt 2 bits hbits_lt
      simpa [maskCode, bits, List.length_ofFn] using h
    have hdig : ∀ i : Fin (ndReps x).length, digit 2 maskCode i.val = if mask i then 1 else 0 := by
      intro i
      rw [digit_encodeDigitsList 2 bits hbits_lt i.val (by simp [bits])]
      simp [bits, List.getD_eq_getElem?_getD]
    refine ⟨maskCode, List.mem_range.mpr (lt_of_lt_of_le hcode_lt hpow_le), ?_⟩
    rw [Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨hcode_lt, ?_⟩
    have hprops := buildNDILP_valid_and_recession x maskCode
    have hm : (buildNDILP x maskCode).p = 0 ∨ 1 ≤ (buildNDILP x maskCode).A.length := by
      rw [hprops.1, hprops.2.1]; omega
    have hN : 2 ^ smallILPExp (buildNDILP x maskCode).p (buildNDILP x maskCode).A.length ≤
        2 ^ ndExp x := by
      rw [hprops.1, hprops.2.1]; rfl
    rw [solveSmallILP_eq_true_iff (buildNDILP x maskCode) (2 ^ ndExp x)
      hprops.2.2.1 hprops.2.2.2 hm hN]
    refine ⟨fun i => (xv i : ℤ), (buildNDILP_feasible_iff x hvalid maskCode _).mpr ?_⟩
    refine ⟨fun i => Nat.cast_nonneg _, fun i => Int.ofNat_le.mpr (hle i), ?_, ?_, ?_⟩
    · intro i hc
      have hmi := hmask i hc
      rw [hdig i]
      cases h : mask i <;> simp [h] at hmi ⊢ <;> omega
    · intro i
      have hti := hthr i
      dsimp only at hti ⊢
      rw [hdig i]
      have hsum : (∑ j ∈ Finset.univ.filter (fun j => (ndFinTwinPartition x).typeAdj i j),
            (xv j : ℤ)) =
          ((∑ j ∈ Finset.univ.filter (fun j => (ndFinTwinPartition x).typeAdj i j),
            xv j : ℕ) : ℤ) := by
        push_cast; rfl
      rw [hsum]
      by_cases hc : (ndFinTwinPartition x).isCliqueClass i
      · cases h : mask i
        · simp only [hc, h, Bool.false_eq_true, ↓reduceIte, zero_ne_one, decide_false] at hti ⊢
          omega
        · simp only [hc, h, ↓reduceIte, decide_true] at hti ⊢
          have hm := hmask i hc; simp only [h, ↓reduceIte] at hm
          have h1 : 1 ≤ classMinCount x.finThreshold ((ndFinTwinPartition x).cls i)
              ((ndFinTwinPartition x).nonempty i) := one_le_classMinCount _ _ _
          omega
      · simp only [hc, ↓reduceIte] at hti ⊢
        omega
    · have hsum : (∑ i : Fin (ndReps x).length, (xv i : ℤ)) =
          ((∑ i : Fin (ndReps x).length, xv i : ℕ) : ℤ) := by
        push_cast; rfl
      rw [hsum]
      exact Int.ofNat_le.mpr hobj

/-! ### Polynomial-time computability and Theorem 1 -/

section PolyTimeND

open ComputableInPolyTime

attribute [local irreducible] encHarmlessSetInstance encGraph encIntBin encNat
  encUnary encList encPair encBool

private theorem computableInPolyTime_distinctVerts :
    ComputableInPolyTime (fun x : HarmlessSetInstance => x.graph.distinctVertices)
      encHarmlessSetInstance (encList encNat) :=
  Cslib.Complexity.Graph.computableInPolyTime_distinctVertices.comp
    (encHarmlessSetInstance_graph_polyTime id')

theorem computableInPolyTime_n :
    ComputableInPolyTime (fun x : HarmlessSetInstance => x.graph.distinctVertices.length)
      encHarmlessSetInstance encUnary :=
  (length_list encNat).comp computableInPolyTime_distinctVerts

theorem computableInPolyTime_finAdjBool :
    ComputableInPolyTime (fun q : (HarmlessSetInstance × ℕ) × ℕ => finAdjBool q.1.1 q.1.2 q.2)
      (encPair (encPair encHarmlessSetInstance encUnary) encUnary) encBool := by
  unfold finAdjBool
  have hx : ComputableInPolyTime (fun q : (HarmlessSetInstance × ℕ) × ℕ => q.1.1)
      (encPair (encPair encHarmlessSetInstance encUnary) encUnary) encHarmlessSetInstance :=
    (fst _ _).comp (fst _ _)
  have hvs := computableInPolyTime_distinctVerts.comp hx
  exact Cslib.Complexity.Graph.computableInPolyTime_adjBool_comp
    (encHarmlessSetInstance_graph_polyTime hx)
    (listGetDWithInput hvs ((snd _ _).comp (fst _ _)) 0)
    (listGetDWithInput hvs (snd _ _) 0)

attribute [local irreducible] finAdjBool

theorem computableInPolyTime_validThresholdsBool :
    ComputableInPolyTime validThresholdsBool encHarmlessSetInstance encBool := by
  unfold validThresholdsBool
  dsimp only
  refine allWithInput (range.comp computableInPolyTime_n) ?_
  have hx : ComputableInPolyTime (fun q : HarmlessSetInstance × ℕ => q.1)
      (encPair encHarmlessSetInstance encUnary) encHarmlessSetInstance := fst _ _
  have hu : ComputableInPolyTime (fun q : HarmlessSetInstance × ℕ => q.2)
      (encPair encHarmlessSetInstance encUnary) encUnary := snd _ _
  have htv : ComputableInPolyTime (fun q : HarmlessSetInstance × ℕ => q.1.thresholds.getD q.2 0)
      (encPair encHarmlessSetInstance encUnary) encNat :=
    listGetDWithInput (encHarmlessSetInstance_thresholds_polyTime hx) hu 0
  have hdeg : ComputableInPolyTime
      (fun q : HarmlessSetInstance × ℕ =>
        ((List.range q.1.graph.distinctVertices.length).filter
          fun v => finAdjBool q.1 q.2 v).length)
      (encPair encHarmlessSetInstance encUnary) encUnary :=
    (length_list encUnary).comp
      (filterWithInput (range.comp (computableInPolyTime_n.comp hx))
        computableInPolyTime_finAdjBool)
  have h1 : ComputableInPolyTime
      (fun q : HarmlessSetInstance × ℕ => decide (1 ≤ q.1.thresholds.getD q.2 0))
      (encPair encHarmlessSetInstance encUnary) encBool :=
    (bool_not.comp (binary_lt' htv (const 1))).of_enc_eq fun q =>
      congrArg encBool (Bool.eq_iff_iff.mpr (by simp [List.getD_eq_getElem?_getD]; omega))
  have h2 : ComputableInPolyTime
      (fun q : HarmlessSetInstance × ℕ =>
        decide (q.1.thresholds.getD q.2 0 ≤
          ((List.range q.1.graph.distinctVertices.length).filter fun v =>
            finAdjBool q.1 q.2 v).length))
      (encPair encHarmlessSetInstance encUnary) encBool :=
    (bool_not.comp (binary_lt' (unary_to_binary.comp hdeg) htv)).of_enc_eq fun q =>
      congrArg encBool (Bool.eq_iff_iff.mpr (by simp [List.getD_eq_getElem?_getD]))
  exact bool_and' h1 h2

attribute [local irreducible] validThresholdsBool

theorem computableInPolyTime_twinEquivBool :
    ComputableInPolyTime (fun q : (HarmlessSetInstance × ℕ) × ℕ => twinEquivBool q.1.1 q.1.2 q.2)
      (encPair (encPair encHarmlessSetInstance encUnary) encUnary) encBool := by
  unfold twinEquivBool
  dsimp only
  refine allWithInput (range.comp (computableInPolyTime_n.comp ((fst _ _).comp (fst _ _)))) ?_
  have hx : ComputableInPolyTime (fun y : ((HarmlessSetInstance × ℕ) × ℕ) × ℕ => y.1.1.1)
      (encPair (encPair (encPair encHarmlessSetInstance encUnary) encUnary) encUnary)
      encHarmlessSetInstance := (fst _ _).comp ((fst _ _).comp (fst _ _))
  have hu : ComputableInPolyTime (fun y : ((HarmlessSetInstance × ℕ) × ℕ) × ℕ => y.1.1.2)
      (encPair (encPair (encPair encHarmlessSetInstance encUnary) encUnary) encUnary) encUnary :=
    (snd _ _).comp ((fst _ _).comp (fst _ _))
  have hv : ComputableInPolyTime (fun y : ((HarmlessSetInstance × ℕ) × ℕ) × ℕ => y.1.2)
      (encPair (encPair (encPair encHarmlessSetInstance encUnary) encUnary) encUnary) encUnary :=
    (snd _ _).comp (fst _ _)
  have hw : ComputableInPolyTime (fun y : ((HarmlessSetInstance × ℕ) × ℕ) × ℕ => y.2)
      (encPair (encPair (encPair encHarmlessSetInstance encUnary) encUnary) encUnary) encUnary :=
    snd _ _
  have h1 : ComputableInPolyTime
      (fun y : ((HarmlessSetInstance × ℕ) × ℕ) × ℕ => decide (y.2 = y.1.1.2))
      (encPair (encPair (encPair encHarmlessSetInstance encUnary) encUnary) encUnary) encBool :=
    (unary_beq hw hu).of_enc_eq fun _ => by simp [beq_eq_decide]
  have h2 : ComputableInPolyTime
      (fun y : ((HarmlessSetInstance × ℕ) × ℕ) × ℕ => decide (y.2 = y.1.2))
      (encPair (encPair (encPair encHarmlessSetInstance encUnary) encUnary) encUnary) encBool :=
    (unary_beq hw hv).of_enc_eq fun _ => by simp [beq_eq_decide]
  have hau := computableInPolyTime_finAdjBool.comp ((hx.prod hu).prod hw)
  have hav := computableInPolyTime_finAdjBool.comp ((hx.prod hv).prod hw)
  have heq : ComputableInPolyTime
      (fun y : ((HarmlessSetInstance × ℕ) × ℕ) × ℕ =>
        finAdjBool y.1.1.1 y.1.1.2 y.2 == finAdjBool y.1.1.1 y.1.2 y.2)
      (encPair (encPair (encPair encHarmlessSetInstance encUnary) encUnary) encUnary) encBool :=
    (of_finite (encIn := encPair encBool encBool) (encOut := encBool)
      (fun p : Bool × Bool => p.1 == p.2)).comp (hau.prod hav)
  exact bool_or' (bool_or' h1 h2) heq

attribute [local irreducible] twinEquivBool

private theorem computableInPolyTime_ndReps :
    ComputableInPolyTime ndReps encHarmlessSetInstance (encList encUnary) := by
  unfold ndReps
  dsimp only
  refine filterWithInput (range.comp computableInPolyTime_n) ?_
  refine allWithInput (range.comp (snd _ _)) ?_
  exact bool_not.comp computableInPolyTime_twinEquivBool

attribute [local irreducible] ndReps

private theorem computableInPolyTime_ndClasses :
    ComputableInPolyTime ndClasses encHarmlessSetInstance (encList (encList encUnary)) := by
  unfold ndClasses
  dsimp only
  refine mapWithInput computableInPolyTime_ndReps ?_
  exact filterWithInput (range.comp (computableInPolyTime_n.comp (fst _ _)))
    computableInPolyTime_twinEquivBool

attribute [local irreducible] ndClasses

theorem computableInPolyTime_tCap :
    ComputableInPolyTime (fun q : HarmlessSetInstance × ℕ => tCap q.1 q.2)
      (encPair encHarmlessSetInstance encUnary) encUnary := by
  unfold tCap
  exact binary_min_unary' (computableInPolyTime_n.comp (fst _ _))
    (listGetDWithInput (encHarmlessSetInstance_thresholds_polyTime (fst _ _)) (snd _ _) 0)

attribute [local irreducible] tCap

theorem computableInPolyTime_classMinThrList :
    ComputableInPolyTime (fun q : HarmlessSetInstance × List ℕ => classMinThrList q.1 q.2)
      (encPair encHarmlessSetInstance (encList encUnary)) encUnary := by
  unfold classMinThrList
  dsimp only
  have hfind : ComputableInPolyTime
      (fun q : HarmlessSetInstance × List ℕ =>
        (List.range (q.1.graph.distinctVertices.length + 1)).find? fun thr =>
          q.2.any fun u => decide (tCap q.1 u = thr))
      (encPair encHarmlessSetInstance (encList encUnary)) (encOption encUnary) := by
    refine findWithInput
      (range.comp (unary_add' (computableInPolyTime_n.comp (fst _ _)) (const 1))) ?_
    have hlist : ComputableInPolyTime
        (fun p : (HarmlessSetInstance × List ℕ) × ℕ => p.1.2)
        (encPair (encPair encHarmlessSetInstance (encList encUnary)) encUnary)
        (encList encUnary) :=
      (snd _ _).comp (fst _ _)
    refine anyWithInput hlist ?_
    have htc : ComputableInPolyTime
        (fun y : ((HarmlessSetInstance × List ℕ) × ℕ) × ℕ => tCap y.1.1.1 y.2)
        (encPair (encPair (encPair encHarmlessSetInstance (encList encUnary)) encUnary) encUnary)
        encUnary :=
      computableInPolyTime_tCap.comp
        (((fst _ _).comp ((fst _ _).comp (fst _ _))).prod (snd _ _))
    have hthr : ComputableInPolyTime
        (fun y : ((HarmlessSetInstance × List ℕ) × ℕ) × ℕ => y.1.2)
        (encPair (encPair (encPair encHarmlessSetInstance (encList encUnary)) encUnary) encUnary)
        encUnary := (snd _ _).comp (fst _ _)
    exact (unary_beq htc hthr).of_enc_eq fun _ => by simp [beq_eq_decide]
  exact (optionGetD encUnary).comp (hfind.prod (const 0))

attribute [local irreducible] classMinThrList

theorem computableInPolyTime_classAlphaList :
    ComputableInPolyTime (fun q : HarmlessSetInstance × List ℕ => classAlphaList q.1 q.2)
      (encPair encHarmlessSetInstance (encList encUnary)) encUnary := by
  unfold classAlphaList
  dsimp only
  refine (length_list encUnary).comp (filterWithInput (snd _ _) ?_)
  have htc : ComputableInPolyTime
      (fun p : (HarmlessSetInstance × List ℕ) × ℕ => tCap p.1.1 p.2)
      (encPair (encPair encHarmlessSetInstance (encList encUnary)) encUnary) encUnary :=
    computableInPolyTime_tCap.comp (((fst _ _).comp (fst _ _)).prod (snd _ _))
  have hthr : ComputableInPolyTime
      (fun p : (HarmlessSetInstance × List ℕ) × ℕ => classMinThrList p.1.1 p.1.2)
      (encPair (encPair encHarmlessSetInstance (encList encUnary)) encUnary) encUnary :=
    computableInPolyTime_classMinThrList.comp (fst _ _)
  exact (unary_beq htc hthr).of_enc_eq fun _ => by simp [beq_eq_decide]

attribute [local irreducible] classAlphaList

private theorem computableInPolyTime_classIsCliqueBool :
    ComputableInPolyTime (fun q : HarmlessSetInstance × List ℕ => classIsCliqueBool q.1 q.2)
      (encPair encHarmlessSetInstance (encList encUnary)) encBool := by
  unfold classIsCliqueBool
  refine anyWithInput (snd _ _) (anyWithInput ((snd _ _).comp (fst _ _)) ?_)
  exact computableInPolyTime_finAdjBool.comp
    ((((fst _ _).comp ((fst _ _).comp (fst _ _))).prod ((snd _ _).comp (fst _ _))).prod (snd _ _))

attribute [local irreducible] classIsCliqueBool

theorem computableInPolyTime_digit2 :
    ComputableInPolyTime (fun q : ℕ × ℕ => digit 2 q.1 q.2)
      (encPair encUnary encUnary) encUnary := by
  simp only [digit_def]
  have hcode : ComputableInPolyTime (fun q : ℕ × ℕ => q.1) (encPair encUnary encUnary) encUnary :=
    fst _ _
  have hj : ComputableInPolyTime (fun q : ℕ × ℕ => q.2) (encPair encUnary encUnary) encUnary :=
    snd _ _
  have hpow : ComputableInPolyTime (fun q : ℕ × ℕ => 2 ^ q.2) (encPair encUnary encUnary) encNat :=
    binary_two_pow.comp hj
  have hdiv : ComputableInPolyTime (fun q : ℕ × ℕ => q.1 / 2 ^ q.2)
      (encPair encUnary encUnary) encNat :=
    binary_div' (unary_to_binary.comp hcode) hpow
  have hmod : ComputableInPolyTime (fun q : ℕ × ℕ => (q.1 / 2 ^ q.2) % 2)
      (encPair encUnary encUnary) encNat :=
    binary_mod' hdiv (const 2)
  exact binary_min_unary' (const 2) hmod

attribute [local irreducible] digit

private theorem computableInPolyTime_buildNDILP :
    ComputableInPolyTime (fun q : HarmlessSetInstance × ℕ => buildNDILP q.1 q.2)
      (encPair encHarmlessSetInstance encUnary) encSmallILP := by
  unfold buildNDILP
  dsimp only
  have hx : ComputableInPolyTime (fun q : HarmlessSetInstance × ℕ => q.1)
      (encPair encHarmlessSetInstance encUnary) encHarmlessSetInstance := fst _ _
  have hm : ComputableInPolyTime (fun q : HarmlessSetInstance × ℕ => q.2)
      (encPair encHarmlessSetInstance encUnary) encUnary := snd _ _
  have hreps := computableInPolyTime_ndReps.comp hx
  have hcls := computableInPolyTime_ndClasses.comp hx
  have hk : ComputableInPolyTime (fun q : HarmlessSetInstance × ℕ => (ndReps q.1).length)
      (encPair encHarmlessSetInstance encUnary) encUnary := (length_list encUnary).comp hreps
  have hlowerA : ComputableInPolyTime
      (fun q : HarmlessSetInstance × ℕ =>
        (List.range (ndReps q.1).length).map fun i =>
          (List.range (ndReps q.1).length).map fun j => if decide (j = i) then (-1 : ℤ) else 0)
      (encPair encHarmlessSetInstance encUnary) (encList (encList encIntBin)) := by
    refine mapWithInput (range.comp hk) (mapWithInput (range.comp (hk.comp (fst _ _))) ?_)
    have hcond : ComputableInPolyTime
        (fun y : ((HarmlessSetInstance × ℕ) × ℕ) × ℕ => decide (y.2 = y.1.2))
        (encPair (encPair (encPair encHarmlessSetInstance encUnary) encUnary) encUnary) encBool :=
      (unary_beq (snd _ _) ((snd _ _).comp (fst _ _))).of_enc_eq fun _ => by simp [beq_eq_decide]
    exact hcond.ite' (const (-1 : ℤ)) (const (0 : ℤ))
  have hupperA : ComputableInPolyTime
      (fun q : HarmlessSetInstance × ℕ =>
        (List.range (ndReps q.1).length).map fun i =>
          (List.range (ndReps q.1).length).map fun j => if decide (j = i) then (1 : ℤ) else 0)
      (encPair encHarmlessSetInstance encUnary) (encList (encList encIntBin)) := by
    refine mapWithInput (range.comp hk) (mapWithInput (range.comp (hk.comp (fst _ _))) ?_)
    have hcond : ComputableInPolyTime
        (fun y : ((HarmlessSetInstance × ℕ) × ℕ) × ℕ => decide (y.2 = y.1.2))
        (encPair (encPair (encPair encHarmlessSetInstance encUnary) encUnary) encUnary) encBool :=
      (unary_beq (snd _ _) ((snd _ _).comp (fst _ _))).of_enc_eq fun _ => by simp [beq_eq_decide]
    exact hcond.ite' (const (1 : ℤ)) (const (0 : ℤ))
  have hthrA : ComputableInPolyTime
      (fun q : HarmlessSetInstance × ℕ =>
        (List.range (ndReps q.1).length).map fun i =>
          (List.range (ndReps q.1).length).map fun j =>
            if decide (j = i) then
              if classIsCliqueBool q.1 ((ndClasses q.1).getD i []) then (1 : ℤ) else 0
            else if finAdjBool q.1 ((ndReps q.1).getD i 0) ((ndReps q.1).getD j 0) then 1 else 0)
      (encPair encHarmlessSetInstance encUnary) (encList (encList encIntBin)) := by
    refine mapWithInput (range.comp hk) (mapWithInput (range.comp (hk.comp (fst _ _))) ?_)
    have hx' : ComputableInPolyTime
        (fun y : ((HarmlessSetInstance × ℕ) × ℕ) × ℕ => y.1.1.1)
        (encPair (encPair (encPair encHarmlessSetInstance encUnary) encUnary) encUnary)
        encHarmlessSetInstance := hx.comp ((fst _ _).comp (fst _ _))
    have hi : ComputableInPolyTime (fun y : ((HarmlessSetInstance × ℕ) × ℕ) × ℕ => y.1.2)
        (encPair (encPair (encPair encHarmlessSetInstance encUnary) encUnary) encUnary) encUnary :=
      (snd _ _).comp (fst _ _)
    have hj : ComputableInPolyTime (fun y : ((HarmlessSetInstance × ℕ) × ℕ) × ℕ => y.2)
        (encPair (encPair (encPair encHarmlessSetInstance encUnary) encUnary) encUnary) encUnary :=
      snd _ _
    have hcond : ComputableInPolyTime
        (fun y : ((HarmlessSetInstance × ℕ) × ℕ) × ℕ => decide (y.2 = y.1.2))
        (encPair (encPair (encPair encHarmlessSetInstance encUnary) encUnary) encUnary) encBool :=
      (unary_beq hj hi).of_enc_eq fun _ => by simp [beq_eq_decide]
    have hclq := computableInPolyTime_classIsCliqueBool.comp
      (hx'.prod (listGetDWithInput (hcls.comp ((fst _ _).comp (fst _ _))) hi []))
    have hadj := computableInPolyTime_finAdjBool.comp
      ((hx'.prod (listGetDWithInput (hreps.comp ((fst _ _).comp (fst _ _))) hi 0)).prod
        (listGetDWithInput (hreps.comp ((fst _ _).comp (fst _ _))) hj 0))
    exact hcond.ite' (hclq.ite' (const (1 : ℤ)) (const (0 : ℤ)))
      (hadj.ite' (const (1 : ℤ)) (const (0 : ℤ)))
  have hA := (listAppend (encList encIntBin)).comp
    (((listAppend (encList encIntBin)).comp (hlowerA.prod hupperA)).prod hthrA)
  have hlowerB : ComputableInPolyTime
      (fun q : HarmlessSetInstance × ℕ =>
        (List.range (ndReps q.1).length).map fun i =>
          if classIsCliqueBool q.1 ((ndClasses q.1).getD i []) && decide (digit 2 q.2 i = 1) then
            -(classAlphaList q.1 ((ndClasses q.1).getD i []) : ℤ)
          else 0)
      (encPair encHarmlessSetInstance encUnary) (encList encIntBin) := by
    refine mapWithInput (range.comp hk) ?_
    have hx' : ComputableInPolyTime (fun y : (HarmlessSetInstance × ℕ) × ℕ => y.1.1)
        (encPair (encPair encHarmlessSetInstance encUnary) encUnary) encHarmlessSetInstance :=
      hx.comp (fst _ _)
    have hci := listGetDWithInput (hcls.comp (fst _ _)) (snd _ _) []
    have hclq := computableInPolyTime_classIsCliqueBool.comp (hx'.prod hci)
    have hdig1 : ComputableInPolyTime
        (fun y : (HarmlessSetInstance × ℕ) × ℕ => decide (digit 2 y.1.2 y.2 = 1))
        (encPair (encPair encHarmlessSetInstance encUnary) encUnary) encBool :=
      (unary_beq (computableInPolyTime_digit2.comp ((hm.comp (fst _ _)).prod (snd _ _)))
        (const 1)).of_enc_eq fun _ => by simp [beq_eq_decide]
    have halpha := intBin_neg.comp (intBin_natCast_unary.comp
      (computableInPolyTime_classAlphaList.comp (hx'.prod hci)))
    exact (bool_and' hclq hdig1).ite' halpha (const (0 : ℤ))
  have hupperB : ComputableInPolyTime
      (fun q : HarmlessSetInstance × ℕ =>
        (List.range (ndReps q.1).length).map fun i =>
          if classIsCliqueBool q.1 ((ndClasses q.1).getD i []) && decide (digit 2 q.2 i = 0) then
            (classAlphaList q.1 ((ndClasses q.1).getD i []) : ℤ) - 1
          else (((ndClasses q.1).getD i []).length : ℤ))
      (encPair encHarmlessSetInstance encUnary) (encList encIntBin) := by
    refine mapWithInput (range.comp hk) ?_
    have hx' : ComputableInPolyTime (fun y : (HarmlessSetInstance × ℕ) × ℕ => y.1.1)
        (encPair (encPair encHarmlessSetInstance encUnary) encUnary) encHarmlessSetInstance :=
      hx.comp (fst _ _)
    have hci := listGetDWithInput (hcls.comp (fst _ _)) (snd _ _) []
    have hclq := computableInPolyTime_classIsCliqueBool.comp (hx'.prod hci)
    have hdig0 : ComputableInPolyTime
        (fun y : (HarmlessSetInstance × ℕ) × ℕ => decide (digit 2 y.1.2 y.2 = 0))
        (encPair (encPair encHarmlessSetInstance encUnary) encUnary) encBool :=
      (unary_beq (computableInPolyTime_digit2.comp ((hm.comp (fst _ _)).prod (snd _ _)))
        (const 0)).of_enc_eq fun _ => by simp [beq_eq_decide]
    have halpha := intBin_sub'
      (intBin_natCast_unary.comp (computableInPolyTime_classAlphaList.comp (hx'.prod hci)))
      (const (1 : ℤ))
    have hlen := intBin_natCast_unary.comp ((length_list encUnary).comp hci)
    exact (bool_and' hclq hdig0).ite' halpha hlen
  have hthrB : ComputableInPolyTime
      (fun q : HarmlessSetInstance × ℕ =>
        (List.range (ndReps q.1).length).map fun i =>
          if classIsCliqueBool q.1 ((ndClasses q.1).getD i []) && decide (digit 2 q.2 i = 1) then
            (classMinThrList q.1 ((ndClasses q.1).getD i []) : ℤ)
          else (classMinThrList q.1 ((ndClasses q.1).getD i []) : ℤ) - 1)
      (encPair encHarmlessSetInstance encUnary) (encList encIntBin) := by
    refine mapWithInput (range.comp hk) ?_
    have hx' : ComputableInPolyTime (fun y : (HarmlessSetInstance × ℕ) × ℕ => y.1.1)
        (encPair (encPair encHarmlessSetInstance encUnary) encUnary) encHarmlessSetInstance :=
      hx.comp (fst _ _)
    have hci := listGetDWithInput (hcls.comp (fst _ _)) (snd _ _) []
    have hclq := computableInPolyTime_classIsCliqueBool.comp (hx'.prod hci)
    have hdig1 : ComputableInPolyTime
        (fun y : (HarmlessSetInstance × ℕ) × ℕ => decide (digit 2 y.1.2 y.2 = 1))
        (encPair (encPair encHarmlessSetInstance encUnary) encUnary) encBool :=
      (unary_beq (computableInPolyTime_digit2.comp ((hm.comp (fst _ _)).prod (snd _ _)))
        (const 1)).of_enc_eq fun _ => by simp [beq_eq_decide]
    have hthr := intBin_natCast_unary.comp
      (computableInPolyTime_classMinThrList.comp (hx'.prod hci))
    exact (bool_and' hclq hdig1).ite' hthr (intBin_sub' hthr (const (1 : ℤ)))
  have hb := (listAppend encIntBin).comp
    (((listAppend encIntBin)).comp (hlowerB.prod hupperB) |>.prod hthrB)
  have hc : ComputableInPolyTime
      (fun q : HarmlessSetInstance × ℕ => (List.range (ndReps q.1).length).map fun _ => (1 : ℤ))
      (encPair encHarmlessSetInstance encUnary) (encList encIntBin) :=
    mapWithInput (range.comp hk) (const (1 : ℤ))
  have ht : ComputableInPolyTime (fun q : HarmlessSetInstance × ℕ => (q.1.k : ℤ))
      (encPair encHarmlessSetInstance encUnary) encIntBin :=
    intBin_natCast.comp (encHarmlessSetInstance_k_polyTime hx)
  exact computableInPolyTime_smallILP_mk hk hA hb hc ht

attribute [local irreducible] buildNDILP

private theorem computableInPolyTime_ndExp :
    ComputableInPolyTime ndExp encHarmlessSetInstance encUnary := by
  unfold ndExp
  dsimp only
  have hk : ComputableInPolyTime (fun x : HarmlessSetInstance => (ndReps x).length)
      encHarmlessSetInstance encUnary :=
    (length_list encUnary).comp computableInPolyTime_ndReps
  exact computableInPolyTime_smallILPExp.comp (hk.prod (unary_mul' (const 3) hk))

private theorem computableInPolyTime_decideND :
    ComputableInPolyTime (fun q : HarmlessSetInstance × ℕ => decideND q.1 q.2)
      (encPair encHarmlessSetInstance encUnary) encBool := by
  unfold decideND
  have hval : ComputableInPolyTime
      (fun q : HarmlessSetInstance × ℕ => validThresholdsBool q.1)
      (encPair encHarmlessSetInstance encUnary) encBool :=
    computableInPolyTime_validThresholdsBool.comp (fst _ _)
  have hsearch : ComputableInPolyTime
      (fun q : HarmlessSetInstance × ℕ =>
        (List.range q.2).any fun maskCode =>
          decide (maskCode < 2 ^ (ndReps q.1).length) &&
            solveSmallILP (buildNDILP q.1 maskCode) q.2)
      (encPair encHarmlessSetInstance encUnary) encBool := by
    refine anyWithInput (range.comp (snd _ _)) ?_
    have hk : ComputableInPolyTime
        (fun y : (HarmlessSetInstance × ℕ) × ℕ => (ndReps y.1.1).length)
        (encPair (encPair encHarmlessSetInstance encUnary) encUnary) encUnary :=
      (length_list encUnary).comp (computableInPolyTime_ndReps.comp ((fst _ _).comp (fst _ _)))
    have hlt : ComputableInPolyTime
        (fun y : (HarmlessSetInstance × ℕ) × ℕ => decide (y.2 < 2 ^ (ndReps y.1.1).length))
        (encPair (encPair encHarmlessSetInstance encUnary) encUnary) encBool :=
      binary_lt' (unary_to_binary.comp (snd _ _)) (binary_two_pow.comp hk)
    have hsolve : ComputableInPolyTime
        (fun y : (HarmlessSetInstance × ℕ) × ℕ =>
          solveSmallILP (buildNDILP y.1.1 y.2) y.1.2)
        (encPair (encPair encHarmlessSetInstance encUnary) encUnary) encBool :=
      computableInPolyTime_solveSmallILP.comp
        ((computableInPolyTime_buildNDILP.comp
          (((fst _ _).comp (fst _ _)).prod (snd _ _))).prod ((snd _ _).comp (fst _ _)))
    exact bool_and' hlt hsolve
  exact bool_and' hval hsearch

end PolyTimeND

/-- **Theorem 1** (`theoremnd1`, `main.tex:391–393`): The **Harmless Set** problem with general
thresholds is fixed-parameter tractable (`FPT`) when parameterized by the neighborhood diversity
`x.toSimpleGraph.neighborhoodDiversity`. -/
theorem theoremnd1 :
    HarmlessSet ∈ FPT encHarmlessSetInstance (fun x => x.toSimpleGraph.neighborhoodDiversity) := by
  refine mem_FPT_of_padded_decider (fun k => smallILPExp k (3 * k))
    computableInPolyTime_decideND computableInPolyTime_ndExp (fun x => ?_) decideND_eq_true_iff
  rw [ndExp, ndReps_length_eq_neighborhoodDiversity]

end NDAlgorithm

end Papers.arxiv_2111_06267
