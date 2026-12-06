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

public import Papers.arxiv_2111_06267.TwinCoverApprox
import CslibFrontier.Computability.Complexity.Problems.Graph
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary

/-!
# Section 3 (Algorithm): FPT Algorithm Parameterized by Twin Cover

This module completes Section 3 (`main.tex:542–660`) of Gaikwad & Maity, *The Harmless Set
Problem*, building on `TwinCoverApprox.lean` and `ProximityILPSolver.lean`:

* Repaired twin-cover ILP `buildTCILP` and padded FPT decider `decideTC`.
* Exactness `decideTC_eq_true_iff` and `ComputableInPolyTime` certificates.
* **Theorem 2** (`theorem_tc`, `main.tex:556–558`): `HarmlessSet ∈ FPT encHarmlessSetInstance
  (fun x => twinCoverNum x.toSimpleGraph)`, proved unconditionally under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2111_06267

open SimpleGraph BigOperators Turing.MultiTapeTM Cslib.Complexity

/-! ### Repaired Section 3 ILP and padded FPT decider -/

section TCAlgorithm

/-- Build the repaired Section 3 `{-1, 0, 1}` ILP for fixed `S_X` (`maskCode`). -/
def buildTCILP (x : HarmlessSetInstance) (maskCode : ℕ) : SmallILP :=
  let X := greedyTwinCover x
  let sx := tcSX x maskCode
  let treps := tcClassReps x
  let t := treps.length
  let lowerA : List (List ℤ) :=
    (List.range t).map fun j =>
      (List.range t).map fun j' => if decide (j' = j) then (-1 : ℤ) else 0
  let upperA : List (List ℤ) :=
    (List.range t).map fun j =>
      (List.range t).map fun j' => if decide (j' = j) then (1 : ℤ) else 0
  let xRowsA : List (List ℤ) :=
    X.map fun w =>
      (List.range t).map fun j =>
        if finAdjBool x (treps.getD j 0) w then (1 : ℤ) else 0
  let lowerB : List ℤ := (List.range t).map fun _ => (0 : ℤ)
  let upperB : List ℤ :=
    treps.map fun r => (tcClassCapList x maskCode r : ℤ)
  let xRowsB : List ℤ :=
    X.map fun w =>
      let nx := (sx.filter fun u => finAdjBool x w u).length
      (tCap x w : ℤ) - (nx : ℤ) - 1
  { p := t
    A := (lowerA ++ upperA) ++ xRowsA
    b := (lowerB ++ upperB) ++ xRowsB
    c := (List.range t).map fun _ => (1 : ℤ)
    target := (x.k : ℤ) - (sx.length : ℤ) }

/-- Padded FPT decision procedure for **Harmless Set** parameterized by twin-cover number. -/
def decideTC (x : HarmlessSetInstance) (N : ℕ) : Bool :=
  let k' := (greedyTwinCover x).length
  validThresholdsBool x &&
    (List.range N).any fun maskCode =>
      decide (maskCode < 2 ^ k') && tcMaskValidBool x maskCode &&
        solveSmallILP (buildTCILP x maskCode) N

/-- Polynomial exponent bound depending only on `(greedyTwinCover x).length ≤ 2 * twc(G)`. -/
def tcExp (x : HarmlessSetInstance) : ℕ :=
  let k' := (greedyTwinCover x).length
  let t := (tcClassReps x).length
  max k' (smallILPExp t (2 * t + k'))

private lemma buildTCILP_valid_and_recession (x : HarmlessSetInstance) (maskCode : ℕ) :
    (buildTCILP x maskCode).IsValid ∧
    (buildTCILP x maskCode).HasBoundedRecession ∧
    (buildTCILP x maskCode).A.length =
      2 * (tcClassReps x).length + (greedyTwinCover x).length := by
  let inst := buildTCILP x maskCode
  have hp : inst.p = (tcClassReps x).length := rfl
  have hAlen : inst.A.length = 2 * (tcClassReps x).length + (greedyTwinCover x).length := by
    simp only [inst, buildTCILP, List.length_append, List.length_map, List.length_range]
    omega
  have hblen : inst.b.length = inst.A.length := by
    simp only [inst, buildTCILP, List.length_append, List.length_map, List.length_range]
  have hclen : inst.c.length = inst.p := by
    simp [inst, buildTCILP]
  have hrows : ∀ row ∈ inst.A, row.length = inst.p ∧ ∀ a ∈ row, |a| ≤ 1 := by
    intro row hrow
    simp only [inst, buildTCILP, List.mem_append, List.mem_map, List.mem_range] at hrow
    rcases hrow with (⟨j, _, rfl⟩ | ⟨j, _, rfl⟩) | ⟨w, _, rfl⟩
    · refine ⟨by simp [hp], fun a ha => ?_⟩
      simp only [List.mem_map, List.mem_range] at ha
      obtain ⟨j', _, rfl⟩ := ha; split_ifs <;> decide
    · refine ⟨by simp [hp], fun a ha => ?_⟩
      simp only [List.mem_map, List.mem_range] at ha
      obtain ⟨j', _, rfl⟩ := ha; split_ifs <;> decide
    · refine ⟨by simp [hp], fun a ha => ?_⟩
      simp only [List.mem_map, List.mem_range] at ha
      obtain ⟨j, _, rfl⟩ := ha; split_ifs <;> decide
  have hrec : inst.HasBoundedRecession := by
    refine inst.hasBoundedRecession_of_unit_rows ?_ ?_
    · intro j
      have hj_lt : j.val < (tcClassReps x).length := hp ▸ j.isLt
      refine ⟨⟨(tcClassReps x).length + j.val, by rw [hAlen]; omega⟩, fun k => ?_⟩
      rw [SmallILP.toMatrix_def]
      have hk_lt : k.val < (tcClassReps x).length := hp ▸ k.isLt
      have hrow_eq : inst.A.getD ((tcClassReps x).length + j.val) [] =
          (List.range (tcClassReps x).length).map fun j' =>
            if decide (j' = j.val) then (1 : ℤ) else 0 := by
        rw [list_getD_eq_getElem_tc _ _ _ (by rw [hAlen]; omega)]
        simp only [inst, buildTCILP]
        rw [List.getElem_append_left (by simp; omega)]
        rw [List.getElem_append_right (by simp)]
        simp [List.getElem_map, List.getElem_range]
      rw [hrow_eq, list_getD_eq_getElem_tc _ _ _ (by simp [hk_lt]), List.getElem_map,
        List.getElem_range]
      by_cases hkj : k = j
      · subst hkj; simp
      · have hne : k.val ≠ j.val := fun h => hkj (Fin.ext h)
        simp [hkj, hne]
    · intro j
      have hj_lt : j.val < (tcClassReps x).length := hp ▸ j.isLt
      refine ⟨⟨j.val, by rw [hAlen]; omega⟩, fun k => ?_⟩
      rw [SmallILP.toMatrix_def]
      have hk_lt : k.val < (tcClassReps x).length := hp ▸ k.isLt
      have hrow_eq : inst.A.getD j.val [] =
          (List.range (tcClassReps x).length).map fun j' =>
            if decide (j' = j.val) then (-1 : ℤ) else 0 := by
        rw [list_getD_eq_getElem_tc _ _ _ (by rw [hAlen]; omega)]
        simp only [inst, buildTCILP]
        rw [List.getElem_append_left (by simp; omega)]
        rw [List.getElem_append_left (by simp [hj_lt])]
        simp [List.getElem_map, List.getElem_range]
      rw [hrow_eq, list_getD_eq_getElem_tc _ _ _ (by simp [hk_lt]), List.getElem_map,
        List.getElem_range]
      by_cases hkj : k = j
      · subst hkj; simp
      · have hne : k.val ≠ j.val := fun h => hkj (Fin.ext h)
        simp [hkj, hne]
  exact ⟨⟨hblen, hclen, hrows⟩, hrec, hAlen⟩

private lemma buildTCILP_feasible_iff (x : HarmlessSetInstance)
    (hvalid : ∀ i : Fin x.graph.distinctVertices.length,
      1 ≤ x.finThreshold i ∧ x.finThreshold i ≤ x.finGraph.degree i)
    (maskCode : ℕ) (z : Fin (tcClassReps x).length → ℤ) :
    (buildTCILP x maskCode).IsFeasibleInt z ↔
      (∀ j : Fin (tcClassReps x).length, 0 ≤ z j) ∧
      (∀ j : Fin (tcClassReps x).length,
        z j ≤ ∑ q ∈ Finset.univ.filter (fun q : Fin (tcCliqueReps x).length =>
            (tcDecomp x).classOf q = j),
          (tcCliqueCap
            (classThreshold x.finThreshold ((tcDecomp x).clique q)
              ((tcDecomp x).isOutsideClique q).nonempty)
            (classMinCount x.finThreshold ((tcDecomp x).clique q)
              ((tcDecomp x).isOutsideClique q).nonempty)
            ((tcSXFinset x maskCode).filter fun w =>
              x.finGraph.Adj ((tcDecomp x).cliqueRep ((tcDecomp x).classRep j)) w).card
            ((tcDecomp x).clique q).card : ℤ)) ∧
      (∀ w ∈ (tcDecomp x).X,
        ((tcSXFinset x maskCode).filter fun u => x.finGraph.Adj w u).card +
          ∑ j ∈ Finset.univ.filter (fun j : Fin (tcClassReps x).length =>
            x.finGraph.Adj ((tcDecomp x).cliqueRep ((tcDecomp x).classRep j)) w), z j <
              (x.finThreshold w : ℤ)) ∧
      (x.k : ℤ) ≤ ((tcSXFinset x maskCode).card : ℤ) + ∑ j : Fin (tcClassReps x).length, z j := by
  classical
  let D := tcDecomp x
  have hAlen : (buildTCILP x maskCode).A.length =
      2 * (tcClassReps x).length + (greedyTwinCover x).length :=
    (buildTCILP_valid_and_recession x maskCode).2.2
  have hobj_eq : ∑ j : Fin (buildTCILP x maskCode).p, (buildTCILP x maskCode).toC j * z j =
      ∑ j : Fin (tcClassReps x).length, z j := by
    refine Finset.sum_congr rfl fun j _ => ?_
    erw [SmallILP.toC_def]
    rw [list_getD_eq_getElem_tc _ _ _
      (by simp only [buildTCILP, List.length_map, List.length_range]; exact j.isLt)]
    simp [buildTCILP]
  have hrow_lower : ∀ j : Fin (tcClassReps x).length,
      (∑ j' : Fin (tcClassReps x).length,
          (buildTCILP x maskCode).toMatrix ⟨j.val, by rw [hAlen]; omega⟩ j' * z j' ≤
        (buildTCILP x maskCode).toB ⟨j.val, by rw [hAlen]; omega⟩) ↔ 0 ≤ z j := by
    intro j
    have hrow_j : (buildTCILP x maskCode).A.getD j.val [] =
        (List.range (tcClassReps x).length).map fun j' =>
          if decide (j' = j.val) then (-1 : ℤ) else 0 := by
      rw [list_getD_eq_getElem_tc _ _ _ (by rw [hAlen]; omega)]
      simp only [buildTCILP]
      rw [List.getElem_append_left (by simp; omega),
        List.getElem_append_left (by simp [j.isLt])]
      simp [List.getElem_map, List.getElem_range]
    have hA : ∑ j' : Fin (tcClassReps x).length, (buildTCILP x maskCode).toMatrix
        ⟨j.val, by rw [hAlen]; omega⟩ j' * z j' = -z j := by
      rw [Finset.sum_eq_single j]
      · erw [SmallILP.toMatrix_def]
        rw [hrow_j, list_getD_eq_getElem_tc _ _ _ (by simp [j.isLt]), List.getElem_map,
          List.getElem_range]; simp
      · intro j' _ hj'
        erw [SmallILP.toMatrix_def]
        have hne : j'.val ≠ j.val := fun h => hj' (Fin.ext h)
        rw [hrow_j, list_getD_eq_getElem_tc _ _ _ (by simp [j'.isLt]), List.getElem_map,
          List.getElem_range]; simp [hne]
      · intro h; exact (h (Finset.mem_univ j)).elim
    have hB : (buildTCILP x maskCode).toB ⟨j.val, by rw [hAlen]; omega⟩ = 0 := by
      rw [SmallILP.toB_def]; dsimp only
      rw [list_getD_eq_getElem_tc _ _ _ (by simp [buildTCILP]; omega)]
      simp only [buildTCILP]
      rw [List.getElem_append_left (by simp; omega),
        List.getElem_append_left (by simp [j.isLt])]
      simp
    rw [hA, hB]; omega
  have hrow_upper : ∀ j : Fin (tcClassReps x).length,
      (∑ j' : Fin (tcClassReps x).length,
          (buildTCILP x maskCode).toMatrix
            ⟨(tcClassReps x).length + j.val, by rw [hAlen]; omega⟩ j' * z j' ≤
        (buildTCILP x maskCode).toB
          ⟨(tcClassReps x).length + j.val, by rw [hAlen]; omega⟩) ↔
      z j ≤ ∑ q ∈ Finset.univ.filter (fun q : Fin (tcCliqueReps x).length =>
          D.classOf q = j),
        (tcCliqueCap
          (classThreshold x.finThreshold (D.clique q) (D.isOutsideClique q).nonempty)
          (classMinCount x.finThreshold (D.clique q) (D.isOutsideClique q).nonempty)
          ((tcSXFinset x maskCode).filter fun w =>
            x.finGraph.Adj (D.cliqueRep (D.classRep j)) w).card
          (D.clique q).card : ℤ) := by
    intro j
    have hrow_j : (buildTCILP x maskCode).A.getD ((tcClassReps x).length + j.val) [] =
        (List.range (tcClassReps x).length).map fun j' =>
          if decide (j' = j.val) then (1 : ℤ) else 0 := by
      rw [list_getD_eq_getElem_tc _ _ _ (by rw [hAlen]; omega)]
      simp only [buildTCILP]
      rw [List.getElem_append_left (by simp [j.isLt]),
        List.getElem_append_right (by simp)]
      simp [List.getElem_map, List.getElem_range]
    have hA : ∑ j' : Fin (tcClassReps x).length, (buildTCILP x maskCode).toMatrix
        ⟨(tcClassReps x).length + j.val, by rw [hAlen]; omega⟩ j' * z j' = z j := by
      rw [Finset.sum_eq_single j]
      · erw [SmallILP.toMatrix_def]
        rw [hrow_j, list_getD_eq_getElem_tc _ _ _ (by simp [j.isLt]), List.getElem_map,
          List.getElem_range]; simp
      · intro j' _ hj'
        erw [SmallILP.toMatrix_def]
        have hne : j'.val ≠ j.val := fun h => hj' (Fin.ext h)
        rw [hrow_j, list_getD_eq_getElem_tc _ _ _ (by simp [j'.isLt]), List.getElem_map,
          List.getElem_range]; simp [hne]
      · intro h; exact (h (Finset.mem_univ j)).elim
    have hB : (buildTCILP x maskCode).toB
        ⟨(tcClassReps x).length + j.val, by rw [hAlen]; omega⟩ =
        (tcClassCapList x maskCode (tcClassReps x)[j] : ℤ) := by
      rw [SmallILP.toB_def]; dsimp only
      rw [list_getD_eq_getElem_tc _ _ _
        (by simp only [buildTCILP, List.length_append, List.length_map, List.length_range]
            have := j.isLt; omega)]
      simp only [buildTCILP]
      rw [List.getElem_append_left (by simp [j.isLt]),
        List.getElem_append_right (by simp)]
      simp [List.getElem_map]
    rw [hA, hB, tcClassCapList_eq x hvalid maskCode j, Nat.cast_sum]
  have hrow_X : ∀ l : Fin (greedyTwinCover x).length,
      let w : Fin x.graph.distinctVertices.length :=
        ⟨(greedyTwinCover x)[l], (greedyTwinCover_spec x).2.1 _ (List.getElem_mem l.isLt)⟩
      (∑ j : Fin (tcClassReps x).length, (buildTCILP x maskCode).toMatrix
          ⟨2 * (tcClassReps x).length + l.val, by rw [hAlen]; omega⟩ j * z j ≤
        (buildTCILP x maskCode).toB
          ⟨2 * (tcClassReps x).length + l.val, by rw [hAlen]; omega⟩) ↔
      ((tcSXFinset x maskCode).filter fun u => x.finGraph.Adj w u).card +
        ∑ j ∈ Finset.univ.filter (fun j : Fin (tcClassReps x).length =>
          x.finGraph.Adj (D.cliqueRep (D.classRep j)) w), z j < (x.finThreshold w : ℤ) := by
    intro l
    dsimp only
    set w : Fin x.graph.distinctVertices.length :=
      ⟨(greedyTwinCover x)[l], (greedyTwinCover_spec x).2.1 _ (List.getElem_mem l.isLt)⟩
    have hrow_l : (buildTCILP x maskCode).A.getD (2 * (tcClassReps x).length + l.val) [] =
        (List.range (tcClassReps x).length).map fun j =>
          if finAdjBool x ((tcClassReps x).getD j 0) w.val then (1 : ℤ) else 0 := by
      rw [list_getD_eq_getElem_tc _ _ _ (by rw [hAlen]; omega)]
      simp only [buildTCILP]
      rw [List.getElem_append_right (by simp; omega)]
      have hidx : 2 * (tcClassReps x).length + l.val -
          ((tcClassReps x).length + (tcClassReps x).length) = l.val := by omega
      simp only [List.length_append, List.length_map, List.length_range, hidx, List.getElem_map]
      rfl
    have hA_entry : ∀ j : Fin (tcClassReps x).length,
        (buildTCILP x maskCode).toMatrix
          ⟨2 * (tcClassReps x).length + l.val, by rw [hAlen]; omega⟩ j =
          if x.finGraph.Adj (D.cliqueRep (D.classRep j)) w then (1 : ℤ) else 0 := by
      intro j
      erw [SmallILP.toMatrix_def]
      rw [hrow_l, list_getD_eq_getElem_tc _ _ _ (by simp [j.isLt]), List.getElem_map,
        List.getElem_range, list_getD_eq_getElem_tc _ _ _ j.isLt]
      have hrep : D.cliqueRep (D.classRep j) =
          ⟨(tcClassReps x)[j.val], tcClassRep_lt x j⟩ :=
        Fin.ext (tcDecomp_cliqueRep_classRep_val x j)
      by_cases hadj : x.finGraph.Adj (D.cliqueRep (D.classRep j)) w
      · have hadjb : finAdjBool x (tcClassReps x)[j.val] w.val = true := by
          rw [finAdjBool_eq_true_iff x ⟨(tcClassReps x)[j.val], tcClassRep_lt x j⟩ w, ← hrep]
          exact hadj
        change (if finAdjBool x (tcClassReps x)[j.val] w.val = true then (1 : ℤ) else 0) =
          if x.finGraph.Adj (D.cliqueRep (D.classRep j)) w then 1 else 0
        rw [hadjb]; simp [hadj]
      · have hadjb : finAdjBool x (tcClassReps x)[j.val] w.val = false :=
          Bool.eq_false_iff.mpr fun h => by
            rw [finAdjBool_eq_true_iff x ⟨(tcClassReps x)[j.val], tcClassRep_lt x j⟩ w, ← hrep] at h
            exact hadj h
        change (if finAdjBool x (tcClassReps x)[j.val] w.val = true then (1 : ℤ) else 0) =
          if x.finGraph.Adj (D.cliqueRep (D.classRep j)) w then 1 else 0
        rw [hadjb]; simp [hadj]
    have hA : ∑ j : Fin (tcClassReps x).length, (buildTCILP x maskCode).toMatrix
        ⟨2 * (tcClassReps x).length + l.val, by rw [hAlen]; omega⟩ j * z j =
        ∑ j ∈ Finset.univ.filter (fun j : Fin (tcClassReps x).length =>
          x.finGraph.Adj (D.cliqueRep (D.classRep j)) w), z j := by
      rw [← Finset.sum_subset (Finset.filter_subset
        (fun j : Fin (tcClassReps x).length => x.finGraph.Adj (D.cliqueRep (D.classRep j)) w)
        Finset.univ)]
      · refine Finset.sum_congr rfl fun j hj => ?_
        rw [hA_entry j]; simp [(Finset.mem_filter.mp hj).2]
      · intro j _ hnot
        have hna : ¬ x.finGraph.Adj (D.cliqueRep (D.classRep j)) w :=
          fun h => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        rw [hA_entry j]; simp [hna]
    have hB : (buildTCILP x maskCode).toB
        ⟨2 * (tcClassReps x).length + l.val, by rw [hAlen]; omega⟩ =
        (x.finThreshold w : ℤ) -
          ((tcSXFinset x maskCode).filter fun u => x.finGraph.Adj w u).card - 1 := by
      rw [SmallILP.toB_def]; dsimp only
      rw [list_getD_eq_getElem_tc _ _ _
        (by simp only [buildTCILP, List.length_append, List.length_map, List.length_range]
            have := l.isLt; omega)]
      simp only [buildTCILP]
      rw [List.getElem_append_right (by simp; omega)]
      have hidx : 2 * (tcClassReps x).length + l.val -
          ((tcClassReps x).length + (tcClassReps x).length) = l.val := by omega
      simp only [List.length_append, List.length_map, List.length_range, hidx, List.getElem_map]
      change (tCap x w.val : ℤ) -
          (((tcSX x maskCode).filter fun u => finAdjBool x w.val u).length : ℤ) - 1 = _
      rw [tCap_eq_finThreshold x hvalid w, tcSX_filter_adj_card x maskCode w]
    rw [hA, hB]
    omega
  erw [SmallILP.IsFeasibleInt_def]
  constructor
  · rintro ⟨hrows, hobj⟩
    have hobj' : (x.k : ℤ) ≤
        ((tcSXFinset x maskCode).card : ℤ) + ∑ j : Fin (tcClassReps x).length, z j := by
      have ht : (buildTCILP x maskCode).target = (x.k : ℤ) - ((tcSX x maskCode).length : ℤ) := rfl
      rw [ht, hobj_eq, tcSX_length_eq x maskCode] at hobj
      omega
    refine ⟨fun j => (hrow_lower j).mp (hrows ⟨j.val, by rw [hAlen]; omega⟩),
      fun j => (hrow_upper j).mp (hrows ⟨(tcClassReps x).length + j.val, by rw [hAlen]; omega⟩),
      fun w hwX => ?_, hobj'⟩
    have hw_tc : w.val ∈ greedyTwinCover x := (mem_tcDecomp_X_iff x w).mp hwX
    obtain ⟨l, hl_lt, hl_eq⟩ := List.mem_iff_getElem.mp hw_tc
    let l' : Fin (greedyTwinCover x).length := ⟨l, hl_lt⟩
    have hw_eq : (⟨(greedyTwinCover x)[l'], (greedyTwinCover_spec x).2.1 _
        (List.getElem_mem hl_lt)⟩ : Fin _) = w := Fin.ext hl_eq
    have hl := (hrow_X l').mp
      (hrows ⟨2 * (tcClassReps x).length + l, by rw [hAlen]; omega⟩)
    rwa [hw_eq] at hl
  · rintro ⟨h0, hcap, hX, hobj⟩
    refine ⟨fun idx => ?_, ?_⟩
    swap
    · have ht : (buildTCILP x maskCode).target = (x.k : ℤ) - ((tcSX x maskCode).length : ℤ) := rfl
      rw [ht, hobj_eq, tcSX_length_eq x maskCode]
      omega
    have hidx_lt : idx.val < 2 * (tcClassReps x).length + (greedyTwinCover x).length :=
      hAlen ▸ idx.isLt
    by_cases h1 : idx.val < (tcClassReps x).length
    · exact (hrow_lower ⟨idx.val, h1⟩).mpr (h0 ⟨idx.val, h1⟩)
    · by_cases h2 : idx.val < 2 * (tcClassReps x).length
      · let j : Fin (tcClassReps x).length := ⟨idx.val - (tcClassReps x).length, by omega⟩
        have heq : idx = ⟨(tcClassReps x).length + j.val, by rw [hAlen]; omega⟩ :=
          Fin.ext (by simp [j]; omega)
        rw [heq]; exact (hrow_upper j).mpr (hcap j)
      · let l : Fin (greedyTwinCover x).length :=
          ⟨idx.val - 2 * (tcClassReps x).length, by omega⟩
        have heq : idx = ⟨2 * (tcClassReps x).length + l.val, by rw [hAlen]; omega⟩ :=
          Fin.ext (by simp [l]; omega)
        rw [heq]
        apply (hrow_X l).mpr
        apply hX
        rw [mem_tcDecomp_X_iff]
        exact List.getElem_mem l.isLt

/-- Exact correctness of `decideTC` on padded unary budget `2 ^ tcExp x`. -/
theorem decideTC_eq_true_iff (x : HarmlessSetInstance) :
    decideTC x (2 ^ tcExp x) = true ↔ x ∈ HarmlessSet := by
  classical
  rw [mem_HarmlessSet_iff_finGraph]
  unfold decideTC
  rw [Bool.and_eq_true, validThresholdsBool_eq_true_iff]
  refine and_congr_right fun hvalid => ?_
  rw [List.any_eq_true]
  have hpow_k' : 2 ^ (greedyTwinCover x).length ≤ 2 ^ tcExp x :=
    Nat.pow_le_pow_right (by omega) (le_max_left _ _)
  have hpow_ilp : ∀ maskCode,
      2 ^ smallILPExp (buildTCILP x maskCode).p (buildTCILP x maskCode).A.length ≤ 2 ^ tcExp x := by
    intro maskCode
    apply Nat.pow_le_pow_right (by omega)
    have hAlen := (buildTCILP_valid_and_recession x maskCode).2.2
    have hp_eq : (buildTCILP x maskCode).p = (tcClassReps x).length := rfl
    rw [hp_eq, hAlen]
    exact le_max_right _ _
  have hm_or : ∀ maskCode,
      (buildTCILP x maskCode).p = 0 ∨ 1 ≤ (buildTCILP x maskCode).A.length := fun maskCode => by
    have hAlen := (buildTCILP_valid_and_recession x maskCode).2.2
    change (tcClassReps x).length = 0 ∨ 1 ≤ (buildTCILP x maskCode).A.length
    by_cases ht : (tcClassReps x).length = 0
    · exact Or.inl ht
    · right; rw [hAlen]; omega
  constructor
  · rintro ⟨maskCode, _, hcond⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
    rcases hcond with ⟨⟨_, hmvalid⟩, hsolve⟩
    have hv := (buildTCILP_valid_and_recession x maskCode).1
    have hrec := (buildTCILP_valid_and_recession x maskCode).2.1
    obtain ⟨z, hz⟩ := (solveSmallILP_eq_true_iff _ _ hv hrec (hm_or maskCode)
      (hpow_ilp maskCode)).mp hsolve
    obtain ⟨hz0, hzcap, hzX, hzk⟩ := (buildTCILP_feasible_iff x hvalid maskCode z).mp hz
    have hSX_valid := (tcMaskValidBool_eq_true_iff x hvalid maskCode).mp hmvalid
    let xn : Fin (tcClassReps x).length → ℕ := fun j => (z j).toNat
    have hxn_eq : ∀ j, (xn j : ℤ) = z j := fun j => Int.toNat_of_nonneg (hz0 j)
    have hchar : (∀ q, ((tcSXFinset x maskCode).filter fun w =>
          x.finGraph.Adj ((tcDecomp x).cliqueRep q) w).card + 1 ≤
            classThreshold x.finThreshold ((tcDecomp x).clique q)
              ((tcDecomp x).isOutsideClique q).nonempty) ∧
        ∃ x_vec : Fin (tcClassReps x).length → ℕ,
          (∀ j, x_vec j ≤ ∑ q ∈ Finset.univ.filter (fun q => (tcDecomp x).classOf q = j),
            tcCliqueCap
              (classThreshold x.finThreshold ((tcDecomp x).clique q)
                ((tcDecomp x).isOutsideClique q).nonempty)
              (classMinCount x.finThreshold ((tcDecomp x).clique q)
                ((tcDecomp x).isOutsideClique q).nonempty)
              ((tcSXFinset x maskCode).filter fun w =>
                x.finGraph.Adj ((tcDecomp x).cliqueRep ((tcDecomp x).classRep j)) w).card
              ((tcDecomp x).clique q).card) ∧
          (∀ w ∈ (tcDecomp x).X,
            ((tcSXFinset x maskCode).filter fun u => x.finGraph.Adj w u).card +
              ∑ j ∈ Finset.univ.filter (fun j =>
                x.finGraph.Adj ((tcDecomp x).cliqueRep ((tcDecomp x).classRep j)) w), x_vec j <
                  x.finThreshold w) ∧
          x.k ≤ (tcSXFinset x maskCode).card + ∑ j, x_vec j := by
      refine ⟨hSX_valid, xn, ?_, ?_, ?_⟩
      · intro j; have h := hzcap j; rw [← hxn_eq j] at h; exact_mod_cast h
      · intro w hw; have h := hzX w hw; simp_rw [← hxn_eq] at h; exact_mod_cast h
      · have h := hzk; simp_rw [← hxn_eq] at h; exact_mod_cast h
    obtain ⟨S, _, hharmless, hcard⟩ :=
      (tc_ilp_characterization (tcDecomp x) x.finThreshold
        (tcSXFinset_subset x maskCode) x.k).mpr hchar
    exact ⟨S, hharmless, hcard⟩
  · rintro ⟨S, hharmless, hcard⟩
    let S_X := S ∩ (tcDecomp x).X
    have hSX : S_X ⊆ (tcDecomp x).X := Finset.inter_subset_right
    obtain ⟨maskCode, hm_lt, hm_eq⟩ := exists_maskCode_of_subset x S_X hSX
    obtain ⟨hnsx_all, x_vec, hx_cap, hx_X, hx_target⟩ :=
      (tc_ilp_characterization (tcDecomp x) x.finThreshold hSX x.k).mp
        ⟨S, rfl, hharmless, hcard⟩
    rw [← hm_eq] at hnsx_all hx_cap hx_X hx_target
    refine ⟨maskCode, List.mem_range.mpr (lt_of_lt_of_le hm_lt hpow_k'), ?_⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨hm_lt, (tcMaskValidBool_eq_true_iff x hvalid maskCode).mpr hnsx_all⟩, ?_⟩
    have hv := (buildTCILP_valid_and_recession x maskCode).1
    have hrec := (buildTCILP_valid_and_recession x maskCode).2.1
    rw [solveSmallILP_eq_true_iff _ _ hv hrec (hm_or maskCode) (hpow_ilp maskCode)]
    let z : Fin (tcClassReps x).length → ℤ := fun j => (x_vec j : ℤ)
    refine ⟨z, (buildTCILP_feasible_iff x hvalid maskCode z).mpr
      ⟨fun _ => Nat.cast_nonneg _, ?_, ?_, ?_⟩⟩
    · intro j; dsimp only [z]; exact_mod_cast hx_cap j
    · intro w hw; dsimp only [z]; exact_mod_cast hx_X w hw
    · dsimp only [z]; exact_mod_cast hx_target

/-! ### Polynomial-time certificates for Theorem 2 -/

section PolyTimeTC

open ComputableInPolyTime

private theorem computableInPolyTime_tcEdgePairs :
    ComputableInPolyTime tcEdgePairs encHarmlessSetInstance
      (encList (encPair encUnary encUnary)) := by
  rw [tcEdgePairs_def]
  dsimp only
  refine (flatten (encPair encUnary encUnary)).comp
    (mapWithInput (range.comp computableInPolyTime_n) ?_)
  refine mapWithInput (range.comp (computableInPolyTime_n.comp (fst _ _))) ?_
  exact ((snd encHarmlessSetInstance encUnary).comp (fst _ _)).prod (snd _ _)

attribute [local irreducible] tcEdgePairs

private theorem computableInPolyTime_greedyTCStep :
    ComputableInPolyTime
      (fun q : (HarmlessSetInstance × List ℕ) × (ℕ × ℕ) => greedyTCStep q.1.1 q.1.2 q.2)
      (encPair (encPair encHarmlessSetInstance (encList encUnary)) (encPair encUnary encUnary))
      (encList encUnary) := by
  simp only [greedyTCStep_def]
  have hx : ComputableInPolyTime
      (fun q : (HarmlessSetInstance × List ℕ) × (ℕ × ℕ) => q.1.1)
      (encPair (encPair encHarmlessSetInstance (encList encUnary)) (encPair encUnary encUnary))
      encHarmlessSetInstance := (fst _ _).comp (fst _ _)
  have hacc : ComputableInPolyTime
      (fun q : (HarmlessSetInstance × List ℕ) × (ℕ × ℕ) => q.1.2)
      (encPair (encPair encHarmlessSetInstance (encList encUnary)) (encPair encUnary encUnary))
      (encList encUnary) := (snd _ _).comp (fst _ _)
  have hu : ComputableInPolyTime
      (fun q : (HarmlessSetInstance × List ℕ) × (ℕ × ℕ) => q.2.1)
      (encPair (encPair encHarmlessSetInstance (encList encUnary)) (encPair encUnary encUnary))
      encUnary := (fst _ _).comp (snd _ _)
  have hv : ComputableInPolyTime
      (fun q : (HarmlessSetInstance × List ℕ) × (ℕ × ℕ) => q.2.2)
      (encPair (encPair encHarmlessSetInstance (encList encUnary)) (encPair encUnary encUnary))
      encUnary := (snd _ _).comp (snd _ _)
  have hlt := unary_lt' hu hv
  have hadj := computableInPolyTime_finAdjBool.comp ((hx.prod hu).prod hv)
  have hntw := bool_not.comp (computableInPolyTime_twinEquivBool.comp ((hx.prod hu).prod hv))
  have hanyU : ComputableInPolyTime
      (fun q : (HarmlessSetInstance × List ℕ) × (ℕ × ℕ) => q.1.2.any fun a => decide (a = q.2.1))
      (encPair (encPair encHarmlessSetInstance (encList encUnary)) (encPair encUnary encUnary))
      encBool := by
    refine anyWithInput hacc ?_
    exact (unary_beq (snd _ _) (hu.comp (fst _ _))).of_enc_eq fun _ => by simp [beq_eq_decide]
  have hanyV : ComputableInPolyTime
      (fun q : (HarmlessSetInstance × List ℕ) × (ℕ × ℕ) => q.1.2.any fun a => decide (a = q.2.2))
      (encPair (encPair encHarmlessSetInstance (encList encUnary)) (encPair encUnary encUnary))
      encBool := by
    refine anyWithInput hacc ?_
    exact (unary_beq (snd _ _) (hv.comp (fst _ _))).of_enc_eq fun _ => by simp [beq_eq_decide]
  have hcond := bool_and' (bool_and' (bool_and' hlt hadj) hntw)
    (bool_and' (bool_not.comp hanyU) (bool_not.comp hanyV))
  have happ := (listAppend encUnary).comp
    (hacc.prod ((cons encUnary).comp (hu.prod ((cons encUnary).comp (hv.prod (const []))))))
  exact (hcond.ite' happ hacc).of_enc_eq fun q => by
    simp only [Function.comp_apply, Bool.and_assoc]

attribute [local irreducible] greedyTCStep

private theorem computableInPolyTime_greedyTwinCover :
    ComputableInPolyTime greedyTwinCover encHarmlessSetInstance (encList encUnary) := by
  rw [greedyTwinCover_def]
  have hbound : PolyBounded (fun x => (encHarmlessSetInstance x).length)
      (fun x => 4 * x.graph.distinctVertices.length + 20) :=
    ((PolyBounded.const 4).mul (ComputableInPolyTime.polyBounded computableInPolyTime_n)).add
      (.const 20)
  refine foldlWithInput_of_bounded_growth (const [])
    ⟨computableInPolyTime_tcEdgePairs, computableInPolyTime_greedyTCStep,
      inferInstance, inferInstance⟩
    ⟨hbound, fun x state uv huv => ?_⟩
  have ⟨hu_lt, hv_lt⟩ := (mem_tcEdgePairs_iff x uv.1 uv.2).mp huv
  simp only [greedyTCStep_def]
  split_ifs
  · simp only [encList_append, encList_cons, encList_nil, List.append_nil, List.length_append,
      length_frame, encUnary_apply, List.length_replicate]
    omega
  · omega

attribute [local irreducible] greedyTwinCover

private theorem computableInPolyTime_tcOutside :
    ComputableInPolyTime tcOutside encHarmlessSetInstance (encList encUnary) := by
  simp only [tcOutside_def]
  refine filterWithInput (range.comp computableInPolyTime_n) ?_
  have hany : ComputableInPolyTime
      (fun q : HarmlessSetInstance × ℕ => (greedyTwinCover q.1).any fun w => decide (w = q.2))
      (encPair encHarmlessSetInstance encUnary) encBool := by
    refine anyWithInput (computableInPolyTime_greedyTwinCover.comp (fst _ _)) ?_
    exact (unary_beq (snd _ _) ((snd _ _).comp (fst _ _))).of_enc_eq fun _ => by
      simp [beq_eq_decide]
  exact bool_not.comp hany

attribute [local irreducible] tcOutside

private theorem computableInPolyTime_tcCliqueReps :
    ComputableInPolyTime tcCliqueReps encHarmlessSetInstance (encList encUnary) := by
  rw [tcCliqueReps_def]
  dsimp only
  refine filterWithInput computableInPolyTime_tcOutside ?_
  refine allWithInput (computableInPolyTime_tcOutside.comp (fst _ _)) ?_
  have hx : ComputableInPolyTime (fun y : (HarmlessSetInstance × ℕ) × ℕ => y.1.1)
      (encPair (encPair encHarmlessSetInstance encUnary) encUnary) encHarmlessSetInstance :=
    (fst _ _).comp (fst _ _)
  have hu : ComputableInPolyTime (fun y : (HarmlessSetInstance × ℕ) × ℕ => y.1.2)
      (encPair (encPair encHarmlessSetInstance encUnary) encUnary) encUnary :=
    (snd _ _).comp (fst _ _)
  have hv : ComputableInPolyTime (fun y : (HarmlessSetInstance × ℕ) × ℕ => y.2)
      (encPair (encPair encHarmlessSetInstance encUnary) encUnary) encUnary := snd _ _
  exact bool_or' (unary_le' hu hv)
    (bool_not.comp (computableInPolyTime_finAdjBool.comp ((hx.prod hu).prod hv)))

attribute [local irreducible] tcCliqueReps

private theorem computableInPolyTime_tcCliqueOf :
    ComputableInPolyTime (fun q : HarmlessSetInstance × ℕ => tcCliqueOf q.1 q.2)
      (encPair encHarmlessSetInstance encUnary) (encList encUnary) := by
  simp only [tcCliqueOf_def]
  refine filterWithInput (computableInPolyTime_tcOutside.comp (fst _ _)) ?_
  have hx : ComputableInPolyTime (fun y : (HarmlessSetInstance × ℕ) × ℕ => y.1.1)
      (encPair (encPair encHarmlessSetInstance encUnary) encUnary) encHarmlessSetInstance :=
    (fst _ _).comp (fst _ _)
  have hr : ComputableInPolyTime (fun y : (HarmlessSetInstance × ℕ) × ℕ => y.1.2)
      (encPair (encPair encHarmlessSetInstance encUnary) encUnary) encUnary :=
    (snd _ _).comp (fst _ _)
  have hu : ComputableInPolyTime (fun y : (HarmlessSetInstance × ℕ) × ℕ => y.2)
      (encPair (encPair encHarmlessSetInstance encUnary) encUnary) encUnary := snd _ _
  have heq : ComputableInPolyTime (fun y : (HarmlessSetInstance × ℕ) × ℕ => decide (y.2 = y.1.2))
      (encPair (encPair encHarmlessSetInstance encUnary) encUnary) encBool :=
    (unary_beq hu hr).of_enc_eq fun _ => by simp [beq_eq_decide]
  exact bool_or' heq (computableInPolyTime_finAdjBool.comp ((hx.prod hr).prod hu))

attribute [local irreducible] tcCliqueOf

private theorem computableInPolyTime_tcSameXNbBool :
    ComputableInPolyTime (fun q : (HarmlessSetInstance × ℕ) × ℕ => tcSameXNbBool q.1.1 q.1.2 q.2)
      (encPair (encPair encHarmlessSetInstance encUnary) encUnary) encBool := by
  simp only [tcSameXNbBool_def]
  refine allWithInput
    (computableInPolyTime_greedyTwinCover.comp ((fst _ _).comp (fst _ _))) ?_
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
  have hau := computableInPolyTime_finAdjBool.comp ((hx.prod hu).prod hw)
  have hav := computableInPolyTime_finAdjBool.comp ((hx.prod hv).prod hw)
  exact (of_finite (encIn := encPair encBool encBool) (encOut := encBool)
    (fun ab : Bool × Bool => ab.1 == ab.2)).comp (hau.prod hav)

attribute [local irreducible] tcSameXNbBool

private theorem computableInPolyTime_tcClassReps :
    ComputableInPolyTime tcClassReps encHarmlessSetInstance (encList encUnary) := by
  rw [tcClassReps_def]
  dsimp only
  refine filterWithInput computableInPolyTime_tcCliqueReps ?_
  refine allWithInput (computableInPolyTime_tcCliqueReps.comp (fst _ _)) ?_
  have hx : ComputableInPolyTime (fun y : (HarmlessSetInstance × ℕ) × ℕ => y.1.1)
      (encPair (encPair encHarmlessSetInstance encUnary) encUnary) encHarmlessSetInstance :=
    (fst _ _).comp (fst _ _)
  have hr : ComputableInPolyTime (fun y : (HarmlessSetInstance × ℕ) × ℕ => y.1.2)
      (encPair (encPair encHarmlessSetInstance encUnary) encUnary) encUnary :=
    (snd _ _).comp (fst _ _)
  have hr' : ComputableInPolyTime (fun y : (HarmlessSetInstance × ℕ) × ℕ => y.2)
      (encPair (encPair encHarmlessSetInstance encUnary) encUnary) encUnary := snd _ _
  exact bool_or' (unary_le' hr hr')
    (bool_not.comp (computableInPolyTime_tcSameXNbBool.comp ((hx.prod hr').prod hr)))

attribute [local irreducible] tcClassReps

private theorem computableInPolyTime_tcSX :
    ComputableInPolyTime (fun q : HarmlessSetInstance × ℕ => tcSX q.1 q.2)
      (encPair encHarmlessSetInstance encUnary) (encList encUnary) := by
  simp only [tcSX_def]
  have hX : ComputableInPolyTime (fun q : HarmlessSetInstance × ℕ => greedyTwinCover q.1)
      (encPair encHarmlessSetInstance encUnary) (encList encUnary) :=
    computableInPolyTime_greedyTwinCover.comp (fst _ _)
  have hfilt : ComputableInPolyTime
      (fun q : HarmlessSetInstance × ℕ =>
        (List.range (greedyTwinCover q.1).length).filter fun idx =>
          decide (digit 2 q.2 idx = 1))
      (encPair encHarmlessSetInstance encUnary) (encList encUnary) := by
    refine filterWithInput (range.comp ((length_list encUnary).comp hX)) ?_
    exact (unary_beq (computableInPolyTime_digit2.comp
        (((snd _ _).comp (fst _ _)).prod (snd _ _))) (const 1)).of_enc_eq fun _ => by
      simp [beq_eq_decide]
  exact mapWithInput hfilt (listGetDWithInput (hX.comp (fst _ _)) (snd _ _) 0)

attribute [local irreducible] tcSX

private theorem computableInPolyTime_tcMaskValidBool :
    ComputableInPolyTime (fun q : HarmlessSetInstance × ℕ => tcMaskValidBool q.1 q.2)
      (encPair encHarmlessSetInstance encUnary) encBool := by
  simp only [tcMaskValidBool_def]
  refine allWithInput (computableInPolyTime_tcCliqueReps.comp (fst _ _)) ?_
  have hx : ComputableInPolyTime (fun y : (HarmlessSetInstance × ℕ) × ℕ => y.1.1)
      (encPair (encPair encHarmlessSetInstance encUnary) encUnary) encHarmlessSetInstance :=
    (fst _ _).comp (fst _ _)
  have hq : ComputableInPolyTime (fun y : (HarmlessSetInstance × ℕ) × ℕ => y.2)
      (encPair (encPair encHarmlessSetInstance encUnary) encUnary) encUnary := snd _ _
  have hsx : ComputableInPolyTime (fun y : (HarmlessSetInstance × ℕ) × ℕ => tcSX y.1.1 y.1.2)
      (encPair (encPair encHarmlessSetInstance encUnary) encUnary) (encList encUnary) :=
    computableInPolyTime_tcSX.comp (fst _ _)
  have hnsx : ComputableInPolyTime
      (fun y : (HarmlessSetInstance × ℕ) × ℕ =>
        ((tcSX y.1.1 y.1.2).filter fun w => finAdjBool y.1.1 y.2 w).length)
      (encPair (encPair encHarmlessSetInstance encUnary) encUnary) encUnary :=
    (length_list encUnary).comp (filterWithInput hsx
      (computableInPolyTime_finAdjBool.comp
        (((hx.comp (fst _ _)).prod (hq.comp (fst _ _))).prod (snd _ _))))
  have hthr := computableInPolyTime_classMinThrList.comp
    (hx.prod (computableInPolyTime_tcCliqueOf.comp (hx.prod hq)))
  exact unary_le' (unary_add' hnsx (const 1)) hthr

attribute [local irreducible] tcMaskValidBool

private theorem computableInPolyTime_tcClassCapList :
    ComputableInPolyTime (fun q : (HarmlessSetInstance × ℕ) × ℕ => tcClassCapList q.1.1 q.1.2 q.2)
      (encPair (encPair encHarmlessSetInstance encUnary) encUnary) encUnary := by
  simp only [tcClassCapList_def]
  have hx : ComputableInPolyTime (fun q : (HarmlessSetInstance × ℕ) × ℕ => q.1.1)
      (encPair (encPair encHarmlessSetInstance encUnary) encUnary) encHarmlessSetInstance :=
    (fst _ _).comp (fst _ _)
  have hm : ComputableInPolyTime (fun q : (HarmlessSetInstance × ℕ) × ℕ => q.1.2)
      (encPair (encPair encHarmlessSetInstance encUnary) encUnary) encUnary :=
    (snd _ _).comp (fst _ _)
  have hr : ComputableInPolyTime (fun q : (HarmlessSetInstance × ℕ) × ℕ => q.2)
      (encPair (encPair encHarmlessSetInstance encUnary) encUnary) encUnary := snd _ _
  have hclqs : ComputableInPolyTime
      (fun q : (HarmlessSetInstance × ℕ) × ℕ =>
        (tcCliqueReps q.1.1).filter fun u => tcSameXNbBool q.1.1 u q.2)
      (encPair (encPair encHarmlessSetInstance encUnary) encUnary) (encList encUnary) := by
    refine filterWithInput (computableInPolyTime_tcCliqueReps.comp hx) ?_
    exact computableInPolyTime_tcSameXNbBool.comp
      (((hx.comp (fst _ _)).prod (snd _ _)).prod (hr.comp (fst _ _)))
  let contrib : (HarmlessSetInstance × ℕ) × ℕ → ℕ → ℕ := fun q u =>
    let C := tcCliqueOf q.1.1 u
    let thr := classMinThrList q.1.1 C
    let alpha := classAlphaList q.1.1 C
    let nsx := ((tcSX q.1.1 q.1.2).filter fun w => finAdjBool q.1.1 u w).length
    tcCliqueCap thr alpha nsx C.length
  have hcontrib : ComputableInPolyTime
      (fun y : ((HarmlessSetInstance × ℕ) × ℕ) × ℕ => contrib y.1 y.2)
      (encPair (encPair (encPair encHarmlessSetInstance encUnary) encUnary) encUnary) encUnary := by
    dsimp only [contrib]
    have hx' : ComputableInPolyTime
        (fun y : ((HarmlessSetInstance × ℕ) × ℕ) × ℕ => y.1.1.1)
        (encPair (encPair (encPair encHarmlessSetInstance encUnary) encUnary) encUnary)
        encHarmlessSetInstance := hx.comp (fst _ _)
    have hm' : ComputableInPolyTime
        (fun y : ((HarmlessSetInstance × ℕ) × ℕ) × ℕ => y.1.1.2)
        (encPair (encPair (encPair encHarmlessSetInstance encUnary) encUnary) encUnary) encUnary :=
      hm.comp (fst _ _)
    have hu' : ComputableInPolyTime (fun y : ((HarmlessSetInstance × ℕ) × ℕ) × ℕ => y.2)
        (encPair (encPair (encPair encHarmlessSetInstance encUnary) encUnary) encUnary) encUnary :=
      snd _ _
    have hC := computableInPolyTime_tcCliqueOf.comp (hx'.prod hu')
    have hthr := computableInPolyTime_classMinThrList.comp (hx'.prod hC)
    have halpha := computableInPolyTime_classAlphaList.comp (hx'.prod hC)
    have hsx := computableInPolyTime_tcSX.comp (hx'.prod hm')
    have hnsx : ComputableInPolyTime
        (fun y : ((HarmlessSetInstance × ℕ) × ℕ) × ℕ =>
          ((tcSX y.1.1.1 y.1.1.2).filter fun w => finAdjBool y.1.1.1 y.2 w).length)
        (encPair (encPair (encPair encHarmlessSetInstance encUnary) encUnary) encUnary) encUnary :=
      (length_list encUnary).comp (filterWithInput hsx
        (computableInPolyTime_finAdjBool.comp
          (((hx'.comp (fst _ _)).prod (hu'.comp (fst _ _))).prod (snd _ _))))
    have hlen := (length_list encUnary).comp hC
    have hgt := unary_lt' hthr (unary_add' halpha hnsx)
    simp only [tcCliqueCap_def]
    exact (unary_min.comp (hlen.prod (hgt.ite'
      (unary_sub' (unary_sub' hthr hnsx) (const 1)) (unary_sub' hthr hnsx)))).of_enc_eq fun y =>
      by simp only [Function.comp_apply, decide_eq_true_eq]
  have hbound : PolyBounded
      (fun q : (HarmlessSetInstance × ℕ) × ℕ =>
        (encPair (encPair encHarmlessSetInstance encUnary) encUnary q).length)
      (fun q : (HarmlessSetInstance × ℕ) × ℕ => q.1.1.graph.distinctVertices.length) :=
    ComputableInPolyTime.polyBounded (computableInPolyTime_n.comp hx)
  change ComputableInPolyTime
    (fun q : (HarmlessSetInstance × ℕ) × ℕ =>
      ((tcCliqueReps q.1.1).filter fun u => tcSameXNbBool q.1.1 u q.2).foldl
        (fun acc u => acc + contrib q u) 0)
    (encPair (encPair encHarmlessSetInstance encUnary) encUnary) encUnary
  refine foldlWithInput_of_bounded_growth (encA := encUnary) (const 0)
    ⟨hclqs, ?_, inferInstance, inferInstance⟩ ⟨hbound, fun q state u _ => ?_⟩
  · have hq : ComputableInPolyTime
        (fun p : (((HarmlessSetInstance × ℕ) × ℕ) × ℕ) × ℕ => p.1.1)
        (encPair (encPair (encPair (encPair encHarmlessSetInstance encUnary) encUnary) encUnary)
          encUnary)
        (encPair (encPair encHarmlessSetInstance encUnary) encUnary) :=
      (fst _ _).comp (fst _ _)
    have hacc : ComputableInPolyTime
        (fun p : (((HarmlessSetInstance × ℕ) × ℕ) × ℕ) × ℕ => p.1.2)
        (encPair (encPair (encPair (encPair encHarmlessSetInstance encUnary) encUnary) encUnary)
          encUnary)
        encUnary :=
      (snd _ _).comp (fst _ _)
    have hu : ComputableInPolyTime
        (fun p : (((HarmlessSetInstance × ℕ) × ℕ) × ℕ) × ℕ => p.2)
        (encPair (encPair (encPair (encPair encHarmlessSetInstance encUnary) encUnary) encUnary)
          encUnary)
        encUnary :=
      snd _ _
    exact unary_add' hacc (hcontrib.comp (hq.prod hu))
  · simp only [encUnary_apply, List.length_replicate]
    have hle1 : contrib q u ≤ (tcCliqueOf q.1.1 u).length := by
      dsimp only [contrib]; rw [tcCliqueCap_def]; split_ifs <;> exact Nat.min_le_left _ _
    have hle2 : (tcCliqueOf q.1.1 u).length ≤ (tcOutside q.1.1).length := by
      rw [tcCliqueOf_def]; exact List.length_filter_le _ _
    have hle3 : (tcOutside q.1.1).length ≤ q.1.1.graph.distinctVertices.length := by
      simp only [tcOutside_def]; exact (List.length_filter_le _ _).trans (by simp)
    omega

attribute [local irreducible] tcClassCapList

private theorem computableInPolyTime_buildTCILP :
    ComputableInPolyTime (fun q : HarmlessSetInstance × ℕ => buildTCILP q.1 q.2)
      (encPair encHarmlessSetInstance encUnary) encSmallILP := by
  unfold buildTCILP
  dsimp only
  have hx : ComputableInPolyTime (fun q : HarmlessSetInstance × ℕ => q.1)
      (encPair encHarmlessSetInstance encUnary) encHarmlessSetInstance := fst _ _
  have hm : ComputableInPolyTime (fun q : HarmlessSetInstance × ℕ => q.2)
      (encPair encHarmlessSetInstance encUnary) encUnary := snd _ _
  have hX := computableInPolyTime_greedyTwinCover.comp hx
  have hsx := computableInPolyTime_tcSX.comp (hx.prod hm)
  have htreps := computableInPolyTime_tcClassReps.comp hx
  have ht := (length_list encUnary).comp htreps
  have hlowerA : ComputableInPolyTime
      (fun q : HarmlessSetInstance × ℕ =>
        (List.range (tcClassReps q.1).length).map fun j =>
          (List.range (tcClassReps q.1).length).map fun j' =>
            if decide (j' = j) then (-1 : ℤ) else 0)
      (encPair encHarmlessSetInstance encUnary) (encList (encList encIntBin)) := by
    refine mapWithInput (range.comp ht) (mapWithInput (range.comp (ht.comp (fst _ _))) ?_)
    have hcond : ComputableInPolyTime
        (fun y : ((HarmlessSetInstance × ℕ) × ℕ) × ℕ => decide (y.2 = y.1.2))
        (encPair (encPair (encPair encHarmlessSetInstance encUnary) encUnary) encUnary) encBool :=
      (unary_beq (snd _ _) ((snd _ _).comp (fst _ _))).of_enc_eq fun _ => by simp [beq_eq_decide]
    exact hcond.ite' (const (-1 : ℤ)) (const (0 : ℤ))
  have hupperA : ComputableInPolyTime
      (fun q : HarmlessSetInstance × ℕ =>
        (List.range (tcClassReps q.1).length).map fun j =>
          (List.range (tcClassReps q.1).length).map fun j' =>
            if decide (j' = j) then (1 : ℤ) else 0)
      (encPair encHarmlessSetInstance encUnary) (encList (encList encIntBin)) := by
    refine mapWithInput (range.comp ht) (mapWithInput (range.comp (ht.comp (fst _ _))) ?_)
    have hcond : ComputableInPolyTime
        (fun y : ((HarmlessSetInstance × ℕ) × ℕ) × ℕ => decide (y.2 = y.1.2))
        (encPair (encPair (encPair encHarmlessSetInstance encUnary) encUnary) encUnary) encBool :=
      (unary_beq (snd _ _) ((snd _ _).comp (fst _ _))).of_enc_eq fun _ => by simp [beq_eq_decide]
    exact hcond.ite' (const (1 : ℤ)) (const (0 : ℤ))
  have hxRowsA : ComputableInPolyTime
      (fun q : HarmlessSetInstance × ℕ =>
        (greedyTwinCover q.1).map fun w =>
          (List.range (tcClassReps q.1).length).map fun j =>
            if finAdjBool q.1 ((tcClassReps q.1).getD j 0) w then (1 : ℤ) else 0)
      (encPair encHarmlessSetInstance encUnary) (encList (encList encIntBin)) := by
    refine mapWithInput hX (mapWithInput (range.comp (ht.comp (fst _ _))) ?_)
    have hx' : ComputableInPolyTime
        (fun y : ((HarmlessSetInstance × ℕ) × ℕ) × ℕ => y.1.1.1)
        (encPair (encPair (encPair encHarmlessSetInstance encUnary) encUnary) encUnary)
        encHarmlessSetInstance := hx.comp ((fst _ _).comp (fst _ _))
    have hw : ComputableInPolyTime (fun y : ((HarmlessSetInstance × ℕ) × ℕ) × ℕ => y.1.2)
        (encPair (encPair (encPair encHarmlessSetInstance encUnary) encUnary) encUnary) encUnary :=
      (snd _ _).comp (fst _ _)
    have hj : ComputableInPolyTime (fun y : ((HarmlessSetInstance × ℕ) × ℕ) × ℕ => y.2)
        (encPair (encPair (encPair encHarmlessSetInstance encUnary) encUnary) encUnary) encUnary :=
      snd _ _
    have hrepj := listGetDWithInput (htreps.comp ((fst _ _).comp (fst _ _))) hj 0
    exact (computableInPolyTime_finAdjBool.comp ((hx'.prod hrepj).prod hw)).ite'
      (const (1 : ℤ)) (const (0 : ℤ))
  have hA := (listAppend (encList encIntBin)).comp
    (((listAppend (encList encIntBin)).comp (hlowerA.prod hupperA)).prod hxRowsA)
  have hlowerB : ComputableInPolyTime
      (fun q : HarmlessSetInstance × ℕ =>
        (List.range (tcClassReps q.1).length).map fun _ => (0 : ℤ))
      (encPair encHarmlessSetInstance encUnary) (encList encIntBin) :=
    mapWithInput (range.comp ht) (const (0 : ℤ))
  have hupperB : ComputableInPolyTime
      (fun q : HarmlessSetInstance × ℕ =>
        (tcClassReps q.1).map fun r => (tcClassCapList q.1 q.2 r : ℤ))
      (encPair encHarmlessSetInstance encUnary) (encList encIntBin) :=
    mapWithInput htreps (intBin_natCast_unary.comp computableInPolyTime_tcClassCapList)
  have hxRowsB : ComputableInPolyTime
      (fun q : HarmlessSetInstance × ℕ =>
        (greedyTwinCover q.1).map fun w =>
          (tCap q.1 w : ℤ) -
            (((tcSX q.1 q.2).filter fun u => finAdjBool q.1 w u).length : ℤ) - 1)
      (encPair encHarmlessSetInstance encUnary) (encList encIntBin) := by
    refine mapWithInput hX ?_
    have hx' : ComputableInPolyTime (fun y : (HarmlessSetInstance × ℕ) × ℕ => y.1.1)
        (encPair (encPair encHarmlessSetInstance encUnary) encUnary) encHarmlessSetInstance :=
      hx.comp (fst _ _)
    have hw : ComputableInPolyTime (fun y : (HarmlessSetInstance × ℕ) × ℕ => y.2)
        (encPair (encPair encHarmlessSetInstance encUnary) encUnary) encUnary := snd _ _
    have htw := intBin_natCast_unary.comp (computableInPolyTime_tCap.comp (hx'.prod hw))
    have hsx' := hsx.comp (fst (encPair encHarmlessSetInstance encUnary) encUnary)
    have hadj : ComputableInPolyTime
        (fun p : ((HarmlessSetInstance × ℕ) × ℕ) × ℕ => finAdjBool p.1.1.1 p.1.2 p.2)
        (encPair (encPair (encPair encHarmlessSetInstance encUnary) encUnary) encUnary) encBool :=
      computableInPolyTime_finAdjBool.comp
        (((hx'.comp (fst _ _)).prod (hw.comp (fst _ _))).prod (snd _ _))
    have hnx := intBin_natCast_unary.comp ((length_list encUnary).comp
      (filterWithInput (test := fun (y : (HarmlessSetInstance × ℕ) × ℕ) u => finAdjBool y.1.1 y.2 u)
        hsx' hadj))
    exact intBin_sub' (intBin_sub' htw hnx) (const (1 : ℤ))
  have hb := (listAppend encIntBin).comp
    (((listAppend encIntBin)).comp (hlowerB.prod hupperB) |>.prod hxRowsB)
  have hc : ComputableInPolyTime
      (fun q : HarmlessSetInstance × ℕ =>
        (List.range (tcClassReps q.1).length).map fun _ => (1 : ℤ))
      (encPair encHarmlessSetInstance encUnary) (encList encIntBin) :=
    mapWithInput (range.comp ht) (const (1 : ℤ))
  have htarget := intBin_sub' (intBin_natCast.comp (encHarmlessSetInstance_k_polyTime hx))
    (intBin_natCast_unary.comp ((length_list encUnary).comp hsx))
  exact computableInPolyTime_smallILP_mk ht hA hb hc htarget

attribute [local irreducible] buildTCILP

private theorem computableInPolyTime_tcExp :
    ComputableInPolyTime tcExp encHarmlessSetInstance encUnary := by
  unfold tcExp
  dsimp only
  have hk' := (length_list encUnary).comp computableInPolyTime_greedyTwinCover
  have ht := (length_list encUnary).comp computableInPolyTime_tcClassReps
  have hm := unary_add' (unary_mul' (const 2) ht) hk'
  exact unary_max.comp (hk'.prod (computableInPolyTime_smallILPExp.comp (ht.prod hm)))

private theorem computableInPolyTime_decideTC :
    ComputableInPolyTime (fun q : HarmlessSetInstance × ℕ => decideTC q.1 q.2)
      (encPair encHarmlessSetInstance encUnary) encBool := by
  unfold decideTC
  dsimp only
  have hval : ComputableInPolyTime
      (fun q : HarmlessSetInstance × ℕ => validThresholdsBool q.1)
      (encPair encHarmlessSetInstance encUnary) encBool :=
    computableInPolyTime_validThresholdsBool.comp (fst _ _)
  have hsearch : ComputableInPolyTime
      (fun q : HarmlessSetInstance × ℕ =>
        (List.range q.2).any fun maskCode =>
          decide (maskCode < 2 ^ (greedyTwinCover q.1).length) &&
            tcMaskValidBool q.1 maskCode && solveSmallILP (buildTCILP q.1 maskCode) q.2)
      (encPair encHarmlessSetInstance encUnary) encBool := by
    refine anyWithInput (range.comp (snd _ _)) ?_
    have hy11 : ComputableInPolyTime
        (fun y : (HarmlessSetInstance × ℕ) × ℕ => y.1.1)
        (encPair (encPair encHarmlessSetInstance encUnary) encUnary) encHarmlessSetInstance :=
      (fst _ _).comp (fst _ _)
    have hy12 : ComputableInPolyTime
        (fun y : (HarmlessSetInstance × ℕ) × ℕ => y.1.2)
        (encPair (encPair encHarmlessSetInstance encUnary) encUnary) encUnary :=
      (snd _ _).comp (fst _ _)
    have hy2 : ComputableInPolyTime
        (fun y : (HarmlessSetInstance × ℕ) × ℕ => y.2)
        (encPair (encPair encHarmlessSetInstance encUnary) encUnary) encUnary :=
      snd _ _
    have hk' := (length_list encUnary).comp (computableInPolyTime_greedyTwinCover.comp hy11)
    have hlt := binary_lt' (unary_to_binary.comp hy2) (binary_two_pow.comp hk')
    have hmval := computableInPolyTime_tcMaskValidBool.comp (hy11.prod hy2)
    have hsolve := computableInPolyTime_solveSmallILP.comp
      ((computableInPolyTime_buildTCILP.comp (hy11.prod hy2)).prod hy12)
    exact bool_and' (bool_and' hlt hmval) hsolve
  exact bool_and' hval hsearch

end PolyTimeTC

/-- **Theorem 2** (`theorem_tc`, `main.tex:556–558`): The **Harmless Set** problem with general
thresholds is fixed-parameter tractable (`FPT`) when parameterized by the twin-cover number
`twinCoverNum x.toSimpleGraph`. -/
theorem theorem_tc :
    HarmlessSet ∈ FPT encHarmlessSetInstance (fun x => twinCoverNum x.toSimpleGraph) := by
  refine mem_FPT_of_padded_decider
    (fun k => max (2 * k) (smallILPExp (2 ^ (2 * k)) (2 * 2 ^ (2 * k) + 2 * k)))
    computableInPolyTime_decideTC computableInPolyTime_tcExp (fun x => ?_) decideTC_eq_true_iff
  have hiso : twinCoverNum x.finGraph = twinCoverNum x.toSimpleGraph :=
    twinCoverNum_iso_eq x.finGraphIso
  have hk' : (greedyTwinCover x).length ≤ 2 * twinCoverNum x.toSimpleGraph := by
    rw [← hiso]; exact greedyTwinCover_length_le x
  have ht : (tcClassReps x).length ≤ 2 ^ (2 * twinCoverNum x.toSimpleGraph) :=
    (tcClassReps_length_le x).trans (Nat.pow_le_pow_right (by omega) hk')
  unfold tcExp
  dsimp only
  refine max_le (le_max_of_le_left hk') (le_max_of_le_right ?_)
  simp only [smallILPExp_def]
  gcongr

end TCAlgorithm

end Papers.arxiv_2111_06267
