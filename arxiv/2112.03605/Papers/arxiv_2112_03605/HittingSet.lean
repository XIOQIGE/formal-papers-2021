module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raymond Devillers, Ronny Tredup, "Some
   Basic Techniques allowing Petri Net Synthesis: Complexity and Algorithmic Issues",
   arXiv:2112.03605, https://arxiv.org/abs/2112.03605. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Classes.ApproximationSchemes
public import CslibFrontier.Computability.Complexity.Classes.NP
public import CslibFrontier.Computability.Complexity.Parameterized.WHierarchy
public import CslibFrontier.Computability.Complexity.Problems.DominatingSet
public import CslibFrontier.Computability.Complexity.Problems.SetCover
public import CslibFrontier.Computability.Complexity.Reduction
public import CslibFrontier.Computability.Complexity.Reduction.LinearApproximation
public import CslibFrontier.Computability.PCP.Approximation.SetCover.ApproxReduction
public import CslibFrontier.Computability.PCP.Approximation.SetCover.LundYannakakis
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Circuit.Encoding.Evaluation
import CslibFrontier.Computability.Circuit.Encoding.Layer
import CslibFrontier.Computability.Complexity.Classes.NP.Witness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD

/-!
# Hitting Set: NP-Completeness, `W[2]` Membership, and Inapproximability

This module formalizes the **Hitting Set** (`HS`) decision and minimization problems used across
Sections 3–7 of Devillers and Tredup (`arXiv:2112.03605`):

* **Example 5 (`ex:hs`)**: the concrete 6-element, 9-set instance and its hitting set of size 4.
* **Theorem 1 (`the:hitting_set_np`)**: `HittingSet` is `NP`-complete (via a polynomial-time
  reduction from `Cslib.Complexity.DominatingSet`).
* **Theorem `the:hs_para` (membership half)**: `HittingSet` parameterized by the budget `λ`
  belongs to `W[2]` (via a depth-2, weft-2 monotone CNF circuit).
* **Minimum Hitting Set** (`minHittingSet`, `minHittingSetNPO`) and constant-factor
  inapproximability (`P_eq_NP_of_hittingSet_approx_const`) via incidence-matrix transposition from
  `Cslib.Complexity.minSetCover` and `Cslib.Complexity.P_eq_NP_of_setCover_approx_const`.

`W[2]`-hardness of `HittingSet` (the second half of Theorem `the:hs_para`) is proved in the
companion module `Papers.arxiv_2112_03605.HittingSetW2`.

## Main definitions

* `HittingSetSystem`, `encHittingSetSystem`, `HittingSetInstance`, `encHittingSet`: finite
  hitting-set systems `(U, M)` with unary universe elements and binary cardinality budget `λ`.
* `HittingSet`: the Hitting Set decision problem.
* `exHSInstance`: the concrete instance of Example 5 (`ex:hs`).
* `minHittingSet`: `MinOptProblem` formulation of Minimum Hitting Set.
* `minHittingSetNPO`: `NPOptimizationProblem` formulation on hittable systems.

## Main results

* `ex_hs`: Example 5 (`ex:hs`) is a positive instance of `HittingSet`.
* `HittingSet_npComplete`: Theorem 1 (`the:hitting_set_np`).
* `HittingSet_mem_W2`: `HittingSet ∈ W 2 encHittingSet HittingSetInstance.bound`.
* `approxPreservingReducible_setCover_hittingSet`, `P_eq_NP_of_hittingSet_approx_const`:
  transposition reduction from `minSetCover` and constant-factor inapproximability.

## References

* Raymond Devillers and Ronny Tredup, *Some Basic Techniques allowing Petri Net Synthesis:
  Complexity and Algorithmic Issues*, arXiv:2112.03605 (2021).
-/

public section

namespace Papers.arxiv_2112_03605

open Cslib Cslib.Complexity Cslib.Circuits Cslib.Circuits.Boolean
open Turing.MultiTapeTM ComputableInPolyTime Finset

/-! ### Hitting Set systems, instances, and encodings -/

/-- A finite hitting-set system `(U, M)` with ground universe `U = {0, ..., numElements - 1}` and
family `M = sets` of subsets of `U`. -/
@[ext]
structure HittingSetSystem where
  /-- Cardinality `n = |U|` of the universe `U = {0, ..., n - 1}`. -/
  numElements : ℕ
  /-- The family `M = [M_0, ..., M_{m-1}]` of target subsets. -/
  sets : List (List ℕ)
  deriving DecidableEq, Repr

/-- Framed encoding of a `HittingSetSystem` with unary universe size and unary element labels. -/
enc_structure encHittingSetSystem : HittingSetSystem where
  numElements : encUnary,
  sets : (encList (encList encUnary))

/-- An instance `(U, M, λ)` of the Hitting Set decision problem. -/
@[ext]
structure HittingSetInstance where
  /-- Underlying set system `(U, M)`. -/
  system : HittingSetSystem
  /-- Maximum allowed hitting-set cardinality `λ`. -/
  bound : ℕ
  deriving DecidableEq, Repr

/-- Framed encoding of a `HittingSetInstance` with binary cardinality bound `λ`. -/
enc_structure encHittingSet : HittingSetInstance where
  system : encHittingSetSystem,
  bound : encNat

@[fun_prop] theorem computableInPolyTime_hsNumElements :
    ComputableInPolyTime HittingSetSystem.numElements encHittingSetSystem encUnary :=
  encHittingSetSystem_numElements_deg.computableInPolyTime

@[fun_prop] theorem computableInPolyTime_hsSets :
    ComputableInPolyTime HittingSetSystem.sets encHittingSetSystem
      (encList (encList encUnary)) :=
  encHittingSetSystem_sets_deg.computableInPolyTime

@[fun_prop] theorem computableInPolyTime_hsMk {γ : Type} {enc : γ ↪ List Bool}
    {n : γ → ℕ} {s : γ → List (List ℕ)}
    (hn : ComputableInPolyTime n enc encUnary)
    (hs : ComputableInPolyTime s enc (encList (encList encUnary))) :
    ComputableInPolyTime (fun x => HittingSetSystem.mk (n x) (s x)) enc encHittingSetSystem :=
  encHittingSetSystem_mk_deg.computableInPolyTime.comp (hn.prod hs)

@[fun_prop] theorem computableInPolyTime_hsInstSystem :
    ComputableInPolyTime HittingSetInstance.system encHittingSet encHittingSetSystem :=
  encHittingSet_system_deg.computableInPolyTime

@[fun_prop] theorem computableInPolyTime_hsInstBound :
    ComputableInPolyTime HittingSetInstance.bound encHittingSet encNat :=
  encHittingSet_bound_deg.computableInPolyTime

@[fun_prop] theorem computableInPolyTime_hsInstMk {γ : Type} {enc : γ ↪ List Bool}
    {sys : γ → HittingSetSystem} {b : γ → ℕ}
    (hsys : ComputableInPolyTime sys enc encHittingSetSystem)
    (hb : ComputableInPolyTime b enc encNat) :
    ComputableInPolyTime (fun x => HittingSetInstance.mk (sys x) (b x)) enc encHittingSet :=
  (hsys.prod hb).of_enc_eq fun _ => rfl

namespace HittingSetSystem

/-- `Z ⊆ {0, ..., H.numElements - 1}` is a hitting set for `H` if it intersects every
`M ∈ H.sets` in at least one element of `U`. -/
@[expose] def IsHittingSet (H : HittingSetSystem) (Z : Finset ℕ) : Prop :=
  (∀ x ∈ Z, x < H.numElements) ∧ ∀ M ∈ H.sets, ∃ x ∈ Z, x ∈ M

/-- `H` admits some hitting set (equivalently, every `M ∈ H.sets` contains an element `< n`). -/
@[expose] def Hittable (H : HittingSetSystem) : Prop :=
  ∃ Z : Finset ℕ, H.IsHittingSet Z

/-- Boolean check that `H` admits at least one hitting set. -/
@[expose] def hittableBool (H : HittingSetSystem) : Bool :=
  H.sets.all fun M => M.any fun x => decide (x < H.numElements)

theorem hittableBool_eq_true_iff (H : HittingSetSystem) :
    H.hittableBool = true ↔ H.Hittable := by
  simp only [hittableBool, List.all_eq_true, List.any_eq_true, decide_eq_true_eq, Hittable,
    IsHittingSet]
  constructor
  · intro h
    refine ⟨Finset.range H.numElements, fun x hx => Finset.mem_range.mp hx, fun M hM => ?_⟩
    obtain ⟨x, hxM, hxlt⟩ := h M hM
    exact ⟨x, Finset.mem_range.mpr hxlt, hxM⟩
  · rintro ⟨Z, hZlt, hZhit⟩ M hM
    obtain ⟨x, hxZ, hxM⟩ := hZhit M hM
    exact ⟨x, hxM, hZlt x hxZ⟩

@[fun_prop] theorem computableInPolyTime_hittableBool :
    ComputableInPolyTime hittableBool encHittingSetSystem encBool := by
  unfold hittableBool
  refine allWithInput computableInPolyTime_hsSets ?_
  refine anyWithInput (snd encHittingSetSystem (encList encUnary)) ?_
  exact unary_lt.comp
    ((snd (encPair encHittingSetSystem (encList encUnary)) encUnary).prod
      (computableInPolyTime_hsNumElements.comp
        ((fst encHittingSetSystem (encList encUnary)).comp
          (fst (encPair encHittingSetSystem (encList encUnary)) encUnary))))

/-- Boolean check that a list `Z` of universe elements is a hitting set for `H`. -/
@[expose] def isHittingSetList (H : HittingSetSystem) (Z : List ℕ) : Bool :=
  Z.all (fun x => decide (x < H.numElements)) &&
    H.sets.all fun M => Z.any fun x => M.contains x

theorem isHittingSetList_eq_true_iff (H : HittingSetSystem) (Z : List ℕ) :
    H.isHittingSetList Z = true ↔ H.IsHittingSet Z.toFinset := by
  simp only [isHittingSetList, Bool.and_eq_true, List.all_eq_true, List.any_eq_true,
    decide_eq_true_eq, List.contains_iff_mem, IsHittingSet, List.mem_toFinset]

@[fun_prop] theorem computableInPolyTime_isHittingSetList :
    ComputableInPolyTime (fun p : HittingSetSystem × List ℕ => p.1.isHittingSetList p.2)
      (encPair encHittingSetSystem (encList encUnary)) encBool := by
  unfold isHittingSetList
  set E := encPair encHittingSetSystem (encList encUnary)
  have h1 : ComputableInPolyTime (fun p : HittingSetSystem × List ℕ =>
      p.2.all fun x => decide (x < p.1.numElements)) E encBool :=
    allWithInput (snd encHittingSetSystem (encList encUnary))
      (unary_lt.comp
        ((snd E encUnary).prod
          (computableInPolyTime_hsNumElements.comp
            ((fst encHittingSetSystem (encList encUnary)).comp (fst E encUnary)))))
  have h2 : ComputableInPolyTime (fun p : HittingSetSystem × List ℕ =>
      p.1.sets.all fun M => p.2.any fun x => M.contains x) E encBool := by
    refine allWithInput (computableInPolyTime_hsSets.comp (fst encHittingSetSystem _)) ?_
    set E1 := encPair E (encList encUnary)
    refine anyWithInput ((snd encHittingSetSystem (encList encUnary)).comp (fst E _)) ?_
    exact ComputableInPolyTime.contains
      ((snd E (encList encUnary)).comp (fst E1 encUnary)) (snd E1 encUnary)
  exact bool_and.comp (h1.prod h2)

private lemma exists_size_of_hittable {H : HittingSetSystem} (h : H.Hittable) :
    ∃ k, ∃ Z : Finset ℕ, H.IsHittingSet Z ∧ Z.card ≤ k := by
  obtain ⟨Z, hZ⟩ := h
  refine ⟨H.numElements, Z, hZ, ?_⟩
  have hsub : Z ⊆ Finset.range H.numElements := fun x hx => Finset.mem_range.mpr (hZ.1 x hx)
  simpa using Finset.card_le_card hsub

/-- Minimum hitting-set cardinality on a hittable system (0 if not hittable). -/
noncomputable def optHittingSetSize (H : HittingSetSystem) : ℕ := by
  classical
  exact if h : H.Hittable then Nat.find (exists_size_of_hittable h) else 0

theorem optHittingSetSize_le {H : HittingSetSystem} {Z : Finset ℕ} (hZ : H.IsHittingSet Z) :
    H.optHittingSetSize ≤ Z.card := by
  classical
  have hH : H.Hittable := ⟨Z, hZ⟩
  simp only [optHittingSetSize, hH, ↓reduceDIte]
  exact Nat.find_min' (exists_size_of_hittable hH) ⟨Z, hZ, le_rfl⟩

theorem exists_isHittingSet_optHittingSetSize {H : HittingSetSystem} (hH : H.Hittable) :
    ∃ Z : Finset ℕ, H.IsHittingSet Z ∧ Z.card = H.optHittingSetSize := by
  classical
  simp only [optHittingSetSize, hH, ↓reduceDIte]
  obtain ⟨Z, hZ, hle⟩ := Nat.find_spec (exists_size_of_hittable hH)
  have hge : Nat.find (exists_size_of_hittable hH) ≤ Z.card :=
    Nat.find_min' (exists_size_of_hittable hH) ⟨Z, hZ, le_rfl⟩
  exact ⟨Z, hZ, le_antisymm hle hge⟩

theorem optHittingSetSize_le_iff {H : HittingSetSystem} (hH : H.Hittable) {k : ℕ} :
    H.optHittingSetSize ≤ k ↔ ∃ Z : Finset ℕ, H.IsHittingSet Z ∧ Z.card ≤ k := by
  constructor
  · intro hk
    obtain ⟨Z, hZ, hcard⟩ := exists_isHittingSet_optHittingSetSize hH
    exact ⟨Z, hZ, hcard.le.trans hk⟩
  · rintro ⟨Z, hZ, hcard⟩
    exact (optHittingSetSize_le hZ).trans hcard

end HittingSetSystem

/-- The **Hitting Set** (`HS`) decision problem (Section 3.1). -/
@[expose] def HittingSet : Set HittingSetInstance :=
  {inst | ∃ Z : Finset ℕ, inst.system.IsHittingSet Z ∧ Z.card ≤ inst.bound}

theorem mem_HittingSet_iff {inst : HittingSetInstance} :
    inst ∈ HittingSet ↔
      ∃ Z : Finset ℕ, inst.system.IsHittingSet Z ∧ Z.card ≤ inst.bound :=
  Iff.rfl

/-! ### Example 5 (`ex:hs`) -/

/-- The Hitting Set instance `(U, M, 4)` from Example 5 (`ex:hs`). -/
@[expose] def exHSInstance : HittingSetInstance where
  system :=
    { numElements := 6
      sets := [[0, 1], [0, 3], [0, 5], [1, 2], [1, 5], [2, 3], [2, 4], [3, 4], [4, 5]] }
  bound := 4

/-- **Example 5 (`ex:hs`)**: `Z = {X_0, X_2, X_3, X_5}` is a hitting set of cardinality `4`, so
`exHSInstance ∈ HittingSet`. -/
theorem ex_hs :
    exHSInstance.system.IsHittingSet ({0, 2, 3, 5} : Finset ℕ) ∧
      ({0, 2, 3, 5} : Finset ℕ).card = 4 ∧ exHSInstance ∈ HittingSet := by
  have hhit : exHSInstance.system.IsHittingSet ({0, 2, 3, 5} : Finset ℕ) := by
    simp only [HittingSetSystem.IsHittingSet, exHSInstance]
    decide
  have hcard : ({0, 2, 3, 5} : Finset ℕ).card = 4 := by decide
  exact ⟨hhit, hcard, ⟨{0, 2, 3, 5}, hhit, hcard.le⟩⟩

/-! ### Theorem 1 (`the:hitting_set_np`): Hitting Set is NP-complete -/

/-- `HittingSet` belongs to `NP`. -/
theorem HittingSet_mem_NP : HittingSet ∈ NP encHittingSet := by
  have hmem := mem_NP_of_subsetWitness (encγ := encUnary)
    (vs := fun inst : HittingSetInstance => List.range inst.system.numElements)
    (range.comp (computableInPolyTime_hsNumElements.comp computableInPolyTime_hsInstSystem))
    (check := fun q : HittingSetInstance × List ℕ =>
      decide (q.2.length ≤ q.1.bound) && q.1.system.isHittingSetList q.2)
    (by
      have hlen := unary_to_binary.comp
        ((length (enc := encUnary)).comp (snd encHittingSet (encList encUnary)))
      have hb := computableInPolyTime_hsInstBound.comp (fst encHittingSet (encList encUnary))
      have hchk := HittingSetSystem.computableInPolyTime_isHittingSetList.comp
        ((computableInPolyTime_hsInstSystem.comp (fst encHittingSet (encList encUnary))).prod
          (snd encHittingSet (encList encUnary)))
      exact bool_and.comp ((binary_le' hlen hb).prod hchk))
    (P := fun inst S => S.card ≤ inst.bound ∧ inst.system.IsHittingSet S)
    (fun inst l hnd _ => by
      rw [Bool.and_eq_true, decide_eq_true_eq, List.toFinset_card_of_nodup hnd,
        HittingSetSystem.isHittingSetList_eq_true_iff])
  convert hmem using 1
  ext inst
  simp only [HittingSet, Set.mem_ofPred_eq, List.mem_range]
  constructor
  · rintro ⟨Z, hZ, hcard⟩
    exact ⟨Z, hZ.1, hcard, hZ⟩
  · rintro ⟨Z, _, hcard, hZ⟩
    exact ⟨Z, hZ, hcard⟩

/-- Closed-neighborhood hitting-set reduction from `DominatingSet` to `HittingSet`. -/
@[expose] def dominatingSetToHittingSet (x : DominatingSetInstance) : HittingSetInstance :=
  let vs := x.graph.distinctVertices
  if vs.length < x.bound then
    ⟨⟨0, [[]]⟩, 0⟩
  else
    let sets := (List.range vs.length).map fun i =>
      (List.range vs.length).filter fun j =>
        let vi := vs.getD i 0
        let vj := vs.getD j 0
        decide (j = i) ||
          (decide (vi ≠ vj) &&
            (x.graph.edges.contains (vi, vj) || x.graph.edges.contains (vj, vi)))
    ⟨⟨vs.length, sets⟩, x.bound⟩

private lemma dominatingSetToHittingSet_mem_iff (x : DominatingSetInstance) :
    dominatingSetToHittingSet x ∈ HittingSet ↔ x ∈ DominatingSet := by
  obtain ⟨G, k⟩ := x
  rw [mem_DominatingSet_iff_exists_card_le]
  have hcard_vs : G.distinctVertices.length = G.vertices.toFinset.card := by
    rw [← List.toFinset_card_of_nodup G.nodup_distinctVertices]
    congr 1
    ext v
    simp [Graph.mem_distinctVertices]
  unfold dominatingSetToHittingSet
  dsimp only
  by_cases hlt : G.distinctVertices.length < k
  · simp only [hlt, ↓reduceIte, mem_HittingSet_iff]
    constructor
    · rintro ⟨Z, ⟨_, hhit⟩, _⟩
      obtain ⟨_, _, hmem⟩ := hhit [] (by simp)
      cases hmem
    · rintro ⟨hle, _⟩
      omega
  · simp only [hlt, ↓reduceIte, mem_HittingSet_iff]
    have hkle : k ≤ G.vertices.toFinset.card := by omega
    rw [and_iff_right hkle]
    set vs := G.distinctVertices
    have hnd : vs.Nodup := G.nodup_distinctVertices
    have hmem_vs : ∀ v, v ∈ vs ↔ v ∈ G.vertices := fun v => Graph.mem_distinctVertices
    have hadj_iff (i j : ℕ) (hi : i < vs.length) (hj : j < vs.length) :
        (decide (j = i) ||
          (decide (vs.getD i 0 ≠ vs.getD j 0) &&
            (G.edges.contains (vs.getD i 0, vs.getD j 0) ||
              G.edges.contains (vs.getD j 0, vs.getD i 0)))) = true ↔
        vs[i] = vs[j] ∨ G.toSimpleGraph.Adj vs[i] vs[j] := by
      rw [List.getD_eq_getElem vs 0 hi, List.getD_eq_getElem vs 0 hj]
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem,
        Graph.toSimpleGraph_adj]
      constructor
      · rintro (rfl | ⟨hne, he⟩)
        · exact Or.inl rfl
        · exact Or.inr ⟨hne, he⟩
      · rintro (heq | ⟨hne, he⟩)
        · exact Or.inl ((List.Nodup.getElem_inj_iff hnd).mp heq).symm
        · exact Or.inr ⟨hne, he⟩
    constructor
    · rintro ⟨Z, ⟨hZlt, hZhit⟩, hZcard⟩
      let S : Finset ℕ := Z.image fun j => vs.getD j 0
      refine ⟨S, ?_, ?_, (Finset.card_image_le).trans hZcard⟩
      · intro w hw
        obtain ⟨j, hjZ, rfl⟩ := Finset.mem_image.mp hw
        have hj := hZlt j hjZ
        rw [List.getD_eq_getElem vs 0 hj]
        exact (hmem_vs _).mp (List.getElem_mem hj)
      · intro v hv
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ((hmem_vs v).mpr hv)
        have hMi := (List.mem_map (f := fun i' =>
          (List.range vs.length).filter fun j =>
            decide (j = i') ||
              (decide (vs.getD i' 0 ≠ vs.getD j 0) &&
                (G.edges.contains (vs.getD i' 0, vs.getD j 0) ||
                  G.edges.contains (vs.getD j 0, vs.getD i' 0))))).mpr
          ⟨i, List.mem_range.mpr hi, rfl⟩
        obtain ⟨j, hjZ, hjM⟩ := hZhit _ hMi
        simp only [List.mem_filter, List.mem_range] at hjM
        have hcond := (hadj_iff i j hi hjM.1).mp hjM.2
        have hvsj : vs[j]'(hjM.1) ∈ S := by
          rw [← List.getD_eq_getElem vs 0 hjM.1]
          exact Finset.mem_image_of_mem _ hjZ
        rcases hcond with heq | hadj
        · exact Or.inl (heq ▸ hvsj)
        · exact Or.inr ⟨vs[j]'(hjM.1), hvsj, hadj⟩
    · rintro ⟨S, hSsub, hSdom, hScard⟩
      let Z : Finset ℕ := (Finset.range vs.length).filter fun j => vs.getD j 0 ∈ S
      have hZcard : Z.card ≤ S.card := by
        refine Finset.card_le_card_of_injOn (fun j => vs.getD j 0)
          (fun j hj => (Finset.mem_filter.mp hj).2) ?_
        intro j₁ hj₁ j₂ hj₂ heq
        dsimp only at heq
        have h1 : j₁ < vs.length := Finset.mem_range.mp (Finset.mem_filter.mp hj₁).1
        have h2 : j₂ < vs.length := Finset.mem_range.mp (Finset.mem_filter.mp hj₂).1
        rw [List.getD_eq_getElem vs 0 h1, List.getD_eq_getElem vs 0 h2] at heq
        exact (List.Nodup.getElem_inj_iff hnd).mp heq
      refine ⟨Z, ⟨fun j hj => Finset.mem_range.mp (Finset.mem_filter.mp hj).1, ?_⟩,
        hZcard.trans hScard⟩
      intro M hM
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hM
      have hi' : i < vs.length := List.mem_range.mp hi
      have hvi : vs[i] ∈ G.vertices := (hmem_vs _).mp (List.getElem_mem hi')
      rcases hSdom vs[i] hvi with hmem | ⟨w, hwS, hadj⟩
      · refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi', ?_⟩, ?_⟩
        · rwa [List.getD_eq_getElem vs 0 hi']
        · simp [hi']
      · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ((hmem_vs w).mpr (hSsub w hwS))
        refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj, ?_⟩, ?_⟩
        · rwa [List.getD_eq_getElem vs 0 hj]
        · simp only [List.mem_filter, List.mem_range]
          exact ⟨hj, (hadj_iff i j hi' hj).mpr (Or.inr hadj)⟩

private lemma computableInPolyTime_dominatingSetToHittingSet :
    ComputableInPolyTime dominatingSetToHittingSet encDominatingSet encHittingSet := by
  unfold dominatingSetToHittingSet
  have hG : ComputableInPolyTime (fun x : DominatingSetInstance => x.graph)
      encDominatingSet encGraph := by fun_prop
  have hk : ComputableInPolyTime (fun x : DominatingSetInstance => x.bound)
      encDominatingSet encNat := by fun_prop
  have hvs : ComputableInPolyTime (fun x : DominatingSetInstance => x.graph.distinctVertices)
      encDominatingSet (encList encNat) := by fun_prop
  have hn : ComputableInPolyTime (fun x : DominatingSetInstance => x.graph.distinctVertices.length)
      encDominatingSet encUnary := (length (enc := encNat)).comp hvs
  have hlt : ComputableInPolyTime
      (fun x : DominatingSetInstance => decide (x.graph.distinctVertices.length < x.bound))
      encDominatingSet encBool := binary_lt' (unary_to_binary.comp hn) hk
  have hsets : ComputableInPolyTime (fun x : DominatingSetInstance =>
      (List.range x.graph.distinctVertices.length).map fun i =>
        (List.range x.graph.distinctVertices.length).filter fun j =>
          decide (j = i) ||
            (decide (x.graph.distinctVertices.getD i 0 ≠ x.graph.distinctVertices.getD j 0) &&
              (x.graph.edges.contains
                  (x.graph.distinctVertices.getD i 0, x.graph.distinctVertices.getD j 0) ||
                x.graph.edges.contains
                  (x.graph.distinctVertices.getD j 0, x.graph.distinctVertices.getD i 0))))
      encDominatingSet (encList (encList encUnary)) := by
    refine mapWithInput (range.comp hn) ?_
    set E1 := encPair encDominatingSet encUnary
    refine filterWithInput (range.comp (hn.comp (fst encDominatingSet encUnary))) ?_
    set E2 := encPair E1 encUnary
    have hx : ComputableInPolyTime (fun p : (DominatingSetInstance × ℕ) × ℕ => p.1.1)
        E2 encDominatingSet :=
      (fst encDominatingSet encUnary).comp (fst E1 encUnary)
    have hi : ComputableInPolyTime (fun p : (DominatingSetInstance × ℕ) × ℕ => p.1.2)
        E2 encUnary :=
      (snd encDominatingSet encUnary).comp (fst E1 encUnary)
    have hj : ComputableInPolyTime (fun p : (DominatingSetInstance × ℕ) × ℕ => p.2)
        E2 encUnary := snd E1 encUnary
    have hvi : ComputableInPolyTime
        (fun p : (DominatingSetInstance × ℕ) × ℕ => p.1.1.graph.distinctVertices.getD p.1.2 0)
        E2 encNat := listGetDWithInput (hvs.comp hx) hi 0
    have hvj : ComputableInPolyTime
        (fun p : (DominatingSetInstance × ℕ) × ℕ => p.1.1.graph.distinctVertices.getD p.2 0)
        E2 encNat := listGetDWithInput (hvs.comp hx) hj 0
    have hedges : ComputableInPolyTime
        (fun p : (DominatingSetInstance × ℕ) × ℕ => p.1.1.graph.edges)
        E2 (encList (encPair encNat encNat)) := by fun_prop
    have heq_ji := unary_eq' hj hi
    have hne : ComputableInPolyTime
        (fun p : (DominatingSetInstance × ℕ) × ℕ =>
          decide (p.1.1.graph.distinctVertices.getD p.1.2 0 ≠
            p.1.1.graph.distinctVertices.getD p.2 0)) E2 encBool :=
      (bool_or.comp ((binary_lt' hvi hvj).prod (binary_lt' hvj hvi))).of_enc_eq fun p => by
        dsimp only [Function.comp_apply]
        congr 1
        apply Bool.eq_iff_iff.mpr
        simp only [Bool.or_eq_true, decide_eq_true_eq]
        omega
    have he1 := ComputableInPolyTime.contains hedges (hvi.prod hvj)
    have he2 := ComputableInPolyTime.contains hedges (hvj.prod hvi)
    exact bool_or.comp (heq_ji.prod (bool_and.comp (hne.prod (bool_or.comp (he1.prod he2)))))
  have hbr2 := computableInPolyTime_hsInstMk (computableInPolyTime_hsMk hn hsets) hk
  exact (hlt.ite' (const (⟨⟨0, [[]]⟩, 0⟩ : HittingSetInstance)) hbr2).of_enc_eq fun x => by
    dsimp only [Function.comp_apply]
    by_cases h : x.graph.distinctVertices.length < x.bound <;> simp [h]

/-- `HittingSet` is `NP`-hard (via `DominatingSet`). -/
theorem HittingSet_npHard : NPHard encHittingSet HittingSet :=
  DominatingSet_npHard.trans
    ⟨dominatingSetToHittingSet, computableInPolyTime_dominatingSetToHittingSet,
      fun x => (dominatingSetToHittingSet_mem_iff x).symm⟩

/-- **Theorem 1 (`the:hitting_set_np`)**: Hitting Set is `NP`-complete. -/
theorem HittingSet_npComplete : NPComplete encHittingSet HittingSet :=
  ⟨HittingSet_mem_NP, HittingSet_npHard⟩

/-! ### Theorem `the:hs_para` (part 1): Hitting Set belongs to `W[2]` -/

/-- Restrict each target set of a hitting-set system to elements `< n`. -/
@[expose] def hsCleanSets (n : ℕ) (sets : List (List ℕ)) : List (List ℕ) :=
  sets.map fun M => M.filter fun x => decide (x < n)

/-- Unbounded fan-in depth-2 CNF gate list for a hitting-set system on `n + lam` inputs. -/
@[expose] def hsCircuitGates (n lam : ℕ) (sets : List (List ℕ)) :
    List (Unbounded.Op × List ℕ) :=
  let cs := hsCleanSets n sets
  cs.map (fun M => (.or M.length, M)) ++
    [(.and cs.length, (List.range cs.length).map (n + lam + ·))]

/-- Circuit code pair `(gates, outputs)` for the `W[2]` hitting-set circuit. -/
@[expose] def hsCircuitCode (n lam : ℕ) (sets : List (List ℕ)) :
    List (Unbounded.Op × List ℕ) × List ℕ :=
  (hsCircuitGates n lam sets, [n + lam + sets.length])

lemma isCodeFrom_hsCircuitGates (n lam : ℕ) (sets : List (List ℕ)) :
    Program.IsCodeFrom Unbounded.signature (n + lam) 0 (hsCircuitGates n lam sets) := by
  rw [hsCircuitGates, Program.isCodeFrom_append]
  refine ⟨Program.isCodeFrom_of_forall
      (List.forall_mem_map.2 fun M hM => ⟨rfl, fun x hx => ?_⟩),
    Program.isCodeFrom_of_forall (List.forall_mem_singleton.2
      ⟨by simp [hsCleanSets], List.forall_mem_map.2 fun j hj => ?_⟩)⟩
  · obtain ⟨M₀, _, rfl⟩ := List.mem_map.mp hM
    have hxlt : x < n := decide_eq_true_eq.mp (List.mem_filter.mp hx).2
    omega
  · simp only [List.mem_range, List.length_map, hsCleanSets] at hj ⊢
    omega

lemma isSome_ofCode_hsCircuitCode (n lam : ℕ) (sets : List (List ℕ)) :
    (Circuit.ofCode (n + lam) 1 (hsCircuitCode n lam sets) :
      Option (Circuit Unbounded.signature (n + lam) 1)).isSome := by
  rw [Circuit.isSome_ofCode_iff]
  refine ⟨isCodeFrom_hsCircuitGates n lam sets, rfl, ?_⟩
  simp only [hsCircuitCode, hsCircuitGates, hsCleanSets, List.mem_singleton, forall_eq,
    List.length_append, List.length_map, List.length_singleton]
  omega

/-- Construct the unbounded fan-in circuit encoding hitting-set feasibility on `n + lam` bits. -/
@[expose] def hsToCircuit (n lam : ℕ) (sets : List (List ℕ)) :
    Σ m, Circuit Unbounded.signature m 1 :=
  ⟨n + lam, (Circuit.ofCode (n + lam) 1 (hsCircuitCode n lam sets)).get
    (isSome_ofCode_hsCircuitCode n lam sets)⟩

lemma code_hsToCircuit (n lam : ℕ) (sets : List (List ℕ)) :
    (hsToCircuit n lam sets).2.code = hsCircuitCode n lam sets :=
  Circuit.code_of_ofCode_eq_some (Option.some_get _).symm

private lemma evalCode_hsCircuitGates (n lam : ℕ) (sets : List (List ℕ))
    (x : List Bool) (hx : x.length = n + lam) :
    (evalCode Unbounded.interpretation false x (hsCircuitGates n lam sets)).getD
      (n + lam + sets.length) false =
      decide (∀ M ∈ sets, ∃ u ∈ M, u < n ∧ x.getD u false = true) := by
  set cs := hsCleanSets n sets
  have h1 : evalCode Unbounded.interpretation false x
      (cs.map fun M => (.or M.length, M)) =
      x ++ cs.map (fun M => decide (∃ u ∈ M, x.getD u false = true)) := by
    rw [evalCode_layer]
    · congr 1
      rw [List.map_map]
      refine List.map_congr_left fun M hM => ?_
      simp only [Function.comp_apply, Unbounded.interpretation_or, decide_eq_decide]
      constructor
      · rintro ⟨j, hj⟩
        have hlt : j.1 < M.length := j.2
        rw [List.getElem?_eq_getElem hlt] at hj
        exact ⟨M[j.1], List.getElem_mem hlt, hj⟩
      · rintro ⟨u, hu, hxu⟩
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hu
        exact ⟨⟨j, hj⟩, by simpa [List.getElem?_eq_getElem hj] using hxu⟩
    · refine List.forall_mem_map.2 fun M hM u hu => ?_
      obtain ⟨M₀, _, rfl⟩ := List.mem_map.mp hM
      have hlt : u < n := decide_eq_true_eq.mp (List.mem_filter.mp hu).2
      omega
  rw [hsCircuitGates, evalCode_append, h1, evalCode_layer]
  · have hlen : (x ++ cs.map (fun M => decide (∃ u ∈ M, x.getD u false = true))).length =
        n + lam + sets.length := by
      simp [hx, cs, hsCleanSets]
    rw [← hlen, List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self]
    simp only [List.map_singleton, List.getD_cons_zero, Unbounded.interpretation_and,
      decide_eq_decide]
    rw [List.forall_mem_iff_getElem, Fin.forall_iff]
    refine forall_congr' fun j => ?_
    have hclen : cs.length = sets.length := by simp [cs, hsCleanSets]
    rw [hclen]
    refine forall_congr' fun hj => ?_
    rw [List.getElem?_eq_getElem (by simpa [hclen] using hj)]
    simp only [Option.elim_some, List.getElem_map, List.getElem_range]
    rw [show n + lam + j = x.length + j by omega,
      List.getD_append_right _ _ _ _ (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
      List.getD_eq_getElem _ _ (by simpa [hclen] using hj), List.getElem_map, decide_eq_true_eq]
    simp only [cs, hsCleanSets, List.getElem_map, List.mem_filter, decide_eq_true_eq]
    exact ⟨fun ⟨u, ⟨huM, hult⟩, hxu⟩ => ⟨u, huM, hult, hxu⟩,
      fun ⟨u, huM, hult, hxu⟩ => ⟨u, ⟨huM, hult⟩, hxu⟩⟩
  · refine List.forall_mem_singleton.2 (List.forall_mem_map.2 fun j hj => ?_)
    have hcs_eq : cs.length = (hsCleanSets n sets).length := rfl
    simp only [List.mem_range, List.length_append, List.length_map, hx] at hj ⊢
    omega

private lemma eval_hsToCircuit (n lam : ℕ) (sets : List (List ℕ))
    (x : BitString (hsToCircuit n lam sets).1) :
    (hsToCircuit n lam sets).2.eval Unbounded.interpretation x 0 =
      decide (∀ M ∈ sets, ∃ u ∈ M, ∃ hu : u < n,
        x ⟨u, by change u < n + lam; omega⟩ = true) := by
  have hout : ((hsToCircuit n lam sets).2.outputs 0).toNat = n + lam + sets.length :=
    congrArg (fun c => c.2.headD 0) (code_hsToCircuit n lam sets)
  rw [Circuit.eval_eq_getD _ _ false, hout, code_hsToCircuit]
  change (evalCode Unbounded.interpretation false (List.ofFn x)
    (hsCircuitGates n lam sets)).getD (n + lam + sets.length) false = _
  have hlenx : (List.ofFn x).length = n + lam := List.length_ofFn
  rw [evalCode_hsCircuitGates n lam sets (List.ofFn x) hlenx, decide_eq_decide]
  refine forall₂_congr fun M _ => exists_congr fun u => and_congr_right fun _ => ?_
  constructor
  · rintro ⟨hu, hxu⟩
    have hlt : u < (List.ofFn x).length := by omega
    rw [List.getD_eq_getElem _ _ hlt, List.getElem_ofFn] at hxu
    exact ⟨hu, hxu⟩
  · rintro ⟨hu, hxu⟩
    have hlt : u < (List.ofFn x).length := by omega
    exact ⟨hu, by rwa [List.getD_eq_getElem _ _ hlt, List.getElem_ofFn]⟩

private lemma le_of_mem_evalCode_hsCircuitGates (cost : Unbounded.Op → ℕ)
    (n lam : ℕ) (sets : List (List ℕ)) {c₁ c₂ : ℕ}
    (h₁ : ∀ M ∈ hsCleanSets n sets, cost (.or M.length) ≤ c₁)
    (h₂ : cost (.and (hsCleanSets n sets).length) ≤ c₂) :
    ∀ v ∈ evalCode (depthInterpretation (σ := Unbounded.signature) cost) 0
      (List.replicate (n + lam) 0) (hsCircuitGates n lam sets),
      v ≤ 0 + c₁ + c₂ := by
  rw [hsCircuitGates, evalCode_append]
  refine le_of_mem_evalCode_depth_layer _ _ _
    (List.forall_mem_singleton.2 (List.forall_mem_map.2 fun j hj => ?_))
    (le_of_mem_evalCode_depth_layer _ _ _
      (List.forall_mem_map.2 fun M hM u hu => ?_)
      (fun _ hv => (List.eq_of_mem_replicate hv).le)
      (List.forall_mem_map.2 fun M hM => h₁ M hM))
    (by simp [h₂])
  · simp only [List.mem_range, length_evalCode, List.length_replicate, List.length_map] at hj ⊢
    omega
  · obtain ⟨M₀, _, rfl⟩ := List.mem_map.mp hM
    have hlt : u < n := decide_eq_true_eq.mp (List.mem_filter.mp hu).2
    simp only [List.length_replicate]
    omega

lemma weft_hsToCircuit_le (n lam : ℕ) (sets : List (List ℕ)) :
    (hsToCircuit n lam sets).2.weft ≤ 2 := by
  refine Circuit.depthWith_le_of_evalCode _ _ fun v hv => ?_
  rw [code_hsToCircuit] at hv
  simpa using le_of_mem_evalCode_hsCircuitGates (largeGateCost Unbounded.signature) n lam sets
    (c₁ := 1) (c₂ := 1) (fun _ _ => largeGateCost_le_one _) (largeGateCost_le_one _) v hv

lemma depth_hsToCircuit_le (n lam : ℕ) (sets : List (List ℕ)) :
    (hsToCircuit n lam sets).2.depth ≤ 2 := by
  rw [← Circuit.depthWith_one]
  refine Circuit.depthWith_le_of_evalCode _ _ fun v hv => ?_
  rw [code_hsToCircuit] at hv
  simpa using le_of_mem_evalCode_hsCircuitGates 1 n lam sets (c₁ := 1) (c₂ := 1)
    (fun _ _ => le_rfl) le_rfl v hv

/-- Reduction from `HittingSet` to `WCS 2 2`. -/
@[expose] def hsToWCS (inst : HittingSetInstance) : WCSInstance 2 2 :=
  if inst.system.numElements < inst.bound then
    if inst.system.hittableBool then
      ⟨⟨WCS.trueCircuit, (by decide : WCS.trueCircuit.2.weft = 0).trans_le (by omega),
        by decide⟩, 0⟩
    else
      ⟨⟨WCS.falseCircuit, (by decide : WCS.falseCircuit.2.weft = 0).trans_le (by omega),
        by decide⟩, 0⟩
  else
    ⟨⟨hsToCircuit inst.system.numElements inst.bound inst.system.sets,
      weft_hsToCircuit_le _ _ _, depth_hsToCircuit_le _ _ _⟩, inst.bound⟩

private lemma hsToWCS_mem_iff (inst : HittingSetInstance) :
    hsToWCS inst ∈ WCS 2 2 ↔ inst ∈ HittingSet := by
  obtain ⟨⟨n, sets⟩, lam⟩ := inst
  unfold hsToWCS
  dsimp only
  by_cases hlt : n < lam
  · simp only [hlt, ↓reduceIte]
    by_cases hhit : (HittingSetSystem.mk n sets).hittableBool = true
    · simp only [hhit, ↓reduceIte, mem_WCS, mem_HittingSet_iff]
      constructor
      · intro _
        obtain ⟨Z, hZ⟩ := (HittingSetSystem.hittableBool_eq_true_iff _).mp hhit
        have hsub : Z ⊆ Finset.range n := fun x hx => Finset.mem_range.mpr (hZ.1 x hx)
        have hcard : Z.card ≤ n := by simpa using Finset.card_le_card hsub
        exact ⟨Z, hZ, hcard.trans hlt.le⟩
      · intro _
        exact WCS.yesInstance_mem 2
    · have hf : (HittingSetSystem.mk n sets).hittableBool = false := Bool.eq_false_iff.mpr hhit
      simp only [hf, Bool.false_eq_true, ↓reduceIte, mem_WCS, mem_HittingSet_iff]
      constructor
      · intro h
        exact absurd h (WCS.noInstance_not_mem 2)
      · rintro ⟨Z, hZ, _⟩
        exact absurd ((HittingSetSystem.hittableBool_eq_true_iff _).mpr ⟨Z, hZ⟩) hhit
  · simp only [hlt, ↓reduceIte, mem_WCS, mem_HittingSet_iff, Circuit.SatisfiableWithWeight]
    constructor
    · rintro ⟨x, hwt, heval⟩
      rw [eval_hsToCircuit, decide_eq_true_eq] at heval
      let Z : Finset ℕ := (Finset.range n).filter fun u =>
        if hu : u < n then x ⟨u, by change u < n + lam; omega⟩ = true else false
      have hZcard : Z.card ≤ BitString.weight x := by
        have h1 : Z.card =
            (Finset.univ.filter fun i : Fin (hsToCircuit n lam sets).1 =>
              i.1 < n ∧ x i = true).card := by
          refine Finset.card_bij
            (fun u hu => ⟨u, by
              have hult := Finset.mem_range.mp (Finset.mem_filter.mp hu).1
              change u < n + lam; omega⟩)
            (fun u hu => by
              have hf := Finset.mem_filter.mp hu
              have hult := Finset.mem_range.mp hf.1
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hult, ?_⟩
              simpa [hult] using hf.2)
            (fun _ _ _ _ h => congrArg Fin.val h)
            (fun i hi => by
              have hf := (Finset.mem_filter.mp hi).2
              exact ⟨i.1, Finset.mem_filter.mpr
                ⟨Finset.mem_range.mpr hf.1, by simp [hf.1, hf.2]⟩, Fin.ext rfl⟩)
        rw [h1, BitString.weight]
        exact Finset.card_le_card fun i hi =>
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2.2⟩
      refine ⟨Z, ⟨fun u hu => Finset.mem_range.mp (Finset.mem_filter.mp hu).1,
        fun M hM => ?_⟩, hZcard.trans hwt.le⟩
      obtain ⟨u, huM, hult, hxu⟩ := heval M hM
      exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hult, by simp [hult, hxu]⟩, huM⟩
    · rintro ⟨Z, ⟨hZlt, hZhit⟩, hZcard⟩
      dsimp only at hZlt hZhit
      let slack := lam - Z.card
      let x : BitString (hsToCircuit n lam sets).1 := fun i =>
        if i.1 < n then decide (i.1 ∈ Z) else decide (i.1 < n + slack)
      have hwt : BitString.weight x = lam := by
        change (Finset.univ.filter fun i : Fin (n + lam) => x i = true).card = lam
        have hpart : (Finset.univ.filter fun i : Fin (n + lam) => x i = true) =
            (Finset.univ.filter fun i : Fin (n + lam) => i.1 < n ∧ i.1 ∈ Z) ∪
            (Finset.univ.filter fun i : Fin (n + lam) => n ≤ i.1 ∧ i.1 < n + slack) := by
          ext i
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, x]
          by_cases h : i.1 < n
          · simp [h, show ¬ n ≤ i.1 by omega]
          · simp [h, show n ≤ i.1 by omega]
        rw [hpart, Finset.card_union_of_disjoint]
        · have hc1 : (Finset.univ.filter fun i : Fin (n + lam) => i.1 < n ∧ i.1 ∈ Z).card =
              Z.card := by
            refine Finset.card_bij (fun (i : Fin (n + lam)) _ => i.1)
              (fun i hi => (Finset.mem_filter.mp hi).2.2)
              (fun _ _ _ _ h => Fin.ext h) (fun u hu => ?_)
            have hult : u < n := hZlt u hu
            exact ⟨⟨u, by omega⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hult, hu⟩, rfl⟩
          have hc2 : (Finset.univ.filter fun i : Fin (n + lam) =>
              n ≤ i.1 ∧ i.1 < n + slack).card = slack := by
            have hbij : (Finset.univ.filter fun i : Fin (n + lam) =>
                n ≤ i.1 ∧ i.1 < n + slack).card = (Finset.range slack).card := by
              refine Finset.card_bij (fun (i : Fin (n + lam)) _ => i.1 - n)
                (fun i hi => by
                  have h := (Finset.mem_filter.mp hi).2
                  exact Finset.mem_range.mpr (by omega))
                (fun i₁ hi₁ i₂ hi₂ h => by
                  have h1 := (Finset.mem_filter.mp hi₁).2.1
                  have h2 := (Finset.mem_filter.mp hi₂).2.1
                  exact Fin.ext (by omega))
                (fun j hj => by
                  have hjlt : j < slack := Finset.mem_range.mp hj
                  have hjlt' : n + j < n + lam := by dsimp only [slack] at hjlt; omega
                  refine ⟨⟨n + j, hjlt'⟩,
                    Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩
                  · dsimp only; omega
                  · dsimp only; omega
                  · dsimp only; omega)
            rw [hbij, Finset.card_range]
          rw [hc1, hc2]
          omega
        · rw [Finset.disjoint_filter]
          intro i _ h1 h2
          omega
      refine ⟨x, hwt, ?_⟩
      rw [eval_hsToCircuit, decide_eq_true_eq]
      intro M hM
      obtain ⟨u, huZ, huM⟩ := hZhit M hM
      have hult : u < n := hZlt u huZ
      exact ⟨u, huM, hult, by simp [x, hult, huZ]⟩

private lemma computableInPolyTime_hsToWCS :
    ComputableInPolyTime hsToWCS encHittingSet (encWCS 2 2) := by
  have hn := computableInPolyTime_hsNumElements.comp computableInPolyTime_hsInstSystem
  have hsets := computableInPolyTime_hsSets.comp computableInPolyTime_hsInstSystem
  have hlam := computableInPolyTime_hsInstBound
  have hlt : ComputableInPolyTime
      (fun inst : HittingSetInstance => decide (inst.system.numElements < inst.bound))
      encHittingSet encBool := binary_lt' (unary_to_binary.comp hn) hlam
  have hbranch1 : ComputableInPolyTime (fun inst : HittingSetInstance =>
      if inst.system.hittableBool then
        (⟨⟨WCS.trueCircuit, (by decide : WCS.trueCircuit.2.weft = 0).trans_le (by omega),
          by decide⟩, 0⟩ : WCSInstance 2 2)
      else
        ⟨⟨WCS.falseCircuit, (by decide : WCS.falseCircuit.2.weft = 0).trans_le (by omega),
          by decide⟩, 0⟩) encHittingSet (encWCS 2 2) :=
    (HittingSetSystem.computableInPolyTime_hittableBool.comp computableInPolyTime_hsInstSystem).ite'
      (const _) (const _)
  have hlamU : ComputableInPolyTime
      (fun inst : HittingSetInstance => min inst.system.numElements inst.bound)
      encHittingSet encUnary := by fun_prop
  have hmU : ComputableInPolyTime
      (fun inst : HittingSetInstance =>
        inst.system.numElements + min inst.system.numElements inst.bound)
      encHittingSet encUnary := unary_add.comp (hn.prod hlamU)
  have hclean : ComputableInPolyTime
      (fun inst : HittingSetInstance => hsCleanSets inst.system.numElements inst.system.sets)
      encHittingSet (encList (encList encUnary)) := by
    unfold hsCleanSets
    refine mapWithInput hsets ?_
    refine filterWithInput (snd encHittingSet (encList encUnary)) ?_
    exact unary_lt.comp
      ((snd (encPair encHittingSet (encList encUnary)) encUnary).prod
        (hn.comp ((fst encHittingSet (encList encUnary)).comp
          (fst (encPair encHittingSet (encList encUnary)) encUnary))))
  have hcleanBin : ComputableInPolyTime
      (fun inst : HittingSetInstance => hsCleanSets inst.system.numElements inst.system.sets)
      encHittingSet (encList (encList encNat)) := by
    have hinner : ComputableInPolyTime
        (fun p : HittingSetInstance × List ℕ => p.2)
        (encPair encHittingSet (encList encUnary)) (encList encNat) := by
      have h1 : ComputableInPolyTime
          (fun p : (HittingSetInstance × List ℕ) × ℕ => p.2)
          (encPair (encPair encHittingSet (encList encUnary)) encUnary) encNat :=
        (unary_to_binary.comp (snd (encPair encHittingSet (encList encUnary)) encUnary)).of_enc_eq
          fun _ => rfl
      exact (mapWithInput (f := fun _ n => n) (snd encHittingSet (encList encUnary)) h1).of_enc_eq
        fun p => by rw [List.map_id']
    exact (mapWithInput (f := fun _ l => l) hclean hinner).of_enc_eq fun inst => by
      rw [List.map_id']
  have hlayer1 : ComputableInPolyTime (fun inst : HittingSetInstance =>
      (hsCleanSets inst.system.numElements inst.system.sets).map
        fun M => (Unbounded.Op.or M.length, M))
      encHittingSet (encList (Circuit.encGate Unbounded.encOp)) := by
    refine mapWithInput hcleanBin ?_
    have hop : ComputableInPolyTime
        (fun p : HittingSetInstance × List ℕ => Unbounded.Op.or p.2.length)
        (encPair encHittingSet (encList encNat)) Unbounded.encOp :=
      (Unbounded.computableInPolyTime_or.comp
        ((length (enc := encNat)).comp (snd _ _))).of_enc_eq fun _ => rfl
    exact hop.prod (snd _ _)
  have hlayer2 : ComputableInPolyTime (fun inst : HittingSetInstance =>
      [(Unbounded.Op.and (hsCleanSets inst.system.numElements inst.system.sets).length,
        (List.range (hsCleanSets inst.system.numElements inst.system.sets).length).map
          (inst.system.numElements + min inst.system.numElements inst.bound + ·))])
      encHittingSet (encList (Circuit.encGate Unbounded.encOp)) := by
    have hclen : ComputableInPolyTime
        (fun inst : HittingSetInstance =>
          (hsCleanSets inst.system.numElements inst.system.sets).length)
        encHittingSet encUnary := (length (enc := encList encUnary)).comp hclean
    have hop : ComputableInPolyTime
        (fun inst : HittingSetInstance =>
          Unbounded.Op.and (hsCleanSets inst.system.numElements inst.system.sets).length)
        encHittingSet Unbounded.encOp :=
      (Unbounded.computableInPolyTime_and.comp hclen).of_enc_eq fun _ => rfl
    have hargs : ComputableInPolyTime (fun inst : HittingSetInstance =>
        (List.range (hsCleanSets inst.system.numElements inst.system.sets).length).map
          (inst.system.numElements + min inst.system.numElements inst.bound + ·))
        encHittingSet (encList encNat) := by
      refine mapWithInput (range.comp hclen) ?_
      exact (unary_to_binary.comp
        (unary_add.comp ((hmU.comp (fst _ _)).prod (snd _ _)))).of_enc_eq fun _ => rfl
    exact ((ComputableInPolyTime.cons (Circuit.encGate Unbounded.encOp)).comp
      ((hop.prod hargs).prod (const []))).of_enc_eq fun _ => rfl
  have hgates : ComputableInPolyTime (fun inst : HittingSetInstance =>
      hsCircuitGates inst.system.numElements (min inst.system.numElements inst.bound)
        inst.system.sets)
      encHittingSet (encList (Circuit.encGate Unbounded.encOp)) :=
    ((listAppend (Circuit.encGate Unbounded.encOp)).comp (hlayer1.prod hlayer2)).of_enc_eq
      fun _ => rfl
  have houts : ComputableInPolyTime (fun inst : HittingSetInstance =>
      [inst.system.numElements + min inst.system.numElements inst.bound + inst.system.sets.length])
      encHittingSet (encList encNat) := by
    have hval := unary_to_binary.comp
      (unary_add.comp (hmU.prod ((length (enc := encList encUnary)).comp hsets)))
    exact ((ComputableInPolyTime.cons encNat).comp (hval.prod (const []))).of_enc_eq fun _ => rfl
  have hcirc : ComputableInPolyTime (fun inst : HittingSetInstance =>
      (⟨hsToCircuit inst.system.numElements (min inst.system.numElements inst.bound)
          inst.system.sets,
        weft_hsToCircuit_le _ _ _, depth_hsToCircuit_le _ _ _⟩ : WeftCircuit 2 2))
      encHittingSet (encWeftCircuit 2 2) := by
    have hcode : ComputableInPolyTime (fun inst : HittingSetInstance =>
        (inst.system.numElements + min inst.system.numElements inst.bound,
          (hsCircuitGates inst.system.numElements (min inst.system.numElements inst.bound)
              inst.system.sets,
            [inst.system.numElements + min inst.system.numElements inst.bound +
              inst.system.sets.length])))
        encHittingSet
        (encPair encUnary (encPair (encList (Circuit.encGate Unbounded.encOp)) (encList encNat))) :=
      hmU.prod (hgates.prod houts)
    exact hcode.of_enc_eq fun inst => by
      change encPair encUnary
          (encPair (encList (Circuit.encGate Unbounded.encOp)) (encList encNat))
          ((hsToCircuit inst.system.numElements (min inst.system.numElements inst.bound)
              inst.system.sets).1,
            (hsToCircuit inst.system.numElements (min inst.system.numElements inst.bound)
              inst.system.sets).2.code) = _
      rw [code_hsToCircuit]
      rfl
  have hbranch2 : ComputableInPolyTime (fun inst : HittingSetInstance =>
      (⟨⟨hsToCircuit inst.system.numElements (min inst.system.numElements inst.bound)
          inst.system.sets,
        weft_hsToCircuit_le _ _ _, depth_hsToCircuit_le _ _ _⟩,
        inst.bound⟩ : WCSInstance 2 2)) encHittingSet (encWCS 2 2) :=
    (hcirc.prod hlam).of_enc_eq fun _ => rfl
  exact (hlt.ite' hbranch1 hbranch2).of_enc_eq fun inst => by
    dsimp only [Function.comp_apply, hsToWCS]
    by_cases h : inst.system.numElements < inst.bound
    · simp [h]
    · have hmin : min inst.system.numElements inst.bound = inst.bound :=
        Nat.min_eq_right (Nat.le_of_not_lt h)
      simp [h, hmin]

/-- **Theorem `the:hs_para` (membership half)**: Hitting Set parameterized by `λ` belongs to
`W[2]`. -/
theorem HittingSet_mem_W2 :
    HittingSet ∈ W 2 encHittingSet HittingSetInstance.bound := by
  refine ⟨2, FPTReducible.of_computableInPolyTime computableInPolyTime_hsToWCS (h := id)
    (fun inst => ?_) (fun inst => (hsToWCS_mem_iff inst).symm)⟩
  unfold hsToWCS
  by_cases h : inst.system.numElements < inst.bound
  · simp only [h, ↓reduceIte]
    cases inst.system.hittableBool <;> exact Nat.zero_le _
  · simp [h]

/-! ### Minimum Hitting Set (`MinOptProblem` & `NPOptimizationProblem`) and Inapproximability -/

/-- `MinOptProblem` view of **Minimum Hitting Set** (Section 7), dual to `minSetCover`. -/
@[expose] noncomputable def minHittingSet : MinOptProblem HittingSetSystem (List ℕ) where
  IsValid := HittingSetSystem.Hittable
  Feasible H Z := H.isHittingSetList Z = true
  cost _ Z := (Z.length : ℝ)
  opt H := (H.optHittingSetSize : ℝ)
  opt_le H Z _ hZ := by
    exact_mod_cast (HittingSetSystem.optHittingSetSize_le
      ((H.isHittingSetList_eq_true_iff Z).mp hZ)).trans (List.toFinset_card_le Z)
  exists_opt H hH := by
    obtain ⟨Z, hZ, hcard⟩ := HittingSetSystem.exists_isHittingSet_optHittingSetSize hH
    refine ⟨Z.toList, (H.isHittingSetList_eq_true_iff _).mpr ?_, ?_⟩
    · simpa [Finset.toList_toFinset] using hZ
    · simp [hcard]

theorem minHittingSet_cost_eq (H : HittingSetSystem) (Z : List ℕ) :
    minHittingSet.cost H Z = (Z.length : ℝ) :=
  rfl

theorem minHittingSet_opt_eq (H : HittingSetSystem) :
    minHittingSet.opt H = (H.optHittingSetSize : ℝ) :=
  rfl

/-- Incidence-matrix transpose mapping a `SetSystem` `(U, S)` to the dual `HittingSetSystem`
whose elements are the set indices `{0, ..., |S| - 1}` and whose target sets are
`{i | u ∈ S_i}` for each `u ∈ U`. -/
@[expose] def setSystemToHittingSet (S : SetSystem) : HittingSetSystem where
  numElements := S.sets.length
  sets := S.ground.map fun u =>
    (List.range S.sets.length).filter fun i => (S.sets.getD i []).contains u

private lemma computableInPolyTime_setSystemToHittingSet :
    ComputableInPolyTime setSystemToHittingSet encSetSystem encHittingSetSystem := by
  unfold setSystemToHittingSet
  have hn : ComputableInPolyTime (fun S : SetSystem => S.sets.length) encSetSystem encUnary :=
    (length (enc := encList encNat)).comp computableInPolyTime_setSystemSets
  have hsets : ComputableInPolyTime (fun S : SetSystem =>
      S.ground.map fun u =>
        (List.range S.sets.length).filter fun i => (S.sets.getD i []).contains u)
      encSetSystem (encList (encList encUnary)) := by
    refine mapWithInput computableInPolyTime_setSystemGround ?_
    set E1 := encPair encSetSystem encNat
    refine filterWithInput (range.comp (hn.comp (fst encSetSystem encNat))) ?_
    set E2 := encPair E1 encUnary
    have hSsets := computableInPolyTime_setSystemSets.comp
      ((fst encSetSystem encNat).comp (fst E1 encUnary))
    have hu := (snd encSetSystem encNat).comp (fst E1 encUnary)
    have hi := snd E1 encUnary
    exact ComputableInPolyTime.contains (listGetDWithInput hSsets hi []) hu
  exact computableInPolyTime_hsMk hn hsets

private lemma setSystemToHittingSet_isHittingSet_iff (S : SetSystem) (Z : Finset ℕ) :
    (setSystemToHittingSet S).IsHittingSet Z ↔
      (∀ i ∈ Z, i < S.sets.length) ∧
        S.IsCover (Finset.univ.filter fun i : Fin S.sets.length => (i : ℕ) ∈ Z) := by
  simp only [HittingSetSystem.IsHittingSet, setSystemToHittingSet, SetSystem.IsCover]
  refine and_congr_right fun hZlt => ?_
  constructor
  · intro hhit u hu
    obtain ⟨i, hiZ, hiM⟩ := hhit _ (List.mem_map.mpr ⟨u, hu, rfl⟩)
    simp only [List.mem_filter, List.mem_range, List.contains_iff_mem] at hiM
    rw [List.getD_eq_getElem _ _ hiM.1] at hiM
    exact ⟨⟨i, hiM.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiZ⟩, hiM.2⟩
  · intro hcov M hM
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hM
    obtain ⟨i, hiC, hui⟩ := hcov u hu
    have hiZ : (i : ℕ) ∈ Z := (Finset.mem_filter.mp hiC).2
    refine ⟨i.1, hiZ, ?_⟩
    simp only [List.mem_filter, List.mem_range, List.contains_iff_mem]
    exact ⟨i.2, by rwa [List.getD_eq_getElem _ _ i.2]⟩

private lemma setSystemToHittingSet_opt (S : SetSystem) (hS : S.Coverable) :
    (setSystemToHittingSet S).Hittable ∧
      (setSystemToHittingSet S).optHittingSetSize = S.optCoverSize := by
  have hH : (setSystemToHittingSet S).Hittable := by
    obtain ⟨C, hC⟩ := hS
    refine ⟨C.image Fin.val, (setSystemToHittingSet_isHittingSet_iff S _).mpr ⟨?_, ?_⟩⟩
    · intro x hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      exact i.2
    · intro u hu
      obtain ⟨i, hiC, hui⟩ := hC u hu
      exact ⟨i, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, Finset.mem_image_of_mem _ hiC⟩, hui⟩
  refine ⟨hH, le_antisymm ?_ ?_⟩
  · obtain ⟨C, hC, hcard⟩ := SetSystem.exists_isCover_optCoverSize hS
    have hhit : (setSystemToHittingSet S).IsHittingSet (C.image Fin.val) := by
      refine (setSystemToHittingSet_isHittingSet_iff S _).mpr ⟨?_, ?_⟩
      · intro x hx; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx; exact i.2
      · intro u hu
        obtain ⟨i, hiC, hui⟩ := hC u hu
        exact ⟨i, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, Finset.mem_image_of_mem _ hiC⟩, hui⟩
    calc (setSystemToHittingSet S).optHittingSetSize
        ≤ (C.image Fin.val).card := HittingSetSystem.optHittingSetSize_le hhit
      _ = C.card := Finset.card_image_of_injective _ Fin.val_injective
      _ = S.optCoverSize := hcard
  · obtain ⟨Z, hZ, hcard⟩ := HittingSetSystem.exists_isHittingSet_optHittingSetSize hH
    obtain ⟨hZlt, hcov⟩ := (setSystemToHittingSet_isHittingSet_iff S Z).mp hZ
    have hcard' :
        (Finset.univ.filter fun i : Fin S.sets.length => (i : ℕ) ∈ Z).card ≤ Z.card := by
      refine Finset.card_le_card_of_injOn Fin.val (fun i hi => (Finset.mem_filter.mp hi).2)
        (fun _ _ _ _ h => Fin.ext h)
    exact (SetSystem.optCoverSize_le hcov).trans (hcard'.trans hcard.le)

/-- Exact approximation-preserving reduction (factor `1`) from `minSetCover` to `minHittingSet`
via incidence-matrix transposition (Section 7). -/
theorem approxPreservingReducible_setCover_hittingSet :
    ApproxPreservingReducible minSetCover minHittingSet
      encSetSystem encHittingSetSystem (encList encNat) (encList encUnary) (fun _ ρ => ρ) := by
  have hlift : ComputableInPolyTime (fun p : SetSystem × List ℕ => p.2)
      (encPair encSetSystem (encList encUnary)) (encList encNat) := by
    have h1 : ComputableInPolyTime
        (fun p : (SetSystem × List ℕ) × ℕ => p.2)
        (encPair (encPair encSetSystem (encList encUnary)) encUnary) encNat :=
      (unary_to_binary.comp (snd (encPair encSetSystem (encList encUnary)) encUnary)).of_enc_eq
        fun _ => rfl
    exact (mapWithInput (f := fun _ n => n) (snd encSetSystem (encList encUnary)) h1).of_enc_eq
      fun p => by rw [List.map_id']
  refine ⟨setSystemToHittingSet, fun _ Z => Z, computableInPolyTime_setSystemToHittingSet, hlift,
    fun S hS => (setSystemToHittingSet_opt S hS).1, ?_, ?_⟩
  · intro S Z _ hZ
    dsimp only [minHittingSet, minSetCover] at hZ ⊢
    obtain ⟨hZlt, hcov⟩ :=
      (setSystemToHittingSet_isHittingSet_iff S Z.toFinset).mp
        ((HittingSetSystem.isHittingSetList_eq_true_iff _ _).mp hZ)
    rw [SetSystem.isCoverList_eq_true_iff]
    refine ⟨fun i hi => hZlt i (List.mem_toFinset.mpr hi), fun u hu => ?_⟩
    obtain ⟨i, hiC, hui⟩ := hcov u hu
    exact ⟨i.1, List.mem_toFinset.mp (Finset.mem_filter.mp hiC).2, i.2, hui⟩
  · intro S ρ₂ Z hS _ hcost
    simp only [minSetCover, minHittingSet] at hcost ⊢
    rwa [(setSystemToHittingSet_opt S hS).2] at hcost

/-- Constant-factor inapproximability of **Minimum Hitting Set** (Section 7): for every constant
`c ≥ 0`, a polynomial-time `c`-approximation algorithm for `minHittingSet` implies `P = NP`. -/
theorem P_eq_NP_of_hittingSet_approx_const {A : HittingSetSystem → List ℕ} {c : ℝ}
    (hc0 : 0 ≤ c) (hA : ComputableInPolyTime A encHittingSetSystem (encList encUnary))
    (happrox : minHittingSet.IsApprox (fun _ => c) A) {α : Type} (enc : α ↪ List Bool) :
    P enc = NP enc := by
  obtain ⟨A₁, hA₁, happrox₁⟩ :=
    approxPreservingReducible_setCover_hittingSet.comp_isApprox hA happrox
  exact P_eq_NP_of_setCover_approx_const hc0 hA₁ happrox₁ enc

/-! ### `NPOptimizationProblem` view of Minimum Hitting Set (Definition 16 / Lemma 15) -/

/-- Valid (hittable) hitting-set system instances for the typed `NPOptimizationProblem` view. -/
abbrev ValidHittingSetSystem : Type := {H : HittingSetSystem // H.Hittable}

/-- Encoding of `ValidHittingSetSystem` inherited from `encHittingSetSystem`. -/
def encValidHittingSetSystem : ValidHittingSetSystem ↪ List Bool :=
  (⟨Subtype.val, Subtype.val_injective⟩ : ValidHittingSetSystem ↪ HittingSetSystem).trans
    encHittingSetSystem

theorem encValidHittingSetSystem_apply (H : ValidHittingSetSystem) :
    encValidHittingSetSystem H = encHittingSetSystem H.1 := by
  rfl

/-- **Minimum Hitting Set** as a typed `Cslib.Complexity.NPOptimizationProblem` (Definition 16),
with feasible solutions restricted to duplicate-free lists of universe elements `Z` hitting every
target set, and measure `|Z|`. -/
@[expose] def minHittingSetNPO :
    NPOptimizationProblem encValidHittingSetSystem (encList encUnary) where
  Feasible H Z := Z.Nodup ∧ H.1.isHittingSetList Z = true
  exists_feasible H := by
    obtain ⟨Z, hZ⟩ := H.2
    refine ⟨Z.toList, Finset.nodup_toList Z,
      (H.1.isHittingSetList_eq_true_iff _).mpr (by simpa [Finset.toList_toFinset] using hZ)⟩
  feasible_mem_P := by
    have hval : ComputableInPolyTime
        (fun p : ValidHittingSetSystem × List ℕ => (p.1.1, p.2))
        (encPair encValidHittingSetSystem (encList encUnary))
        (encPair encHittingSetSystem (encList encUnary)) :=
      id'.of_enc_eq fun _ => rfl
    have hchk := HittingSetSystem.computableInPolyTime_isHittingSetList.comp hval
    have hnd : ComputableInPolyTime
        (fun p : ValidHittingSetSystem × List ℕ =>
          (List.range p.2.length).all fun i =>
            (List.range p.2.length).all fun j =>
              decide (i = j) || decide (p.2.getD i 0 ≠ p.2.getD j 0))
        (encPair encValidHittingSetSystem (encList encUnary)) encBool := by
      set E := encPair encValidHittingSetSystem (encList encUnary)
      have hl := snd encValidHittingSetSystem (encList encUnary)
      have hlen := (length (enc := encUnary)).comp hl
      refine allWithInput (range.comp hlen) ?_
      refine allWithInput (range.comp (hlen.comp (fst E encUnary))) ?_
      set E2 := encPair (encPair E encUnary) encUnary
      have hl2 := hl.comp ((fst E encUnary).comp (fst (encPair E encUnary) encUnary))
      have hi := (snd E encUnary).comp (fst (encPair E encUnary) encUnary)
      have hj := snd (encPair E encUnary) encUnary
      exact bool_or.comp ((unary_eq' hi hj).prod
        (bool_not.comp (unary_eq' (listGetDWithInput hl2 hi 0) (listGetDWithInput hl2 hj 0))))
    refine ⟨_, bool_and.comp (hnd.prod hchk), fun ⟨H, Z⟩ => ?_⟩
    simp only [Set.mem_ofPred_eq, Bool.and_eq_true, Function.comp_apply]
    refine and_congr_left fun _ => ?_
    simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq]
    rw [List.nodup_iff_injective_getElem]
    constructor
    · intro hinj i hi j hj
      by_cases hij : i = j
      · exact Or.inl hij
      · right
        rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj]
        intro heq
        exact hij (congrArg Fin.val (hinj (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) heq))
    · intro h i j hij
      by_contra hne
      have hne' : i.1 ≠ j.1 := fun heq => hne (Fin.ext heq)
      rcases h i.1 i.2 j.1 j.2 with heq | hne_val
      · exact hne' heq
      · rw [List.getD_eq_getElem _ _ i.2, List.getD_eq_getElem _ _ j.2] at hne_val
        exact hne_val hij
  solution_length_bound := by
    have hpoly : PolyBounded
        (fun H : ValidHittingSetSystem => (encValidHittingSetSystem H).length)
        (fun H => (encList encUnary (List.range H.1.numElements)).length) := by
      have h1 : ComputableInPolyTime
          (fun H : ValidHittingSetSystem => List.range H.1.numElements)
          encValidHittingSetSystem (encList encUnary) :=
        range.comp (computableInPolyTime_hsNumElements.comp (id'.of_enc_eq fun _ => rfl))
      exact h1.polyBounded_length
    obtain ⟨p, hp⟩ := hpoly.exists_polynomial
    refine ⟨p, fun H Z ⟨hnd, hhit⟩ => ?_⟩
    have hZlt : ∀ x ∈ Z, x < H.1.numElements := fun x hx =>
      ((H.1.isHittingSetList_eq_true_iff Z).mp hhit).1 x (List.mem_toFinset.mpr hx)
    have hsum_le : (encList encUnary Z).length ≤
        (encList encUnary (List.range H.1.numElements)).length := by
      have hlen_list : ∀ l : List ℕ, (encList encUnary l).length =
          (l.map fun x => (Turing.MultiTapeTM.frame (encUnary x)).length).sum := by
        intro l
        induction l with
        | nil => rfl
        | cons a t ih =>
          rw [encList_cons, List.length_append, List.map_cons, List.sum_cons, ih]
      rw [hlen_list Z, hlen_list (List.range H.1.numElements)]
      have hsub : Z.toFinset ⊆ Finset.range H.1.numElements := fun x hx =>
        Finset.mem_range.mpr (hZlt x (List.mem_toFinset.mp hx))
      have hsum1 : (Z.map fun x => (Turing.MultiTapeTM.frame (encUnary x)).length).sum =
          ∑ x ∈ Z.toFinset, (Turing.MultiTapeTM.frame (encUnary x)).length := by
        rw [List.sum_toFinset _ hnd]
      have hsum2 : ((List.range H.1.numElements).map fun x =>
            (Turing.MultiTapeTM.frame (encUnary x)).length).sum =
          ∑ x ∈ Finset.range H.1.numElements,
            (Turing.MultiTapeTM.frame (encUnary x)).length := by
        rw [← List.toFinset_range, List.sum_toFinset _ List.nodup_range]
      rw [hsum1, hsum2]
      exact Finset.sum_le_sum_of_subset hsub
    exact hsum_le.trans (hp H)
  value p := p.2.length
  computableInPolyTime_value :=
    unary_to_binary.comp ((length (enc := encUnary)).comp (snd encValidHittingSetSystem _))
  goal := .minimize

theorem minHittingSetNPO_optimum (H : ValidHittingSetSystem) :
    minHittingSetNPO.optimum H = H.1.optHittingSetSize := by
  apply le_antisymm
  · obtain ⟨Z, hZ, hcard⟩ := HittingSetSystem.exists_isHittingSet_optHittingSetSize H.2
    have hfeas : minHittingSetNPO.Feasible H Z.toList :=
      ⟨Finset.nodup_toList Z,
        (H.1.isHittingSetList_eq_true_iff _).mpr (by simpa [Finset.toList_toFinset] using hZ)⟩
    have hle := minHittingSetNPO.optimum_le_value rfl hfeas
    simpa [minHittingSetNPO, hcard] using hle
  · obtain ⟨Z, ⟨hnd, hhit⟩, hval⟩ := minHittingSetNPO.exists_optimum H
    have hZ := (H.1.isHittingSetList_eq_true_iff Z).mp hhit
    have hopt := HittingSetSystem.optHittingSetSize_le hZ
    rw [List.toFinset_card_of_nodup hnd] at hopt
    exact hopt.trans_eq hval

end Papers.arxiv_2112_03605
