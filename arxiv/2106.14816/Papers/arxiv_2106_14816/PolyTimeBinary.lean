module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hannaneh Akrami, Bhaskar Ray Chaudhury,
   Kurt Mehlhorn, Golnoosh Shahkarami, Quentin Vermande, "Nash Social Welfare for 2-value
   Instances", arXiv:2106.14816, https://arxiv.org/abs/2106.14816. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2106_14816.BinaryAlg
public import Papers.arxiv_2106_14816.PolyTimeEncodings
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith

/-!
# Polynomial-Time List Implementation of Phase 1 (Binary / Heavy-Only NSW)

Multi-tape Turing-machine polynomial-time (`Turing.MultiTapeTM.ComputableInPolyTime`)
implementation and correctness proof of Algorithm 1 (`BinaryMaxNSW`, Section 5.1 of
arXiv:2106.14816) on list-encoded 2-value instances.

## Main definitions

* `initMaxHeavyList`, `bfsInitList`, `bfsStepList`, `bfsRunList`, `augmentFromList`, `findAugPair`,
  `binaryStepList`, `binaryMaxNSWList`: list-level Algorithm 1 running `m * m` BFS-based heavy
  augmentation rounds.

## Main results

* `binaryMaxNSWList_polyTime`: `Turing.MultiTapeTM.ComputableInPolyTime` certificate for Phase 1.
* `binaryMaxNSWList_spec`: whenever `heavy` matches the heavy-edge predicate of
  `decodeIntegralValuation n m p heavy`, `decodeAlloc n m (binaryMaxNSWList n m heavy)` is
  heavy-only, allocates every heavy-eligible good, maximizes heavy-only NSW, and is leximax.
-/

public section

namespace Papers.arxiv_2106_14816

open Cslib.GameTheory.FairDivision.Indivisible
open Turing.MultiTapeTM

section Phase1List

/-! ### List-Level Algorithm 1 Definitions -/

/-- Initial maximum-cardinality heavy-only assignment list (line 2 of Algorithm 1). -/
def initMaxHeavyList (n m : ℕ) (heavy : List (List Bool)) : List (Option ℕ) :=
  (List.range m).map fun g => (List.range n).find? fun i => heavyEdge heavy i g

theorem initMaxHeavyList_valid (n m : ℕ) (heavy : List (List Bool)) :
    ValidAssign n m (initMaxHeavyList n m heavy) := by
  refine ⟨by simp [initMaxHeavyList], fun e he i hi => ?_⟩
  simp only [initMaxHeavyList, List.mem_map, List.mem_range] at he
  obtain ⟨g, _, hfind⟩ := he
  rw [hi] at hfind
  exact List.mem_range.1 (List.mem_of_find?_eq_some hfind)

theorem initMaxHeavyList_heavy (n m : ℕ) (heavy : List (List Bool)) {g i : ℕ}
    (hg : (initMaxHeavyList n m heavy).getD g none = some i) :
    g < m ∧ i < n ∧ heavyEdge heavy i g = true := by
  have hv := initMaxHeavyList_valid n m heavy
  obtain ⟨hgm, hin⟩ := validAssign_getD_lt hv hg
  rw [List.getD_eq_getElem _ _ (by simp [initMaxHeavyList, hgm])] at hg
  simp only [initMaxHeavyList, List.getElem_map, List.getElem_range] at hg
  have h1 := List.find?_some hg
  exact ⟨hgm, hin, h1⟩

theorem initMaxHeavyList_allocates_heavy (n m : ℕ) (heavy : List (List Bool)) {g i : ℕ}
    (hgm : g < m) (hin : i < n) (he : heavyEdge heavy i g = true) :
    ((initMaxHeavyList n m heavy).getD g none).isSome = true := by
  rw [List.getD_eq_getElem _ _ (by simp [initMaxHeavyList, hgm])]
  simp only [initMaxHeavyList, List.getElem_map, List.getElem_range]
  cases hf : (List.range n).find? (fun j => heavyEdge heavy j g) with
  | none =>
    exact absurd he (by simpa using List.find?_eq_none.1 hf i (List.mem_range.2 hin))
  | some _ => rfl

/-- Initial BFS parent/distance table starting at source `s`. -/
def bfsInitList (n s : ℕ) : List (Option (ℕ × ℕ × ℕ)) :=
  (List.range n).map fun v => if v == s then some (0, s, 0) else none

/-- Find a good `g < m` owned by `v` that is heavy for `u`. -/
def findHeavyTransferGood (m : ℕ) (heavy : List (List Bool)) (assign : List (Option ℕ))
    (u v : ℕ) : Option ℕ :=
  (List.range m).find? fun g => heavyEdge heavy u g && (assign.getD g none == some v)

/-- One synchronous BFS expansion round updating all newly reachable vertices. -/
def bfsStepList (n m : ℕ) (heavy : List (List Bool)) (assign : List (Option ℕ))
    (tbl : List (Option (ℕ × ℕ × ℕ))) : List (Option (ℕ × ℕ × ℕ)) :=
  (List.range n).map fun v =>
    (tbl.getD v none).elim
      (((List.range n).find? fun u =>
          (tbl.getD u none).isSome &&
            (findHeavyTransferGood m heavy assign u v).isSome).elim none fun u =>
        let d := ((tbl.getD u none).map Prod.fst).getD 0
        let g := (findHeavyTransferGood m heavy assign u v).getD 0
        some (d + 1, u, g))
      some

/-- Full `n`-round BFS from source `s`. -/
def bfsRunList (n m : ℕ) (heavy : List (List Bool)) (assign : List (Option ℕ)) (s : ℕ) :
    List (Option (ℕ × ℕ × ℕ)) :=
  (bfsStepList n m heavy assign)^[n] (bfsInitList n s)

/-- Single backward augmentation step along a BFS parent table. -/
def augmentWalkStep (tbl : List (Option (ℕ × ℕ × ℕ)))
    (st : ℕ × List (Option ℕ)) : ℕ × List (Option ℕ) :=
  (tbl.getD st.1 none).elim st fun e =>
    if 0 < e.1 then (e.2.1, listSet st.2 e.2.2 (some e.2.1)) else st

/-- Walk backwards for `n` steps from target `t` along `tbl`, shifting one good per edge. -/
def augmentFromList (n : ℕ) (tbl : List (Option (ℕ × ℕ × ℕ)))
    (assign : List (Option ℕ)) (t : ℕ) : List (Option ℕ) :=
  ((augmentWalkStep tbl)^[n] (t, assign)).2

/-- Find a target agent `t < n` reachable from `s` in `bfsRunList` with `deg(s) + 2 ≤ deg(t)`. -/
def findAugTarget (n m : ℕ) (heavy : List (List Bool)) (assign : List (Option ℕ)) (s : ℕ) :
    Option ℕ :=
  let tbl := bfsRunList n m heavy assign s
  (List.range n).find? fun t =>
    (tbl.getD t none).isSome &&
      decide (assignDegList assign s + 2 ≤ assignDegList assign t)

/-- Search for a pair `(s, t)` where `t` is heavy-reachable from `s` and `deg(t) ≥ deg(s) + 2`. -/
def findAugPair (n m : ℕ) (heavy : List (List Bool)) (assign : List (Option ℕ)) :
    Option (ℕ × ℕ) :=
  ((List.range n).find? fun s => (findAugTarget n m heavy assign s).isSome).elim none fun s =>
    (findAugTarget n m heavy assign s).elim none fun t => some (s, t)

/-- One augmentation step of list-level Algorithm 1. -/
def binaryStepList (n m : ℕ) (heavy : List (List Bool)) (assign : List (Option ℕ)) :
    List (Option ℕ) :=
  (findAugPair n m heavy assign).elim assign fun st =>
    augmentFromList n (bfsRunList n m heavy assign st.1) assign st.2

/-- List-level Algorithm 1 (`BinaryMaxNSW`, `main.tex:594-605`): runs `m * m` augmentation rounds.
-/
def binaryMaxNSWList (n m : ℕ) (heavy : List (List Bool)) : List (Option ℕ) :=
  (binaryStepList n m heavy)^[m * m] (initMaxHeavyList n m heavy)

/-! ### Polynomial-Time Certificates for Phase 1 -/

private theorem bin_n_pt :
    ComputableInPolyTime (fun x : BinaryInstance => x.1) encBinaryInstance encUnary :=
  ComputableInPolyTime.fst _ _

private theorem bin_m_pt :
    ComputableInPolyTime (fun x : BinaryInstance => x.2.1) encBinaryInstance encUnary :=
  (ComputableInPolyTime.snd _ _).fst'

private theorem bin_h_pt :
    ComputableInPolyTime (fun x : BinaryInstance => x.2.2) encBinaryInstance encHeavyMatrix :=
  (ComputableInPolyTime.snd _ _).snd'

theorem initMaxHeavyList_polyTime :
    ComputableInPolyTime (fun x : BinaryInstance => initMaxHeavyList x.1 x.2.1 x.2.2)
      encBinaryInstance encAlloc := by
  unfold initMaxHeavyList
  refine ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp bin_m_pt) ?_
  have p1 : ComputableInPolyTime (fun p : BinaryInstance × ℕ => p.1)
      (encPair encBinaryInstance encUnary) encBinaryInstance := ComputableInPolyTime.fst _ _
  have p2 : ComputableInPolyTime (fun p : BinaryInstance × ℕ => p.2)
      (encPair encBinaryInstance encUnary) encUnary := ComputableInPolyTime.snd _ _
  refine ComputableInPolyTime.findWithInput
    (ComputableInPolyTime.range.comp (bin_n_pt.comp p1)) ?_
  have q1 : ComputableInPolyTime (fun q : (BinaryInstance × ℕ) × ℕ => q.1)
      (encPair (encPair encBinaryInstance encUnary) encUnary)
      (encPair encBinaryInstance encUnary) := ComputableInPolyTime.fst _ _
  have q2 : ComputableInPolyTime (fun q : (BinaryInstance × ℕ) × ℕ => q.2)
      (encPair (encPair encBinaryInstance encUnary) encUnary) encUnary :=
    ComputableInPolyTime.snd _ _
  exact heavyEdge_polyTime (bin_h_pt.comp (p1.comp q1)) q2 (p2.comp q1)

private theorem findHeavyTransferGood_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {m : γ → ℕ} {heavy : γ → List (List Bool)} {assign : γ → List (Option ℕ)} {u v : γ → ℕ}
    (hm : ComputableInPolyTime m encIn encUnary)
    (hH : ComputableInPolyTime heavy encIn encHeavyMatrix)
    (ha : ComputableInPolyTime assign encIn encAlloc)
    (hu : ComputableInPolyTime u encIn encUnary)
    (hv : ComputableInPolyTime v encIn encUnary) :
    ComputableInPolyTime (fun x => findHeavyTransferGood (m x) (heavy x) (assign x) (u x) (v x))
      encIn (encOption encUnary) := by
  unfold findHeavyTransferGood
  refine ComputableInPolyTime.findWithInput (ComputableInPolyTime.range.comp hm) ?_
  have f1 : ComputableInPolyTime (fun p : γ × ℕ => p.1) (encPair encIn encUnary) encIn :=
    ComputableInPolyTime.fst _ _
  have f2 : ComputableInPolyTime (fun p : γ × ℕ => p.2) (encPair encIn encUnary) encUnary :=
    ComputableInPolyTime.snd _ _
  refine ComputableInPolyTime.bool_and' (heavyEdge_polyTime (hH.comp f1) (hu.comp f1) f2) ?_
  exact ComputableInPolyTime.beq
    (ComputableInPolyTime.listGetDWithInput (ha.comp f1) f2 none)
    ((ComputableInPolyTime.optionSome encUnary).comp (hv.comp f1))

private abbrev BFSPar := BinaryInstance × List (Option ℕ)
private abbrev encBFSPar : BFSPar ↪ List Bool := encPair encBinaryInstance encAlloc

private theorem bfsStepList_polyTime :
    ComputableInPolyTime
      (fun p : BFSPar × List (Option (ℕ × ℕ × ℕ)) =>
        bfsStepList p.1.1.1 p.1.1.2.1 p.1.1.2.2 p.1.2 p.2)
      (encPair encBFSPar encBFSTable) encBFSTable := by
  unfold bfsStepList
  let E0 := encPair encBFSPar encBFSTable
  have e0_par : ComputableInPolyTime (fun p : BFSPar × List (Option (ℕ × ℕ × ℕ)) => p.1)
      E0 encBFSPar := ComputableInPolyTime.fst _ _
  have e0_tbl : ComputableInPolyTime (fun p : BFSPar × List (Option (ℕ × ℕ × ℕ)) => p.2)
      E0 encBFSTable := ComputableInPolyTime.snd _ _
  have e0_bin : ComputableInPolyTime (fun p : BFSPar × List (Option (ℕ × ℕ × ℕ)) => p.1.1)
      E0 encBinaryInstance := e0_par.fst'
  have e0_ass : ComputableInPolyTime (fun p : BFSPar × List (Option (ℕ × ℕ × ℕ)) => p.1.2)
      E0 encAlloc := e0_par.snd'
  refine ComputableInPolyTime.mapWithInput
    (ComputableInPolyTime.range.comp (bin_n_pt.comp e0_bin)) ?_
  let E1 := encPair E0 encUnary
  have e1_0 : ComputableInPolyTime (fun q : (BFSPar × List (Option (ℕ × ℕ × ℕ))) × ℕ => q.1)
      E1 E0 := ComputableInPolyTime.fst _ _
  have e1_v : ComputableInPolyTime (fun q : (BFSPar × List (Option (ℕ × ℕ × ℕ))) × ℕ => q.2)
      E1 encUnary := ComputableInPolyTime.snd _ _
  refine ComputableInPolyTime.optionElimWithInput
    (ComputableInPolyTime.listGetDWithInput (e0_tbl.comp e1_0) e1_v none) ?_
    ((ComputableInPolyTime.optionSome _).comp (ComputableInPolyTime.snd _ _))
  have hfind : ComputableInPolyTime
      (fun q : (BFSPar × List (Option (ℕ × ℕ × ℕ))) × ℕ =>
        (List.range q.1.1.1.1).find? fun u =>
          (q.1.2.getD u none).isSome &&
            (findHeavyTransferGood q.1.1.1.2.1 q.1.1.1.2.2 q.1.1.2 u q.2).isSome)
      E1 (encOption encUnary) := by
    refine ComputableInPolyTime.findWithInput
      (ComputableInPolyTime.range.comp (bin_n_pt.comp (e0_bin.comp e1_0))) ?_
    let E2 := encPair E1 encUnary
    have e2_1 : ComputableInPolyTime (fun r : ((BFSPar × List (Option (ℕ × ℕ × ℕ))) × ℕ) × ℕ => r.1)
        E2 E1 := ComputableInPolyTime.fst _ _
    have e2_u : ComputableInPolyTime (fun r : ((BFSPar × List (Option (ℕ × ℕ × ℕ))) × ℕ) × ℕ => r.2)
        E2 encUnary := ComputableInPolyTime.snd _ _
    refine ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.optionIsSome
        (ComputableInPolyTime.listGetDWithInput (e0_tbl.comp (e1_0.comp e2_1)) e2_u none))
      (ComputableInPolyTime.optionIsSome
        (findHeavyTransferGood_polyTime
          (bin_m_pt.comp (e0_bin.comp (e1_0.comp e2_1)))
          (bin_h_pt.comp (e0_bin.comp (e1_0.comp e2_1)))
          (e0_ass.comp (e1_0.comp e2_1)) e2_u (e1_v.comp e2_1)))
  refine ComputableInPolyTime.optionElimWithInput hfind (ComputableInPolyTime.const none) ?_
  let E2 := encPair E1 encUnary
  have e2_1 : ComputableInPolyTime (fun r : ((BFSPar × List (Option (ℕ × ℕ × ℕ))) × ℕ) × ℕ => r.1)
      E2 E1 := ComputableInPolyTime.fst _ _
  have e2_u : ComputableInPolyTime (fun r : ((BFSPar × List (Option (ℕ × ℕ × ℕ))) × ℕ) × ℕ => r.2)
      E2 encUnary := ComputableInPolyTime.snd _ _
  have hd : ComputableInPolyTime
      (fun r : ((BFSPar × List (Option (ℕ × ℕ × ℕ))) × ℕ) × ℕ =>
        ((r.1.1.2.getD r.2 none).map Prod.fst).getD 0) E2 encUnary :=
    ComputableInPolyTime.optionGetDWithInput
      (ComputableInPolyTime.optionMapWithInput
        (ComputableInPolyTime.listGetDWithInput (e0_tbl.comp (e1_0.comp e2_1)) e2_u none)
        (ComputableInPolyTime.fst' (ComputableInPolyTime.snd _ _)))
      (ComputableInPolyTime.const 0)
  have hg : ComputableInPolyTime
      (fun r : ((BFSPar × List (Option (ℕ × ℕ × ℕ))) × ℕ) × ℕ =>
        (findHeavyTransferGood r.1.1.1.1.2.1 r.1.1.1.1.2.2 r.1.1.1.2 r.2 r.1.2).getD 0)
      E2 encUnary :=
    ComputableInPolyTime.optionGetDWithInput
      (findHeavyTransferGood_polyTime
        (bin_m_pt.comp (e0_bin.comp (e1_0.comp e2_1)))
        (bin_h_pt.comp (e0_bin.comp (e1_0.comp e2_1)))
        (e0_ass.comp (e1_0.comp e2_1)) e2_u (e1_v.comp e2_1))
      (ComputableInPolyTime.const 0)
  exact (ComputableInPolyTime.optionSome _).comp
    ((ComputableInPolyTime.unary_add' hd (ComputableInPolyTime.const 1)).prod (e2_u.prod hg))

private theorem bfsRunList_polyTime :
    ComputableInPolyTime
      (fun p : BFSPar × ℕ => bfsRunList p.1.1.1 p.1.1.2.1 p.1.1.2.2 p.1.2 p.2)
      (encPair encBFSPar encUnary) encBFSTable := by
  unfold bfsRunList
  let E0 := encPair encBFSPar encUnary
  have e0_par : ComputableInPolyTime (fun p : BFSPar × ℕ => p.1) E0 encBFSPar :=
    ComputableInPolyTime.fst _ _
  have e0_s : ComputableInPolyTime (fun p : BFSPar × ℕ => p.2) E0 encUnary :=
    ComputableInPolyTime.snd _ _
  have e0_n : ComputableInPolyTime (fun p : BFSPar × ℕ => p.1.1.1) E0 encUnary :=
    bin_n_pt.comp e0_par.fst'
  have hinit : ComputableInPolyTime (fun p : BFSPar × ℕ => bfsInitList p.1.1.1 p.2)
      E0 encBFSTable := by
    unfold bfsInitList
    refine ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp e0_n) ?_
    have f1 : ComputableInPolyTime (fun q : (BFSPar × ℕ) × ℕ => q.1) (encPair E0 encUnary) E0 :=
      ComputableInPolyTime.fst _ _
    have f2 : ComputableInPolyTime (fun q : (BFSPar × ℕ) × ℕ => q.2)
        (encPair E0 encUnary) encUnary := ComputableInPolyTime.snd _ _
    refine ComputableInPolyTime.ite' (ComputableInPolyTime.unary_beq f2 (e0_s.comp f1))
      ((ComputableInPolyTime.optionSome _).comp
        ((ComputableInPolyTime.const 0).prod ((e0_s.comp f1).prod (ComputableInPolyTime.const 0))))
      (ComputableInPolyTime.const none)
  let inv : (BFSPar × ℕ) → ℕ → List (Option (ℕ × ℕ × ℕ)) → Prop :=
    fun p k tbl =>
      tbl.length = p.1.1.1 ∧
        ∀ e ∈ tbl, ∀ d u g : ℕ, e = some (d, u, g) →
          d ≤ k ∧ u ≤ p.1.1.1 + p.2 ∧ g ≤ p.1.1.2.1
  have hsize : PolyBounded (fun p : BFSPar × ℕ => (E0 p).length)
      (fun p => p.1.1.1 * (2 * (5 * (p.1.1.1 + p.1.1.2.1 + p.2) + 3) + 1)) := by
    have hn : PolyBounded (fun p : BFSPar × ℕ => (E0 p).length) (fun p => p.1.1.1) :=
      PolyBounded.self.mono fun p => by
        have h1 := length_le_encPair_left encBFSPar encUnary p
        have h2 := length_le_encPair_left encBinaryInstance encAlloc p.1
        have h3 := length_le_encPair_left encUnary (encPair encUnary encHeavyMatrix) p.1.1
        simp only [encUnary_apply, List.length_replicate] at h3
        exact (h3.trans h2).trans h1
    have hm : PolyBounded (fun p : BFSPar × ℕ => (E0 p).length) (fun p => p.1.1.2.1) :=
      PolyBounded.self.mono fun p => by
        have h1 := length_le_encPair_left encBFSPar encUnary p
        have h2 := length_le_encPair_left encBinaryInstance encAlloc p.1
        have h3 := length_le_encPair_right encUnary (encPair encUnary encHeavyMatrix) p.1.1
        have h4 := length_le_encPair_left encUnary encHeavyMatrix p.1.1.2
        simp only [encUnary_apply, List.length_replicate] at h4
        exact ((h4.trans h3).trans h2).trans h1
    have hs : PolyBounded (fun p : BFSPar × ℕ => (E0 p).length) (fun p => p.2) :=
      PolyBounded.self.mono fun p => by
        have h1 := length_le_encPair_right encBFSPar encUnary p
        simpa only [encUnary_apply, List.length_replicate] using h1
    exact hn.mul ((((PolyBounded.const 2).mul
      (((PolyBounded.const 5).mul ((hn.add hm).add hs)).add (PolyBounded.const 3))).add
      (PolyBounded.const 1)))
  refine (ComputableInPolyTime.iterateWith_spec
    (par := fun p : BFSPar × ℕ => p.1) (count := fun p => p.1.1.1)
    (init := fun p => bfsInitList p.1.1.1 p.2)
    (step := fun q tbl => bfsStepList q.1.1 q.1.2.1 q.1.2.2 q.2 tbl)
    e0_par e0_n hinit bfsStepList_polyTime inv ?_ ?_ hsize ?_).1
  · intro p
    refine ⟨by simp [bfsInitList], fun e he d u g hEq => ?_⟩
    simp only [bfsInitList, List.mem_map, List.mem_range] at he
    obtain ⟨v, _, hv⟩ := he
    split_ifs at hv with hvs
    · have h1 := Option.some.inj (hv.trans hEq)
      rcases Prod.mk.inj h1 with ⟨rfl, h2⟩
      rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
      omega
    · exact absurd (hv.trans hEq) (by simp)
  · intro p k tbl hk hinv
    refine ⟨by simp [bfsStepList], fun e he d u g hEq => ?_⟩
    simp only [bfsStepList, List.mem_map, List.mem_range] at he
    obtain ⟨v, hv, hbody⟩ := he
    cases hget : tbl.getD v none with
    | some e0 =>
      rw [hget] at hbody; simp only [Option.elim_some] at hbody
      have hmem : some e0 ∈ tbl := by
        rw [List.getD_eq_getElem _ _ (by omega)] at hget
        exact hget ▸ List.getElem_mem (by omega)
      have := hinv.2 (some e0) hmem d u g (hbody.trans hEq)
      omega
    | none =>
      rw [hget] at hbody; simp only [Option.elim_none] at hbody
      cases hf : (List.range p.1.1.1).find? (fun u' =>
          (tbl.getD u' none).isSome &&
            (findHeavyTransferGood p.1.1.2.1 p.1.1.2.2 p.1.2 u' v).isSome) with
      | none =>
        rw [hf] at hbody; simp only [Option.elim_none] at hbody
        exact absurd (hbody.trans hEq) (by simp)
      | some u0 =>
        rw [hf] at hbody; simp only [Option.elim_some] at hbody
        have h1 := Option.some.inj (hbody.trans hEq)
        rcases Prod.mk.inj h1 with ⟨hd, h2⟩
        rcases Prod.mk.inj h2 with ⟨hu, hg⟩
        have hu_lt : u0 < p.1.1.1 := List.mem_range.1 (List.mem_of_find?_eq_some hf)
        have hpred := List.find?_some hf
        simp only [Bool.and_eq_true] at hpred
        have hd_le : ((tbl.getD u0 none).map Prod.fst).getD 0 ≤ k := by
          cases hgu : tbl.getD u0 none with
          | none => rw [hgu] at hpred; simp at hpred
          | some x =>
            rcases x with ⟨dx, ux, gx⟩
            have hmem : some (dx, ux, gx) ∈ tbl := by
              rw [List.getD_eq_getElem _ _ (by omega)] at hgu
              exact hgu ▸ List.getElem_mem (by omega)
            have := (hinv.2 _ hmem dx ux gx rfl).1
            simpa using this
        have hg_le : (findHeavyTransferGood p.1.1.2.1 p.1.1.2.2 p.1.2 u0 v).getD 0 ≤ p.1.1.2.1 := by
          cases hfg : findHeavyTransferGood p.1.1.2.1 p.1.1.2.2 p.1.2 u0 v with
          | none => simp
          | some g0 =>
            have hg_lt := List.mem_range.1 (List.mem_of_find?_eq_some hfg)
            simp; omega
        omega
  · intro p k tbl hk hinv
    refine length_encBFSTable_le (le_of_eq hinv.1) fun e he d u g hEq => ?_
    obtain ⟨hd, hu, hg⟩ := hinv.2 e he d u g hEq
    omega

private abbrev AugIn := ((ℕ × List (Option (ℕ × ℕ × ℕ))) × List (Option ℕ)) × ℕ
private abbrev encAugIn : AugIn ↪ List Bool :=
  encPair (encPair (encPair encUnary encBFSTable) encAlloc) encUnary

private theorem augmentFromList_polyTime :
    ComputableInPolyTime (fun p : AugIn => augmentFromList p.1.1.1 p.1.1.2 p.1.2 p.2)
      encAugIn encAlloc := by
  unfold augmentFromList
  have hstep : ComputableInPolyTime
      (fun q : List (Option (ℕ × ℕ × ℕ)) × (ℕ × List (Option ℕ)) =>
        augmentWalkStep q.1 q.2)
      (encPair encBFSTable (encPair encUnary encAlloc)) (encPair encUnary encAlloc) := by
    unfold augmentWalkStep
    let ES := encPair encBFSTable (encPair encUnary encAlloc)
    have s_tbl : ComputableInPolyTime
        (fun q : List (Option (ℕ × ℕ × ℕ)) × (ℕ × List (Option ℕ)) => q.1) ES encBFSTable :=
      ComputableInPolyTime.fst _ _
    have s_st : ComputableInPolyTime
        (fun q : List (Option (ℕ × ℕ × ℕ)) × (ℕ × List (Option ℕ)) => q.2)
        ES (encPair encUnary encAlloc) := ComputableInPolyTime.snd _ _
    refine ComputableInPolyTime.optionElimWithInput
      (ComputableInPolyTime.listGetDWithInput s_tbl s_st.fst' none) s_st ?_
    let EB := encPair ES (encPair encUnary (encPair encUnary encUnary))
    have b_q : ComputableInPolyTime
        (fun r : (List (Option (ℕ × ℕ × ℕ)) × (ℕ × List (Option ℕ))) × (ℕ × ℕ × ℕ) => r.1)
        EB ES := ComputableInPolyTime.fst _ _
    have b_e : ComputableInPolyTime
        (fun r : (List (Option (ℕ × ℕ × ℕ)) × (ℕ × List (Option ℕ))) × (ℕ × ℕ × ℕ) => r.2)
        EB (encPair encUnary (encPair encUnary encUnary)) := ComputableInPolyTime.snd _ _
    refine ComputableInPolyTime.ite_decide
      (ComputableInPolyTime.unary_lt' (ComputableInPolyTime.const 0) b_e.fst') ?_
      (s_st.comp b_q)
    exact b_e.snd'.fst'.prod
      (listSet_polyTime (s_st.snd'.comp b_q) b_e.snd'.snd'
        ((ComputableInPolyTime.optionSome encUnary).comp b_e.snd'.fst'))
  let inv : AugIn → ℕ → (ℕ × List (Option ℕ)) → Prop :=
    fun p _ st =>
      st.1 ≤ p.2 + (encBFSTable p.1.1.2).length ∧
      st.2.length = p.1.2.length ∧
      ∀ e ∈ st.2, ∀ i : ℕ, e = some i →
        i ≤ (encAlloc p.1.2).length + (encBFSTable p.1.1.2).length
  have hmem_tbl_u : ∀ (tbl : List (Option (ℕ × ℕ × ℕ))) (d u g : ℕ),
      some (d, u, g) ∈ tbl → u ≤ (encBFSTable tbl).length :=
    fun _ _ _ _ hmem => length_le_encBFSTable_of_mem hmem
  have hmem_alloc : ∀ (assign : List (Option ℕ)) (i : ℕ),
      some i ∈ assign → i ≤ (encAlloc assign).length := by
    intro assign i hmem
    have h1 := SizedListEncoding.length_elem_le (encA := encOption encUnary) (encL := encAlloc)
      assign _ hmem
    simp only [encOption_some, List.length_cons, encUnary_apply, List.length_replicate] at h1
    omega
  have hsize : PolyBounded (fun p : AugIn => (encAugIn p).length)
      (fun p =>
        2 * (p.2 + (encBFSTable p.1.1.2).length) + 1 +
          p.1.2.length *
            (2 * ((encAlloc p.1.2).length + (encBFSTable p.1.1.2).length + 1) + 1)) := by
    have ht : PolyBounded (fun p : AugIn => (encAugIn p).length) (fun p => p.2) :=
      PolyBounded.self.mono fun p => by
        have h := length_le_encPair_right (encPair (encPair encUnary encBFSTable) encAlloc)
          encUnary p
        simpa only [encUnary_apply, List.length_replicate] using h
    have htbl : PolyBounded (fun p : AugIn => (encAugIn p).length)
        (fun p => (encBFSTable p.1.1.2).length) :=
      PolyBounded.self.mono fun p => by
        have h1 := length_le_encPair_left (encPair (encPair encUnary encBFSTable) encAlloc)
          encUnary p
        have h2 := length_le_encPair_left (encPair encUnary encBFSTable) encAlloc p.1
        have h3 := length_le_encPair_right encUnary encBFSTable p.1.1
        exact (h3.trans h2).trans h1
    have ha : PolyBounded (fun p : AugIn => (encAugIn p).length)
        (fun p => (encAlloc p.1.2).length) :=
      PolyBounded.self.mono fun p => by
        have h1 := length_le_encPair_left (encPair (encPair encUnary encBFSTable) encAlloc)
          encUnary p
        have h2 := length_le_encPair_right (encPair encUnary encBFSTable) encAlloc p.1
        exact h2.trans h1
    have halen : PolyBounded (fun p : AugIn => (encAugIn p).length) (fun p => p.1.2.length) :=
      ha.mono fun p => SizedListEncoding.length_le (encA := encOption encUnary) (encL := encAlloc)
        p.1.2
    exact (((PolyBounded.const 2).mul (ht.add htbl)).add (PolyBounded.const 1)).add
      (halen.mul (((PolyBounded.const 2).mul ((ha.add htbl).add (PolyBounded.const 1))).add
        (PolyBounded.const 1)))
  have a_1 : ComputableInPolyTime (fun p : AugIn => p.1) encAugIn
      (encPair (encPair encUnary encBFSTable) encAlloc) := ComputableInPolyTime.fst _ _
  have a_t : ComputableInPolyTime (fun p : AugIn => p.2) encAugIn encUnary :=
    ComputableInPolyTime.snd _ _
  have hit := (ComputableInPolyTime.iterateWith_spec
    (par := fun p : AugIn => p.1.1.2)
    (count := fun p => p.1.1.1)
    (init := fun p => (p.2, p.1.2))
    (step := augmentWalkStep)
    a_1.fst'.snd' a_1.fst'.fst' (a_t.prod a_1.snd') hstep inv ?_ ?_ hsize ?_).1
  · exact hit.snd'
  · intro p
    exact ⟨by omega, rfl, fun e he i hEq => by subst e; have := hmem_alloc p.1.2 i he; omega⟩
  · intro p k st _ hinv
    unfold augmentWalkStep
    cases hget : p.1.1.2.getD st.1 none with
    | none => exact hinv
    | some e =>
      rcases e with ⟨d, u, g⟩
      have hmem : some (d, u, g) ∈ p.1.1.2 := by
        by_cases hlt : st.1 < p.1.1.2.length
        · rw [List.getD_eq_getElem _ _ hlt] at hget
          exact hget ▸ List.getElem_mem hlt
        · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hlt)] at hget
          exact absurd hget (by simp)
      have hu := hmem_tbl_u p.1.1.2 d u g hmem
      simp only [Option.elim_some]
      split_ifs with hd
      · refine ⟨by omega, by rw [listSet_length, hinv.2.1], fun e' he' i hEq => ?_⟩
        rcases mem_listSet he' with rfl | h0
        · have : u = i := Option.some.inj hEq
          omega
        · exact hinv.2.2 e' h0 i hEq
      · exact hinv
  · intro p k st _ hinv
    rw [length_encPair]
    simp only [encUnary_apply, List.length_replicate]
    have h2 := length_encAlloc_le (le_of_eq hinv.2.1) hinv.2.2
    omega

private theorem findAugTarget_polyTime :
    ComputableInPolyTime
      (fun q : BFSPar × ℕ => findAugTarget q.1.1.1 q.1.1.2.1 q.1.1.2.2 q.1.2 q.2)
      (encPair encBFSPar encUnary) (encOption encUnary) := by
  unfold findAugTarget
  let EQ := encPair encBFSPar encUnary
  have q_par : ComputableInPolyTime (fun q : BFSPar × ℕ => q.1) EQ encBFSPar :=
    ComputableInPolyTime.fst _ _
  have q_s : ComputableInPolyTime (fun q : BFSPar × ℕ => q.2) EQ encUnary :=
    ComputableInPolyTime.snd _ _
  have p_bin : ComputableInPolyTime (fun p : BFSPar => p.1) encBFSPar encBinaryInstance :=
    ComputableInPolyTime.fst _ _
  have p_ass : ComputableInPolyTime (fun p : BFSPar => p.2) encBFSPar encAlloc :=
    ComputableInPolyTime.snd _ _
  refine ComputableInPolyTime.findWithInput
    (ComputableInPolyTime.range.comp (bin_n_pt.comp (p_bin.comp q_par))) ?_
  let ER := encPair EQ encUnary
  have r_q : ComputableInPolyTime (fun r : (BFSPar × ℕ) × ℕ => r.1) ER EQ :=
    ComputableInPolyTime.fst _ _
  have r_t : ComputableInPolyTime (fun r : (BFSPar × ℕ) × ℕ => r.2) ER encUnary :=
    ComputableInPolyTime.snd _ _
  have r_ass : ComputableInPolyTime (fun r : (BFSPar × ℕ) × ℕ => r.1.1.2) ER encAlloc :=
    p_ass.comp (q_par.comp r_q)
  refine ComputableInPolyTime.bool_and'
    (ComputableInPolyTime.optionIsSome
      (ComputableInPolyTime.listGetDWithInput (bfsRunList_polyTime.comp r_q) r_t none))
    (ComputableInPolyTime.unary_le'
      (ComputableInPolyTime.unary_add'
        (assignDegList_polyTime r_ass (q_s.comp r_q)) (ComputableInPolyTime.const 2))
      (assignDegList_polyTime r_ass r_t))

private theorem findAugPair_polyTime :
    ComputableInPolyTime (fun p : BFSPar => findAugPair p.1.1 p.1.2.1 p.1.2.2 p.2)
      encBFSPar (encOption (encPair encUnary encUnary)) := by
  unfold findAugPair
  have p_bin : ComputableInPolyTime (fun p : BFSPar => p.1) encBFSPar encBinaryInstance :=
    ComputableInPolyTime.fst _ _
  refine ComputableInPolyTime.optionElimWithInput
    (ComputableInPolyTime.findWithInput
      (ComputableInPolyTime.range.comp (bin_n_pt.comp p_bin))
      (ComputableInPolyTime.optionIsSome findAugTarget_polyTime))
    (ComputableInPolyTime.const none) ?_
  refine ComputableInPolyTime.optionElimWithInput findAugTarget_polyTime
    (ComputableInPolyTime.const none) ?_
  have k1 : ComputableInPolyTime (fun r : (BFSPar × ℕ) × ℕ => r.1.2)
      (encPair (encPair encBFSPar encUnary) encUnary) encUnary :=
    (ComputableInPolyTime.fst _ _).snd'
  have k2 : ComputableInPolyTime (fun r : (BFSPar × ℕ) × ℕ => r.2)
      (encPair (encPair encBFSPar encUnary) encUnary) encUnary :=
    ComputableInPolyTime.snd _ _
  exact (ComputableInPolyTime.optionSome _).comp (k1.prod k2)

section BinaryStepPolyTime

attribute [local irreducible] bfsRunList augmentFromList findAugPair

private theorem binaryStepList_polyTime :
    ComputableInPolyTime (fun p : BFSPar => binaryStepList p.1.1 p.1.2.1 p.1.2.2 p.2)
      encBFSPar encAlloc := by
  unfold binaryStepList
  have p_bin : ComputableInPolyTime (fun p : BFSPar => p.1) encBFSPar encBinaryInstance :=
    ComputableInPolyTime.fst _ _
  have p_ass : ComputableInPolyTime (fun p : BFSPar => p.2) encBFSPar encAlloc :=
    ComputableInPolyTime.snd _ _
  refine ComputableInPolyTime.optionElimWithInput findAugPair_polyTime p_ass ?_
  let EC := encPair encBFSPar (encPair encUnary encUnary)
  have c_par : ComputableInPolyTime (fun q : BFSPar × (ℕ × ℕ) => q.1) EC encBFSPar :=
    ComputableInPolyTime.fst _ _
  have c_st : ComputableInPolyTime (fun q : BFSPar × (ℕ × ℕ) => q.2)
      EC (encPair encUnary encUnary) := ComputableInPolyTime.snd _ _
  have htbl : ComputableInPolyTime
      (fun q : BFSPar × (ℕ × ℕ) => bfsRunList q.1.1.1 q.1.1.2.1 q.1.1.2.2 q.1.2 q.2.1)
      EC encBFSTable :=
    bfsRunList_polyTime.comp' (c_par.prod c_st.fst')
  have harg : ComputableInPolyTime
      (fun q : BFSPar × (ℕ × ℕ) =>
        (((q.1.1.1, bfsRunList q.1.1.1 q.1.1.2.1 q.1.1.2.2 q.1.2 q.2.1), q.1.2), q.2.2))
      EC encAugIn :=
    (((bin_n_pt.comp' (p_bin.comp' c_par)).prod htbl).prod (p_ass.comp' c_par)).prod c_st.snd'
  exact augmentFromList_polyTime.comp' harg

end BinaryStepPolyTime

/-! ### Correctness of BFS and Augmentation in Phase 1 -/

/-- Structural validity invariant of the BFS table after `k` expansion rounds. -/
private def BFSValid (n m : ℕ) (heavy : List (List Bool)) (assign : List (Option ℕ))
    (s k : ℕ) (tbl : List (Option (ℕ × ℕ × ℕ))) : Prop :=
  tbl.length = n ∧
  (s < n → tbl.getD s none = some (0, s, 0)) ∧
  ∀ v < n, ∀ d u g : ℕ, tbl.getD v none = some (d, u, g) →
    d ≤ k ∧
    (d = 0 → v = s) ∧
    (0 < d →
      u < n ∧ g < m ∧ heavyEdge heavy u g = true ∧ assign.getD g none = some v ∧
        ∃ u' g' : ℕ, tbl.getD u none = some (d - 1, u', g'))

private theorem bfsValid_init (n m : ℕ) (heavy : List (List Bool)) (assign : List (Option ℕ))
    (s : ℕ) : BFSValid n m heavy assign s 0 (bfsInitList n s) := by
  refine ⟨by simp [bfsInitList], fun hs => ?_, fun v hv d u g hget => ?_⟩
  · rw [List.getD_eq_getElem _ _ (by simp [bfsInitList, hs])]
    simp [bfsInitList]
  · rw [List.getD_eq_getElem _ _ (by simp [bfsInitList, hv])] at hget
    simp only [bfsInitList, List.getElem_map, List.getElem_range] at hget
    split_ifs at hget with hvs
    · have h1 := Option.some.inj hget
      rcases Prod.mk.inj h1 with ⟨rfl, _⟩
      exact ⟨le_rfl, fun _ => beq_iff_eq.1 hvs, fun h => by omega⟩

private theorem bfsValid_step {n m : ℕ} {heavy : List (List Bool)} {assign : List (Option ℕ)}
    {s k : ℕ} {tbl : List (Option (ℕ × ℕ × ℕ))}
    (hv : BFSValid n m heavy assign s k tbl) :
    BFSValid n m heavy assign s (k + 1) (bfsStepList n m heavy assign tbl) ∧
      (∀ v < n, ∀ e, tbl.getD v none = some e →
        (bfsStepList n m heavy assign tbl).getD v none = some e) ∧
      (∀ u < n, ∀ v < n, ∀ g < m,
        (tbl.getD u none).isSome = true →
        heavyEdge heavy u g = true →
        assign.getD g none = some v →
        ((bfsStepList n m heavy assign tbl).getD v none).isSome = true) := by
  have hkeep : ∀ v < n, ∀ e, tbl.getD v none = some e →
      (bfsStepList n m heavy assign tbl).getD v none = some e := by
    intro v hvlt e hget
    rw [List.getD_eq_getElem _ _ (by simp [bfsStepList, hvlt])]
    simp only [bfsStepList, List.getElem_map, List.getElem_range]
    rw [hget]; rfl
  refine ⟨⟨by simp [bfsStepList], fun hs => hkeep s hs _ (hv.2.1 hs),
      fun v hvlt d u g hget => ?_⟩, hkeep, fun u hult v hvlt g hglt hu_vis hhe hown => ?_⟩
  · rw [List.getD_eq_getElem _ _ (by simp [bfsStepList, hvlt])] at hget
    simp only [bfsStepList, List.getElem_map, List.getElem_range] at hget
    cases h0 : tbl.getD v none with
    | some e0 =>
      rw [h0] at hget; simp only [Option.elim_some] at hget
      have hEq : e0 = (d, u, g) := Option.some.inj hget
      subst hEq
      obtain ⟨hd, h0d, hpos⟩ := hv.2.2 v hvlt d u g h0
      refine ⟨by omega, h0d, fun hdpos => ?_⟩
      obtain ⟨hu, hg, hhe, hown, u', g', htu⟩ := hpos hdpos
      exact ⟨hu, hg, hhe, hown, u', g', hkeep u hu _ htu⟩
    | none =>
      rw [h0] at hget; simp only [Option.elim_none] at hget
      cases hf : (List.range n).find? (fun u' =>
          (tbl.getD u' none).isSome &&
            (findHeavyTransferGood m heavy assign u' v).isSome) with
      | none =>
        rw [hf] at hget; simp only [Option.elim_none] at hget
        exact absurd hget (by simp)
      | some u0 =>
        rw [hf] at hget; simp only [Option.elim_some] at hget
        have h1 := Option.some.inj hget
        rcases Prod.mk.inj h1 with ⟨hd, h2⟩
        rcases Prod.mk.inj h2 with ⟨hu, hg⟩
        subst u0
        have hu_lt : u < n := List.mem_range.1 (List.mem_of_find?_eq_some hf)
        have hpred := List.find?_some hf
        simp only [Bool.and_eq_true] at hpred
        cases hgu : tbl.getD u none with
        | none => rw [hgu] at hpred; simp at hpred
        | some x =>
          rcases x with ⟨dx, ux, gx⟩
          have hdx : dx ≤ k := (hv.2.2 u hu_lt dx ux gx hgu).1
          cases hfg : findHeavyTransferGood m heavy assign u v with
          | none => rw [hfg] at hpred; simp at hpred
          | some g0 =>
            have hg0_lt : g0 < m := List.mem_range.1 (List.mem_of_find?_eq_some hfg)
            have hg0_p := List.find?_some hfg
            simp only [Bool.and_eq_true, beq_iff_eq] at hg0_p
            rw [hgu] at hd; simp only [Option.map_some, Option.getD_some] at hd
            rw [hfg] at hg; simp only [Option.getD_some] at hg
            subst hd; subst hg
            refine ⟨by omega, fun h => by omega, fun _ => ?_⟩
            exact ⟨hu_lt, hg0_lt, hg0_p.1, hg0_p.2, ux, gx, hkeep u hu_lt _ hgu⟩
  · rw [List.getD_eq_getElem _ _ (by simp [bfsStepList, hvlt])]
    simp only [bfsStepList, List.getElem_map, List.getElem_range]
    cases h0 : tbl.getD v none with
    | some _ => simp
    | none =>
      simp only [Option.elim_none]
      have hfg_ne : findHeavyTransferGood m heavy assign u v ≠ none := by
        intro hnone
        have h1 := List.find?_eq_none.1 hnone g (List.mem_range.2 hglt)
        rw [hhe, hown] at h1; simp at h1
      have hfg_some : (findHeavyTransferGood m heavy assign u v).isSome = true :=
        Option.isSome_iff_ne_none.2 hfg_ne
      have hf_ne : ((List.range n).find? fun u' =>
          (tbl.getD u' none).isSome &&
            (findHeavyTransferGood m heavy assign u' v).isSome) ≠ none := by
        intro hnone
        have h1 := List.find?_eq_none.1 hnone u (List.mem_range.2 hult)
        rw [hu_vis, hfg_some] at h1; simp at h1
      cases hf : (List.range n).find? (fun u' =>
          (tbl.getD u' none).isSome &&
            (findHeavyTransferGood m heavy assign u' v).isSome) with
      | none => exact absurd hf hf_ne
      | some _ => simp

private theorem bfsRunList_valid (n m : ℕ) (heavy : List (List Bool)) (assign : List (Option ℕ))
    (s : ℕ) : BFSValid n m heavy assign s n (bfsRunList n m heavy assign s) := by
  suffices h : ∀ k : ℕ,
      BFSValid n m heavy assign s k ((bfsStepList n m heavy assign)^[k] (bfsInitList n s)) from h n
  intro k
  induction k with
  | zero => exact bfsValid_init n m heavy assign s
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact (bfsValid_step ih).1

private theorem bfsRunList_reach {n m p : ℕ} {heavy : List (List Bool)}
    {assign : List (Option ℕ)}
    (hiff : ∀ (i : Fin n) (g : Fin m),
      (decodeIntegralValuation n m p heavy).weight i g = (p : ℤ) ↔
        heavyEdge heavy i.1 g.1 = true)
    (s : Fin n) :
    ∀ k : ℕ, ∀ v : Fin n,
      HeavyReachIn (decodeIntegralValuation n m p heavy) (p : ℤ) (decodeAlloc n m assign) s k v →
      (((bfsStepList n m heavy assign)^[k] (bfsInitList n s.1)).getD v.1 none).isSome = true := by
  have hvalid : ∀ k, BFSValid n m heavy assign s.1 k
      ((bfsStepList n m heavy assign)^[k] (bfsInitList n s.1)) := by
    intro k
    induction k with
    | zero => exact bfsValid_init n m heavy assign s.1
    | succ k ih => rw [Function.iterate_succ_apply']; exact (bfsValid_step ih).1
  intro k
  induction k with
  | zero =>
    intro v hreach
    cases hreach
    have := (bfsValid_init n m heavy assign s.1).2.1 s.2
    rw [Function.iterate_zero, id_eq, this]; rfl
  | succ k ih =>
    intro v hreach
    cases hreach with
    | step hru hstep =>
      rename_i u
      obtain ⟨g, hgv, hwu⟩ := heavyEdgeStep_iff.1 hstep
      have hu_vis := ih u hru
      have hown : assign.getD g.1 none = some v.1 := mem_decodeAlloc_bundle.1 hgv
      have hhe : heavyEdge heavy u.1 g.1 = true := (hiff u g).1 hwu
      rw [Function.iterate_succ_apply']
      exact (bfsValid_step (hvalid k)).2.2 u.1 u.2 v.1 v.2 g.1 g.2 hu_vis hhe hown

private theorem bfsRunList_mono {n m : ℕ} {heavy : List (List Bool)} {assign : List (Option ℕ)}
    {s : ℕ} {k₁ k₂ : ℕ} (hle : k₁ ≤ k₂) {v : ℕ} (hv : v < n) {e : ℕ × ℕ × ℕ}
    (he : ((bfsStepList n m heavy assign)^[k₁] (bfsInitList n s)).getD v none = some e) :
    ((bfsStepList n m heavy assign)^[k₂] (bfsInitList n s)).getD v none = some e := by
  have hvalid : ∀ k, BFSValid n m heavy assign s k
      ((bfsStepList n m heavy assign)^[k] (bfsInitList n s)) := by
    intro k
    induction k with
    | zero => exact bfsValid_init n m heavy assign s
    | succ k ih => rw [Function.iterate_succ_apply']; exact (bfsValid_step ih).1
  induction hle with
  | refl => exact he
  | @step k _ ih =>
    rw [Function.iterate_succ_apply']
    exact (bfsValid_step (hvalid k)).2.1 v hv e ih

private theorem bfsRunList_complete {n m p : ℕ} {heavy : List (List Bool)}
    {assign : List (Option ℕ)}
    (hiff : ∀ (i : Fin n) (g : Fin m),
      (decodeIntegralValuation n m p heavy).weight i g = (p : ℤ) ↔
        heavyEdge heavy i.1 g.1 = true)
    {s t : Fin n}
    (hreach : HeavyReach (decodeIntegralValuation n m p heavy) (p : ℤ)
      (decodeAlloc n m assign) s t) :
    ((bfsRunList n m heavy assign s.1).getD t.1 none).isSome = true := by
  obtain ⟨k, hkn, hrik⟩ := heavyReach_lt_card hreach
  have hvis := bfsRunList_reach hiff s k t hrik
  cases he : ((bfsStepList n m heavy assign)^[k] (bfsInitList n s.1)).getD t.1 none with
  | none => rw [he] at hvis; simp at hvis
  | some e =>
    have hmon := bfsRunList_mono (Nat.le_of_lt hkn) t.2 he
    change (((bfsStepList n m heavy assign)^[n] (bfsInitList n s.1)).getD t.1 none).isSome = true
    rw [hmon]; rfl

private theorem augmentFromList_spec {n m : ℕ} {heavy : List (List Bool)}
    {assign : List (Option ℕ)} (hv : ValidAssign n m assign)
    (hH : ∀ g < m, ∀ i : ℕ, assign.getD g none = some i → heavyEdge heavy i g = true)
    {s t : ℕ} (hs : s < n) (ht : t < n)
    (hvis : ((bfsRunList n m heavy assign s).getD t none).isSome = true) :
    let assign' := augmentFromList n (bfsRunList n m heavy assign s) assign t
    ValidAssign n m assign' ∧
    (∀ g < m, (assign'.getD g none).isSome = (assign.getD g none).isSome) ∧
    (∀ g < m, ∀ i : ℕ, assign'.getD g none = some i → heavyEdge heavy i g = true) ∧
    (s ≠ t →
      assignDegList assign' s = assignDegList assign s + 1 ∧
      assignDegList assign' t + 1 = assignDegList assign t ∧
      ∀ w : ℕ, w ≠ s → w ≠ t → assignDegList assign' w = assignDegList assign w) := by
  set tbl := bfsRunList n m heavy assign s
  have htbl : BFSValid n m heavy assign s n tbl := bfsRunList_valid n m heavy assign s
  have hwalk : ∀ (d r : ℕ), d ≤ r →
      ∀ (curr : ℕ) (curA : List (Option ℕ)),
        curr < n →
        (∃ u g : ℕ, tbl.getD curr none = some (d, u, g)) →
        ValidAssign n m curA →
        (∀ g < m, (curA.getD g none).isSome = (assign.getD g none).isSome) →
        (∀ g < m, ∀ i : ℕ, curA.getD g none = some i → heavyEdge heavy i g = true) →
        (∀ g < m, ∀ w < n, assign.getD g none = some w →
          ∀ dw uw gw : ℕ, tbl.getD w none = some (dw, uw, gw) → dw ≤ d →
          curA.getD g none = some w) →
        let res := ((augmentWalkStep tbl)^[r] (curr, curA)).2
        ValidAssign n m res ∧
        (∀ g < m, (res.getD g none).isSome = (assign.getD g none).isSome) ∧
        (∀ g < m, ∀ i : ℕ, res.getD g none = some i → heavyEdge heavy i g = true) ∧
        (s ≠ curr →
          assignDegList res s = assignDegList curA s + 1 ∧
          assignDegList res curr + 1 = assignDegList curA curr ∧
          ∀ w : ℕ, w ≠ s → w ≠ curr → assignDegList res w = assignDegList curA w) ∧
        (s = curr → res = curA) := by
    intro d
    induction d with
    | zero =>
      intro r _ curr curA hcurr ⟨u, g, hget⟩ hvC hdomC hHC _
      have hsc : curr = s := (htbl.2.2 curr hcurr 0 u g hget).2.1 rfl
      have hfix : ∀ k : ℕ, (augmentWalkStep tbl)^[k] (curr, curA) = (curr, curA) := by
        intro k
        induction k with
        | zero => rfl
        | succ k ih =>
          rw [Function.iterate_succ_apply', ih]
          dsimp only [augmentWalkStep]
          rw [hget]; simp
      change let res := ((augmentWalkStep tbl)^[r] (curr, curA)).2; _
      rw [hfix r]
      exact ⟨hvC, hdomC, hHC, fun hne => absurd hsc.symm hne, fun _ => rfl⟩
    | succ d ih =>
      intro r hdr curr curA hcurr ⟨u, g, hget⟩ hvC hdomC hHC hagree
      cases r with
      | zero => omega
      | succ r =>
        obtain ⟨_, _, hpos⟩ := htbl.2.2 curr hcurr (d + 1) u g hget
        obtain ⟨hu_lt, hg_lt, hhe, hown, u', g', htu⟩ := hpos (Nat.succ_pos d)
        have hstep1 : augmentWalkStep tbl (curr, curA) = (u, listSet curA g (some u)) := by
          dsimp only [augmentWalkStep]
          rw [hget]; simp
        dsimp only
        rw [Function.iterate_succ_apply, hstep1]
        have hcur_g : curA.getD g none = some curr :=
          hagree g hg_lt curr hcurr hown (d + 1) u g hget le_rfl
        have hne_cu : curr ≠ u := by
          intro hEq; subst hEq
          rw [hget] at htu
          have := Prod.mk.inj (Option.some.inj htu)
          omega
        have hv1 : ValidAssign n m (listSet curA g (some u)) := validAssign_listSet hvC hu_lt
        have hdom1 : ∀ g' < m,
            ((listSet curA g (some u)).getD g' none).isSome = (assign.getD g' none).isSome := by
          intro g' hg'
          by_cases hgg : g' = g
          · subst g'
            rw [listSet_getD_eq curA g (some u) none (hvC.1 ▸ hg_lt), hown]
            rfl
          · rw [listSet_getD_ne curA g g' (some u) none hgg]
            exact hdomC g' hg'
        have hH1 : ∀ g' < m, ∀ i : ℕ,
            (listSet curA g (some u)).getD g' none = some i → heavyEdge heavy i g' = true := by
          intro g' hg' i hi
          by_cases hgg : g' = g
          · subst g'
            rw [listSet_getD_eq curA g (some u) none (hvC.1 ▸ hg_lt)] at hi
            exact Option.some.inj hi ▸ hhe
          · rw [listSet_getD_ne curA g g' (some u) none hgg] at hi
            exact hHC g' hg' i hi
        have hagree1 : ∀ g' < m, ∀ w < n, assign.getD g' none = some w →
            ∀ dw uw gw : ℕ, tbl.getD w none = some (dw, uw, gw) → dw ≤ d →
            (listSet curA g (some u)).getD g' none = some w := by
          intro g' hg' w hw hown' dw uw gw htw hdw
          have hgg : g' ≠ g := by
            intro hEq; subst hEq
            rw [hown] at hown'
            have hwc : w = curr := (Option.some.inj hown').symm
            subst hwc
            rw [hget] at htw
            have := Prod.mk.inj (Option.some.inj htw)
            omega
          rw [listSet_getD_ne curA g g' (some u) none hgg]
          exact hagree g' hg' w hw hown' dw uw gw htw (by omega)
        obtain ⟨hvr, hdomr, hHr, hdegr, heqr⟩ :=
          ih r (by omega) u (listSet curA g (some u)) hu_lt ⟨u', g', by simpa using htu⟩
            hv1 hdom1 hH1 hagree1
        obtain ⟨hd_u, hd_c, hd_oth⟩ :=
          assignDegList_listSet_transfer (hvC.1 ▸ hg_lt) hcur_g hne_cu
        have hsc_ne : s ≠ curr := by
          intro hEq; subst hEq
          rw [htbl.2.1 hs] at hget
          have := Prod.mk.inj (Option.some.inj hget)
          omega
        refine ⟨hvr, hdomr, hHr, fun _ => ?_, fun h => absurd h hsc_ne⟩
        by_cases hsu : s = u
        · rw [heqr hsu]
          subst hsu
          exact ⟨hd_u, hd_c, hd_oth⟩
        · obtain ⟨hds, hdu, hdo⟩ := hdegr hsu
          refine ⟨by rw [hds, hd_oth s hsu hsc_ne], ?_, fun w hws hwc => ?_⟩
          · rw [hdo curr hsc_ne.symm hne_cu]; exact hd_c
          · by_cases hwu : w = u
            · subst hwu; omega
            · rw [hdo w hws hwu, hd_oth w hwu hwc]
  cases ht_get : tbl.getD t none with
  | none => rw [ht_get] at hvis; simp at hvis
  | some e =>
    rcases e with ⟨dt, ut, gt⟩
    have hdt : dt ≤ n := (htbl.2.2 t ht dt ut gt ht_get).1
    obtain ⟨hvr, hdomr, hHr, hdegr, _⟩ :=
      hwalk dt n hdt t assign ht ⟨ut, gt, ht_get⟩ hv (fun _ _ => rfl) hH
        (fun _ _ _ _ h _ _ _ _ _ => h)
    exact ⟨hvr, hdomr, hHr, hdegr⟩

private theorem binaryStepList_spec {n m : ℕ} {heavy : List (List Bool)}
    {assign : List (Option ℕ)} (hv : ValidAssign n m assign)
    (hH : ∀ g < m, ∀ i : ℕ, assign.getD g none = some i → heavyEdge heavy i g = true) :
    let assign' := binaryStepList n m heavy assign
    ValidAssign n m assign' ∧
    (∀ g < m, (assign'.getD g none).isSome = (assign.getD g none).isSome) ∧
    (∀ g < m, ∀ i : ℕ, assign'.getD g none = some i → heavyEdge heavy i g = true) ∧
    ((findAugPair n m heavy assign = none ∧ assign' = assign) ∨
      ((∑ i : Fin n, (assignDegList assign' i.1) ^ 2) + 2 ≤
        ∑ i : Fin n, (assignDegList assign i.1) ^ 2)) := by
  cases hfp : findAugPair n m heavy assign with
  | none =>
    have hEq : binaryStepList n m heavy assign = assign := by simp [binaryStepList, hfp]
    dsimp only; rw [hEq]
    exact ⟨hv, fun _ _ => rfl, hH, Or.inl ⟨rfl, rfl⟩⟩
  | some st =>
    rcases st with ⟨s, t⟩
    have hEq : binaryStepList n m heavy assign =
        augmentFromList n (bfsRunList n m heavy assign s) assign t := by
      simp [binaryStepList, hfp]
    dsimp only; rw [hEq]
    unfold findAugPair at hfp
    cases hfs : (List.range n).find? (fun s' => (findAugTarget n m heavy assign s').isSome) with
    | none => rw [hfs] at hfp; simp at hfp
    | some s0 =>
      rw [hfs] at hfp; simp only [Option.elim_some] at hfp
      cases hft : findAugTarget n m heavy assign s0 with
      | none => rw [hft] at hfp; simp at hfp
      | some t0 =>
        rw [hft] at hfp; simp only [Option.elim_some] at hfp
        have hsEq : s0 = s := (Prod.mk.inj (Option.some.inj hfp)).1
        have htEq : t0 = t := (Prod.mk.inj (Option.some.inj hfp)).2
        subst hsEq; subst htEq
        have hs : s0 < n := List.mem_range.1 (List.mem_of_find?_eq_some hfs)
        have hft' : (List.range n).find? (fun t' =>
            ((bfsRunList n m heavy assign s0).getD t' none).isSome &&
              decide (assignDegList assign s0 + 2 ≤ assignDegList assign t')) = some t0 := hft
        have ht : t0 < n := List.mem_range.1 (List.mem_of_find?_eq_some hft')
        have htp := List.find?_some hft'
        simp only [Bool.and_eq_true, decide_eq_true_eq] at htp
        obtain ⟨hvis, hgap⟩ := htp
        have hst : s0 ≠ t0 := by intro h; subst h; omega
        obtain ⟨hv', hdom', hH', hdeg'⟩ := augmentFromList_spec hv hH hs ht hvis
        obtain ⟨hds, hdt, hdoth⟩ := hdeg' hst
        refine ⟨hv', hdom', hH', Or.inr ?_⟩
        set sf : Fin n := ⟨s0, hs⟩
        set tf : Fin n := ⟨t0, ht⟩
        have hstf : sf ≠ tf := fun h => hst (congrArg Fin.val h)
        have hsum_eq (f : Fin n → ℕ) :
            ∑ i : Fin n, f i =
              f sf + f tf + ∑ i ∈ (Finset.univ.erase sf).erase tf, f i := by
          have h1 := Finset.add_sum_erase (Finset.univ : Finset (Fin n)) f (Finset.mem_univ sf)
          have htf_mem : tf ∈ (Finset.univ : Finset (Fin n)).erase sf :=
            Finset.mem_erase.2 ⟨hstf.symm, Finset.mem_univ tf⟩
          have h2 := Finset.add_sum_erase ((Finset.univ : Finset (Fin n)).erase sf) f htf_mem
          omega
        rw [hsum_eq (fun i => (assignDegList _ i.1) ^ 2),
          hsum_eq (fun i => (assignDegList assign i.1) ^ 2)]
        have hrest :
            ∑ i ∈ (Finset.univ.erase sf).erase tf,
              (assignDegList
                (augmentFromList n (bfsRunList n m heavy assign s0) assign t0) i.1) ^ 2 =
            ∑ i ∈ (Finset.univ.erase sf).erase tf, (assignDegList assign i.1) ^ 2 := by
          refine Finset.sum_congr rfl fun i hi => ?_
          have hit : i.1 ≠ t0 := fun h => (Finset.mem_erase.1 hi).1 (Fin.ext h)
          have his : i.1 ≠ s0 := fun h =>
            (Finset.mem_erase.1 (Finset.mem_erase.1 hi).2).1 (Fin.ext h)
          rw [hdoth i.1 his hit]
        rw [hrest]
        change (assignDegList _ s0) ^ 2 + (assignDegList _ t0) ^ 2 + _ + 2 ≤
          (assignDegList assign s0) ^ 2 + (assignDegList assign t0) ^ 2 + _
        nlinarith

theorem binaryMaxNSWList_polyTime :
    ComputableInPolyTime (fun x : BinaryInstance => binaryMaxNSWList x.1 x.2.1 x.2.2)
      encBinaryInstance encAlloc := by
  unfold binaryMaxNSWList
  let inv : BinaryInstance → ℕ → List (Option ℕ) → Prop :=
    fun x _ assign =>
      ValidAssign x.1 x.2.1 assign ∧
        ∀ g < x.2.1, ∀ i : ℕ, assign.getD g none = some i → heavyEdge x.2.2 i g = true
  have hsize : PolyBounded (fun x : BinaryInstance => (encBinaryInstance x).length)
      (fun x => x.2.1 * (2 * (x.1 + 1) + 1)) := by
    have hn : PolyBounded (fun x : BinaryInstance => (encBinaryInstance x).length)
        (fun x => x.1) :=
      PolyBounded.self.mono fun x => by
        have h := length_le_encPair_left encUnary (encPair encUnary encHeavyMatrix) x
        simpa only [encUnary_apply, List.length_replicate] using h
    have hm : PolyBounded (fun x : BinaryInstance => (encBinaryInstance x).length)
        (fun x => x.2.1) :=
      PolyBounded.self.mono fun x => by
        have h1 := length_le_encPair_right encUnary (encPair encUnary encHeavyMatrix) x
        have h2 := length_le_encPair_left encUnary encHeavyMatrix x.2
        simp only [encUnary_apply, List.length_replicate] at h2
        exact h2.trans h1
    exact hm.mul (((PolyBounded.const 2).mul (hn.add (PolyBounded.const 1))).add
      (PolyBounded.const 1))
  refine (ComputableInPolyTime.iterateWith_spec
    (par := fun x : BinaryInstance => x)
    (count := fun x : BinaryInstance => x.2.1 * x.2.1)
    (init := fun x : BinaryInstance => initMaxHeavyList x.1 x.2.1 x.2.2)
    (step := fun x assign => binaryStepList x.1 x.2.1 x.2.2 assign)
    ComputableInPolyTime.id'
    (ComputableInPolyTime.unary_mul' bin_m_pt bin_m_pt)
    initMaxHeavyList_polyTime binaryStepList_polyTime inv ?_ ?_ hsize ?_).1
  · intro x
    exact ⟨initMaxHeavyList_valid x.1 x.2.1 x.2.2,
      fun g _ i hg => (initMaxHeavyList_heavy x.1 x.2.1 x.2.2 hg).2.2⟩
  · intro x _ assign _ hinv
    obtain ⟨hv', _, hH', _⟩ := binaryStepList_spec hinv.1 hinv.2
    exact ⟨hv', hH'⟩
  · intro x _ assign _ hinv
    exact length_encAlloc_le (le_of_eq hinv.1.1) fun e he i hEq =>
      Nat.le_of_lt (hinv.1.2 e he i hEq)

/-- Full specification of list-level Phase 1 (`binaryMaxNSWList`): whenever `heavy` agrees with the
heavy predicate of `decodeIntegralValuation n m p heavy` (automatic for `1 < p`, or with the
all-`true` matrix for `p = 1`), `decodeAlloc n m (binaryMaxNSWList n m heavy)` is valid, heavy-only,
allocates every heavy-eligible good, has no heavy augmenting path, maximizes heavy-only NSW, and is
leximax heavy-only. -/
theorem binaryMaxNSWList_spec {n m p : ℕ} {heavy : List (List Bool)}
    (hiff : ∀ (i : Fin n) (g : Fin m),
      (decodeIntegralValuation n m p heavy).weight i g = (p : ℤ) ↔
        heavyEdge heavy i.1 g.1 = true) :
    let W := decodeIntegralValuation n m p heavy
    let A := decodeAlloc n m (binaryMaxNSWList n m heavy)
    ValidAssign n m (binaryMaxNSWList n m heavy) ∧
    (∀ g < m, ∀ i : ℕ, (binaryMaxNSWList n m heavy).getD g none = some i →
      heavyEdge heavy i g = true) ∧
    IsHeavyOnly W (p : ℤ) A ∧
    (∀ g : Fin m, (∃ i : Fin n, W.weight i g = (p : ℤ)) → g ∈ A.allocatedGoods) ∧
    IsHeavyMaxNashWelfare W (p : ℤ) A ∧
    IsLeximaxHeavy W (p : ℤ) A := by
  set W := decodeIntegralValuation n m p heavy
  set seq : ℕ → List (Option ℕ) :=
    fun k => (binaryStepList n m heavy)^[k] (initMaxHeavyList n m heavy)
  have hinv : ∀ k : ℕ,
      ValidAssign n m (seq k) ∧
      (∀ g < m, ((seq k).getD g none).isSome = ((initMaxHeavyList n m heavy).getD g none).isSome) ∧
      (∀ g < m, ∀ i : ℕ, (seq k).getD g none = some i → heavyEdge heavy i g = true) := by
    intro k
    induction k with
    | zero =>
      exact ⟨initMaxHeavyList_valid n m heavy, fun _ _ => rfl,
        fun g _ i hg => (initMaxHeavyList_heavy n m heavy hg).2.2⟩
    | succ k ih =>
      simp only [seq, Function.iterate_succ_apply']
      obtain ⟨hv', hdom', hH', _⟩ := binaryStepList_spec ih.1 ih.2.2
      exact ⟨hv', fun g hg => (hdom' g hg).trans (ih.2.1 g hg), hH'⟩
  have hstep : ∀ k : ℕ,
      (findAugPair n m heavy (seq k) = none ∧ seq (k + 1) = seq k) ∨
      ((∑ i : Fin n, (assignDegList (seq (k + 1)) i.1) ^ 2) + 2 ≤
        ∑ i : Fin n, (assignDegList (seq k) i.1) ^ 2) := fun k => by
    have := (binaryStepList_spec (hinv k).1 (hinv k).2.2).2.2.2
    simpa only [seq, Function.iterate_succ_apply'] using this
  have hfix : ∀ {k : ℕ}, findAugPair n m heavy (seq k) = none →
      ∀ r ≥ k, seq r = seq k := by
    intro k hk r hr
    induction hr with
    | refl => rfl
    | @step j _ ih =>
      have hEq : seq (j + 1) = binaryStepList n m heavy (seq j) := by
        simp [seq, Function.iterate_succ_apply']
      rw [hEq, ih]
      simp [binaryStepList, hk]
  have hterm : findAugPair n m heavy (seq (m * m)) = none := by
    by_contra hne
    have hpot_drop : ∀ k ≤ m * m,
        (∑ i : Fin n, (assignDegList (seq k) i.1) ^ 2) + 2 * k ≤
          ∑ i : Fin n, (assignDegList (seq 0) i.1) ^ 2 := by
      intro k
      induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        rcases hstep k with ⟨hnone, _⟩ | hdec
        · have := hfix hnone (m * m) (by omega)
          rw [this] at hne
          exact absurd hnone hne
        · have := ih (by omega); omega
    have h0_bound : ∑ i : Fin n, (assignDegList (seq 0) i.1) ^ 2 ≤ m * m := by
      have hsum_deg : ∑ i : Fin n, assignDegList (seq 0) i.1 ≤ m := by
        calc ∑ i : Fin n, assignDegList (seq 0) i.1
            = ∑ i : Fin n, ((decodeAlloc n m (seq 0)).bundle i).card := by
              refine Finset.sum_congr rfl fun i _ => assignDegList_eq_card_bundle (hinv 0).1.1 i
          _ = (decodeAlloc n m (seq 0)).allocatedGoods.card :=
              (card_allocatedGoods_eq_sum_card _).symm
          _ ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_le_univ _
          _ = m := by simp
      calc ∑ i : Fin n, (assignDegList (seq 0) i.1) ^ 2
          ≤ ∑ i : Fin n, assignDegList (seq 0) i.1 * m := by
            refine Finset.sum_le_sum fun i _ => ?_
            have hi : assignDegList (seq 0) i.1 ≤ m :=
              (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans hsum_deg
            rw [Nat.pow_two]; exact Nat.mul_le_mul_left _ hi
        _ = (∑ i : Fin n, assignDegList (seq 0) i.1) * m := (Finset.sum_mul ..).symm
        _ ≤ m * m := Nat.mul_le_mul_right m hsum_deg
    have hlast := hpot_drop (m * m) le_rfl
    rcases hstep (m * m) with ⟨hnone, _⟩ | hdec
    · exact hne hnone
    · omega
  obtain ⟨hvM, hdomM, hHM⟩ := hinv (m * m)
  have hseqM : seq (m * m) = binaryMaxNSWList n m heavy := rfl
  rw [hseqM] at hvM hdomM hHM hterm
  set A := decodeAlloc n m (binaryMaxNSWList n m heavy)
  have hHeavyOnly : IsHeavyOnly W (p : ℤ) A := by
    rw [isHeavyOnly_iff]
    intro i g hg
    have hget := mem_decodeAlloc_bundle.1 hg
    have hhe := hHM g.1 g.2 i.1 hget
    exact (hiff i g).2 hhe
  have hallHeavy : ∀ g : Fin m, (∃ i : Fin n, W.weight i g = (p : ℤ)) → g ∈ A.allocatedGoods := by
    intro g ⟨i, hi⟩
    have hhe : heavyEdge heavy i.1 g.1 = true := (hiff i g).1 hi
    have his0 := initMaxHeavyList_allocates_heavy n m heavy g.2 i.2 hhe
    have hisM : ((binaryMaxNSWList n m heavy).getD g.1 none).isSome = true :=
      (hdomM g.1 g.2).trans his0
    cases hval : (binaryMaxNSWList n m heavy).getD g.1 none with
    | none => rw [hval] at hisM; simp at hisM
    | some j =>
      have hj := (validAssign_getD_lt hvM hval).2
      exact mem_decodeAlloc_allocatedGoods.2 ⟨⟨j, hj⟩, hval⟩
  have hno_aug : ∀ s t : Fin n,
      HeavyReach W (p : ℤ) A s t → (A.bundle t).card ≤ (A.bundle s).card + 1 := by
    intro s t hreach
    have hvis := bfsRunList_complete hiff hreach
    have hdeg_s : assignDegList (binaryMaxNSWList n m heavy) s.1 = (A.bundle s).card :=
      assignDegList_eq_card_bundle hvM.1 s
    have hdeg_t : assignDegList (binaryMaxNSWList n m heavy) t.1 = (A.bundle t).card :=
      assignDegList_eq_card_bundle hvM.1 t
    rw [← hdeg_s, ← hdeg_t]
    by_contra hlt
    have hgap : assignDegList (binaryMaxNSWList n m heavy) s.1 + 2 ≤
        assignDegList (binaryMaxNSWList n m heavy) t.1 := by omega
    have hfindT_ne : findAugTarget n m heavy (binaryMaxNSWList n m heavy) s.1 ≠ none := by
      intro hnone
      have h1 := List.find?_eq_none.1 hnone t.1 (List.mem_range.2 t.2)
      rw [hvis] at h1; simp [hgap] at h1
    have hfindS_ne : ((List.range n).find? fun s' =>
        (findAugTarget n m heavy (binaryMaxNSWList n m heavy) s').isSome) ≠ none := by
      intro hnone
      have h1 := List.find?_eq_none.1 hnone s.1 (List.mem_range.2 s.2)
      have hts := Option.isSome_iff_ne_none.2 hfindT_ne
      rw [hts] at h1; exact h1 rfl
    unfold findAugPair at hterm
    cases hfs : (List.range n).find? (fun s' =>
        (findAugTarget n m heavy (binaryMaxNSWList n m heavy) s').isSome) with
    | none => exact absurd hfs hfindS_ne
    | some s0 =>
      have hs0 := List.find?_some hfs
      rw [hfs] at hterm; simp only [Option.elim_some] at hterm
      cases hft : findAugTarget n m heavy (binaryMaxNSWList n m heavy) s0 with
      | none => rw [hft] at hs0; simp at hs0
      | some t0 => rw [hft] at hterm; simp at hterm
  exact ⟨hvM, hHM, hHeavyOnly, hallHeavy,
    isHeavyMaxNashWelfare_of_no_aug hHeavyOnly hallHeavy hno_aug,
    isLeximaxHeavy_of_no_aug hHeavyOnly hallHeavy hno_aug⟩

end Phase1List

end Papers.arxiv_2106_14816
