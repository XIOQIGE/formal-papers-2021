/-
Copyright (c) 2026 FormalPapers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christos Papadimitriou, Binghui Peng,
   "Public Goods Games in Directed Networks", arXiv:2106.00718,
   https://arxiv.org/abs/2106.00718. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_00718.GeneralizedCircuitGadgets
public import Papers.arxiv_2106_00718.ThresholdEquivalence

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.PolyTime.Graph.RotationSystem
import Mathlib.Tactic.IntervalCases

/-!
# Generalized-Circuit Compiler and Graph Structure (`arXiv:2106.00718`, Section 4.2 & App. A.2)

This file defines the polynomial-time compiler `gcircuitToThresholdGraph` mapping a generalized
circuit `C` to a directed threshold-game graph (`t = 1/2`) whose vertices partition into four
disjoint residue classes modulo `4`, proves `computableInPolyTime_gcircuitToThresholdGraph`,
establishes vertex uniqueness and edge-ownership invariants, and proves that every vertex has
in-degree at most `3`.

## Main definitions

* `Papers.arxiv_2106_00718.GCircuitInstance.wellFormedB`: polynomial-time syntax checker for
  well-formed generalized circuits.
* `Papers.arxiv_2106_00718.gcircuitToThresholdGraph`: polynomial-time compiler from generalized
  circuits to bounded-in-degree (`≤ 3`) threshold-game digraphs.

## Main results

* `Papers.arxiv_2106_00718.GCircuitInstance.wellFormedB_eq_true_iff`: equivalence between
  `wellFormedB` and `WellFormed`.
* `Papers.arxiv_2106_00718.computableInPolyTime_gcircuitToThresholdGraph`: polynomial-time
  computability of `gcircuitToThresholdGraph`.
* `Papers.arxiv_2106_00718.gcircuitToThresholdGraph_inDeg_le_three`: uniform in-degree bound
  `≤ 3` on every vertex of `gcircuitToThresholdGraph C`.

## References

* Christos Papadimitriou and Binghui Peng, *Public Goods Games in Directed Networks*,
  arXiv:2106.00718 (EC '21), Section 4.2 and Appendix A.2.
-/

public section

namespace Papers.arxiv_2106_00718

open Cslib.Complexity Cslib.Complexity.Graph Turing.MultiTapeTM

private local instance instDecidableRelGraphToDigraphGCC (G : Graph) :
    DecidableRel G.toDigraph.Adj :=
  graphDigraphDec G

/-! ### Disjoint Vertex Encoding and Well-Formedness Checker -/

/-- Circuit node vertex ID (`% 4 = 0`). -/
@[expose] def gcNode (u : ℕ) : ℕ := 4 * u

/-- Global constant-`1/4` gadget vertex ID (`% 4 = 1`, `s < 15`). -/
@[expose] def gcConst (s : ℕ) : ℕ := 4 * s + 1

/-- Free-node auxiliary vertex ID (`% 4 = 2`, `s < 2`). -/
@[expose] def gcFree (u s : ℕ) : ℕ := 4 * (2 * u + s) + 2

/-- Per-gate internal auxiliary vertex ID (`% 4 = 3`, `slot < 16`). -/
@[expose] def gcGate (idx slot : ℕ) : ℕ := 4 * (16 * idx + slot) + 3

theorem gcNode_mod (u : ℕ) : gcNode u % 4 = 0 := by unfold gcNode; omega
theorem gcConst_mod (s : ℕ) : gcConst s % 4 = 1 := by unfold gcConst; omega
theorem gcFree_mod (u s : ℕ) : gcFree u s % 4 = 2 := by unfold gcFree; omega
theorem gcGate_mod (idx slot : ℕ) : gcGate idx slot % 4 = 3 := by unfold gcGate; omega

theorem gcNode_inj : Function.Injective gcNode := fun _ _ h ↦ by unfold gcNode at h; omega
theorem gcConst_inj : Function.Injective gcConst := fun _ _ h ↦ by unfold gcConst at h; omega

theorem gcFree_eq_iff {u₁ u₂ s₁ s₂ : ℕ} (hs₁ : s₁ < 2) (hs₂ : s₂ < 2) :
    gcFree u₁ s₁ = gcFree u₂ s₂ ↔ u₁ = u₂ ∧ s₁ = s₂ := by
  unfold gcFree; omega

theorem gcGate_eq_iff {i₁ i₂ s₁ s₂ : ℕ} (hs₁ : s₁ < 16) (hs₂ : s₂ < 16) :
    gcGate i₁ s₁ = gcGate i₂ s₂ ↔ i₁ = i₂ ∧ s₁ = s₂ := by
  unfold gcGate; omega

theorem gcNode_ne_gcFree (u v s : ℕ) : gcNode u ≠ gcFree v s := fun h ↦ by
  have hm := congrArg (· % 4) h; rw [gcNode_mod, gcFree_mod] at hm; omega

theorem gcNode_ne_gcGate (u idx slot : ℕ) : gcNode u ≠ gcGate idx slot := fun h ↦ by
  have hm := congrArg (· % 4) h; rw [gcNode_mod, gcGate_mod] at hm; omega

theorem gcConst_ne_gcGate (s idx slot : ℕ) : gcConst s ≠ gcGate idx slot := fun h ↦ by
  have hm := congrArg (· % 4) h; rw [gcConst_mod, gcGate_mod] at hm; omega

theorem gcFree_ne_of_ne {u s₁ s₂ : ℕ} (hs₁ : s₁ < 2) (hs₂ : s₂ < 2) (h : s₁ ≠ s₂) :
    gcFree u s₁ ≠ gcFree u s₂ := fun heq ↦ h ((gcFree_eq_iff hs₁ hs₂).mp heq).2

theorem gcGate_ne_of_ne {idx s₁ s₂ : ℕ} (hs₁ : s₁ < 16) (hs₂ : s₂ < 16) (h : s₁ ≠ s₂) :
    gcGate idx s₁ ≠ gcGate idx s₂ := fun heq ↦ h ((gcGate_eq_iff hs₁ hs₂).mp heq).2

/-- Polynomial-time computable boolean checker for `GCircuitInstance.WellFormed`. -/
@[expose] def GCircuitInstance.wellFormedB (C : GCircuitInstance) : Bool :=
  C.gates.all (fun g ↦
    decide (g.out < C.numNodes) &&
    (!g.kind.usesIn1 || decide (g.in1 < C.numNodes)) &&
    (!g.kind.usesIn2 || decide (g.in2 < C.numNodes))) &&
  (C.gates.zipIdx).all (fun p ↦
    !(C.gates.zipIdx).any (fun q ↦ (q.2 != p.2) && (q.1.out == p.1.out)))

theorem GCircuitInstance.wellFormedB_eq_true_iff (C : GCircuitInstance) :
    C.wellFormedB = true ↔ C.WellFormed := by
  unfold wellFormedB
  rw [wellFormed_iff]
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true', Bool.or_eq_true,
    decide_eq_true_eq, List.any_eq_false, bne_iff_ne, beq_iff_eq, not_and]
  constructor
  · rintro ⟨hbd, hnodup⟩
    refine ⟨fun g hg ↦ ?_, ?_⟩
    · have h := hbd g hg
      refine ⟨h.1.1, fun h1 ↦ ?_, fun h2 ↦ ?_⟩
      · rcases h.1.2 with h1' | h1'
        · exact absurd (h1.symm.trans h1') (by decide)
        · exact h1'
      · rcases h.2 with h2' | h2'
        · exact absurd (h2.symm.trans h2') (by decide)
        · exact h2'
    · rw [List.nodup_iff_injective_getElem]
      intro ⟨i, hi⟩ ⟨j, hj⟩ heq
      simp only [List.length_map] at hi hj
      simp only [List.getElem_map] at heq
      ext
      by_contra hne
      have hi_mem : (C.gates[i], i) ∈ C.gates.zipIdx :=
        List.mem_zipIdx_iff_getElem?.mpr (by simp [List.getElem?_eq_getElem hi])
      have hj_mem : (C.gates[j], j) ∈ C.gates.zipIdx :=
        List.mem_zipIdx_iff_getElem?.mpr (by simp [List.getElem?_eq_getElem hj])
      exact hnodup _ hi_mem _ hj_mem (Ne.symm hne) heq.symm
  · rintro ⟨hbd, hnodup⟩
    refine ⟨fun g hg ↦ ?_, ?_⟩
    · obtain ⟨ho, h1, h2⟩ := hbd g hg
      refine ⟨⟨ho, ?_⟩, ?_⟩
      · cases hu : g.kind.usesIn1
        · exact Or.inl rfl
        · exact Or.inr (h1 hu)
      · cases hu : g.kind.usesIn2
        · exact Or.inl rfl
        · exact Or.inr (h2 hu)
    · intro p hp q hq hne hout
      have hp' := List.mem_zipIdx_iff_getElem?.mp hp
      have hq' := List.mem_zipIdx_iff_getElem?.mp hq
      have hpi : p.2 < C.gates.length := by
        by_contra hge; simp [List.getElem?_eq_none (not_lt.mp hge)] at hp'
      have hqi : q.2 < C.gates.length := by
        by_contra hge; simp [List.getElem?_eq_none (not_lt.mp hge)] at hq'
      rw [List.getElem?_eq_getElem hpi, Option.some.injEq] at hp'
      rw [List.getElem?_eq_getElem hqi, Option.some.injEq] at hq'
      have hinj := List.nodup_iff_injective_getElem.mp hnodup
      have hfin : (⟨q.2, by simpa using hqi⟩ : Fin (C.gates.map GCircuitGate.out).length) =
          ⟨p.2, by simpa using hpi⟩ := by
        apply hinj
        simp only [List.getElem_map, hp', hq', hout]
      exact hne (congrArg Fin.val hfin)

/-! ### Elementary Edge Builders and Graph Compiler -/

/-- Zero-input elementary gadget edges (`G_{1/2-}(∅; out)`). -/
@[expose] def elem0Edges (a b out : ℕ) : List (ℕ × ℕ) :=
  [(out, a), (a, b), (b, out)]

/-- One-input elementary gadget edges (`G_{1/2-}(u; out)`). -/
@[expose] def elem1Edges (u a b out : ℕ) : List (ℕ × ℕ) :=
  [(u, a), (out, a), (a, b), (b, out)]

/-- Two-input elementary gadget edges (`G_{1/2-}(u₁, u₂; out)`). -/
@[expose] def elem2Edges (u₁ u₂ a b out : ℕ) : List (ℕ × ℕ) :=
  [(u₁, a), (u₂, a), (out, a), (a, b), (b, out)]

/-- Edges of the global constant-`1/4` gadget on `gcConst 0..14` (`gcConst 2 ≈ 1/2`,
`gcConst 14 ≈ 1/4`). -/
@[expose] def gcConstEdges : List (ℕ × ℕ) :=
  elem0Edges (gcConst 0) (gcConst 1) (gcConst 2) ++
  elem1Edges (gcConst 2) (gcConst 3) (gcConst 4) (gcConst 5) ++
  elem2Edges (gcConst 5) (gcConst 14) (gcConst 6) (gcConst 7) (gcConst 8) ++
  elem1Edges (gcConst 8) (gcConst 9) (gcConst 10) (gcConst 11) ++
  elem1Edges (gcConst 11) (gcConst 12) (gcConst 13) (gcConst 14)

/-- Circuit nodes `u < C.numNodes` not driven by any gate in `C.gates`. -/
@[expose] def gcFreeNodes (C : GCircuitInstance) : List ℕ :=
  (List.range C.numNodes).filter fun u ↦ !C.gates.any (fun g ↦ g.out == u)

/-- Default `G_{1/2-}(∅; gcNode u)` edges for a free circuit node `u`. -/
@[expose] def gcFreeEdges (u : ℕ) : List (ℕ × ℕ) :=
  elem0Edges (gcFree u 0) (gcFree u 1) (gcNode u)

/-- Edges implementing gate `g` (at index `idx`) using fresh slots `gcGate idx 0..15` and global
constant `1/4` node `gcConst 14`. -/
@[expose] def gcGateEdges (g : GCircuitGate) (idx : ℕ) : List (ℕ × ℕ) :=
  let s := gcGate idx
  let u1 := gcNode g.in1
  let u2 := gcNode g.in2
  let out := gcNode g.out
  let q := gcConst 14
  match g.kind with
  | .constHalf => elem0Edges (s 0) (s 1) out
  | .mulHalf =>
      elem1Edges u1 (s 0) (s 1) (s 2) ++
      elem2Edges (s 2) out (s 3) (s 4) (s 5) ++
      elem1Edges (s 5) (s 6) (s 7) (s 8) ++
      elem1Edges (s 8) (s 9) (s 10) out
  | .copy =>
      elem1Edges u1 (s 0) (s 1) (s 2) ++
      elem1Edges (s 2) (s 3) (s 4) out
  | .add =>
      elem1Edges u2 (s 0) (s 1) (s 2) ++
      elem1Edges (s 2) (s 3) (s 4) (s 5) ++
      elem2Edges u1 (s 5) (s 6) (s 7) (s 8) ++
      elem1Edges (s 8) (s 9) (s 10) out
  | .sub =>
      elem1Edges u2 (s 0) (s 1) (s 2) ++
      elem1Edges (s 2) (s 3) (s 4) (s 5) ++
      elem1Edges u1 (s 6) (s 7) (s 8) ++
      elem2Edges (s 5) (s 8) (s 9) (s 10) out
  | .cmp =>
      elem1Edges u2 (s 0) (s 1) (s 2) ++
      [(u1, s 3), (s 2, s 3)] ++
      elem1Edges (s 3) (s 4) (s 5) (s 6) ++
      elem1Edges (s 6) (s 7) (s 8) out
  | .andGate =>
      elem1Edges u1 (s 0) (s 1) (s 2) ++
      [(q, s 3), (s 2, s 3)] ++
      elem1Edges u2 (s 4) (s 5) (s 6) ++
      [(q, s 7), (s 6, s 7), (s 3, s 8), (s 7, s 9), (s 8, s 10), (s 9, s 10)] ++
      elem1Edges (s 10) (s 11) (s 12) (s 13) ++
      elem1Edges (s 13) (s 14) (s 15) out
  | .orGate =>
      elem1Edges u1 (s 0) (s 1) (s 2) ++
      [(q, s 3), (s 2, s 3)] ++
      elem1Edges u2 (s 4) (s 5) (s 6) ++
      [(q, s 7), (s 6, s 7), (s 3, s 8), (s 7, s 8), (s 8, s 9)] ++
      elem1Edges (s 9) (s 10) (s 11) (s 12) ++
      elem1Edges (s 12) (s 13) (s 14) out
  | .notGate =>
      elem1Edges u1 (s 0) (s 1) (s 2) ++
      [(q, s 3), (s 2, s 3), (s 3, s 4)] ++
      elem1Edges (s 4) (s 5) (s 6) (s 7) ++
      elem1Edges (s 7) (s 8) (s 9) out

/-- Raw threshold-game digraph compiled from a generalized circuit `C`. -/
@[expose] def gcircuitToThresholdGraphRaw (C : GCircuitInstance) : Graph :=
  { vertices :=
      (List.range C.numNodes).map gcNode ++
      (List.range 15).map gcConst ++
      (gcFreeNodes C).flatMap (fun u ↦ [gcFree u 0, gcFree u 1]) ++
      (C.gates.zipIdx).flatMap (fun p ↦ (List.range 16).map (gcGate p.2))
    edges :=
      gcConstEdges ++
      (gcFreeNodes C).flatMap gcFreeEdges ++
      (C.gates.zipIdx).flatMap (fun p ↦ gcGateEdges p.1 p.2) }

/-- Guarded compiler from generalized circuits to bounded-in-degree (`≤ 3`) threshold-game graphs:
returns the empty graph on ill-formed inputs and `gcircuitToThresholdGraphRaw C` otherwise. -/
@[expose] def gcircuitToThresholdGraph (C : GCircuitInstance) : Graph :=
  if C.wellFormedB then gcircuitToThresholdGraphRaw C else ⟨[], []⟩

/-! ### Polynomial-Time Computability of the Compiler -/

private theorem finite_gateType : Finite GCircuitGateType :=
  Finite.of_injective (fun k : GCircuitGateType ↦ (⟨k.toNat, by cases k <;> decide⟩ : Fin 9))
    fun a b h ↦ GCircuitGateType.toNat_injective (congrArg Fin.val h)

private theorem poly_kindToNat :
    ComputableInPolyTime (fun g : GCircuitGate ↦ g.kind.toNat) encGCircuitGate encNat :=
  (encGCircuitGate_kind_polyTime ComputableInPolyTime.id').of_enc_eq fun _ ↦ rfl

private theorem poly_usesIn1 :
    ComputableInPolyTime (fun g : GCircuitGate ↦ g.kind.usesIn1) encGCircuitGate encBool :=
  have : Finite GCircuitGateType := finite_gateType
  (ComputableInPolyTime.of_finite GCircuitGateType.usesIn1).comp
    (encGCircuitGate_kind_polyTime ComputableInPolyTime.id')

private theorem poly_usesIn2 :
    ComputableInPolyTime (fun g : GCircuitGate ↦ g.kind.usesIn2) encGCircuitGate encBool :=
  have : Finite GCircuitGateType := finite_gateType
  (ComputableInPolyTime.of_finite GCircuitGateType.usesIn2).comp
    (encGCircuitGate_kind_polyTime ComputableInPolyTime.id')

private theorem poly_numNodesBin :
    ComputableInPolyTime GCircuitInstance.numNodes encGCircuit encNat :=
  ComputableInPolyTime.unary_to_binary.comp
    (encGCircuit_numNodes_polyTime ComputableInPolyTime.id')

private theorem poly_rangeNodes :
    ComputableInPolyTime (fun C : GCircuitInstance ↦ List.range C.numNodes)
      encGCircuit (encList encNat) :=
  RotationCertificate.range_binary' (encGCircuit_numNodes_polyTime ComputableInPolyTime.id')

private theorem poly_wellFormedB :
    ComputableInPolyTime GCircuitInstance.wellFormedB encGCircuit encBool := by
  unfold GCircuitInstance.wellFormedB
  have hgates : ComputableInPolyTime GCircuitInstance.gates encGCircuit
      (encList encGCircuitGate) := encGCircuit_gates_polyTime ComputableInPolyTime.id'
  have hpart1 : ComputableInPolyTime
      (fun C : GCircuitInstance ↦ C.gates.all fun g ↦
        decide (g.out < C.numNodes) &&
        (!g.kind.usesIn1 || decide (g.in1 < C.numNodes)) &&
        (!g.kind.usesIn2 || decide (g.in2 < C.numNodes)))
      encGCircuit encBool := by
    refine ComputableInPolyTime.allWithInput hgates ?_
    have hN : ComputableInPolyTime (fun p : GCircuitInstance × GCircuitGate ↦ p.1.numNodes)
        (encPair encGCircuit encGCircuitGate) encNat :=
      poly_numNodesBin.comp (ComputableInPolyTime.fst _ _)
    have hout : ComputableInPolyTime (fun p : GCircuitInstance × GCircuitGate ↦ p.2.out)
        (encPair encGCircuit encGCircuitGate) encNat :=
      encGCircuitGate_out_polyTime (ComputableInPolyTime.snd _ _)
    have hin1 : ComputableInPolyTime (fun p : GCircuitInstance × GCircuitGate ↦ p.2.in1)
        (encPair encGCircuit encGCircuitGate) encNat :=
      encGCircuitGate_in1_polyTime (ComputableInPolyTime.snd _ _)
    have hin2 : ComputableInPolyTime (fun p : GCircuitInstance × GCircuitGate ↦ p.2.in2)
        (encPair encGCircuit encGCircuitGate) encNat :=
      encGCircuitGate_in2_polyTime (ComputableInPolyTime.snd _ _)
    have hu1 : ComputableInPolyTime (fun p : GCircuitInstance × GCircuitGate ↦ p.2.kind.usesIn1)
        (encPair encGCircuit encGCircuitGate) encBool :=
      poly_usesIn1.comp (ComputableInPolyTime.snd _ _)
    have hu2 : ComputableInPolyTime (fun p : GCircuitInstance × GCircuitGate ↦ p.2.kind.usesIn2)
        (encPair encGCircuit encGCircuitGate) encBool :=
      poly_usesIn2.comp (ComputableInPolyTime.snd _ _)
    have hlt_o := ComputableInPolyTime.binary_lt' hout hN
    have hlt_1 := ComputableInPolyTime.binary_lt' hin1 hN
    have hlt_2 := ComputableInPolyTime.binary_lt' hin2 hN
    fun_prop
  have hzip : ComputableInPolyTime (fun C : GCircuitInstance ↦ C.gates.zipIdx)
      encGCircuit (encList (encPair encGCircuitGate encUnary)) :=
    (ComputableInPolyTime.zipIdx encGCircuitGate).comp hgates
  have hpart2 : ComputableInPolyTime
      (fun C : GCircuitInstance ↦ (C.gates.zipIdx).all fun p ↦
        !(C.gates.zipIdx).any fun q ↦ (q.2 != p.2) && (q.1.out == p.1.out))
      encGCircuit encBool := by
    refine ComputableInPolyTime.allWithInput hzip ?_
    have hinner : ComputableInPolyTime
        (fun x : GCircuitInstance × (GCircuitGate × ℕ) ↦
          (x.1.gates.zipIdx).any fun q ↦ (q.2 != x.2.2) && (q.1.out == x.2.1.out))
        (encPair encGCircuit (encPair encGCircuitGate encUnary)) encBool := by
      refine ComputableInPolyTime.anyWithInput (hzip.comp (ComputableInPolyTime.fst _ _)) ?_
      let encY := encPair (encPair encGCircuit (encPair encGCircuitGate encUnary))
        (encPair encGCircuitGate encUnary)
      have hp : ComputableInPolyTime
          (fun y : (GCircuitInstance × (GCircuitGate × ℕ)) × (GCircuitGate × ℕ) ↦ y.1.2)
          encY (encPair encGCircuitGate encUnary) :=
        (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
      have hq : ComputableInPolyTime
          (fun y : (GCircuitInstance × (GCircuitGate × ℕ)) × (GCircuitGate × ℕ) ↦ y.2)
          encY (encPair encGCircuitGate encUnary) :=
        ComputableInPolyTime.snd _ _
      have hp2 : ComputableInPolyTime (fun y ↦ y.1.2.2) encY encUnary :=
        (ComputableInPolyTime.snd _ _).comp hp
      have hq2 : ComputableInPolyTime (fun y ↦ y.2.2) encY encUnary :=
        (ComputableInPolyTime.snd _ _).comp hq
      have hp1 : ComputableInPolyTime (fun y ↦ y.1.2.1.out) encY encNat :=
        encGCircuitGate_out_polyTime ((ComputableInPolyTime.fst _ _).comp hp)
      have hq1 : ComputableInPolyTime (fun y ↦ y.2.1.out) encY encNat :=
        encGCircuitGate_out_polyTime ((ComputableInPolyTime.fst _ _).comp hq)
      have hne : ComputableInPolyTime (fun y ↦ y.2.2 != y.1.2.2) encY encBool := by
        have heq := ComputableInPolyTime.unary_beq hq2 hp2
        exact (ComputableInPolyTime.bool_not.comp heq).of_enc_eq fun _ ↦
          congrArg encBool (by simp [bne])
      have hout_eq : ComputableInPolyTime (fun y ↦ y.2.1.out == y.1.2.1.out) encY encBool :=
        ComputableInPolyTime.beq hq1 hp1
      fun_prop
    exact ComputableInPolyTime.bool_not.comp hinner
  fun_prop

private theorem poly_freeNodes :
    ComputableInPolyTime gcFreeNodes encGCircuit (encList encNat) := by
  unfold gcFreeNodes
  refine ComputableInPolyTime.filterWithInput poly_rangeNodes ?_
  have hgates : ComputableInPolyTime (fun p : GCircuitInstance × ℕ ↦ p.1.gates)
      (encPair encGCircuit encNat) (encList encGCircuitGate) :=
    (encGCircuit_gates_polyTime ComputableInPolyTime.id').comp (ComputableInPolyTime.fst _ _)
  have hany : ComputableInPolyTime
      (fun p : GCircuitInstance × ℕ ↦ p.1.gates.any fun g ↦ g.out == p.2)
      (encPair encGCircuit encNat) encBool := by
    refine ComputableInPolyTime.anyWithInput hgates ?_
    have hout : ComputableInPolyTime (fun y : (GCircuitInstance × ℕ) × GCircuitGate ↦ y.2.out)
        (encPair (encPair encGCircuit encNat) encGCircuitGate) encNat :=
      encGCircuitGate_out_polyTime (ComputableInPolyTime.snd _ _)
    have hu : ComputableInPolyTime (fun y : (GCircuitInstance × ℕ) × GCircuitGate ↦ y.1.2)
        (encPair (encPair encGCircuit encNat) encGCircuitGate) encNat :=
      (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
    exact ComputableInPolyTime.beq hout hu
  exact ComputableInPolyTime.bool_not.comp hany

private theorem poly_gcNode : ComputableInPolyTime gcNode encNat encNat := by
  unfold gcNode
  exact ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 4) ComputableInPolyTime.id'

private theorem poly_gcFree (s : ℕ) : ComputableInPolyTime (fun u ↦ gcFree u s) encNat encNat := by
  unfold gcFree
  have h2u := ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 2)
    ComputableInPolyTime.id'
  have hadd := ComputableInPolyTime.binary_add' h2u (ComputableInPolyTime.const s)
  have h4 := ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 4) hadd
  exact ComputableInPolyTime.binary_add' h4 (ComputableInPolyTime.const 2)

private theorem poly_gcGate (slot : ℕ) :
    ComputableInPolyTime (fun idx ↦ gcGate idx slot) encUnary encNat := by
  unfold gcGate
  have hidx : ComputableInPolyTime (fun idx : ℕ ↦ idx) encUnary encNat :=
    ComputableInPolyTime.unary_to_binary
  have h16 := ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 16) hidx
  have hadd := ComputableInPolyTime.binary_add' h16 (ComputableInPolyTime.const slot)
  have h4 := ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 4) hadd
  exact ComputableInPolyTime.binary_add' h4 (ComputableInPolyTime.const 3)

private theorem poly_edgeCons {α : Type} {enc : α ↪ List Bool}
    {a b : α → ℕ} {rest : α → List (ℕ × ℕ)}
    (ha : ComputableInPolyTime a enc encNat) (hb : ComputableInPolyTime b enc encNat)
    (hr : ComputableInPolyTime rest enc (encList (encPair encNat encNat))) :
    ComputableInPolyTime (fun x ↦ (a x, b x) :: rest x) enc (encList (encPair encNat encNat)) :=
  ComputableInPolyTime.cons' (ha.prod hb) hr

private theorem poly_gcGateEdges :
    ComputableInPolyTime (fun p : GCircuitGate × ℕ ↦ gcGateEdges p.1 p.2)
      (encPair encGCircuitGate encUnary) (encList (encPair encNat encNat)) := by
  let encP := encPair encGCircuitGate encUnary
  let encEL := encList (encPair encNat encNat)
  have hnil : ComputableInPolyTime (fun _ : GCircuitGate × ℕ ↦ ([] : List (ℕ × ℕ))) encP encEL :=
    ComputableInPolyTime.const []
  have hu1 : ComputableInPolyTime (fun p : GCircuitGate × ℕ ↦ gcNode p.1.in1) encP encNat :=
    poly_gcNode.comp (encGCircuitGate_in1_polyTime (ComputableInPolyTime.fst _ _))
  have hu2 : ComputableInPolyTime (fun p : GCircuitGate × ℕ ↦ gcNode p.1.in2) encP encNat :=
    poly_gcNode.comp (encGCircuitGate_in2_polyTime (ComputableInPolyTime.fst _ _))
  have hout : ComputableInPolyTime (fun p : GCircuitGate × ℕ ↦ gcNode p.1.out) encP encNat :=
    poly_gcNode.comp (encGCircuitGate_out_polyTime (ComputableInPolyTime.fst _ _))
  have hq : ComputableInPolyTime (fun _ : GCircuitGate × ℕ ↦ gcConst 14) encP encNat :=
    ComputableInPolyTime.const (gcConst 14)
  have hs : ∀ k : ℕ, ComputableInPolyTime (fun p : GCircuitGate × ℕ ↦ gcGate p.2 k) encP encNat :=
    fun k ↦ (poly_gcGate k).comp (ComputableInPolyTime.snd _ _)
  have hk : ComputableInPolyTime (fun p : GCircuitGate × ℕ ↦ p.1.kind.toNat) encP encNat :=
    poly_kindToNat.comp (ComputableInPolyTime.fst _ _)
  have heq : ∀ n : ℕ, ComputableInPolyTime (fun p : GCircuitGate × ℕ ↦ p.1.kind.toNat == n)
      encP encBool := fun n ↦ ComputableInPolyTime.beq hk (ComputableInPolyTime.const n)
  have hmk : ∀ {f g : GCircuitGate × ℕ → List (ℕ × ℕ)},
      ComputableInPolyTime f encP encEL → ComputableInPolyTime g encP encEL →
      ComputableInPolyTime (fun p ↦ f p ++ g p) encP encEL :=
    fun hf hg ↦ ComputableInPolyTime.listAppend' hf hg
  have he0 : ∀ {a b o : GCircuitGate × ℕ → ℕ},
      ComputableInPolyTime a encP encNat → ComputableInPolyTime b encP encNat →
      ComputableInPolyTime o encP encNat →
      ComputableInPolyTime (fun p ↦ elem0Edges (a p) (b p) (o p)) encP encEL :=
    fun ha hb ho ↦ poly_edgeCons ho ha (poly_edgeCons ha hb (poly_edgeCons hb ho hnil))
  have he1 : ∀ {u a b o : GCircuitGate × ℕ → ℕ},
      ComputableInPolyTime u encP encNat → ComputableInPolyTime a encP encNat →
      ComputableInPolyTime b encP encNat → ComputableInPolyTime o encP encNat →
      ComputableInPolyTime (fun p ↦ elem1Edges (u p) (a p) (b p) (o p)) encP encEL :=
    fun hu ha hb ho ↦
      poly_edgeCons hu ha (poly_edgeCons ho ha (poly_edgeCons ha hb (poly_edgeCons hb ho hnil)))
  have he2 : ∀ {u₁ u₂ a b o : GCircuitGate × ℕ → ℕ},
      ComputableInPolyTime u₁ encP encNat → ComputableInPolyTime u₂ encP encNat →
      ComputableInPolyTime a encP encNat → ComputableInPolyTime b encP encNat →
      ComputableInPolyTime o encP encNat →
      ComputableInPolyTime (fun p ↦ elem2Edges (u₁ p) (u₂ p) (a p) (b p) (o p)) encP encEL :=
    fun h1 h2 ha hb ho ↦
      poly_edgeCons h1 ha (poly_edgeCons h2 ha
        (poly_edgeCons ho ha (poly_edgeCons ha hb (poly_edgeCons hb ho hnil))))
  have h0 := he0 (hs 0) (hs 1) hout
  have h1 := hmk (hmk (hmk (he1 hu1 (hs 0) (hs 1) (hs 2))
    (he2 (hs 2) hout (hs 3) (hs 4) (hs 5)))
    (he1 (hs 5) (hs 6) (hs 7) (hs 8)))
    (he1 (hs 8) (hs 9) (hs 10) hout)
  have h2 := hmk (he1 hu1 (hs 0) (hs 1) (hs 2)) (he1 (hs 2) (hs 3) (hs 4) hout)
  have h3 := hmk (hmk (hmk (he1 hu2 (hs 0) (hs 1) (hs 2))
    (he1 (hs 2) (hs 3) (hs 4) (hs 5)))
    (he2 hu1 (hs 5) (hs 6) (hs 7) (hs 8)))
    (he1 (hs 8) (hs 9) (hs 10) hout)
  have h4 := hmk (hmk (hmk (he1 hu2 (hs 0) (hs 1) (hs 2))
    (he1 (hs 2) (hs 3) (hs 4) (hs 5)))
    (he1 hu1 (hs 6) (hs 7) (hs 8)))
    (he2 (hs 5) (hs 8) (hs 9) (hs 10) hout)
  have h5 := hmk (hmk (hmk (he1 hu2 (hs 0) (hs 1) (hs 2))
    (poly_edgeCons hu1 (hs 3) (poly_edgeCons (hs 2) (hs 3) hnil)))
    (he1 (hs 3) (hs 4) (hs 5) (hs 6)))
    (he1 (hs 6) (hs 7) (hs 8) hout)
  have h6 := hmk (hmk (hmk (hmk (hmk (he1 hu1 (hs 0) (hs 1) (hs 2))
    (poly_edgeCons hq (hs 3) (poly_edgeCons (hs 2) (hs 3) hnil)))
    (he1 hu2 (hs 4) (hs 5) (hs 6)))
    (poly_edgeCons hq (hs 7) (poly_edgeCons (hs 6) (hs 7)
      (poly_edgeCons (hs 3) (hs 8) (poly_edgeCons (hs 7) (hs 9)
        (poly_edgeCons (hs 8) (hs 10) (poly_edgeCons (hs 9) (hs 10) hnil)))))))
    (he1 (hs 10) (hs 11) (hs 12) (hs 13)))
    (he1 (hs 13) (hs 14) (hs 15) hout)
  have h7 := hmk (hmk (hmk (hmk (hmk (he1 hu1 (hs 0) (hs 1) (hs 2))
    (poly_edgeCons hq (hs 3) (poly_edgeCons (hs 2) (hs 3) hnil)))
    (he1 hu2 (hs 4) (hs 5) (hs 6)))
    (poly_edgeCons hq (hs 7) (poly_edgeCons (hs 6) (hs 7)
      (poly_edgeCons (hs 3) (hs 8) (poly_edgeCons (hs 7) (hs 8)
        (poly_edgeCons (hs 8) (hs 9) hnil))))))
    (he1 (hs 9) (hs 10) (hs 11) (hs 12)))
    (he1 (hs 12) (hs 13) (hs 14) hout)
  have h8 := hmk (hmk (hmk (he1 hu1 (hs 0) (hs 1) (hs 2))
    (poly_edgeCons hq (hs 3) (poly_edgeCons (hs 2) (hs 3) (poly_edgeCons (hs 3) (hs 4) hnil))))
    (he1 (hs 4) (hs 5) (hs 6) (hs 7)))
    (he1 (hs 7) (hs 8) (hs 9) hout)
  have b7 := ComputableInPolyTime.ite' (heq 7) h7 h8
  have b6 := ComputableInPolyTime.ite' (heq 6) h6 b7
  have b5 := ComputableInPolyTime.ite' (heq 5) h5 b6
  have b4 := ComputableInPolyTime.ite' (heq 4) h4 b5
  have b3 := ComputableInPolyTime.ite' (heq 3) h3 b4
  have b2 := ComputableInPolyTime.ite' (heq 2) h2 b3
  have b1 := ComputableInPolyTime.ite' (heq 1) h1 b2
  have b0 := ComputableInPolyTime.ite' (heq 0) h0 b1
  exact b0.of_enc_eq fun p ↦ congrArg encEL (by
    rcases p with ⟨⟨k, i1, i2, o⟩, idx⟩
    cases k <;> rfl)

/-- `gcircuitToThresholdGraph` is computable in polynomial time (`encGCircuit → encGraph`). -/
theorem computableInPolyTime_gcircuitToThresholdGraph :
    ComputableInPolyTime gcircuitToThresholdGraph encGCircuit encGraph := by
  have hraw : ComputableInPolyTime gcircuitToThresholdGraphRaw encGCircuit encGraph := by
    unfold gcircuitToThresholdGraphRaw
    have hzip : ComputableInPolyTime (fun C : GCircuitInstance ↦ C.gates.zipIdx)
        encGCircuit (encList (encPair encGCircuitGate encUnary)) :=
      (ComputableInPolyTime.zipIdx encGCircuitGate).comp
        (encGCircuit_gates_polyTime ComputableInPolyTime.id')
    have hv1 : ComputableInPolyTime (fun C : GCircuitInstance ↦ (List.range C.numNodes).map gcNode)
        encGCircuit (encList encNat) :=
      (ComputableInPolyTime.map poly_gcNode).comp poly_rangeNodes
    have hv2 : ComputableInPolyTime (fun _ : GCircuitInstance ↦ (List.range 15).map gcConst)
        encGCircuit (encList encNat) := ComputableInPolyTime.const _
    have hv3 : ComputableInPolyTime
        (fun C : GCircuitInstance ↦ (gcFreeNodes C).flatMap fun u ↦ [gcFree u 0, gcFree u 1])
        encGCircuit (encList encNat) := by
      have hf : ComputableInPolyTime (fun p : GCircuitInstance × ℕ ↦ [gcFree p.2 0, gcFree p.2 1])
          (encPair encGCircuit encNat) (encList encNat) :=
        ComputableInPolyTime.cons' ((poly_gcFree 0).comp (ComputableInPolyTime.snd _ _))
          (ComputableInPolyTime.cons' ((poly_gcFree 1).comp (ComputableInPolyTime.snd _ _))
            (ComputableInPolyTime.const []))
      exact ComputableInPolyTime.flatMapWithInput poly_freeNodes hf
    have hv4 : ComputableInPolyTime
        (fun C : GCircuitInstance ↦ (C.gates.zipIdx).flatMap fun p ↦
          (List.range 16).map (gcGate p.2))
        encGCircuit (encList encNat) := by
      have hslots : ComputableInPolyTime
          (fun x : GCircuitInstance × (GCircuitGate × ℕ) ↦ (List.range 16).map (gcGate x.2.2))
          (encPair encGCircuit (encPair encGCircuitGate encUnary)) (encList encNat) := by
        have hstep : ∀ k : ℕ, ComputableInPolyTime
            (fun x : GCircuitInstance × (GCircuitGate × ℕ) ↦ (List.range k).map (gcGate x.2.2))
            (encPair encGCircuit (encPair encGCircuitGate encUnary)) (encList encNat) := by
          intro k
          induction k with
          | zero => exact ComputableInPolyTime.const []
          | succ k ih =>
            have hlast : ComputableInPolyTime
                (fun x : GCircuitInstance × (GCircuitGate × ℕ) ↦ [gcGate x.2.2 k])
                (encPair encGCircuit (encPair encGCircuitGate encUnary)) (encList encNat) :=
              ComputableInPolyTime.cons'
                ((poly_gcGate k).comp
                  ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)))
                (ComputableInPolyTime.const [])
            exact (ComputableInPolyTime.listAppend' ih hlast).of_enc_eq fun x ↦
              congrArg (encList encNat) (by rw [List.range_succ, List.map_append]; rfl)
        exact hstep 16
      exact ComputableInPolyTime.flatMapWithInput hzip hslots
    have hverts : ComputableInPolyTime
        (fun C : GCircuitInstance ↦ (gcircuitToThresholdGraphRaw C).vertices)
        encGCircuit (encList encNat) :=
      ComputableInPolyTime.listAppend'
        (ComputableInPolyTime.listAppend' (ComputableInPolyTime.listAppend' hv1 hv2) hv3) hv4
    have he1 : ComputableInPolyTime (fun _ : GCircuitInstance ↦ gcConstEdges)
        encGCircuit (encList (encPair encNat encNat)) := ComputableInPolyTime.const _
    have he2 : ComputableInPolyTime (fun C : GCircuitInstance ↦ (gcFreeNodes C).flatMap gcFreeEdges)
        encGCircuit (encList (encPair encNat encNat)) := by
      have hf : ComputableInPolyTime (fun p : GCircuitInstance × ℕ ↦ gcFreeEdges p.2)
          (encPair encGCircuit encNat) (encList (encPair encNat encNat)) := by
        unfold gcFreeEdges elem0Edges
        have hsnd := ComputableInPolyTime.snd encGCircuit encNat
        have hn := poly_gcNode.comp hsnd
        have hf0 := (poly_gcFree 0).comp hsnd
        have hf1 := (poly_gcFree 1).comp hsnd
        exact poly_edgeCons hn hf0
          (poly_edgeCons hf0 hf1 (poly_edgeCons hf1 hn (ComputableInPolyTime.const [])))
      exact ComputableInPolyTime.flatMapWithInput poly_freeNodes hf
    have he3 : ComputableInPolyTime
        (fun C : GCircuitInstance ↦ (C.gates.zipIdx).flatMap fun p ↦ gcGateEdges p.1 p.2)
        encGCircuit (encList (encPair encNat encNat)) :=
      ComputableInPolyTime.flatMapWithInput hzip
        (poly_gcGateEdges.comp (ComputableInPolyTime.snd _ _))
    have hedges : ComputableInPolyTime
        (fun C : GCircuitInstance ↦ (gcircuitToThresholdGraphRaw C).edges)
        encGCircuit (encList (encPair encNat encNat)) :=
      ComputableInPolyTime.listAppend' (ComputableInPolyTime.listAppend' he1 he2) he3
    exact encGraph_mk_polyTime hverts hedges
  unfold gcircuitToThresholdGraph
  exact ComputableInPolyTime.ite' poly_wellFormedB hraw
    (ComputableInPolyTime.const (⟨[], []⟩ : Graph))

/-! ### Vertex Membership, Edge Ownership, and In-Degree `≤ 3` -/

theorem poly_rangeNodes_export :
    ComputableInPolyTime (fun C : GCircuitInstance ↦ List.range C.numNodes)
      encGCircuit (encList encNat) := poly_rangeNodes

theorem poly_gcNode_export : ComputableInPolyTime gcNode encNat encNat := poly_gcNode

theorem mem_raw_gcNode {C : GCircuitInstance} {u : ℕ} (hu : u < C.numNodes) :
    gcNode u ∈ (gcircuitToThresholdGraphRaw C).vertices := by
  simp only [gcircuitToThresholdGraphRaw, List.mem_append, List.mem_map, List.mem_range]
  exact Or.inl (Or.inl (Or.inl ⟨u, hu, rfl⟩))

theorem mem_raw_gcConst {C : GCircuitInstance} {s : ℕ} (hs : s < 15) :
    gcConst s ∈ (gcircuitToThresholdGraphRaw C).vertices := by
  simp only [gcircuitToThresholdGraphRaw, List.mem_append, List.mem_map, List.mem_range]
  exact Or.inl (Or.inl (Or.inr ⟨s, hs, rfl⟩))

theorem mem_raw_gcFree {C : GCircuitInstance} {u : ℕ} (hu : u ∈ gcFreeNodes C)
    {s : ℕ} (hs : s < 2) :
    gcFree u s ∈ (gcircuitToThresholdGraphRaw C).vertices := by
  simp only [gcircuitToThresholdGraphRaw, List.mem_append, List.mem_flatMap, List.mem_cons,
    List.not_mem_nil, or_false]
  refine Or.inl (Or.inr ⟨u, hu, ?_⟩)
  interval_cases s <;> simp

theorem mem_raw_gcGate {C : GCircuitInstance} {g : GCircuitGate} {idx : ℕ}
    (hp : (g, idx) ∈ C.gates.zipIdx) {slot : ℕ} (hslot : slot < 16) :
    gcGate idx slot ∈ (gcircuitToThresholdGraphRaw C).vertices := by
  simp only [gcircuitToThresholdGraphRaw, List.mem_append, List.mem_flatMap, List.mem_map,
    List.mem_range]
  exact Or.inr ⟨(g, idx), hp, slot, hslot, rfl⟩

/-- Abstract target slot indices (`none` = gate output `gcNode g.out`, `some s` = `gcGate idx s`)
for every edge of `gcGateEdges g idx`. -/
private def gateTargetIdx : GCircuitGateType → List (Option (Fin 16))
  | .constHalf => [some 0, some 1, none]
  | .mulHalf =>
      [some 0, some 0, some 1, some 2,
       some 3, some 3, some 3, some 4, some 5,
       some 6, some 6, some 7, some 8,
       some 9, some 9, some 10, none]
  | .copy => [some 0, some 0, some 1, some 2, some 3, some 3, some 4, none]
  | .add =>
      [some 0, some 0, some 1, some 2,
       some 3, some 3, some 4, some 5,
       some 6, some 6, some 6, some 7, some 8,
       some 9, some 9, some 10, none]
  | .sub =>
      [some 0, some 0, some 1, some 2,
       some 3, some 3, some 4, some 5,
       some 6, some 6, some 7, some 8,
       some 9, some 9, some 9, some 10, none]
  | .cmp =>
      [some 0, some 0, some 1, some 2,
       some 3, some 3,
       some 4, some 4, some 5, some 6,
       some 7, some 7, some 8, none]
  | .andGate =>
      [some 0, some 0, some 1, some 2,
       some 3, some 3,
       some 4, some 4, some 5, some 6,
       some 7, some 7, some 8, some 9, some 10, some 10,
       some 11, some 11, some 12, some 13,
       some 14, some 14, some 15, none]
  | .orGate =>
      [some 0, some 0, some 1, some 2,
       some 3, some 3,
       some 4, some 4, some 5, some 6,
       some 7, some 7, some 8, some 8, some 9,
       some 10, some 10, some 11, some 12,
       some 13, some 13, some 14, none]
  | .notGate =>
      [some 0, some 0, some 1, some 2,
       some 3, some 3, some 4,
       some 5, some 5, some 6, some 7,
       some 8, some 8, some 9, none]

private def gateTargetVal (g : GCircuitGate) (idx : ℕ) : Option (Fin 16) → ℕ
  | none => gcNode g.out
  | some s => gcGate idx s.1

private theorem gateTargetVal_inj (g : GCircuitGate) (idx : ℕ) :
    Function.Injective (gateTargetVal g idx) := by
  intro a b h
  cases a <;> cases b
  · rfl
  · rename_i s; simp only [gateTargetVal] at h
    have hm := congrArg (· % 4) h; rw [gcNode_mod, gcGate_mod] at hm; omega
  · rename_i s; simp only [gateTargetVal] at h
    have hm := congrArg (· % 4) h; rw [gcGate_mod, gcNode_mod] at hm; omega
  · rename_i s₁ s₂; simp only [gateTargetVal] at h
    exact congrArg some (Fin.ext ((gcGate_eq_iff s₁.2 s₂.2).mp h).2)

private theorem gateEdges_map_snd (g : GCircuitGate) (idx : ℕ) :
    (gcGateEdges g idx).map Prod.snd = (gateTargetIdx g.kind).map (gateTargetVal g idx) := by
  rcases g with ⟨k, i1, i2, o⟩
  cases k <;> rfl

private theorem gateTargetIdx_count_le_three (k : GCircuitGateType) (x : Option (Fin 16)) :
    (gateTargetIdx k).count x ≤ 3 := by
  cases k <;> cases x with
  | none => decide
  | some s => revert s; decide

private theorem constEdges_target_mod {a w : ℕ} (h : (a, w) ∈ gcConstEdges) : w % 4 = 1 := by
  unfold gcConstEdges elem0Edges elem1Edges elem2Edges at h
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with (((((⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩) |
    (⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩)) |
    (⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩)) |
    (⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩)) |
    (⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩)) <;> exact gcConst_mod _

private theorem freeEdges_target {u a w : ℕ} (h : (a, w) ∈ gcFreeEdges u) :
    w = gcNode u ∨ w = gcFree u 0 ∨ w = gcFree u 1 := by
  unfold gcFreeEdges elem0Edges at h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> tauto

private theorem gateEdges_target {g : GCircuitGate} {idx a w : ℕ} (h : (a, w) ∈ gcGateEdges g idx) :
    w = gcNode g.out ∨ ∃ slot < 16, w = gcGate idx slot := by
  have hw : w ∈ (gcGateEdges g idx).map Prod.snd := List.mem_map.mpr ⟨(a, w), h, rfl⟩
  rw [gateEdges_map_snd, List.mem_map] at hw
  rcases hw with ⟨x, _, rfl⟩
  cases x with
  | none => exact Or.inl rfl
  | some s => exact Or.inr ⟨s.1, s.2, rfl⟩

theorem mem_edges_const (C : GCircuitInstance) (a s : ℕ) :
    (a, gcConst s) ∈ (gcircuitToThresholdGraphRaw C).edges ↔ (a, gcConst s) ∈ gcConstEdges := by
  simp only [gcircuitToThresholdGraphRaw, List.mem_append, List.mem_flatMap]
  constructor
  · rintro ((h | ⟨u, _, h⟩) | ⟨p, _, h⟩)
    · exact h
    · rcases freeEdges_target h with he | he | he <;>
        (have hm := congrArg (· % 4) he;
         simp only [gcConst_mod, gcNode_mod, gcFree_mod] at hm; omega)
    · rcases gateEdges_target h with he | ⟨slot, _, he⟩ <;>
        (have hm := congrArg (· % 4) he;
         simp only [gcConst_mod, gcNode_mod, gcGate_mod] at hm; omega)
  · intro h; exact Or.inl (Or.inl h)

theorem mem_edges_free_aux {C : GCircuitInstance} {u s : ℕ}
    (hu : u ∈ gcFreeNodes C) (hs : s < 2) (a : ℕ) :
    (a, gcFree u s) ∈ (gcircuitToThresholdGraphRaw C).edges ↔ (a, gcFree u s) ∈ gcFreeEdges u := by
  simp only [gcircuitToThresholdGraphRaw, List.mem_append, List.mem_flatMap]
  constructor
  · rintro ((h | ⟨u', _, h⟩) | ⟨p, _, h⟩)
    · have hm := constEdges_target_mod h; rw [gcFree_mod] at hm; omega
    · rcases freeEdges_target h with he | he | he
      · have hm := congrArg (· % 4) he; rw [gcFree_mod, gcNode_mod] at hm; omega
      · have hu' := ((gcFree_eq_iff hs (by omega)).mp he).1; subst hu'; exact h
      · have hu' := ((gcFree_eq_iff hs (by omega)).mp he).1; subst hu'; exact h
    · rcases gateEdges_target h with he | ⟨slot, _, he⟩ <;>
        (have hm := congrArg (· % 4) he;
         simp only [gcFree_mod, gcNode_mod, gcGate_mod] at hm; omega)
  · intro h; exact Or.inl (Or.inr ⟨u, hu, h⟩)

theorem mem_edges_free_node {C : GCircuitInstance} {u : ℕ}
    (hu : u ∈ gcFreeNodes C) (a : ℕ) :
    (a, gcNode u) ∈ (gcircuitToThresholdGraphRaw C).edges ↔ (a, gcNode u) ∈ gcFreeEdges u := by
  have hnotgate : ∀ g ∈ C.gates, g.out ≠ u := by
    intro g hg heq
    unfold gcFreeNodes at hu
    simp only [List.mem_filter, Bool.not_eq_true', List.any_eq_false, beq_iff_eq] at hu
    exact hu.2 g hg heq
  simp only [gcircuitToThresholdGraphRaw, List.mem_append, List.mem_flatMap]
  constructor
  · rintro ((h | ⟨u', _, h⟩) | ⟨p, hp, h⟩)
    · have hm := constEdges_target_mod h; rw [gcNode_mod] at hm; omega
    · rcases freeEdges_target h with he | he | he
      · have hu' := gcNode_inj he; subst hu'; exact h
      · have hm := congrArg (· % 4) he; rw [gcNode_mod, gcFree_mod] at hm; omega
      · have hm := congrArg (· % 4) he; rw [gcNode_mod, gcFree_mod] at hm; omega
    · rcases gateEdges_target h with he | ⟨slot, _, he⟩
      · have hg : p.1 ∈ C.gates := List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hp)
        exact absurd (gcNode_inj he).symm (hnotgate p.1 hg)
      · have hm := congrArg (· % 4) he; rw [gcNode_mod, gcGate_mod] at hm; omega
  · intro h; exact Or.inl (Or.inr ⟨u, hu, h⟩)

private theorem zipIdx_unique_of_idx {α : Type*} {l : List α} {a b : α} {idx : ℕ}
    (ha : (a, idx) ∈ l.zipIdx) (hb : (b, idx) ∈ l.zipIdx) : a = b := by
  have ha' := List.mem_zipIdx_iff_getElem?.mp ha
  have hb' := List.mem_zipIdx_iff_getElem?.mp hb
  rw [ha'] at hb'
  exact Option.some.inj hb'

theorem mem_edges_gate_slot {C : GCircuitInstance} {g : GCircuitGate} {idx slot : ℕ}
    (hp : (g, idx) ∈ C.gates.zipIdx) (hslot : slot < 16) (a : ℕ) :
    (a, gcGate idx slot) ∈ (gcircuitToThresholdGraphRaw C).edges ↔
      (a, gcGate idx slot) ∈ gcGateEdges g idx := by
  simp only [gcircuitToThresholdGraphRaw, List.mem_append, List.mem_flatMap]
  constructor
  · rintro ((h | ⟨u, _, h⟩) | ⟨⟨g', idx'⟩, hp', h⟩)
    · have hm := constEdges_target_mod h; rw [gcGate_mod] at hm; omega
    · rcases freeEdges_target h with he | he | he <;>
        (have hm := congrArg (· % 4) he;
         simp only [gcGate_mod, gcNode_mod, gcFree_mod] at hm; omega)
    · rcases gateEdges_target h with he | ⟨slot', hslot', he⟩
      · have hm := congrArg (· % 4) he; rw [gcGate_mod, gcNode_mod] at hm; omega
      · have hidx := ((gcGate_eq_iff hslot hslot').mp he).1
        subst hidx
        have hg := zipIdx_unique_of_idx hp' hp
        subst hg; exact h
  · intro h; exact Or.inr ⟨(g, idx), hp, h⟩

theorem mem_edges_gate_out {C : GCircuitInstance} (hwf : C.WellFormed)
    {g : GCircuitGate} {idx : ℕ} (hp : (g, idx) ∈ C.gates.zipIdx) (a : ℕ) :
    (a, gcNode g.out) ∈ (gcircuitToThresholdGraphRaw C).edges ↔
      (a, gcNode g.out) ∈ gcGateEdges g idx := by
  have hg_mem : g ∈ C.gates := List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hp)
  simp only [gcircuitToThresholdGraphRaw, List.mem_append, List.mem_flatMap]
  constructor
  · rintro ((h | ⟨u, hu, h⟩) | ⟨⟨g', idx'⟩, hp', h⟩)
    · have hm := constEdges_target_mod h; rw [gcNode_mod] at hm; omega
    · rcases freeEdges_target h with he | he | he
      · have hu' := gcNode_inj he
        subst hu'
        unfold gcFreeNodes at hu
        simp only [List.mem_filter, Bool.not_eq_true', List.any_eq_false, beq_iff_eq] at hu
        exact absurd rfl (hu.2 g hg_mem)
      · have hm := congrArg (· % 4) he; rw [gcNode_mod, gcFree_mod] at hm; omega
      · have hm := congrArg (· % 4) he; rw [gcNode_mod, gcFree_mod] at hm; omega
    · rcases gateEdges_target h with he | ⟨slot', _, he⟩
      · have hout := gcNode_inj he
        have hp1 := List.mem_zipIdx_iff_getElem?.mp hp
        have hp2 := List.mem_zipIdx_iff_getElem?.mp hp'
        have hi : idx < C.gates.length := by
          by_contra hge; simp [List.getElem?_eq_none (not_lt.mp hge)] at hp1
        have hj : idx' < C.gates.length := by
          by_contra hge; simp [List.getElem?_eq_none (not_lt.mp hge)] at hp2
        rw [List.getElem?_eq_getElem hi, Option.some.injEq] at hp1
        rw [List.getElem?_eq_getElem hj, Option.some.injEq] at hp2
        have hinj := List.nodup_iff_injective_getElem.mp hwf.2
        have hfin : (⟨idx, by simpa using hi⟩ : Fin (C.gates.map GCircuitGate.out).length) =
            ⟨idx', by simpa using hj⟩ := by
          apply hinj; simp only [List.getElem_map, hp1, hp2, hout]
        have hidx : idx = idx' := congrArg Fin.val hfin
        subst hidx
        have hg' : g = g' := hp1.symm.trans hp2
        subst hg'; exact h
      · have hm := congrArg (· % 4) he; rw [gcNode_mod, gcGate_mod] at hm; omega
  · intro h; exact Or.inr ⟨(g, idx), hp, h⟩

private theorem inNeighbors_card_le_filter_length (G : Graph) [DecidableRel G.toDigraph.Adj]
    (w : {u // u ∈ G.vertices}) (L : List (ℕ × ℕ))
    (hL : ∀ a, (a, w.1) ∈ G.edges → (a, w.1) ∈ L) :
    (inNeighbors G.toDigraph w).card ≤ (L.filter fun e ↦ e.2 == w.1).length := by
  let f : {u // u ∈ G.vertices} → ℕ := Subtype.val
  have hinj : Function.Injective f := Subtype.val_injective
  have hsub : (inNeighbors G.toDigraph w).image f ⊆
      ((L.filter fun e ↦ e.2 == w.1).map Prod.fst).toFinset := by
    intro a ha
    rw [Finset.mem_image] at ha
    rcases ha with ⟨⟨u, hu⟩, hmem, rfl⟩
    rw [mem_inNeighbors] at hmem
    simp only [List.mem_toFinset, List.mem_map, List.mem_filter, beq_iff_eq]
    exact ⟨(u, w.1), ⟨hL u hmem.2, rfl⟩, rfl⟩
  calc (inNeighbors G.toDigraph w).card
      = ((inNeighbors G.toDigraph w).image f).card := (Finset.card_image_of_injective _ hinj).symm
    _ ≤ (((L.filter fun e ↦ e.2 == w.1).map Prod.fst).toFinset).card := Finset.card_le_card hsub
    _ ≤ ((L.filter fun e ↦ e.2 == w.1).map Prod.fst).length := List.toFinset_card_le _
    _ = (L.filter fun e ↦ e.2 == w.1).length := List.length_map _

private theorem gateEdges_filter_le_three (g : GCircuitGate) (idx w : ℕ) :
    (gcGateEdges g idx |>.filter fun e ↦ e.2 == w).length ≤ 3 := by
  have hcount : (gcGateEdges g idx |>.filter fun e ↦ e.2 == w).length =
      ((gcGateEdges g idx).map Prod.snd).count w := by
    rw [List.count_eq_length_filter, List.filter_map, List.length_map]; rfl
  rw [hcount, gateEdges_map_snd]
  by_cases hw : ∃ x : Option (Fin 16), gateTargetVal g idx x = w
  · rcases hw with ⟨x, rfl⟩
    rw [List.count_map_of_injective (gateTargetIdx g.kind) (gateTargetVal g idx)
      (gateTargetVal_inj g idx)]
    exact gateTargetIdx_count_le_three g.kind x
  · rw [List.count_eq_zero.mpr (by
      simp only [List.mem_map, not_exists, not_and]
      intro x _ heq; exact hw ⟨x, heq⟩)]
    omega

/-- Every vertex of `gcircuitToThresholdGraph C` has in-degree at most `3` (unconditionally for
every `C : GCircuitInstance`). -/
theorem gcircuitToThresholdGraph_inDeg_le_three (C : GCircuitInstance)
    [DecidableRel (gcircuitToThresholdGraph C).toDigraph.Adj]
    (v : {u // u ∈ (gcircuitToThresholdGraph C).vertices}) :
    (inNeighbors (gcircuitToThresholdGraph C).toDigraph v).card ≤ 3 := by
  by_cases hwfB : C.wellFormedB = true
  · have hwf : C.WellFormed := (GCircuitInstance.wellFormedB_eq_true_iff C).mp hwfB
    have hG : gcircuitToThresholdGraph C = gcircuitToThresholdGraphRaw C := by
      simp [gcircuitToThresholdGraph, hwfB]
    rcases v with ⟨w, hw⟩
    have hw_raw : w ∈ (gcircuitToThresholdGraphRaw C).vertices := by simpa [hG] using hw
    have hcard_eq : (inNeighbors (gcircuitToThresholdGraph C).toDigraph ⟨w, hw⟩).card =
        (inNeighbors (gcircuitToThresholdGraphRaw C).toDigraph ⟨w, hw_raw⟩).card := by
      refine Finset.card_bij (fun u _ ↦ ⟨u.1, by simpa [hG] using u.2⟩) ?_ ?_ ?_
      · intro u hu
        rw [mem_inNeighbors] at hu ⊢
        dsimp only [Graph.toDigraph] at hu ⊢
        refine ⟨fun heq ↦ hu.1 (Subtype.ext (Subtype.mk.inj heq)), ?_⟩
        simpa [hG] using hu.2
      · intro u₁ _ u₂ _ heq; exact Subtype.ext (Subtype.mk.inj heq)
      · intro u hu
        rw [mem_inNeighbors] at hu
        dsimp only [Graph.toDigraph] at hu
        refine ⟨⟨u.1, by simpa [hG] using u.2⟩, ?_, Subtype.ext rfl⟩
        rw [mem_inNeighbors]
        dsimp only [Graph.toDigraph]
        refine ⟨fun heq ↦ hu.1 (Subtype.ext (Subtype.mk.inj heq)), ?_⟩
        simpa [hG] using hu.2
    rw [hcard_eq]
    have hw' := hw_raw
    simp only [gcircuitToThresholdGraphRaw, List.mem_append, List.mem_map, List.mem_range,
      List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hw'
    rcases hw' with ((⟨u, hu, rfl⟩ | ⟨s, hs, rfl⟩) | ⟨u, hu, (rfl | rfl)⟩) |
        ⟨⟨g, idx⟩, hp, slot, hslot, rfl⟩
    · by_cases hfree : u ∈ gcFreeNodes C
      · refine le_trans (inNeighbors_card_le_filter_length _ ⟨gcNode u, hw_raw⟩ (gcFreeEdges u)
          fun a ha ↦ (mem_edges_free_node hfree a).mp ha) ?_
        exact le_trans (List.length_filter_le _ _) (by simp [gcFreeEdges, elem0Edges])
      · have hex : ∃ g ∈ C.gates, g.out = u := by
          unfold gcFreeNodes at hfree
          simp only [List.mem_filter, List.mem_range, hu, true_and, Bool.not_eq_true',
            List.any_eq_false, beq_iff_eq, not_forall, not_not] at hfree
          rcases hfree with ⟨g, hg, heq⟩; exact ⟨g, hg, heq⟩
        rcases hex with ⟨g, hg, rfl⟩
        obtain ⟨idx, hi, hget⟩ := List.getElem_of_mem hg
        have hp : (g, idx) ∈ C.gates.zipIdx :=
          List.mem_zipIdx_iff_getElem?.mpr (by rw [List.getElem?_eq_getElem hi, hget])
        exact le_trans (inNeighbors_card_le_filter_length _ ⟨gcNode g.out, hw_raw⟩
          (gcGateEdges g idx) fun a ha ↦ (mem_edges_gate_out hwf hp a).mp ha)
          (gateEdges_filter_le_three g idx (gcNode g.out))
    · refine le_trans (inNeighbors_card_le_filter_length _ ⟨gcConst s, hw_raw⟩ gcConstEdges
        fun a ha ↦ (mem_edges_const C a s).mp ha) ?_
      dsimp only
      interval_cases s <;> decide
    · refine le_trans (inNeighbors_card_le_filter_length _ ⟨gcFree u 0, hw_raw⟩ (gcFreeEdges u)
        fun a ha ↦ (mem_edges_free_aux hu (by omega) a).mp ha) ?_
      exact le_trans (List.length_filter_le _ _) (by simp [gcFreeEdges, elem0Edges])
    · refine le_trans (inNeighbors_card_le_filter_length _ ⟨gcFree u 1, hw_raw⟩ (gcFreeEdges u)
        fun a ha ↦ (mem_edges_free_aux hu (by omega) a).mp ha) ?_
      exact le_trans (List.length_filter_le _ _) (by simp [gcFreeEdges, elem0Edges])
    · exact le_trans (inNeighbors_card_le_filter_length _ ⟨gcGate idx slot, hw_raw⟩
        (gcGateEdges g idx) fun a ha ↦ (mem_edges_gate_slot hp hslot a).mp ha)
        (gateEdges_filter_le_three g idx (gcGate idx slot))
  · exfalso
    have hG : gcircuitToThresholdGraph C = ⟨[], []⟩ := by
      simp [gcircuitToThresholdGraph, hwfB]
    rcases v with ⟨w, hw⟩
    rw [hG] at hw
    simp at hw

/-! ### Semantic Incoming-Edge Specifications for Compiled Gadgets -/

theorem gcircuitToThresholdGraph_of_wellFormedB {C : GCircuitInstance} (h : C.wellFormedB = true) :
    gcircuitToThresholdGraph C = gcircuitToThresholdGraphRaw C := by
  simp [gcircuitToThresholdGraph, h]

theorem mem_gcFreeNodes_iff {C : GCircuitInstance} {u : ℕ} :
    u ∈ gcFreeNodes C ↔ u < C.numNodes ∧ ∀ g ∈ C.gates, g.out ≠ u := by
  simp [gcFreeNodes]

theorem gcFreeEdges_in (u z : ℕ) :
    ((z, gcFree u 0) ∈ gcFreeEdges u ↔ z = gcNode u) ∧
    ((z, gcFree u 1) ∈ gcFreeEdges u ↔ z = gcFree u 0) ∧
    ((z, gcNode u) ∈ gcFreeEdges u ↔ z = gcFree u 1) := by
  simp only [gcFreeEdges, elem0Edges, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq,
    gcNode, gcFree]
  grind

theorem gcConstEdges_in0 (z : ℕ) :
    ((z, gcConst 0) ∈ gcConstEdges ↔ z = gcConst 2) ∧
    ((z, gcConst 1) ∈ gcConstEdges ↔ z = gcConst 0) ∧
    ((z, gcConst 2) ∈ gcConstEdges ↔ z = gcConst 1) := by
  simp only [gcConstEdges, elem0Edges, elem1Edges, elem2Edges, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false, Prod.mk.injEq, gcConst]
  grind

theorem gcConstEdges_in1 (z : ℕ) :
    ((z, gcConst 3) ∈ gcConstEdges ↔ z = gcConst 5 ∨ z = gcConst 2) ∧
    ((z, gcConst 4) ∈ gcConstEdges ↔ z = gcConst 3) ∧
    ((z, gcConst 5) ∈ gcConstEdges ↔ z = gcConst 4) := by
  simp only [gcConstEdges, elem0Edges, elem1Edges, elem2Edges, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false, Prod.mk.injEq, gcConst]
  grind

theorem gcConstEdges_in2 (z : ℕ) :
    ((z, gcConst 6) ∈ gcConstEdges ↔ z = gcConst 8 ∨ z = gcConst 5 ∨ z = gcConst 14) ∧
    ((z, gcConst 7) ∈ gcConstEdges ↔ z = gcConst 6) ∧
    ((z, gcConst 8) ∈ gcConstEdges ↔ z = gcConst 7) := by
  simp only [gcConstEdges, elem0Edges, elem1Edges, elem2Edges, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false, Prod.mk.injEq, gcConst]
  grind

theorem gcConstEdges_in3 (z : ℕ) :
    ((z, gcConst 9) ∈ gcConstEdges ↔ z = gcConst 11 ∨ z = gcConst 8) ∧
    ((z, gcConst 10) ∈ gcConstEdges ↔ z = gcConst 9) ∧
    ((z, gcConst 11) ∈ gcConstEdges ↔ z = gcConst 10) := by
  simp only [gcConstEdges, elem0Edges, elem1Edges, elem2Edges, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false, Prod.mk.injEq, gcConst]
  grind

theorem gcConstEdges_in4 (z : ℕ) :
    ((z, gcConst 12) ∈ gcConstEdges ↔ z = gcConst 14 ∨ z = gcConst 11) ∧
    ((z, gcConst 13) ∈ gcConstEdges ↔ z = gcConst 12) ∧
    ((z, gcConst 14) ∈ gcConstEdges ↔ z = gcConst 13) := by
  simp only [gcConstEdges, elem0Edges, elem1Edges, elem2Edges, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false, Prod.mk.injEq, gcConst]
  grind

theorem gcGateEdges_constHalf_in (i1 i2 o idx z : ℕ) :
    ((z, gcGate idx 0) ∈ gcGateEdges ⟨.constHalf, i1, i2, o⟩ idx ↔ z = gcNode o) ∧
    ((z, gcGate idx 1) ∈ gcGateEdges ⟨.constHalf, i1, i2, o⟩ idx ↔ z = gcGate idx 0) ∧
    ((z, gcNode o) ∈ gcGateEdges ⟨.constHalf, i1, i2, o⟩ idx ↔ z = gcGate idx 1) := by
  simp only [gcGateEdges, elem0Edges, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq,
    gcGate, gcNode]
  grind

theorem gcGateEdges_mulHalf_a (i1 i2 o idx z : ℕ) :
    ((z, gcGate idx 0) ∈ gcGateEdges ⟨.mulHalf, i1, i2, o⟩ idx ↔
      z = gcGate idx 2 ∨ z = gcNode i1) ∧
    ((z, gcGate idx 1) ∈ gcGateEdges ⟨.mulHalf, i1, i2, o⟩ idx ↔ z = gcGate idx 0) ∧
    ((z, gcGate idx 2) ∈ gcGateEdges ⟨.mulHalf, i1, i2, o⟩ idx ↔ z = gcGate idx 1) := by
  simp only [gcGateEdges, elem1Edges, elem2Edges, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false, Prod.mk.injEq, gcGate, gcNode]
  grind

theorem gcGateEdges_mulHalf_b (i1 i2 o idx z : ℕ) :
    ((z, gcGate idx 3) ∈ gcGateEdges ⟨.mulHalf, i1, i2, o⟩ idx ↔
      z = gcGate idx 5 ∨ z = gcGate idx 2 ∨ z = gcNode o) ∧
    ((z, gcGate idx 4) ∈ gcGateEdges ⟨.mulHalf, i1, i2, o⟩ idx ↔ z = gcGate idx 3) ∧
    ((z, gcGate idx 5) ∈ gcGateEdges ⟨.mulHalf, i1, i2, o⟩ idx ↔ z = gcGate idx 4) := by
  simp only [gcGateEdges, elem1Edges, elem2Edges, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false, Prod.mk.injEq, gcGate, gcNode]
  grind

theorem gcGateEdges_mulHalf_c (i1 i2 o idx z : ℕ) :
    ((z, gcGate idx 6) ∈ gcGateEdges ⟨.mulHalf, i1, i2, o⟩ idx ↔
      z = gcGate idx 8 ∨ z = gcGate idx 5) ∧
    ((z, gcGate idx 7) ∈ gcGateEdges ⟨.mulHalf, i1, i2, o⟩ idx ↔ z = gcGate idx 6) ∧
    ((z, gcGate idx 8) ∈ gcGateEdges ⟨.mulHalf, i1, i2, o⟩ idx ↔ z = gcGate idx 7) := by
  simp only [gcGateEdges, elem1Edges, elem2Edges, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false, Prod.mk.injEq, gcGate, gcNode]
  grind

theorem gcGateEdges_mulHalf_d (i1 i2 o idx z : ℕ) :
    ((z, gcGate idx 9) ∈ gcGateEdges ⟨.mulHalf, i1, i2, o⟩ idx ↔
      z = gcNode o ∨ z = gcGate idx 8) ∧
    ((z, gcGate idx 10) ∈ gcGateEdges ⟨.mulHalf, i1, i2, o⟩ idx ↔ z = gcGate idx 9) ∧
    ((z, gcNode o) ∈ gcGateEdges ⟨.mulHalf, i1, i2, o⟩ idx ↔ z = gcGate idx 10) := by
  simp only [gcGateEdges, elem1Edges, elem2Edges, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false, Prod.mk.injEq, gcGate, gcNode]
  grind (splits := 30)

theorem gcGateEdges_copy_a (i1 i2 o idx z : ℕ) :
    ((z, gcGate idx 0) ∈ gcGateEdges ⟨.copy, i1, i2, o⟩ idx ↔
      z = gcGate idx 2 ∨ z = gcNode i1) ∧
    ((z, gcGate idx 1) ∈ gcGateEdges ⟨.copy, i1, i2, o⟩ idx ↔ z = gcGate idx 0) ∧
    ((z, gcGate idx 2) ∈ gcGateEdges ⟨.copy, i1, i2, o⟩ idx ↔ z = gcGate idx 1) := by
  simp only [gcGateEdges, elem1Edges, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    Prod.mk.injEq, gcGate, gcNode]
  grind

theorem gcGateEdges_copy_b (i1 i2 o idx z : ℕ) :
    ((z, gcGate idx 3) ∈ gcGateEdges ⟨.copy, i1, i2, o⟩ idx ↔ z = gcNode o ∨ z = gcGate idx 2) ∧
    ((z, gcGate idx 4) ∈ gcGateEdges ⟨.copy, i1, i2, o⟩ idx ↔ z = gcGate idx 3) ∧
    ((z, gcNode o) ∈ gcGateEdges ⟨.copy, i1, i2, o⟩ idx ↔ z = gcGate idx 4) := by
  simp only [gcGateEdges, elem1Edges, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    Prod.mk.injEq, gcGate, gcNode]
  grind

theorem gcGateEdges_add_a (i1 i2 o idx z : ℕ) :
    ((z, gcGate idx 0) ∈ gcGateEdges ⟨.add, i1, i2, o⟩ idx ↔
      z = gcGate idx 2 ∨ z = gcNode i2) ∧
    ((z, gcGate idx 1) ∈ gcGateEdges ⟨.add, i1, i2, o⟩ idx ↔ z = gcGate idx 0) ∧
    ((z, gcGate idx 2) ∈ gcGateEdges ⟨.add, i1, i2, o⟩ idx ↔ z = gcGate idx 1) := by
  simp only [gcGateEdges, elem1Edges, elem2Edges, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false, Prod.mk.injEq, gcGate, gcNode]
  grind

theorem gcGateEdges_add_b (i1 i2 o idx z : ℕ) :
    ((z, gcGate idx 3) ∈ gcGateEdges ⟨.add, i1, i2, o⟩ idx ↔
      z = gcGate idx 5 ∨ z = gcGate idx 2) ∧
    ((z, gcGate idx 4) ∈ gcGateEdges ⟨.add, i1, i2, o⟩ idx ↔ z = gcGate idx 3) ∧
    ((z, gcGate idx 5) ∈ gcGateEdges ⟨.add, i1, i2, o⟩ idx ↔ z = gcGate idx 4) := by
  simp only [gcGateEdges, elem1Edges, elem2Edges, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false, Prod.mk.injEq, gcGate, gcNode]
  grind

theorem gcGateEdges_add_c (i1 i2 o idx z : ℕ) :
    ((z, gcGate idx 6) ∈ gcGateEdges ⟨.add, i1, i2, o⟩ idx ↔
      z = gcGate idx 8 ∨ z = gcNode i1 ∨ z = gcGate idx 5) ∧
    ((z, gcGate idx 7) ∈ gcGateEdges ⟨.add, i1, i2, o⟩ idx ↔ z = gcGate idx 6) ∧
    ((z, gcGate idx 8) ∈ gcGateEdges ⟨.add, i1, i2, o⟩ idx ↔ z = gcGate idx 7) := by
  simp only [gcGateEdges, elem1Edges, elem2Edges, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false, Prod.mk.injEq, gcGate, gcNode]
  grind

theorem gcGateEdges_add_d (i1 i2 o idx z : ℕ) :
    ((z, gcGate idx 9) ∈ gcGateEdges ⟨.add, i1, i2, o⟩ idx ↔ z = gcNode o ∨ z = gcGate idx 8) ∧
    ((z, gcGate idx 10) ∈ gcGateEdges ⟨.add, i1, i2, o⟩ idx ↔ z = gcGate idx 9) ∧
    ((z, gcNode o) ∈ gcGateEdges ⟨.add, i1, i2, o⟩ idx ↔ z = gcGate idx 10) := by
  simp only [gcGateEdges, elem1Edges, elem2Edges, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false, Prod.mk.injEq, gcGate, gcNode]
  grind (splits := 30)

theorem gcGateEdges_sub_a (i1 i2 o idx z : ℕ) :
    ((z, gcGate idx 0) ∈ gcGateEdges ⟨.sub, i1, i2, o⟩ idx ↔
      z = gcGate idx 2 ∨ z = gcNode i2) ∧
    ((z, gcGate idx 1) ∈ gcGateEdges ⟨.sub, i1, i2, o⟩ idx ↔ z = gcGate idx 0) ∧
    ((z, gcGate idx 2) ∈ gcGateEdges ⟨.sub, i1, i2, o⟩ idx ↔ z = gcGate idx 1) := by
  simp only [gcGateEdges, elem1Edges, elem2Edges, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false, Prod.mk.injEq, gcGate, gcNode]
  grind

theorem gcGateEdges_sub_b (i1 i2 o idx z : ℕ) :
    ((z, gcGate idx 3) ∈ gcGateEdges ⟨.sub, i1, i2, o⟩ idx ↔
      z = gcGate idx 5 ∨ z = gcGate idx 2) ∧
    ((z, gcGate idx 4) ∈ gcGateEdges ⟨.sub, i1, i2, o⟩ idx ↔ z = gcGate idx 3) ∧
    ((z, gcGate idx 5) ∈ gcGateEdges ⟨.sub, i1, i2, o⟩ idx ↔ z = gcGate idx 4) := by
  simp only [gcGateEdges, elem1Edges, elem2Edges, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false, Prod.mk.injEq, gcGate, gcNode]
  grind

theorem gcGateEdges_sub_c (i1 i2 o idx z : ℕ) :
    ((z, gcGate idx 6) ∈ gcGateEdges ⟨.sub, i1, i2, o⟩ idx ↔
      z = gcGate idx 8 ∨ z = gcNode i1) ∧
    ((z, gcGate idx 7) ∈ gcGateEdges ⟨.sub, i1, i2, o⟩ idx ↔ z = gcGate idx 6) ∧
    ((z, gcGate idx 8) ∈ gcGateEdges ⟨.sub, i1, i2, o⟩ idx ↔ z = gcGate idx 7) := by
  simp only [gcGateEdges, elem1Edges, elem2Edges, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false, Prod.mk.injEq, gcGate, gcNode]
  grind

theorem gcGateEdges_sub_d (i1 i2 o idx z : ℕ) :
    ((z, gcGate idx 9) ∈ gcGateEdges ⟨.sub, i1, i2, o⟩ idx ↔
      z = gcNode o ∨ z = gcGate idx 5 ∨ z = gcGate idx 8) ∧
    ((z, gcGate idx 10) ∈ gcGateEdges ⟨.sub, i1, i2, o⟩ idx ↔ z = gcGate idx 9) ∧
    ((z, gcNode o) ∈ gcGateEdges ⟨.sub, i1, i2, o⟩ idx ↔ z = gcGate idx 10) := by
  simp only [gcGateEdges, elem1Edges, elem2Edges, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false, Prod.mk.injEq, gcGate, gcNode]
  grind (splits := 30)

theorem gcGateEdges_cmp_a (i1 i2 o idx z : ℕ) :
    ((z, gcGate idx 0) ∈ gcGateEdges ⟨.cmp, i1, i2, o⟩ idx ↔
      z = gcGate idx 2 ∨ z = gcNode i2) ∧
    ((z, gcGate idx 1) ∈ gcGateEdges ⟨.cmp, i1, i2, o⟩ idx ↔ z = gcGate idx 0) ∧
    ((z, gcGate idx 2) ∈ gcGateEdges ⟨.cmp, i1, i2, o⟩ idx ↔ z = gcGate idx 1) ∧
    ((z, gcGate idx 3) ∈ gcGateEdges ⟨.cmp, i1, i2, o⟩ idx ↔
      z = gcNode i1 ∨ z = gcGate idx 2) := by
  simp only [gcGateEdges, elem1Edges, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    Prod.mk.injEq, gcGate, gcNode]
  grind

theorem gcGateEdges_cmp_b (i1 i2 o idx z : ℕ) :
    ((z, gcGate idx 4) ∈ gcGateEdges ⟨.cmp, i1, i2, o⟩ idx ↔
      z = gcGate idx 6 ∨ z = gcGate idx 3) ∧
    ((z, gcGate idx 5) ∈ gcGateEdges ⟨.cmp, i1, i2, o⟩ idx ↔ z = gcGate idx 4) ∧
    ((z, gcGate idx 6) ∈ gcGateEdges ⟨.cmp, i1, i2, o⟩ idx ↔ z = gcGate idx 5) := by
  simp only [gcGateEdges, elem1Edges, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    Prod.mk.injEq, gcGate, gcNode]
  grind

theorem gcGateEdges_cmp_c (i1 i2 o idx z : ℕ) :
    ((z, gcGate idx 7) ∈ gcGateEdges ⟨.cmp, i1, i2, o⟩ idx ↔ z = gcNode o ∨ z = gcGate idx 6) ∧
    ((z, gcGate idx 8) ∈ gcGateEdges ⟨.cmp, i1, i2, o⟩ idx ↔ z = gcGate idx 7) ∧
    ((z, gcNode o) ∈ gcGateEdges ⟨.cmp, i1, i2, o⟩ idx ↔ z = gcGate idx 8) := by
  simp only [gcGateEdges, elem1Edges, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    Prod.mk.injEq, gcGate, gcNode]
  grind (splits := 30)

theorem gcGateEdges_andGate_a (i1 i2 o idx z : ℕ) :
    ((z, gcGate idx 0) ∈ gcGateEdges ⟨.andGate, i1, i2, o⟩ idx ↔
      z = gcGate idx 2 ∨ z = gcNode i1) ∧
    ((z, gcGate idx 1) ∈ gcGateEdges ⟨.andGate, i1, i2, o⟩ idx ↔ z = gcGate idx 0) ∧
    ((z, gcGate idx 2) ∈ gcGateEdges ⟨.andGate, i1, i2, o⟩ idx ↔ z = gcGate idx 1) ∧
    ((z, gcGate idx 3) ∈ gcGateEdges ⟨.andGate, i1, i2, o⟩ idx ↔
      z = gcConst 14 ∨ z = gcGate idx 2) := by
  simp only [gcGateEdges, elem1Edges, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    Prod.mk.injEq, gcGate, gcNode, gcConst]
  grind

theorem gcGateEdges_andGate_b (i1 i2 o idx z : ℕ) :
    ((z, gcGate idx 4) ∈ gcGateEdges ⟨.andGate, i1, i2, o⟩ idx ↔
      z = gcGate idx 6 ∨ z = gcNode i2) ∧
    ((z, gcGate idx 5) ∈ gcGateEdges ⟨.andGate, i1, i2, o⟩ idx ↔ z = gcGate idx 4) ∧
    ((z, gcGate idx 6) ∈ gcGateEdges ⟨.andGate, i1, i2, o⟩ idx ↔ z = gcGate idx 5) ∧
    ((z, gcGate idx 7) ∈ gcGateEdges ⟨.andGate, i1, i2, o⟩ idx ↔
      z = gcConst 14 ∨ z = gcGate idx 6) := by
  simp only [gcGateEdges, elem1Edges, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    Prod.mk.injEq, gcGate, gcNode, gcConst]
  grind

theorem gcGateEdges_andGate_mid (i1 i2 o idx z : ℕ) :
    ((z, gcGate idx 8) ∈ gcGateEdges ⟨.andGate, i1, i2, o⟩ idx ↔ z = gcGate idx 3) ∧
    ((z, gcGate idx 9) ∈ gcGateEdges ⟨.andGate, i1, i2, o⟩ idx ↔ z = gcGate idx 7) ∧
    ((z, gcGate idx 10) ∈ gcGateEdges ⟨.andGate, i1, i2, o⟩ idx ↔
      z = gcGate idx 8 ∨ z = gcGate idx 9) := by
  simp only [gcGateEdges, elem1Edges, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    Prod.mk.injEq, gcGate, gcNode, gcConst]
  grind

theorem gcGateEdges_andGate_c (i1 i2 o idx z : ℕ) :
    ((z, gcGate idx 11) ∈ gcGateEdges ⟨.andGate, i1, i2, o⟩ idx ↔
      z = gcGate idx 13 ∨ z = gcGate idx 10) ∧
    ((z, gcGate idx 12) ∈ gcGateEdges ⟨.andGate, i1, i2, o⟩ idx ↔ z = gcGate idx 11) ∧
    ((z, gcGate idx 13) ∈ gcGateEdges ⟨.andGate, i1, i2, o⟩ idx ↔ z = gcGate idx 12) := by
  simp only [gcGateEdges, elem1Edges, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    Prod.mk.injEq, gcGate, gcNode, gcConst]
  grind

theorem gcGateEdges_andGate_d (i1 i2 o idx z : ℕ) :
    ((z, gcGate idx 14) ∈ gcGateEdges ⟨.andGate, i1, i2, o⟩ idx ↔
      z = gcNode o ∨ z = gcGate idx 13) ∧
    ((z, gcGate idx 15) ∈ gcGateEdges ⟨.andGate, i1, i2, o⟩ idx ↔ z = gcGate idx 14) ∧
    ((z, gcNode o) ∈ gcGateEdges ⟨.andGate, i1, i2, o⟩ idx ↔ z = gcGate idx 15) := by
  simp only [gcGateEdges, elem1Edges, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    Prod.mk.injEq, gcGate, gcNode, gcConst]
  grind (splits := 30)

theorem gcGateEdges_orGate_a (i1 i2 o idx z : ℕ) :
    ((z, gcGate idx 0) ∈ gcGateEdges ⟨.orGate, i1, i2, o⟩ idx ↔
      z = gcGate idx 2 ∨ z = gcNode i1) ∧
    ((z, gcGate idx 1) ∈ gcGateEdges ⟨.orGate, i1, i2, o⟩ idx ↔ z = gcGate idx 0) ∧
    ((z, gcGate idx 2) ∈ gcGateEdges ⟨.orGate, i1, i2, o⟩ idx ↔ z = gcGate idx 1) ∧
    ((z, gcGate idx 3) ∈ gcGateEdges ⟨.orGate, i1, i2, o⟩ idx ↔
      z = gcConst 14 ∨ z = gcGate idx 2) := by
  simp only [gcGateEdges, elem1Edges, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    Prod.mk.injEq, gcGate, gcNode, gcConst]
  grind

theorem gcGateEdges_orGate_b (i1 i2 o idx z : ℕ) :
    ((z, gcGate idx 4) ∈ gcGateEdges ⟨.orGate, i1, i2, o⟩ idx ↔
      z = gcGate idx 6 ∨ z = gcNode i2) ∧
    ((z, gcGate idx 5) ∈ gcGateEdges ⟨.orGate, i1, i2, o⟩ idx ↔ z = gcGate idx 4) ∧
    ((z, gcGate idx 6) ∈ gcGateEdges ⟨.orGate, i1, i2, o⟩ idx ↔ z = gcGate idx 5) ∧
    ((z, gcGate idx 7) ∈ gcGateEdges ⟨.orGate, i1, i2, o⟩ idx ↔
      z = gcConst 14 ∨ z = gcGate idx 6) := by
  simp only [gcGateEdges, elem1Edges, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    Prod.mk.injEq, gcGate, gcNode, gcConst]
  grind

theorem gcGateEdges_orGate_mid (i1 i2 o idx z : ℕ) :
    ((z, gcGate idx 8) ∈ gcGateEdges ⟨.orGate, i1, i2, o⟩ idx ↔
      z = gcGate idx 3 ∨ z = gcGate idx 7) ∧
    ((z, gcGate idx 9) ∈ gcGateEdges ⟨.orGate, i1, i2, o⟩ idx ↔ z = gcGate idx 8) := by
  simp only [gcGateEdges, elem1Edges, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    Prod.mk.injEq, gcGate, gcNode, gcConst]
  grind

theorem gcGateEdges_orGate_c (i1 i2 o idx z : ℕ) :
    ((z, gcGate idx 10) ∈ gcGateEdges ⟨.orGate, i1, i2, o⟩ idx ↔
      z = gcGate idx 12 ∨ z = gcGate idx 9) ∧
    ((z, gcGate idx 11) ∈ gcGateEdges ⟨.orGate, i1, i2, o⟩ idx ↔ z = gcGate idx 10) ∧
    ((z, gcGate idx 12) ∈ gcGateEdges ⟨.orGate, i1, i2, o⟩ idx ↔ z = gcGate idx 11) := by
  simp only [gcGateEdges, elem1Edges, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    Prod.mk.injEq, gcGate, gcNode, gcConst]
  grind

theorem gcGateEdges_orGate_d (i1 i2 o idx z : ℕ) :
    ((z, gcGate idx 13) ∈ gcGateEdges ⟨.orGate, i1, i2, o⟩ idx ↔
      z = gcNode o ∨ z = gcGate idx 12) ∧
    ((z, gcGate idx 14) ∈ gcGateEdges ⟨.orGate, i1, i2, o⟩ idx ↔ z = gcGate idx 13) ∧
    ((z, gcNode o) ∈ gcGateEdges ⟨.orGate, i1, i2, o⟩ idx ↔ z = gcGate idx 14) := by
  simp only [gcGateEdges, elem1Edges, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    Prod.mk.injEq, gcGate, gcNode, gcConst]
  grind (splits := 30)

theorem gcGateEdges_notGate_a (i1 i2 o idx z : ℕ) :
    ((z, gcGate idx 0) ∈ gcGateEdges ⟨.notGate, i1, i2, o⟩ idx ↔
      z = gcGate idx 2 ∨ z = gcNode i1) ∧
    ((z, gcGate idx 1) ∈ gcGateEdges ⟨.notGate, i1, i2, o⟩ idx ↔ z = gcGate idx 0) ∧
    ((z, gcGate idx 2) ∈ gcGateEdges ⟨.notGate, i1, i2, o⟩ idx ↔ z = gcGate idx 1) ∧
    ((z, gcGate idx 3) ∈ gcGateEdges ⟨.notGate, i1, i2, o⟩ idx ↔
      z = gcConst 14 ∨ z = gcGate idx 2) ∧
    ((z, gcGate idx 4) ∈ gcGateEdges ⟨.notGate, i1, i2, o⟩ idx ↔ z = gcGate idx 3) := by
  simp only [gcGateEdges, elem1Edges, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    Prod.mk.injEq, gcGate, gcNode, gcConst]
  grind

theorem gcGateEdges_notGate_b (i1 i2 o idx z : ℕ) :
    ((z, gcGate idx 5) ∈ gcGateEdges ⟨.notGate, i1, i2, o⟩ idx ↔
      z = gcGate idx 7 ∨ z = gcGate idx 4) ∧
    ((z, gcGate idx 6) ∈ gcGateEdges ⟨.notGate, i1, i2, o⟩ idx ↔ z = gcGate idx 5) ∧
    ((z, gcGate idx 7) ∈ gcGateEdges ⟨.notGate, i1, i2, o⟩ idx ↔ z = gcGate idx 6) := by
  simp only [gcGateEdges, elem1Edges, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    Prod.mk.injEq, gcGate, gcNode, gcConst]
  grind

theorem gcGateEdges_notGate_c (i1 i2 o idx z : ℕ) :
    ((z, gcGate idx 8) ∈ gcGateEdges ⟨.notGate, i1, i2, o⟩ idx ↔ z = gcNode o ∨ z = gcGate idx 7) ∧
    ((z, gcGate idx 9) ∈ gcGateEdges ⟨.notGate, i1, i2, o⟩ idx ↔ z = gcGate idx 8) ∧
    ((z, gcNode o) ∈ gcGateEdges ⟨.notGate, i1, i2, o⟩ idx ↔ z = gcGate idx 9) := by
  simp only [gcGateEdges, elem1Edges, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    Prod.mk.injEq, gcGate, gcNode, gcConst]
  grind (splits := 30)

end Papers.arxiv_2106_00718
