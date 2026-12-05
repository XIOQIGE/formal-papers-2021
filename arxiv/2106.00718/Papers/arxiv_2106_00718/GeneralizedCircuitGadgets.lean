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

public import Papers.arxiv_2106_00718.Defs
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Rat

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-!
# Generalized Circuits and Threshold-Game Gadgets (`arXiv:2106.00718`, Section 4.2 & Appendix A.2)

This file formalizes generalized circuits (Definitions 4.5–4.6) and proves soundness of the
elementary threshold-game gadget (`Lemma A.3`), the clamping lemma (`main.tex:1234-1242`), the
12-node HALF gate (`Lemma A.4`, together with a compiling counterexample to the literal `max` typo
and the sharp `min` repair), and all 9 arithmetic, comparison, and error-resilient logic gadgets
used in the reduction from `ε`-`GCIRCUIT` to threshold games (`Theorem 4.7 / A.2`).

## Main definitions

* `Papers.arxiv_2106_00718.GCircuitGateType`, `GCircuitGate`, `GCircuitInstance`: generalized
  circuits over the 9 gate types `{G_{1/2}, G_{×1/2}, G_=, G_+, G_-, G_<, G_∧, G_∨, G_¬}`.
* `Papers.arxiv_2106_00718.encGCircuit`: canonical polynomial-time encoding of generalized
  circuits (unary node count + framed gate list).
* `Papers.arxiv_2106_00718.IsApproxGCircuitSol`: `ε`-approximate generalized-circuit assignment
  (Table 1, with the repaired `1/2 ± ε` output range for `G_∨` matching Appendix A.2).
* `Papers.arxiv_2106_00718.clampThresholdEq`: `[0, 1/2 + ε] ∪ {1}` threshold-strategy clamping.

## Main results

* `Papers.arxiv_2106_00718.clampThresholdEq_isApproxThresholdEq`: strategy clamping preserves
  `ε`-approximate threshold equilibria (`main.tex:1234-1242`).
* `Papers.arxiv_2106_00718.elementaryGadget_sound`: **Lemma A.3**.
* `Papers.arxiv_2106_00718.counterexample_halfGadget_max_typo` and `halfGadget_sound`:
  **Lemma A.4**, refuting the literal `max` typo and proving the sharp
  `min` bound `|x v - (1/2) * min (x v₁) (1/2)| ≤ 4ε`.
* `Papers.arxiv_2106_00718.copyGadget_sound`, `addGadget_sound`, `subGadget_sound`,
  `compareGadget_sound`, `transformHalfToOne_sound`, `orGadget_sound`, `notGadget_sound`,
  `andGadget_sound`: soundness of all 9 generalized-circuit gadgets for `0 < ε ≤ 1/100`.

## References

* Christos Papadimitriou and Binghui Peng, *Public Goods Games in Directed Networks*,
  arXiv:2106.00718 (EC '21), Section 4.2 and Appendix A.2.
-/

public section

namespace Papers.arxiv_2106_00718

open Turing.MultiTapeTM

/-! ### Generalized Circuits (Definitions 4.5 & 4.6, Table 1) -/

/-- The 9 gate types of a generalized circuit (`main.tex:690, 697, Table 1`), with `ξ = 1/2` fixed
as in Definition 4.6. -/
inductive GCircuitGateType where
  /-- Constant gate `G_{1/2}(v)`: `x[v] = 1/2 ± ε`. -/
  | constHalf
  /-- Halving gate `G_{×1/2}(v₁; v)`: `x[v] = (1/2) x[v₁] ± ε`. -/
  | mulHalf
  /-- Copy gate `G_=(v₁; v)`: `x[v] = x[v₁] ± ε`. -/
  | copy
  /-- Truncated addition `G_+(v₁, v₂; v)`: `x[v] = min(x[v₁] + x[v₂], 1/2) ± ε`. -/
  | add
  /-- Truncated subtraction `G_-(v₁, v₂; v)`: `x[v] = max(x[v₁] - x[v₂], 0) ± ε`. -/
  | sub
  /-- Comparison gate `G_<(v₁, v₂; v)`. -/
  | cmp
  /-- Logical AND gate `G_∧(v₁, v₂; v)` on `{0, 1/2}`. -/
  | andGate
  /-- Logical OR gate `G_∨(v₁, v₂; v)` on `{0, 1/2}`. -/
  | orGate
  /-- Logical NOT gate `G_¬(v₁; v)` on `{0, 1/2}`. -/
  | notGate
  deriving DecidableEq, Repr

namespace GCircuitGateType

/-- Numeric tag `0..8` of a generalized-circuit gate type. -/
@[expose] def toNat : GCircuitGateType → ℕ
  | .constHalf => 0
  | .mulHalf => 1
  | .copy => 2
  | .add => 3
  | .sub => 4
  | .cmp => 5
  | .andGate => 6
  | .orGate => 7
  | .notGate => 8

theorem toNat_injective : Function.Injective toNat := by
  intro a b h
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

/-- Whether a gate type reads its first input node `in1`. -/
@[expose] def usesIn1 : GCircuitGateType → Bool
  | .constHalf => false
  | _ => true

/-- Whether a gate type reads its second input node `in2`. -/
@[expose] def usesIn2 : GCircuitGateType → Bool
  | .add | .sub | .cmp | .andGate | .orGate => true
  | _ => false

end GCircuitGateType

/-- Canonical encoding of `GCircuitGateType` via its numeric tag `0..8`. -/
@[expose] def encGCircuitGateType : GCircuitGateType ↪ List Bool :=
  ⟨fun k ↦ encNat k.toNat, encNat.injective.comp GCircuitGateType.toNat_injective⟩

/-- A single gate `(kind, in1, in2, out)` of a generalized circuit (Definition 4.5). Unused input
slots are ignored when `usesIn1`/`usesIn2` is `false`. -/
@[ext]
structure GCircuitGate where
  /-- Gate type. -/
  kind : GCircuitGateType
  /-- First input node index (ignored for `constHalf`). -/
  in1 : ℕ
  /-- Second input node index (ignored for unary/nullary gates). -/
  in2 : ℕ
  /-- Output node index. -/
  out : ℕ
  deriving DecidableEq, Repr

/-- Canonical bitstring encoding of a generalized-circuit gate. -/
enc_structure encGCircuitGate : GCircuitGate where
  kind : encGCircuitGateType,
  in1 : encNat,
  in2 : encNat,
  out : encNat

/-- A generalized circuit `(V, T)` with vertex set `{0, ..., numNodes - 1}` and gate list `gates`
(Definition 4.5). -/
@[ext]
structure GCircuitInstance where
  /-- Number of circuit nodes `|V|`. -/
  numNodes : ℕ
  /-- Collection `T` of gates. -/
  gates : List GCircuitGate
  deriving DecidableEq, Repr

/-- Canonical encoding of a generalized circuit (unary node count so graph construction is linear
in the encoded size, plus framed list of gates). -/
enc_structure encGCircuit : GCircuitInstance where
  numNodes : encUnary,
  gates : (encList encGCircuitGate)

/-- Well-formedness of a generalized circuit (Definition 4.5): all referenced nodes lie in
`{0, ..., numNodes - 1}` and every node is the output of at most one gate. -/
@[expose] def GCircuitInstance.WellFormed (C : GCircuitInstance) : Prop :=
  (∀ g ∈ C.gates, g.out < C.numNodes ∧
    (g.kind.usesIn1 = true → g.in1 < C.numNodes) ∧
    (g.kind.usesIn2 = true → g.in2 < C.numNodes)) ∧
  (C.gates.map GCircuitGate.out).Nodup

theorem GCircuitInstance.wellFormed_iff (C : GCircuitInstance) :
    C.WellFormed ↔
      (∀ g ∈ C.gates, g.out < C.numNodes ∧
        (g.kind.usesIn1 = true → g.in1 < C.numNodes) ∧
        (g.kind.usesIn2 = true → g.in2 < C.numNodes)) ∧
      (C.gates.map GCircuitGate.out).Nodup :=
  Iff.rfl

/-- **Definition 4.6 / Table 1 (`\label{def:generelized-circuit1}`, `main.tex:698-731`)**:
An assignment `x : ℕ → ℝ` satisfies a single gate `g` to accuracy `ε` (with `G_∨` outputting
`1/2 ± ε` when true, matching Appendix A.2 `main.tex:1488`). -/
@[expose] def GateSatisfied (ε : ℝ) (x : ℕ → ℝ) (g : GCircuitGate) : Prop :=
  match g.kind with
  | .constHalf => |x g.out - 1 / 2| ≤ ε
  | .mulHalf => |x g.out - (1 / 2) * x g.in1| ≤ ε
  | .copy => |x g.out - x g.in1| ≤ ε
  | .add => |x g.out - min (x g.in1 + x g.in2) (1 / 2)| ≤ ε
  | .sub => |x g.out - max (x g.in1 - x g.in2) 0| ≤ ε
  | .cmp =>
      (x g.in1 < x g.in2 - ε → |x g.out - 1 / 2| ≤ ε) ∧
      (x g.in2 + ε < x g.in1 → |x g.out| ≤ ε)
  | .andGate =>
      ((|x g.in1 - 1 / 2| ≤ ε ∧ |x g.in2 - 1 / 2| ≤ ε) → |x g.out - 1 / 2| ≤ ε) ∧
      ((|x g.in1| ≤ ε ∨ |x g.in2| ≤ ε) → |x g.out| ≤ ε)
  | .orGate =>
      ((|x g.in1 - 1 / 2| ≤ ε ∨ |x g.in2 - 1 / 2| ≤ ε) → |x g.out - 1 / 2| ≤ ε) ∧
      ((|x g.in1| ≤ ε ∧ |x g.in2| ≤ ε) → |x g.out| ≤ ε)
  | .notGate =>
      (|x g.in1| ≤ ε → |x g.out - 1 / 2| ≤ ε) ∧
      (|x g.in1 - 1 / 2| ≤ ε → |x g.out| ≤ ε)

theorem gateSatisfied_constHalf (ε : ℝ) (x : ℕ → ℝ) (i1 i2 o : ℕ) :
    GateSatisfied ε x ⟨.constHalf, i1, i2, o⟩ ↔ |x o - 1 / 2| ≤ ε := Iff.rfl

theorem gateSatisfied_mulHalf (ε : ℝ) (x : ℕ → ℝ) (i1 i2 o : ℕ) :
    GateSatisfied ε x ⟨.mulHalf, i1, i2, o⟩ ↔ |x o - (1 / 2) * x i1| ≤ ε := Iff.rfl

theorem gateSatisfied_copy (ε : ℝ) (x : ℕ → ℝ) (i1 i2 o : ℕ) :
    GateSatisfied ε x ⟨.copy, i1, i2, o⟩ ↔ |x o - x i1| ≤ ε := Iff.rfl

theorem gateSatisfied_add (ε : ℝ) (x : ℕ → ℝ) (i1 i2 o : ℕ) :
    GateSatisfied ε x ⟨.add, i1, i2, o⟩ ↔ |x o - min (x i1 + x i2) (1 / 2)| ≤ ε := Iff.rfl

theorem gateSatisfied_sub (ε : ℝ) (x : ℕ → ℝ) (i1 i2 o : ℕ) :
    GateSatisfied ε x ⟨.sub, i1, i2, o⟩ ↔ |x o - max (x i1 - x i2) 0| ≤ ε := Iff.rfl

theorem gateSatisfied_cmp (ε : ℝ) (x : ℕ → ℝ) (i1 i2 o : ℕ) :
    GateSatisfied ε x ⟨.cmp, i1, i2, o⟩ ↔
      (x i1 < x i2 - ε → |x o - 1 / 2| ≤ ε) ∧ (x i2 + ε < x i1 → |x o| ≤ ε) := Iff.rfl

theorem gateSatisfied_andGate (ε : ℝ) (x : ℕ → ℝ) (i1 i2 o : ℕ) :
    GateSatisfied ε x ⟨.andGate, i1, i2, o⟩ ↔
      ((|x i1 - 1 / 2| ≤ ε ∧ |x i2 - 1 / 2| ≤ ε) → |x o - 1 / 2| ≤ ε) ∧
      ((|x i1| ≤ ε ∨ |x i2| ≤ ε) → |x o| ≤ ε) := Iff.rfl

theorem gateSatisfied_orGate (ε : ℝ) (x : ℕ → ℝ) (i1 i2 o : ℕ) :
    GateSatisfied ε x ⟨.orGate, i1, i2, o⟩ ↔
      ((|x i1 - 1 / 2| ≤ ε ∨ |x i2 - 1 / 2| ≤ ε) → |x o - 1 / 2| ≤ ε) ∧
      ((|x i1| ≤ ε ∧ |x i2| ≤ ε) → |x o| ≤ ε) := Iff.rfl

theorem gateSatisfied_notGate (ε : ℝ) (x : ℕ → ℝ) (i1 i2 o : ℕ) :
    GateSatisfied ε x ⟨.notGate, i1, i2, o⟩ ↔
      (|x i1| ≤ ε → |x o - 1 / 2| ≤ ε) ∧ (|x i1 - 1 / 2| ≤ ε → |x o| ≤ ε) := Iff.rfl

/-- **Definition 4.6**: `x : ℕ → ℝ` is an `ε`-approximate
solution of generalized circuit `C` if `x v ∈ [0, 1]` for all `v < C.numNodes` and every gate
constraint in `C.gates` holds to accuracy `ε`. -/
@[expose] def IsApproxGCircuitSol (C : GCircuitInstance) (ε : ℝ) (x : ℕ → ℝ) : Prop :=
  (∀ v < C.numNodes, 0 ≤ x v ∧ x v ≤ 1) ∧ ∀ g ∈ C.gates, GateSatisfied ε x g

/-- Search problem `ε`-`GCIRCUIT` encoded via rational node assignments aligned with
`0, ..., C.numNodes - 1` (well-formed instances require a rational `ε`-approximate solution). -/
@[expose] def gcircuitSearch (ε : ℝ) (C : GCircuitInstance) (w : List Bool) : Prop :=
  C.WellFormed →
    ∃ xs : List ℚ, w = encList encRat xs ∧ xs.length = C.numNodes ∧
      IsApproxGCircuitSol C ε (fun v ↦ (xs.getD v 0 : ℝ))

/-! ### Clamping Lemma (`main.tex:1234-1242`) -/

section Gadgets

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Strategy clamping `x̃_i = x_i` if `x_i ≤ 1/2 + ε` and `1` otherwise (`main.tex:1235-1241`). -/
@[expose] noncomputable def clampThresholdEq (ε : ℝ) (x : V → ℝ) (i : V) : ℝ :=
  if x i ≤ 1 / 2 + ε then x i else 1

/-- Clamping preserves `ε`-approximate threshold equilibria (`t = 1/2`, `0 ≤ ε < 1/4`) and
restricts every coordinate to `[0, 1/2 + ε] ∪ {1}` (`main.tex:1234-1242`). -/
theorem clampThresholdEq_isApproxThresholdEq (G : Digraph V) [DecidableRel G.Adj] {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε4 : ε < 1 / 4) {x : V → ℝ}
    (hx : IsApproxThresholdEq G (1 / 2) ε x) :
    IsApproxThresholdEq G (1 / 2) ε (clampThresholdEq ε x) ∧
      ∀ i, clampThresholdEq ε x i ≤ 1 / 2 + ε ∨ clampThresholdEq ε x i = 1 := by
  have hle : ∀ i, x i ≤ clampThresholdEq ε x i := fun i ↦ by
    unfold clampThresholdEq
    split_ifs
    · exact le_rfl
    · exact (hx.1 i).2
  have hbox : ∀ i, 0 ≤ clampThresholdEq ε x i ∧ clampThresholdEq ε x i ≤ 1 := fun i ↦ by
    unfold clampThresholdEq
    split_ifs
    · exact hx.1 i
    · exact ⟨by norm_num, le_rfl⟩
  have hrange : ∀ i, clampThresholdEq ε x i ≤ 1 / 2 + ε ∨ clampThresholdEq ε x i = 1 := fun i ↦ by
    unfold clampThresholdEq
    split_ifs with h
    · exact Or.inl h
    · exact Or.inr rfl
  refine ⟨⟨hbox, fun i ↦ ⟨fun hgt ↦ ?_, fun hlt ↦ ?_⟩⟩, hrange⟩
  · have hgt_x : 1 / 2 + ε < inNeighborSum G x i := by
      by_contra hnot
      push Not at hnot
      have heq : inNeighborSum G (clampThresholdEq ε x) i = inNeighborSum G x i := by
        refine inNeighborSum_congr fun j hj ↦ ?_
        have hxj : x j ≤ 1 / 2 + ε := by
          have := Finset.single_le_sum (fun u _ ↦ (hx.1 u).1) hj
          change x j ≤ inNeighborSum G x i at this
          linarith
        unfold clampThresholdEq
        simp only [hxj, ↓reduceIte]
      linarith
    have hxi : x i ≤ ε := (hx.2 i).1 hgt_x
    unfold clampThresholdEq
    have hcond : x i ≤ 1 / 2 + ε := by linarith
    simp only [hcond, ↓reduceIte]
    exact hxi
  · have hsum_le : inNeighborSum G x i ≤ inNeighborSum G (clampThresholdEq ε x) i :=
      Finset.sum_le_sum fun j _ ↦ hle j
    have hxi : 1 - ε ≤ x i := (hx.2 i).2 (by linarith)
    unfold clampThresholdEq
    have hcond : ¬ x i ≤ 1 / 2 + ε := by linarith
    simp only [hcond, ↓reduceIte]
    linarith

/-! ### Lemma A.3: Elementary Gadget `G_{1/2-}` (`main.tex:1271-1286`) -/

/-- **Lemma A.3 (`\label{lem:element-gadget}`, `main.tex:1271-1286`)**:
For any finite input set `S` not containing output vertex `v` in an `ε`-approximate threshold
equilibrium (`t = 1/2`, `0 ≤ ε < 1/4`) where `inNeighbors G va = insert v S`,
`inNeighbors G vb = {va}`, and `inNeighbors G v = {vb}`, we have
`|x v - max (1/2 - ∑ u ∈ S, x u) 0| ≤ ε`. -/
theorem elementaryGadget_sound (G : Digraph V) [DecidableRel G.Adj] {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε4 : ε < 1 / 4) {x : V → ℝ}
    (hx : IsApproxThresholdEq G (1 / 2) ε x)
    {va vb v : V} {S : Finset V} (hvS : v ∉ S)
    (hva : inNeighbors G va = insert v S)
    (hvb : inNeighbors G vb = {va})
    (hv : inNeighbors G v = {vb}) :
    |x v - max (1 / 2 - ∑ u ∈ S, x u) 0| ≤ ε := by
  have hsa : inNeighborSum G x va = x v + ∑ u ∈ S, x u := by
    rw [inNeighborSum_eq_sum, hva, Finset.sum_insert hvS]
  have hsb : inNeighborSum G x vb = x va := by
    rw [inNeighborSum_eq_sum, hvb, Finset.sum_singleton]
  have hsv : inNeighborSum G x v = x vb := by
    rw [inNeighborSum_eq_sum, hv, Finset.sum_singleton]
  have hS_nn : 0 ≤ ∑ u ∈ S, x u := Finset.sum_nonneg fun u _ ↦ (hx.1 u).1
  by_cases hgt : 1 / 2 + ε < x v + ∑ u ∈ S, x u
  · have hxa : x va ≤ ε := (hx.2 va).1 (by linarith)
    have hxb : 1 - ε ≤ x vb := (hx.2 vb).2 (by linarith)
    have hxv : x v ≤ ε := (hx.2 v).1 (by linarith)
    have hsum_gt : 1 / 2 < ∑ u ∈ S, x u := by linarith
    rw [max_eq_right (by linarith)]
    exact abs_le.mpr ⟨by linarith [(hx.1 v).1], by linarith⟩
  · by_cases hlt : x v + ∑ u ∈ S, x u < 1 / 2 - ε
    · have hxa : 1 - ε ≤ x va := (hx.2 va).2 (by linarith)
      have hxb : x vb ≤ ε := (hx.2 vb).1 (by linarith)
      have hxv : 1 - ε ≤ x v := (hx.2 v).2 (by linarith)
      linarith
    · push Not at hgt hlt
      rcases le_or_gt (∑ u ∈ S, x u) (1 / 2) with hsle | hsgt
      · rw [max_eq_left (by linarith)]
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      · rw [max_eq_right (by linarith)]
        exact abs_le.mpr ⟨by linarith [(hx.1 v).1], by linarith⟩

/-- Output bound of an elementary gadget: `x v ≤ 1/2 + ε`. -/
theorem elementaryGadget_le (G : Digraph V) [DecidableRel G.Adj] {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε4 : ε < 1 / 4) {x : V → ℝ}
    (hx : IsApproxThresholdEq G (1 / 2) ε x)
    {va vb v : V} {S : Finset V} (hvS : v ∉ S)
    (hva : inNeighbors G va = insert v S)
    (hvb : inNeighbors G vb = {va})
    (hv : inNeighbors G v = {vb}) :
    x v ≤ 1 / 2 + ε := by
  have h := abs_le.mp (elementaryGadget_sound G hε0 hε4 hx hvS hva hvb hv)
  have hS_nn : 0 ≤ ∑ u ∈ S, x u := Finset.sum_nonneg fun u _ ↦ (hx.1 u).1
  have hmax : max (1 / 2 - ∑ u ∈ S, x u) 0 ≤ 1 / 2 := max_le (by linarith) (by norm_num)
  linarith

/-- Zero-input specialization (`G_{1/2}(v)`, Gadget (4)): `|x v - 1/2| ≤ ε`. -/
theorem constHalfGadget_sound (G : Digraph V) [DecidableRel G.Adj] {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε4 : ε < 1 / 4) {x : V → ℝ}
    (hx : IsApproxThresholdEq G (1 / 2) ε x)
    {va vb v : V}
    (hva : inNeighbors G va = {v}) (hvb : inNeighbors G vb = {va})
    (hv : inNeighbors G v = {vb}) :
    |x v - 1 / 2| ≤ ε := by
  have h := elementaryGadget_sound G hε0 hε4 hx (S := ∅) (Finset.notMem_empty v)
    (by simpa using hva) hvb hv
  simpa [max_eq_left (by norm_num : (0 : ℝ) ≤ 1 / 2)] using h

/-- One-input specialization (`G_{1/2-}(v₁; v)`): `|x v - max (1/2 - x v₁) 0| ≤ ε`. -/
theorem elementaryGadget1_sound (G : Digraph V) [DecidableRel G.Adj] {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε4 : ε < 1 / 4) {x : V → ℝ}
    (hx : IsApproxThresholdEq G (1 / 2) ε x)
    {v₁ va vb v : V} (hne : v ≠ v₁)
    (hva : inNeighbors G va = {v, v₁}) (hvb : inNeighbors G vb = {va})
    (hv : inNeighbors G v = {vb}) :
    |x v - max (1 / 2 - x v₁) 0| ≤ ε := by
  have h := elementaryGadget_sound G hε0 hε4 hx (S := {v₁})
    (by simp [hne]) (by simpa using hva) hvb hv
  simpa using h

/-- Two-input specialization (`G_{1/2-}(v₁, v₂; v)`): `|x v - max (1/2 - x v₁ - x v₂) 0| ≤ ε`. -/
theorem elementaryGadget2_sound (G : Digraph V) [DecidableRel G.Adj] {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε4 : ε < 1 / 4) {x : V → ℝ}
    (hx : IsApproxThresholdEq G (1 / 2) ε x)
    {v₁ v₂ va vb v : V} (h12 : v₁ ≠ v₂) (hv1 : v ≠ v₁) (hv2 : v ≠ v₂)
    (hva : inNeighbors G va = {v, v₁, v₂}) (hvb : inNeighbors G vb = {va})
    (hv : inNeighbors G v = {vb}) :
    |x v - max (1 / 2 - x v₁ - x v₂) 0| ≤ ε := by
  have h := elementaryGadget_sound G hε0 hε4 hx (S := {v₁, v₂})
    (by simp [hv1, hv2]) (by simpa using hva) hvb hv
  rw [Finset.sum_pair h12] at h
  simpa [sub_sub] using h

/-! ### Gadgets (1)–(3): COPY, ADD, SUBTRACT (`main.tex:1294-1306`) -/

private theorem abs_max_sub_max_le (a b c : ℝ) : |max a c - max b c| ≤ |a - b| := by
  rcases le_total a c with ha | ha <;> rcases le_total b c with hb | hb
  · rw [max_eq_right ha, max_eq_right hb, sub_self, abs_zero]; exact abs_nonneg _
  · rw [max_eq_right ha, max_eq_left hb, abs_of_nonpos (by linarith),
      abs_of_nonpos (by linarith)]; linarith
  · rw [max_eq_left ha, max_eq_right hb, abs_of_nonneg (by linarith),
      abs_of_nonneg (by linarith)]; linarith
  · rw [max_eq_left ha, max_eq_left hb]

private theorem max_half_sub_max_half_sub {a : ℝ} (ha : 0 ≤ a) :
    max (1 / 2 - max (1 / 2 - a) 0) 0 = min a (1 / 2) := by
  rcases le_total a (1 / 2) with h | h
  · have hm : max (1 / 2 - a) 0 = 1 / 2 - a := max_eq_left (by linarith)
    rw [hm, min_eq_left h, show 1 / 2 - (1 / 2 - a) = a by ring, max_eq_left ha]
  · have hm : max (1 / 2 - a) 0 = 0 := max_eq_right (by linarith)
    rw [hm, sub_zero, max_eq_left (by norm_num), min_eq_right h]

/-- **Gadget (1) COPY (`G_=` / `G_{1, 1/2}`, `main.tex:1294-1296, 1391-1398`)**:
Composing `G_{1/2-}(v₁; w)` and `G_{1/2-}(w; v)` yields `|x v - min (x v₁) (1/2)| ≤ 2ε`. -/
theorem copyGadget_sound {ε : ℝ} {x₁ xw xv : ℝ} (hx₁ : 0 ≤ x₁)
    (hw : |xw - max (1 / 2 - x₁) 0| ≤ ε)
    (hv : |xv - max (1 / 2 - xw) 0| ≤ ε) :
    |xv - min x₁ (1 / 2)| ≤ 2 * ε := by
  have h1 : |max (1 / 2 - xw) 0 - max (1 / 2 - max (1 / 2 - x₁) 0) 0| ≤
      |(1 / 2 - xw) - (1 / 2 - max (1 / 2 - x₁) 0)| := abs_max_sub_max_le _ _ 0
  rw [max_half_sub_max_half_sub hx₁] at h1
  have h2 : |(1 / 2 - xw) - (1 / 2 - max (1 / 2 - x₁) 0)| = |xw - max (1 / 2 - x₁) 0| := by
    rw [show (1 / 2 - xw) - (1 / 2 - max (1 / 2 - x₁) 0) = -(xw - max (1 / 2 - x₁) 0) by ring,
      abs_neg]
  have htri := abs_sub_le xv (max (1 / 2 - xw) 0) (min x₁ (1 / 2))
  linarith

/-- COPY on inputs `x₁ ∈ [0, 1/2 + ε]` preserves `x₁` within `3ε`. -/
theorem copyGadget_sound_of_le {ε : ℝ} {x₁ xw xv : ℝ}
    (hx₁0 : 0 ≤ x₁) (hx₁ : x₁ ≤ 1 / 2 + ε)
    (hw : |xw - max (1 / 2 - x₁) 0| ≤ ε)
    (hv : |xv - max (1 / 2 - xw) 0| ≤ ε) :
    |xv - x₁| ≤ 3 * ε := by
  have hc := copyGadget_sound hx₁0 hw hv
  have hm : |min x₁ (1 / 2) - x₁| ≤ ε := by
    rcases le_total x₁ (1 / 2) with h | h
    · rw [min_eq_left h, sub_self, abs_zero]
      have : 0 ≤ 2 * ε := le_trans (abs_nonneg _) hc
      linarith
    · rw [min_eq_right h, abs_of_nonpos (by linarith)]; linarith
  have htri := abs_sub_le xv (min x₁ (1 / 2)) x₁
  linarith

/-- **Gadget (2) ADD (`G_+`, `main.tex:1299-1301`)** with COPY-buffered second input `w₂`
(avoiding parallel edges when `v₁ = v₂` or self-loops when `v ∈ {v₁, v₂}`):
`|x v - min (x₁ + x₂) (1/2)| ≤ 4ε`. -/
theorem addGadget_sound {ε : ℝ} {x₁ x₂ xw₂ xw₃ xv : ℝ}
    (hx₁ : 0 ≤ x₁) (hxw₂ : 0 ≤ xw₂)
    (hcopy : |xw₂ - min x₂ (1 / 2)| ≤ 2 * ε)
    (hw₃ : |xw₃ - max (1 / 2 - x₁ - xw₂) 0| ≤ ε)
    (hv : |xv - max (1 / 2 - xw₃) 0| ≤ ε) :
    |xv - min (x₁ + x₂) (1 / 2)| ≤ 4 * ε := by
  have hsub : max (1 / 2 - x₁ - xw₂) 0 = max (1 / 2 - (x₁ + xw₂)) 0 := by ring_nf
  rw [hsub] at hw₃
  have hbase : |xv - min (x₁ + xw₂) (1 / 2)| ≤ 2 * ε :=
    copyGadget_sound (by linarith) hw₃ hv
  have hmin_eq : min (x₁ + min x₂ (1 / 2)) (1 / 2) = min (x₁ + x₂) (1 / 2) := by
    rcases le_total x₂ (1 / 2) with h | h
    · rw [min_eq_left h]
    · rw [min_eq_right h, min_eq_right (by linarith), min_eq_right (by linarith)]
  have hlip : |min (x₁ + xw₂) (1 / 2) - min (x₁ + min x₂ (1 / 2)) (1 / 2)| ≤
      |xw₂ - min x₂ (1 / 2)| := by
    rcases le_total (x₁ + xw₂) (1 / 2) with ha | ha <;>
      rcases le_total (x₁ + min x₂ (1 / 2)) (1 / 2) with hb | hb
    · rw [min_eq_left ha, min_eq_left hb,
        show (x₁ + xw₂) - (x₁ + min x₂ (1 / 2)) = xw₂ - min x₂ (1 / 2) by ring]
    · rw [min_eq_left ha, min_eq_right hb, abs_of_nonpos (by linarith),
        abs_of_nonpos (by linarith)]; linarith
    · rw [min_eq_right ha, min_eq_left hb, abs_of_nonneg (by linarith),
        abs_of_nonneg (by linarith)]; linarith
    · rw [min_eq_right ha, min_eq_right hb, sub_self, abs_zero]; exact abs_nonneg _
  rw [hmin_eq] at hlip
  have htri := abs_sub_le xv (min (x₁ + xw₂) (1 / 2)) (min (x₁ + x₂) (1 / 2))
  linarith

/-- **Gadget (3) SUBTRACT (`G_-`, `main.tex:1303-1305`)** with COPY-buffered second input `w₂`
(avoiding self-loops when `v = v₂`): for `0 ≤ x₁, x₂ ≤ 1/2 + ε`,
`|x v - max (x₁ - x₂) 0| ≤ 6ε`. -/
theorem subGadget_sound {ε : ℝ} {x₁ x₂ xw₂ xw₃ xv : ℝ}
    (hε0 : 0 ≤ ε) (hx₁ : x₁ ≤ 1 / 2 + ε) (hx₂ : x₂ ≤ 1 / 2 + ε)
    (hcopy : |xw₂ - min x₂ (1 / 2)| ≤ 2 * ε)
    (hw₃ : |xw₃ - max (1 / 2 - x₁) 0| ≤ ε)
    (hv : |xv - max (1 / 2 - xw₂ - xw₃) 0| ≤ ε) :
    |xv - max (x₁ - x₂) 0| ≤ 6 * ε := by
  have hx₂_err : |min x₂ (1 / 2) - x₂| ≤ ε := by
    rcases le_total x₂ (1 / 2) with h | h
    · rw [min_eq_left h, sub_self, abs_zero]; exact hε0
    · rw [min_eq_right h, abs_of_nonpos (by linarith)]; linarith
  have hxw₂_err : |xw₂ - x₂| ≤ 3 * ε := by
    have := abs_sub_le xw₂ (min x₂ (1 / 2)) x₂; linarith
  have hx₁_err : |max (1 / 2 - x₁) 0 - (1 / 2 - x₁)| ≤ ε := by
    rcases le_total x₁ (1 / 2) with h | h
    · rw [max_eq_left (by linarith), sub_self, abs_zero]; exact hε0
    · rw [max_eq_right (by linarith), zero_sub, abs_neg, abs_of_nonpos (by linarith)]; linarith
  have hxw₃_err : |xw₃ - (1 / 2 - x₁)| ≤ 2 * ε := by
    have := abs_sub_le xw₃ (max (1 / 2 - x₁) 0) (1 / 2 - x₁); linarith
  have hdiff : |(1 / 2 - xw₂ - xw₃) - (x₁ - x₂)| ≤ 5 * ε := by
    have heq : (1 / 2 - xw₂ - xw₃) - (x₁ - x₂) = -(xw₂ - x₂) - (xw₃ - (1 / 2 - x₁)) := by ring
    rw [heq]
    have h1 := abs_sub (-(xw₂ - x₂)) (xw₃ - (1 / 2 - x₁))
    rw [abs_neg] at h1
    linarith
  have hlip := abs_max_sub_max_le (1 / 2 - xw₂ - xw₃) (x₁ - x₂) 0
  have htri := abs_sub_le xv (max (1 / 2 - xw₂ - xw₃) 0) (max (x₁ - x₂) 0)
  linarith

/-! ### Lemma A.4: HALF Gate (`G_{×1/2}`, Figure 5, `main.tex:1310-1386`) -/

/-- **Counterexample to literal Lemma A.4 (`\label{lem:half-gadget}`, `main.tex:1373`)**:
The literal statement writes `x[v] = (1/2) max {x[v₁], 1/2} ± 5ε` (typo for `min`).
On the 14-vertex digraph consisting of a source `0 → 1` (`v₁ = 1`) feeding the 12-vertex Figure 5
HALF gadget (`va = 4`, `vb = 7`, `vc = 10`, `v = 13`), there is an exact (`ε = 0`, hence
`1/100`-approximate) threshold equilibrium with `x[v₁] = 0` and `x[v] = 0`, violating
`|x[v] - (1/2) max {x[v₁], 1/2}| = 1/4 > 5 * (1/100)`. -/
theorem counterexample_halfGadget_max_typo :
    let E : List (Fin 14 × Fin 14) :=
      [(0, 1),
       (1, 2), (4, 2), (2, 3), (3, 4),
       (4, 5), (13, 5), (7, 5), (5, 6), (6, 7),
       (7, 8), (10, 8), (8, 9), (9, 10),
       (10, 11), (13, 11), (11, 12), (12, 13)]
    let G : Digraph (Fin 14) := { Adj := fun i j ↦ (i, j) ∈ E }
    let _ : DecidableRel G.Adj := fun _ _ ↦ inferInstanceAs (Decidable (_ ∈ E))
    let x : Fin 14 → ℝ := fun i ↦
      if i = 0 then 1
      else if i = 1 ∨ i = 7 ∨ i = 13 then 0
      else 1 / 2
    IsApproxThresholdEq G (1 / 2) (1 / 100) x ∧
      ¬ |x 13 - (1 / 2) * max (x 1) (1 / 2)| ≤ 5 * (1 / 100) := by
  intro E G _ x
  have hsum : ∀ i : Fin 14,
      (i = 0 → inNeighborSum G x i = 0) ∧
      (i = 1 → inNeighborSum G x i = 1) ∧
      (i ≠ 0 → i ≠ 1 → inNeighborSum G x i = 1 / 2) := by
    intro i
    fin_cases i <;> dsimp only
    · have h : inNeighbors G ⟨0, by decide⟩ = ∅ := by decide
      refine ⟨fun _ ↦ by rw [inNeighborSum_eq_sum, h, Finset.sum_empty],
        fun h0 ↦ absurd h0 (by decide), fun h0 _ ↦ absurd rfl h0⟩
    · have h : inNeighbors G ⟨1, by decide⟩ = {0} := by decide
      refine ⟨fun h0 ↦ absurd h0 (by decide),
        fun _ ↦ by rw [inNeighborSum_eq_sum, h, Finset.sum_singleton]; simp [x],
        fun _ h1 ↦ absurd rfl h1⟩
    · have h : inNeighbors G ⟨2, by decide⟩ = {1, 4} := by decide
      refine ⟨fun h0 ↦ absurd h0 (by decide), fun h1 ↦ absurd h1 (by decide), fun _ _ ↦ ?_⟩
      rw [inNeighborSum_eq_sum, h, Finset.sum_pair (by decide : (1 : Fin 14) ≠ 4)]; simp [x]
    · have h : inNeighbors G ⟨3, by decide⟩ = {2} := by decide
      refine ⟨fun h0 ↦ absurd h0 (by decide), fun h1 ↦ absurd h1 (by decide), fun _ _ ↦ ?_⟩
      rw [inNeighborSum_eq_sum, h, Finset.sum_singleton]; simp [x]
    · have h : inNeighbors G ⟨4, by decide⟩ = {3} := by decide
      refine ⟨fun h0 ↦ absurd h0 (by decide), fun h1 ↦ absurd h1 (by decide), fun _ _ ↦ ?_⟩
      rw [inNeighborSum_eq_sum, h, Finset.sum_singleton]; simp [x]
    · have h : inNeighbors G ⟨5, by decide⟩ = {4, 7, 13} := by decide
      refine ⟨fun h0 ↦ absurd h0 (by decide), fun h1 ↦ absurd h1 (by decide), fun _ _ ↦ ?_⟩
      rw [inNeighborSum_eq_sum, h]
      have h5 : ∑ j ∈ ({4, 7, 13} : Finset (Fin 14)), x j = x 4 + x 7 + x 13 := by
        rw [Finset.sum_insert (by decide), Finset.sum_pair (by decide)]; ring
      rw [h5]; simp [x]
    · have h : inNeighbors G ⟨6, by decide⟩ = {5} := by decide
      refine ⟨fun h0 ↦ absurd h0 (by decide), fun h1 ↦ absurd h1 (by decide), fun _ _ ↦ ?_⟩
      rw [inNeighborSum_eq_sum, h, Finset.sum_singleton]; simp [x]
    · have h : inNeighbors G ⟨7, by decide⟩ = {6} := by decide
      refine ⟨fun h0 ↦ absurd h0 (by decide), fun h1 ↦ absurd h1 (by decide), fun _ _ ↦ ?_⟩
      rw [inNeighborSum_eq_sum, h, Finset.sum_singleton]; simp [x]
    · have h : inNeighbors G ⟨8, by decide⟩ = {7, 10} := by decide
      refine ⟨fun h0 ↦ absurd h0 (by decide), fun h1 ↦ absurd h1 (by decide), fun _ _ ↦ ?_⟩
      rw [inNeighborSum_eq_sum, h, Finset.sum_pair (by decide : (7 : Fin 14) ≠ 10)]; simp [x]
    · have h : inNeighbors G ⟨9, by decide⟩ = {8} := by decide
      refine ⟨fun h0 ↦ absurd h0 (by decide), fun h1 ↦ absurd h1 (by decide), fun _ _ ↦ ?_⟩
      rw [inNeighborSum_eq_sum, h, Finset.sum_singleton]; simp [x]
    · have h : inNeighbors G ⟨10, by decide⟩ = {9} := by decide
      refine ⟨fun h0 ↦ absurd h0 (by decide), fun h1 ↦ absurd h1 (by decide), fun _ _ ↦ ?_⟩
      rw [inNeighborSum_eq_sum, h, Finset.sum_singleton]; simp [x]
    · have h : inNeighbors G ⟨11, by decide⟩ = {10, 13} := by decide
      refine ⟨fun h0 ↦ absurd h0 (by decide), fun h1 ↦ absurd h1 (by decide), fun _ _ ↦ ?_⟩
      rw [inNeighborSum_eq_sum, h, Finset.sum_pair (by decide : (10 : Fin 14) ≠ 13)]; simp [x]
    · have h : inNeighbors G ⟨12, by decide⟩ = {11} := by decide
      refine ⟨fun h0 ↦ absurd h0 (by decide), fun h1 ↦ absurd h1 (by decide), fun _ _ ↦ ?_⟩
      rw [inNeighborSum_eq_sum, h, Finset.sum_singleton]; simp [x]
    · have h : inNeighbors G ⟨13, by decide⟩ = {12} := by decide
      refine ⟨fun h0 ↦ absurd h0 (by decide), fun h1 ↦ absurd h1 (by decide), fun _ _ ↦ ?_⟩
      rw [inNeighborSum_eq_sum, h, Finset.sum_singleton]; simp [x]
  constructor
  · refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
    · unfold x; split_ifs <;> norm_num
    · by_cases hi0 : i = 0
      · have hs := (hsum i).1 hi0
        have hxi : x i = 1 := by simp [x, hi0]
        rw [hs, hxi]; constructor <;> intro <;> norm_num at *
      · by_cases hi1 : i = 1
        · have hs := (hsum i).2.1 hi1
          have hxi : x i = 0 := by simp [x, hi1]
          rw [hs, hxi]; constructor <;> intro <;> norm_num at *
        · have hs := (hsum i).2.2 hi0 hi1
          rw [hs]; constructor <;> intro <;> norm_num at *
  · have hx1 : x 1 = 0 := by simp [x]
    have hx13 : x 13 = 0 := by simp [x]
    rw [hx1, hx13]
    norm_num

/-- **Lemma A.4, Sharp Repair (`\label{lem:half-gadget}`, `main.tex:1371-1386`)**:
For the 4-gadget HALF composition (`G_{1/2-}(v₁; va)`, `G_{1/2-}(va, v; vb)`,
`G_{1/2-}(vb; vc)`, `G_{1/2-}(vc; v)`), we unconditionally have
`|x v - (1/2) * min (x v₁) (1/2)| ≤ 4ε` for all `x₁, xv ≥ 0`, `ε ≥ 0`. -/
theorem halfGadget_sound {ε : ℝ} {x₁ xa xb xc xv : ℝ}
    (hx₁ : 0 ≤ x₁) (hxv : 0 ≤ xv)
    (ha : |xa - max (1 / 2 - x₁) 0| ≤ ε)
    (hb : |xb - max (1 / 2 - xa - xv) 0| ≤ ε)
    (hc : |xc - max (1 / 2 - xb) 0| ≤ ε)
    (hv : |xv - max (1 / 2 - xc) 0| ≤ ε) :
    |xv - (1 / 2) * min x₁ (1 / 2)| ≤ 4 * ε := by
  let m : ℝ := min x₁ (1 / 2)
  have hm0 : 0 ≤ m := le_min hx₁ (by norm_num)
  have hm12 : m ≤ 1 / 2 := min_le_right _ _
  have ha' : |xa - (1 / 2 - m)| ≤ ε := by
    have : max (1 / 2 - x₁) 0 = 1 / 2 - m := by
      dsimp only [m]
      rcases le_total x₁ (1 / 2) with h | h
      · rw [max_eq_left (by linarith), min_eq_left h]
      · rw [max_eq_right (by linarith), min_eq_right h]; ring
    rwa [this] at ha
  have hb' : |xb - max (m - xv) 0| ≤ 2 * ε := by
    have h1 := abs_max_sub_max_le (1 / 2 - xa - xv) (m - xv) 0
    have h2 : |(1 / 2 - xa - xv) - (m - xv)| = |xa - (1 / 2 - m)| := by
      rw [show (1 / 2 - xa - xv) - (m - xv) = -(xa - (1 / 2 - m)) by ring, abs_neg]
    have htri := abs_sub_le xb (max (1 / 2 - xa - xv) 0) (max (m - xv) 0)
    linarith
  have hmax_le : max (m - xv) 0 ≤ 1 / 2 := max_le (by linarith) (by norm_num)
  have hc' : |xc - (1 / 2 - max (m - xv) 0)| ≤ 3 * ε := by
    have h1 := abs_max_sub_max_le (1 / 2 - xb) (1 / 2 - max (m - xv) 0) 0
    rw [max_eq_left (by linarith : (0 : ℝ) ≤ 1 / 2 - max (m - xv) 0)] at h1
    have h2 : |(1 / 2 - xb) - (1 / 2 - max (m - xv) 0)| = |xb - max (m - xv) 0| := by
      rw [show (1 / 2 - xb) - (1 / 2 - max (m - xv) 0) = -(xb - max (m - xv) 0) by ring, abs_neg]
    have htri := abs_sub_le xc (max (1 / 2 - xb) 0) (1 / 2 - max (m - xv) 0)
    linarith
  have hv' : |xv - max (m - xv) 0| ≤ 4 * ε := by
    have h1 := abs_max_sub_max_le (1 / 2 - xc) (max (m - xv) 0) 0
    rw [max_eq_left (le_max_right _ _)] at h1
    have h2 : |(1 / 2 - xc) - max (m - xv) 0| = |xc - (1 / 2 - max (m - xv) 0)| := by
      rw [show (1 / 2 - xc) - max (m - xv) 0 = -(xc - (1 / 2 - max (m - xv) 0)) by ring, abs_neg]
    have htri := abs_sub_le xv (max (1 / 2 - xc) 0) (max (m - xv) 0)
    linarith
  have hbd := abs_le.mp hv'
  rcases le_or_gt xv m with hle | hgt
  · rw [max_eq_left (by linarith)] at hbd
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · rw [max_eq_right (by linarith)] at hbd
    exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- HALF gate on inputs `x₁ ∈ [0, 1/2 + ε]` gives `|x v - (1/2) * x₁| ≤ 5ε`. -/
theorem halfGadget_sound_of_le {ε : ℝ} {x₁ xa xb xc xv : ℝ}
    (hε0 : 0 ≤ ε) (hx₁0 : 0 ≤ x₁) (hx₁ : x₁ ≤ 1 / 2 + ε) (hxv : 0 ≤ xv)
    (ha : |xa - max (1 / 2 - x₁) 0| ≤ ε)
    (hb : |xb - max (1 / 2 - xa - xv) 0| ≤ ε)
    (hc : |xc - max (1 / 2 - xb) 0| ≤ ε)
    (hv : |xv - max (1 / 2 - xc) 0| ≤ ε) :
    |xv - (1 / 2) * x₁| ≤ 5 * ε := by
  have h := halfGadget_sound hx₁0 hxv ha hb hc hv
  have hm : |min x₁ (1 / 2) - x₁| ≤ ε := by
    rcases le_total x₁ (1 / 2) with hle | hge
    · rw [min_eq_left hle, sub_self, abs_zero]; exact hε0
    · rw [min_eq_right hge, abs_of_nonpos (by linarith)]; linarith
  have hhalf : |(1 / 2) * min x₁ (1 / 2) - (1 / 2) * x₁| ≤ (1 / 2) * ε := by
    rw [show (1 / 2) * min x₁ (1 / 2) - (1 / 2) * x₁ = (1 / 2) * (min x₁ (1 / 2) - x₁) by ring,
      abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    linarith
  have htri := abs_sub_le xv ((1 / 2) * min x₁ (1 / 2)) ((1 / 2) * x₁)
  linarith

/-! ### Gadgets (6)–(9): COMPARE, `G_{1/2, 1}`, OR, NOT, AND (`main.tex:1391-1498`) -/

/-- `G_{1, 1/2}` (implemented via COPY) snaps `0 ± ε ↦ 0 ± 3ε` and `1 ± ε ↦ 1/2 ± 2ε`. -/
theorem transformOneToHalf_sound {ε : ℝ} {xb xw xv : ℝ}
    (hε0 : 0 ≤ ε) (hε4 : ε < 1 / 4) (hxb0 : 0 ≤ xb)
    (hw : |xw - max (1 / 2 - xb) 0| ≤ ε)
    (hv : |xv - max (1 / 2 - xw) 0| ≤ ε) :
    (xb ≤ ε → |xv| ≤ 3 * ε) ∧ (1 - ε ≤ xb → |xv - 1 / 2| ≤ 2 * ε) := by
  have hc := copyGadget_sound hxb0 hw hv
  constructor
  · intro hle
    have hmin : min xb (1 / 2) = xb := min_eq_left (by linarith)
    rw [hmin] at hc
    have hbd := abs_le.mp hc
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · intro hge
    have hmin : min xb (1 / 2) = 1 / 2 := min_eq_right (by linarith)
    rwa [hmin] at hc

/-- **Gadget (6) COMPARE (`G_<`, `main.tex:1462-1470`)**:
For `0 ≤ ε < 1/4` and inputs `x₁, x₂ ∈ [0, 1/2 + ε]`, the compare gadget satisfies the `6ε`
comparison specification (with actual output error `≤ 3ε`). -/
theorem compareGadget_sound {ε : ℝ} {x₁ x₂ xa xb xc xv : ℝ}
    (hε0 : 0 ≤ ε) (hε4 : ε < 1 / 4) (hx₂ : x₂ ≤ 1 / 2 + ε) (hxb0 : 0 ≤ xb)
    (ha : |xa - max (1 / 2 - x₂) 0| ≤ ε)
    (hb : (1 / 2 + ε < x₁ + xa → xb ≤ ε) ∧ (x₁ + xa < 1 / 2 - ε → 1 - ε ≤ xb))
    (hc : |xc - max (1 / 2 - xb) 0| ≤ ε)
    (hv : |xv - max (1 / 2 - xc) 0| ≤ ε) :
    (x₁ < x₂ - 6 * ε → |xv - 1 / 2| ≤ 6 * ε) ∧
    (x₂ + 6 * ε < x₁ → |xv| ≤ 6 * ε) := by
  have hxa : |xa - (1 / 2 - x₂)| ≤ 2 * ε := by
    have h1 : |max (1 / 2 - x₂) 0 - (1 / 2 - x₂)| ≤ ε := by
      rcases le_total x₂ (1 / 2) with h | h
      · rw [max_eq_left (by linarith), sub_self, abs_zero]; exact hε0
      · rw [max_eq_right (by linarith), zero_sub, abs_neg, abs_of_nonpos (by linarith)]; linarith
    have := abs_sub_le xa (max (1 / 2 - x₂) 0) (1 / 2 - x₂); linarith
  have hxa_bd := abs_le.mp hxa
  have htr := transformOneToHalf_sound hε0 hε4 hxb0 hc hv
  constructor
  · intro hlt
    have h1 : 1 - ε ≤ xb := hb.2 (by linarith)
    linarith [htr.2 h1]
  · intro hgt
    have h1 : xb ≤ ε := hb.1 (by linarith)
    linarith [htr.1 h1]

/-- **Transformer `G_{1/2, 1}` (`main.tex:1471-1479`)**:
Given a constant-`1/4` node `q` with `|xq - 1/4| ≤ 5ε`, `G_{1/2-}(u; a)` and threshold node `w`
with in-neighbors `{q, a}`, for `0 ≤ ε ≤ 1/100` and `x u ≤ 1/2 + ε`:
`|x u| ≤ 6ε ⇒ x w ≤ ε`, and `|x u - 1/2| ≤ 6ε ⇒ x w ≥ 1 - ε`. -/
theorem transformHalfToOne_sound {ε : ℝ} {xu xq xa xw : ℝ}
    (hε0 : 0 ≤ ε) (hε100 : ε ≤ 1 / 100) (hxu : xu ≤ 1 / 2 + ε)
    (hq : |xq - 1 / 4| ≤ 5 * ε)
    (ha : |xa - max (1 / 2 - xu) 0| ≤ ε)
    (hw : (1 / 2 + ε < xq + xa → xw ≤ ε) ∧ (xq + xa < 1 / 2 - ε → 1 - ε ≤ xw)) :
    (|xu| ≤ 6 * ε → xw ≤ ε) ∧ (|xu - 1 / 2| ≤ 6 * ε → 1 - ε ≤ xw) := by
  have hxa : |xa - (1 / 2 - xu)| ≤ 2 * ε := by
    have h1 : |max (1 / 2 - xu) 0 - (1 / 2 - xu)| ≤ ε := by
      rcases le_total xu (1 / 2) with h | h
      · rw [max_eq_left (by linarith), sub_self, abs_zero]; exact hε0
      · rw [max_eq_right (by linarith), zero_sub, abs_neg, abs_of_nonpos (by linarith)]; linarith
    have := abs_sub_le xa (max (1 / 2 - xu) 0) (1 / 2 - xu); linarith
  have hq_bd := abs_le.mp hq
  have ha_bd := abs_le.mp hxa
  constructor
  · intro h0
    have h0' := abs_le.mp h0
    exact hw.1 (by linarith)
  · intro h12
    have h12' := abs_le.mp h12
    exact hw.2 (by linarith)

/-- **Gadget (7) OR (`G_∨`, `main.tex:1484-1491`)**:
Error-resilient OR gate on `{0, 1/2}` for `0 ≤ ε ≤ 1/100` at accuracy `6ε`. -/
theorem orGadget_sound {ε : ℝ} {x₁ x₂ xa xb xc xd xe xv : ℝ}
    (hε0 : 0 ≤ ε) (hε100 : ε ≤ 1 / 100)
    (hxa0 : 0 ≤ xa) (hxb0 : 0 ≤ xb) (hxd0 : 0 ≤ xd)
    (ha : (|x₁| ≤ 6 * ε → xa ≤ ε) ∧ (|x₁ - 1 / 2| ≤ 6 * ε → 1 - ε ≤ xa))
    (hb : (|x₂| ≤ 6 * ε → xb ≤ ε) ∧ (|x₂ - 1 / 2| ≤ 6 * ε → 1 - ε ≤ xb))
    (hc : (1 / 2 + ε < xa + xb → xc ≤ ε) ∧ (xa + xb < 1 / 2 - ε → 1 - ε ≤ xc))
    (hd : (1 / 2 + ε < xc → xd ≤ ε) ∧ (xc < 1 / 2 - ε → 1 - ε ≤ xd))
    (he : |xe - max (1 / 2 - xd) 0| ≤ ε)
    (hv : |xv - max (1 / 2 - xe) 0| ≤ ε) :
    ((|x₁ - 1 / 2| ≤ 6 * ε ∨ |x₂ - 1 / 2| ≤ 6 * ε) → |xv - 1 / 2| ≤ 6 * ε) ∧
    ((|x₁| ≤ 6 * ε ∧ |x₂| ≤ 6 * ε) → |xv| ≤ 6 * ε) := by
  have htr := transformOneToHalf_sound hε0 (by linarith) hxd0 he hv
  constructor
  · rintro (h1 | h2)
    · have hxa1 : 1 - ε ≤ xa := ha.2 h1
      have hxc : xc ≤ ε := hc.1 (by linarith)
      have hxd : 1 - ε ≤ xd := hd.2 (by linarith)
      linarith [htr.2 hxd]
    · have hxb1 : 1 - ε ≤ xb := hb.2 h2
      have hxc : xc ≤ ε := hc.1 (by linarith)
      have hxd : 1 - ε ≤ xd := hd.2 (by linarith)
      linarith [htr.2 hxd]
  · rintro ⟨h1, h2⟩
    have hxa1 : xa ≤ ε := ha.1 h1
    have hxb1 : xb ≤ ε := hb.1 h2
    have hxc : 1 - ε ≤ xc := hc.2 (by linarith)
    have hxd : xd ≤ ε := hd.1 (by linarith)
    linarith [htr.1 hxd]

/-- **Gadget (8) NOT (`G_¬`, `main.tex:1493-1495`)**:
Error-resilient NOT gate on `{0, 1/2}` for `0 ≤ ε ≤ 1/100` at accuracy `6ε`. -/
theorem notGadget_sound {ε : ℝ} {x₁ xa xb xc xv : ℝ}
    (hε0 : 0 ≤ ε) (hε100 : ε ≤ 1 / 100) (hxb0 : 0 ≤ xb)
    (ha : (|x₁| ≤ 6 * ε → xa ≤ ε) ∧ (|x₁ - 1 / 2| ≤ 6 * ε → 1 - ε ≤ xa))
    (hb : (1 / 2 + ε < xa → xb ≤ ε) ∧ (xa < 1 / 2 - ε → 1 - ε ≤ xb))
    (hc : |xc - max (1 / 2 - xb) 0| ≤ ε)
    (hv : |xv - max (1 / 2 - xc) 0| ≤ ε) :
    (|x₁| ≤ 6 * ε → |xv - 1 / 2| ≤ 6 * ε) ∧
    (|x₁ - 1 / 2| ≤ 6 * ε → |xv| ≤ 6 * ε) := by
  have htr := transformOneToHalf_sound hε0 (by linarith) hxb0 hc hv
  constructor
  · intro h0
    have hxa : xa ≤ ε := ha.1 h0
    have hxb : 1 - ε ≤ xb := hb.2 (by linarith)
    linarith [htr.2 hxb]
  · intro h12
    have hxa : 1 - ε ≤ xa := ha.2 h12
    have hxb : xb ≤ ε := hb.1 (by linarith)
    linarith [htr.1 hxb]

/-- **Gadget (9) AND (`G_∧`, `main.tex:1497`)**:
Error-resilient AND gate on `{0, 1/2}` via De Morgan (`¬(¬a ∨ ¬b)`) on `{0, 1}` for
`0 ≤ ε ≤ 1/100` at accuracy `6ε`. -/
theorem andGadget_sound {ε : ℝ} {x₁ x₂ xa xb xc xd xe xf xv : ℝ}
    (hε0 : 0 ≤ ε) (hε100 : ε ≤ 1 / 100)
    (hxc0 : 0 ≤ xc) (hxd0 : 0 ≤ xd) (hxe0 : 0 ≤ xe)
    (ha : (|x₁| ≤ 6 * ε → xa ≤ ε) ∧ (|x₁ - 1 / 2| ≤ 6 * ε → 1 - ε ≤ xa))
    (hb : (|x₂| ≤ 6 * ε → xb ≤ ε) ∧ (|x₂ - 1 / 2| ≤ 6 * ε → 1 - ε ≤ xb))
    (hc : (1 / 2 + ε < xa → xc ≤ ε) ∧ (xa < 1 / 2 - ε → 1 - ε ≤ xc))
    (hd : (1 / 2 + ε < xb → xd ≤ ε) ∧ (xb < 1 / 2 - ε → 1 - ε ≤ xd))
    (he : (1 / 2 + ε < xc + xd → xe ≤ ε) ∧ (xc + xd < 1 / 2 - ε → 1 - ε ≤ xe))
    (hf : |xf - max (1 / 2 - xe) 0| ≤ ε)
    (hv : |xv - max (1 / 2 - xf) 0| ≤ ε) :
    ((|x₁ - 1 / 2| ≤ 6 * ε ∧ |x₂ - 1 / 2| ≤ 6 * ε) → |xv - 1 / 2| ≤ 6 * ε) ∧
    ((|x₁| ≤ 6 * ε ∨ |x₂| ≤ 6 * ε) → |xv| ≤ 6 * ε) := by
  have htr := transformOneToHalf_sound hε0 (by linarith) hxe0 hf hv
  constructor
  · rintro ⟨h1, h2⟩
    have hxa : 1 - ε ≤ xa := ha.2 h1
    have hxb : 1 - ε ≤ xb := hb.2 h2
    have hxc : xc ≤ ε := hc.1 (by linarith)
    have hxd : xd ≤ ε := hd.1 (by linarith)
    have hxe : 1 - ε ≤ xe := he.2 (by linarith)
    linarith [htr.2 hxe]
  · rintro (h1 | h2)
    · have hxa : xa ≤ ε := ha.1 h1
      have hxc : 1 - ε ≤ xc := hc.2 (by linarith)
      have hxe : xe ≤ ε := he.1 (by linarith)
      linarith [htr.1 hxe]
    · have hxb : xb ≤ ε := hb.1 h2
      have hxd : 1 - ε ≤ xd := hd.2 (by linarith)
      have hxe : xe ≤ ε := he.1 (by linarith)
      linarith [htr.1 hxe]

end Gadgets

end Papers.arxiv_2106_00718
