module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ciarán M. Gilligan-Lee, "Computation in a
   general physical setting", arXiv:2108.11454, https://arxiv.org/abs/2108.11454, DOI:
   https://doi.org/10.1088/1751-8121/ac2007. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Classical
public import Papers.arxiv_2108_11454.NonFreeTheory
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Affine Circuit Layer-by-Layer State Propagation

This module develops the canonical layer descriptions (`mkLayer`), wire-width accounting
(`validDesc_of_widths`), and bitstring-indexed state-vector propagation engine (`RepresentsState`)
for every primitive gate in the 11-gate rational gate set `affineGateSet` of
`affineCircuitTheory` (`NonFreeTheory.lean`), backing the classical reversible gate router in
`NonFreeTheoryRouting.lean` and the proof of `AWPP ⊆ BGP affineCircuitTheory` (Theorem 8,
`main.tex:277-280`) in `NonFreeTheorySim.lean`.

## Main definitions

* `Papers.arxiv_2108_11454.mkLayer`: canonical single-species layer description
  `(List.replicate L 0, g, List.replicate R 0)`.
* `Papers.arxiv_2108_11454.gateInWidth`, `Papers.arxiv_2108_11454.gateOutWidth`,
  `Papers.arxiv_2108_11454.layerInWidth`, `Papers.arxiv_2108_11454.layerOutWidth`,
  `Papers.arxiv_2108_11454.IsAffineLayer`: wire-width accounting for `affineGateSet`.
* `Papers.arxiv_2108_11454.RepresentsState`: bitstring-indexed state-vector invariant at depth
  `k` of an `affineGateSet` circuit.
* `Papers.arxiv_2108_11454.prep1Weight`, `Papers.arxiv_2108_11454.prep2Weight`,
  `Papers.arxiv_2108_11454.insertAt1`: primitive state-update helpers.

## Main results

* `Papers.arxiv_2108_11454.validDesc_of_widths`: width-matching criterion for
  `affineGateSet.ValidDesc`.
* `Papers.arxiv_2108_11454.RepresentsState.step`: general one-layer propagation via
  `layerTransf_mulVec_bitsEquiv`.
* `Papers.arxiv_2108_11454.RepresentsState.step_prep1`, `step_prep2`, `step_not`,
  `step_swapAdj`, `step_cnot01`, `step_toffoli012`, `step_discard0`, `step_discard1`,
  `step_measZ`: exact one-layer propagation for every gate in `affineGateSet`.
-/

public section

namespace Papers.arxiv_2108_11454

open Cslib.Quantum Cslib.Quantum.GateCode
open scoped BigOperators Matrix

/-! ### Part 1: Canonical `mkLayer` descriptions and wire-width accounting -/

/-- Canonical layer description `(List.replicate L 0, g, List.replicate R 0)` over the single
primitive system type `0` of `affineGateSet`. -/
@[expose] def mkLayer (L g R : ℕ) : LayerDesc :=
  (List.replicate L 0, g, List.replicate R 0)

/-- Left spectator wire list of `mkLayer L g R`. -/
theorem mkLayer_fst (L g R : ℕ) : (mkLayer L g R).1 = List.replicate L 0 := rfl

/-- Gate index of `mkLayer L g R`. -/
theorem mkLayer_gate (L g R : ℕ) : (mkLayer L g R).2.1 = g := rfl

/-- Right spectator wire list of `mkLayer L g R`. -/
theorem mkLayer_right (L g R : ℕ) : (mkLayer L g R).2.2 = List.replicate R 0 := rfl

/-- Number of input wires consumed by gate `g` of `affineGateSet`. -/
@[expose] def gateInWidth : ℕ → ℕ
  | 0 | 1 | 2 | 3 | 4 => 0
  | 5 | 9 | 10 => 1
  | 6 | 7 => 2
  | 8 => 3
  | _ => 0

/-- Number of output wires produced by gate `g` of `affineGateSet`. -/
@[expose] def gateOutWidth : ℕ → ℕ
  | 0 | 1 | 2 | 5 => 1
  | 3 | 4 | 6 | 7 => 2
  | 8 => 3
  | 9 | 10 => 0
  | _ => 0

/-- Input width of preparation gates `g ≤ 4` is `0`. -/
theorem gateInWidth_of_le_four {g : ℕ} (hg : g ≤ 4) : gateInWidth g = 0 := by
  match g with | 0 | 1 | 2 | 3 | 4 => rfl

/-- Input width of `prep0` (gate `0`) is `0`. -/
@[simp] theorem gateInWidth_zero : gateInWidth 0 = 0 := rfl
/-- Input width of `prep1` (gate `1`) is `0`. -/
@[simp] theorem gateInWidth_one : gateInWidth 1 = 0 := rfl
/-- Input width of `prepCoin` (gate `2`) is `0`. -/
@[simp] theorem gateInWidth_two : gateInWidth 2 = 0 := rfl
/-- Input width of `prepFork` (gate `3`) is `0`. -/
@[simp] theorem gateInWidth_three : gateInWidth 3 = 0 := rfl
/-- Input width of `prepSignPair` (gate `4`) is `0`. -/
@[simp] theorem gateInWidth_four : gateInWidth 4 = 0 := rfl
/-- Input width of `NOT` (gate `5`) is `1`. -/
@[simp] theorem gateInWidth_five : gateInWidth 5 = 1 := rfl
/-- Input width of `CNOT` (gate `6`) is `2`. -/
@[simp] theorem gateInWidth_six : gateInWidth 6 = 2 := rfl
/-- Input width of `SWAP` (gate `7`) is `2`. -/
@[simp] theorem gateInWidth_seven : gateInWidth 7 = 2 := rfl
/-- Input width of `Toffoli` (gate `8`) is `3`. -/
@[simp] theorem gateInWidth_eight : gateInWidth 8 = 3 := rfl
/-- Input width of `discard` (gate `9`) is `1`. -/
@[simp] theorem gateInWidth_nine : gateInWidth 9 = 1 := rfl
/-- Input width of `measZ` (gate `10`) is `1`. -/
@[simp] theorem gateInWidth_ten : gateInWidth 10 = 1 := rfl

/-- Output width of `prep0` (gate `0`) is `1`. -/
@[simp] theorem gateOutWidth_zero : gateOutWidth 0 = 1 := rfl
/-- Output width of `prep1` (gate `1`) is `1`. -/
@[simp] theorem gateOutWidth_one : gateOutWidth 1 = 1 := rfl
/-- Output width of `prepCoin` (gate `2`) is `1`. -/
@[simp] theorem gateOutWidth_two : gateOutWidth 2 = 1 := rfl
/-- Output width of `prepFork` (gate `3`) is `2`. -/
@[simp] theorem gateOutWidth_three : gateOutWidth 3 = 2 := rfl
/-- Output width of `prepSignPair` (gate `4`) is `2`. -/
@[simp] theorem gateOutWidth_four : gateOutWidth 4 = 2 := rfl
/-- Output width of `NOT` (gate `5`) is `1`. -/
@[simp] theorem gateOutWidth_five : gateOutWidth 5 = 1 := rfl
/-- Output width of `CNOT` (gate `6`) is `2`. -/
@[simp] theorem gateOutWidth_six : gateOutWidth 6 = 2 := rfl
/-- Output width of `SWAP` (gate `7`) is `2`. -/
@[simp] theorem gateOutWidth_seven : gateOutWidth 7 = 2 := rfl
/-- Output width of `Toffoli` (gate `8`) is `3`. -/
@[simp] theorem gateOutWidth_eight : gateOutWidth 8 = 3 := rfl
/-- Output width of `discard` (gate `9`) is `0`. -/
@[simp] theorem gateOutWidth_nine : gateOutWidth 9 = 0 := rfl
/-- Output width of `measZ` (gate `10`) is `0`. -/
@[simp] theorem gateOutWidth_ten : gateOutWidth 10 = 0 := rfl

/-- Total input wire count of a layer description `d`. -/
@[expose] def layerInWidth (d : LayerDesc) : ℕ :=
  d.1.length + (gateInWidth d.2.1 + d.2.2.length)

/-- Total output wire count of a layer description `d`. -/
@[expose] def layerOutWidth (d : LayerDesc) : ℕ :=
  d.1.length + (gateOutWidth d.2.1 + d.2.2.length)

/-- Input wire count of `mkLayer L g R`. -/
@[simp] theorem layerInWidth_mkLayer (L g R : ℕ) :
    layerInWidth (mkLayer L g R) = L + (gateInWidth g + R) := by
  simp [layerInWidth, mkLayer]

/-- Output wire count of `mkLayer L g R`. -/
@[simp] theorem layerOutWidth_mkLayer (L g R : ℕ) :
    layerOutWidth (mkLayer L g R) = L + (gateOutWidth g + R) := by
  simp [layerOutWidth, mkLayer]

/-- Predicate stating that `d` is a well-formed `affineGateSet` layer description using only
primitive system `0` and gate index `g < 11`. -/
@[expose] def IsAffineLayer (d : LayerDesc) : Prop :=
  d.2.1 < 11 ∧ (∀ s ∈ d.1, s = 0) ∧ (∀ s ∈ d.2.2, s = 0)

/-- `mkLayer L g R` satisfies `IsAffineLayer` whenever `g < 11`. -/
theorem isAffineLayer_mkLayer {L g R : ℕ} (hg : g < 11) :
    IsAffineLayer (mkLayer L g R) := by
  refine ⟨hg, ?_, ?_⟩
  · intro s hs; exact List.eq_of_mem_replicate hs
  · intro s hs; exact List.eq_of_mem_replicate hs

/-- Every `IsAffineLayer` is a valid `affineGateSet` layer. -/
theorem IsAffineLayer.validLayer {d : LayerDesc} (h : IsAffineLayer d) :
    affineGateSet.ValidLayer d :=
  ⟨h.1, fun s hs => by rw [h.2.1 s hs]; exact Nat.zero_lt_one,
    fun s hs => by rw [h.2.2 s hs]; exact Nat.zero_lt_one⟩

/-- Input width of gate `⟨g, hg⟩` in `affineGateSet` equals `gateInWidth g`. -/
theorem affineGateSet_inSys_length {g : ℕ} (hg : g < 11) :
    (affineGateSet.inSys ⟨g, hg⟩).length = gateInWidth g := by
  match g with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 => rfl

/-- Output width of gate `⟨g, hg⟩` in `affineGateSet` equals `gateOutWidth g`. -/
theorem affineGateSet_outSys_length {g : ℕ} (hg : g < 11) :
    (affineGateSet.outSys ⟨g, hg⟩).length = gateOutWidth g := by
  match g with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 => rfl

/-- Any list over `affineCircuitTheory.Sys` equals `List.replicate l.length ()`. -/
theorem list_eq_replicate_unit (l : List affineCircuitTheory.Sys) :
    l = List.replicate l.length (() : affineCircuitTheory.Sys) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases a
    exact congrArg (List.cons (() : affineCircuitTheory.Sys)) ih

/-- `affineGateSet.mapSys` produces a list of length `l.length`. -/
theorem length_mapSys (l : List ℕ) (hl : ∀ s ∈ l, s < affineGateSet.numSys) :
    (affineGateSet.mapSys l hl).length = l.length :=
  affineGateSet.mapSys_length l hl

/-- Input system list of any `ValidLayer` equals `List.replicate (layerInWidth d) ()`. -/
theorem layerInSys_eq_replicate {d : LayerDesc} (hd : affineGateSet.ValidLayer d) :
    affineGateSet.layerInSys d hd =
      List.replicate (layerInWidth d) (() : affineCircuitTheory.Sys) := by
  rw [list_eq_replicate_unit (affineGateSet.layerInSys d hd)]
  congr 1
  simp only [GateSet.layerInSys_eq_append, List.length_append, List.length_map, length_mapSys,
    affineGateSet_inSys_length hd.1, layerInWidth]

/-- Output system list of any `ValidLayer` equals `List.replicate (layerOutWidth d) ()`. -/
theorem layerOutSys_eq_replicate {d : LayerDesc} (hd : affineGateSet.ValidLayer d) :
    affineGateSet.layerOutSys d hd =
      List.replicate (layerOutWidth d) (() : affineCircuitTheory.Sys) := by
  rw [list_eq_replicate_unit (affineGateSet.layerOutSys d hd)]
  congr 1
  simp only [GateSet.layerOutSys_eq_append, List.length_append, List.length_map, length_mapSys,
    affineGateSet_outSys_length hd.1, layerOutWidth]

/-- Width-matching criterion for `affineGateSet.ValidDesc`: a list of affine layers is a valid
closed circuit whenever the first input width is `0`, consecutive output/input widths match, and
the final output width is `0`. -/
theorem validDesc_of_widths (ds : List LayerDesc)
    (haff : ∀ t : Fin ds.length, IsAffineLayer (ds.get t))
    (h0 : ∀ hpos : 0 < ds.length, layerInWidth (ds.get ⟨0, hpos⟩) = 0)
    (hmid : ∀ (t : ℕ) (ht : t + 1 < ds.length),
      layerOutWidth (ds.get ⟨t, by omega⟩) = layerInWidth (ds.get ⟨t + 1, ht⟩))
    (hlast : ∀ hpos : 0 < ds.length,
      layerOutWidth (ds.get ⟨ds.length - 1, by omega⟩) = 0) :
    affineGateSet.ValidDesc ds := by
  refine ⟨fun t => (haff t).validLayer, ?_, ?_, ?_⟩
  · intro hpos
    rw [layerInSys_eq_replicate, h0 hpos]; rfl
  · intro t ht
    rw [layerOutSys_eq_replicate, layerInSys_eq_replicate, hmid t ht]
  · intro hpos
    rw [layerOutSys_eq_replicate, hlast hpos]; rfl

/-- Every `mkLayer L g R` with `g < 10` has a single classical outcome. -/
theorem affineGateSet_outcomes_of_lt_ten {g : ℕ} (hg : g < 11) (h10 : g < 10) :
    affineGateSet.outcomes ⟨g, hg⟩ = 1 := by
  match g with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => rfl

/-- Length of `affineGateSet.buildCircuit ds hds` equals `ds.length`. -/
theorem buildCircuit_len_eq (ds : List LayerDesc) (hds : affineGateSet.ValidDesc ds) :
    (affineGateSet.buildCircuit ds hds).len = ds.length :=
  rfl

/-! ### Part 2: Bitstring-indexed state invariant `RepresentsState` and step lemma -/

/-- State-vector representation invariant at layer `k` of a closed `affineGateSet` circuit:
the wire register has `W` bits and the propagated vector equals `f ∘ (bitsEquiv W).symm`. -/
def RepresentsState {ds : List LayerDesc} (hds : affineGateSet.ValidDesc ds)
    (z : (affineGateSet.buildCircuit ds hds).Outcome)
    (k : ℕ) (hk : k ≤ ds.length) (W : ℕ) (f : (Fin W → Bool) → ℝ) : Prop :=
  ∃ hW : affineCircuitTheory.dim ((affineGateSet.buildCircuit ds hds).wires
      ⟨k, Nat.lt_succ_of_le (hk.trans_eq (buildCircuit_len_eq ds hds).symm)⟩) = 2 ^ W,
    ∀ u : Fin W → Bool,
      (affineGateSet.buildCircuit ds hds).evalPrefix z k
          (hk.trans_eq (buildCircuit_len_eq ds hds).symm) (fun _ => 1)
        ((bitsEquiv W u).cast hW.symm) = f u

/-- Base invariant at depth `0`: `0` wires with scalar value `1`. -/
theorem representsState_zero {ds : List LayerDesc} (hds : affineGateSet.ValidDesc ds)
    (z : (affineGateSet.buildCircuit ds hds).Outcome) :
    RepresentsState hds z 0 (Nat.zero_le ds.length) 0 (fun _ => 1) := by
  have hW : affineCircuitTheory.dim
      ((affineGateSet.buildCircuit ds hds).wires
        ⟨0, Nat.lt_succ_of_le ((Nat.zero_le _).trans_eq (buildCircuit_len_eq ds hds).symm)⟩) =
      2 ^ 0 := by
    have hs := (affineGateSet.buildCircuit ds hds).wires_start
    change affineCircuitTheory.dim ((affineGateSet.buildCircuit ds hds).wires 0) = 1
    rw [hs, affineCircuitTheory.dim_nil]
  refine ⟨hW, fun u => ?_⟩
  rw [ClosedCircuit.evalPrefix_zero]

/-- Readout at final depth `ds.length` (`0` wires): `C.prob` equals `f Fin.elim0`. -/
theorem RepresentsState.prob_eq {ds : List LayerDesc} {hds : affineGateSet.ValidDesc ds}
    {z : (affineGateSet.buildCircuit ds hds).Outcome} {f : (Fin 0 → Bool) → ℝ}
    (h : RepresentsState hds z ds.length le_rfl 0 f) :
    (affineGateSet.buildCircuit ds hds).prob affineCircuitTheory.dim_nil z =
      f (fun i => i.elim0) := by
  rcases h with ⟨hW, hf⟩
  have hgen : ∀ (C : ClosedCircuit affineCircuitTheory.dim) (zC : C.Outcome)
      (n : ℕ) (hn : C.len = n) (hle : n ≤ C.len)
      (hWC : affineCircuitTheory.dim (C.wires ⟨n, Nat.lt_succ_of_le hle⟩) = 2 ^ 0),
      C.evalPrefix zC n hle (fun _ => 1) ((bitsEquiv 0 (fun i => i.elim0)).cast hWC.symm) =
        f (fun i => i.elim0) →
      C.prob affineCircuitTheory.dim_nil zC = f (fun i => i.elim0) := by
    intro C zC n hn hle hWC hval
    subst hn
    rw [ClosedCircuit.prob_eq_evalPrefix]
    have hidx : (⟨0, by rw [C.wires_end, affineCircuitTheory.dim_nil]; exact Nat.zero_lt_one⟩ :
        Fin (affineCircuitTheory.dim (C.wires (Fin.last C.len)))) =
        (bitsEquiv 0 (fun i => i.elim0)).cast hWC.symm :=
      Fin.ext rfl
    rw [hidx]
    exact hval
  exact hgen (affineGateSet.buildCircuit ds hds) z ds.length
    (buildCircuit_len_eq ds hds) _ hW (hf (fun i => i.elim0))

/-- Transport `RepresentsState` across an equality of wire widths `W₁ = W₂`. -/
theorem RepresentsState.castWidth {ds : List LayerDesc} {hds : affineGateSet.ValidDesc ds}
    {z : (affineGateSet.buildCircuit ds hds).Outcome} {k : ℕ} {hk : k ≤ ds.length}
    {W₁ W₂ : ℕ} (hEq : W₁ = W₂) {f : (Fin W₁ → Bool) → ℝ}
    (h : RepresentsState hds z k hk W₁ f) :
    RepresentsState hds z k hk W₂ (fun u => f (fun i => u (i.cast hEq))) := by
  subst hEq
  exact h

/-- Extensionality for `RepresentsState` on the represented function `f`. -/
theorem RepresentsState.congr {ds : List LayerDesc} {hds : affineGateSet.ValidDesc ds}
    {z : (affineGateSet.buildCircuit ds hds).Outcome} {k : ℕ} {hk : k ≤ ds.length}
    {W : ℕ} {f g : (Fin W → Bool) → ℝ}
    (h : RepresentsState hds z k hk W f) (hfg : ∀ u, f u = g u) :
    RepresentsState hds z k hk W g := by
  rcases h with ⟨hW, hf⟩
  exact ⟨hW, fun u => (hf u).trans (hfg u)⟩

/-- General one-step propagation lemma for a layer `ds[k] = mkLayer L g R` (`g < 11`), directly
backed by `layerTransf_mulVec_bitsEquiv`. -/
theorem RepresentsState.step {ds : List LayerDesc} {hds : affineGateSet.ValidDesc ds}
    {z : (affineGateSet.buildCircuit ds hds).Outcome}
    {k : ℕ} (hk : k < ds.length) {L g R : ℕ} (hg : g < 11)
    (hdk : ds[k] = mkLayer L g R)
    {f : (Fin (L + (gateInWidth g + R)) → Bool) → ℝ}
    (hprev : RepresentsState hds z k (Nat.le_of_lt hk) (L + (gateInWidth g + R)) f)
    (T : Matrix (Fin (2 ^ gateOutWidth g)) (Fin (2 ^ gateInWidth g)) ℝ)
    (hT : ∀ (a : Fin (affineCircuitTheory.dim
          ((affineGateSet.outSys ⟨g, hg⟩).map affineGateSet.sys)))
        (b : Fin (affineCircuitTheory.dim
          ((affineGateSet.inSys ⟨g, hg⟩).map affineGateSet.sys))),
      affineGateSet.inst ⟨g, hg⟩
        ((z ⟨k, hk⟩).cast (by
          change affineGateSet.outcomes ⟨(ds[k]).2.1, _⟩ = affineGateSet.outcomes ⟨g, hg⟩
          congr 1; exact Fin.ext (by simp [hdk, mkLayer]))) a b =
        T (a.cast (by
            change 2 ^ ((affineGateSet.outSys ⟨g, hg⟩).map affineGateSet.sys).length =
              2 ^ gateOutWidth g
            simp [affineGateSet_outSys_length hg]))
          (b.cast (by
            change 2 ^ ((affineGateSet.inSys ⟨g, hg⟩).map affineGateSet.sys).length =
              2 ^ gateInWidth g
            simp [affineGateSet_inSys_length hg]))) :
    RepresentsState hds z (k + 1) hk (L + (gateOutWidth g + R))
      (fun u =>
        let xL : Fin L → Bool := fun a => u ⟨a.val, by omega⟩
        let xM : Fin (gateOutWidth g) → Bool := fun b => u ⟨L + b.val, by omega⟩
        let xR : Fin R → Bool := fun c => u ⟨L + gateOutWidth g + c.val, by omega⟩
        ∑ yM : Fin (gateInWidth g) → Bool,
          T (bitsEquiv (gateOutWidth g) xM) (bitsEquiv (gateInWidth g) yM) *
            f (appendBits xL (appendBits yM xR))) := by
  rcases hprev with ⟨hWIn, hf⟩
  let u0 : affineCircuitTheory.Sys := ()
  let left : List affineCircuitTheory.Sys := List.replicate L u0
  let right : List affineCircuitTheory.Sys := List.replicate R u0
  let inS : List affineCircuitTheory.Sys := List.replicate (gateInWidth g) u0
  let outS : List affineCircuitTheory.Sys := List.replicate (gateOutWidth g) u0
  have hvalid : affineGateSet.ValidLayer (ds.get ⟨k, hk⟩) :=
    (show ds.get ⟨k, hk⟩ = mkLayer L g R from hdk) ▸ (isAffineLayer_mkLayer hg).validLayer
  have hwIn_eq : (affineGateSet.buildCircuit ds hds).wires (⟨k, hk⟩ : Fin ds.length).castSucc =
      left ++ (inS ++ right) := by
    rw [affineGateSet.buildCircuit_wires_lt ds hds ⟨k, hk⟩ hvalid, layerInSys_eq_replicate]
    have hlen : layerInWidth (ds.get ⟨k, hk⟩) = L + (gateInWidth g + R) := by
      simp only [List.get_eq_getElem, hdk, mkLayer, layerInWidth, List.length_replicate]
    rw [hlen]
    dsimp only [u0, left, inS, right]
    rw [List.replicate_add, List.replicate_add]
    rfl
  have hwOut_eq : (affineGateSet.buildCircuit ds hds).wires (⟨k, hk⟩ : Fin ds.length).succ =
      left ++ (outS ++ right) := by
    rw [affineGateSet.buildCircuit_wires_succ ds hds ⟨k, hk⟩ hvalid, layerOutSys_eq_replicate]
    have hlen : layerOutWidth (ds.get ⟨k, hk⟩) = L + (gateOutWidth g + R) := by
      simp only [List.get_eq_getElem, hdk, mkLayer, layerOutWidth, List.length_replicate]
    rw [hlen]
    dsimp only [u0, left, outS, right]
    rw [List.replicate_add, List.replicate_add]
    rfl
  have hWOut : affineCircuitTheory.dim
      ((affineGateSet.buildCircuit ds hds).wires
        ⟨k + 1, Nat.lt_succ_of_le (hk.trans_eq (buildCircuit_len_eq ds hds).symm)⟩) =
      2 ^ (L + (gateOutWidth g + R)) := by
    change affineCircuitTheory.dim
      ((affineGateSet.buildCircuit ds hds).wires (⟨k, hk⟩ : Fin ds.length).succ) = _
    rw [hwOut_eq]
    change 2 ^ (left ++ (outS ++ right)).length = _
    simp [left, outS, right]
  refine ⟨hWOut, fun u => ?_⟩
  let xL : Fin L → Bool := fun a => u ⟨a.val, by omega⟩
  let xM : Fin (gateOutWidth g) → Bool := fun b => u ⟨L + b.val, by omega⟩
  let xR : Fin R → Bool := fun c => u ⟨L + gateOutWidth g + c.val, by omega⟩
  have hu_eq : u = appendBits xL (appendBits xM xR) := by
    funext i
    rw [appendBits_apply]
    by_cases hi1 : i.val < L
    · simp only [hi1, ↓reduceDIte, xL]
    · simp only [hi1, ↓reduceDIte, appendBits_apply]
      by_cases hi2 : i.val - L < gateOutWidth g
      · simp only [hi2, ↓reduceDIte, xM]
        exact congrArg u (Fin.ext (by dsimp only; omega))
      · simp only [hi2, ↓reduceDIte, xR]
        exact congrArg u (Fin.ext (by dsimp only; omega))
  let v : Fin (2 ^ (L + (gateInWidth g + R))) → ℝ :=
    fun j => f ((bitsEquiv (L + (gateInWidth g + R))).symm j)
  have hInDim : affineCircuitTheory.dim (left ++ (inS ++ right)) =
      2 ^ (L + (gateInWidth g + R)) := by
    change 2 ^ (left ++ (inS ++ right)).length = _
    simp [left, inS, right]
  have hOutDim : affineCircuitTheory.dim (left ++ (outS ++ right)) =
      2 ^ (L + (gateOutWidth g + R)) := by
    change 2 ^ (left ++ (outS ++ right)).length = _
    simp [left, outS, right]
  have hOutD : affineCircuitTheory.dim outS = 2 ^ gateOutWidth g := by
    change 2 ^ outS.length = _; simp [outS]
  have hInD : affineCircuitTheory.dim inS = 2 ^ gateInWidth g := by
    change 2 ^ inS.length = _; simp [inS]
  let T' : Matrix (Fin (affineCircuitTheory.dim outS))
      (Fin (affineCircuitTheory.dim inS)) ℝ :=
    Matrix.of fun a b => T (a.cast hOutD) (b.cast hInD)
  have hmul := layerTransf_mulVec_bitsEquiv (L := L) (inN := gateInWidth g)
    (outN := gateOutWidth g) (R := R) T v xL xM xR
  dsimp only at hmul
  have hv_eval : ∀ w : Fin (L + (gateInWidth g + R)) → Bool,
      v (bitsEquiv (L + (gateInWidth g + R)) w) = f w := fun w => by
    simp [v]
  rw [ClosedCircuit.evalPrefix_succ]
  dsimp only [Matrix.mulVec, dotProduct] at hmul ⊢
  let i0 : Fin (affineCircuitTheory.dim
      ((affineGateSet.buildCircuit ds hds).wires (⟨k, hk⟩ : Fin ds.length).succ)) :=
    (bitsEquiv (L + (gateOutWidth g + R)) u).cast hWOut.symm
  let eqJ : Fin (affineCircuitTheory.dim
        ((affineGateSet.buildCircuit ds hds).wires (⟨k, hk⟩ : Fin ds.length).castSucc)) ≃
      Fin (affineCircuitTheory.dim (left ++ (inS ++ right))) :=
    finCongr (congrArg affineCircuitTheory.dim hwIn_eq)
  have hsum_eq :
      ∑ j : Fin (affineCircuitTheory.dim
          ((affineGateSet.buildCircuit ds hds).wires (⟨k, hk⟩ : Fin ds.length).castSucc)),
        (affineGateSet.buildCircuit ds hds).layerMat ⟨k, hk⟩ (z ⟨k, hk⟩) i0 j *
          (affineGateSet.buildCircuit ds hds).evalPrefix z k
            ((Nat.le_of_lt hk).trans_eq (buildCircuit_len_eq ds hds).symm) (fun _ => 1) j =
      ∑ j : Fin (affineCircuitTheory.dim (left ++ (inS ++ right))),
        affineCircuitTheory.toGPT.layerTransf left right T'
          ((bitsEquiv (L + (gateOutWidth g + R)) (appendBits xL (appendBits xM xR))).cast
            hOutDim.symm) j *
          (v ∘ Fin.cast hInDim) j := by
    refine Fintype.sum_equiv eqJ _ _ fun j => ?_
    congr 1
    · refine (affineGateSet.buildCircuit_layerMat_entry ds hds ⟨k, hk⟩ hvalid
        (z ⟨k, hk⟩) i0 j).trans ?_
      rw [GateSet.layerMat_apply]
      have hleft_eq : affineGateSet.mapSys (ds.get ⟨k, hk⟩).1 hvalid.2.1 = left :=
        (list_eq_replicate_unit _).trans (congrArg (fun n => List.replicate n u0) (by
          simp only [length_mapSys, List.get_eq_getElem, hdk, mkLayer, List.length_replicate]))
      have hright_eq : affineGateSet.mapSys (ds.get ⟨k, hk⟩).2.2 hvalid.2.2 = right :=
        (list_eq_replicate_unit _).trans (congrArg (fun n => List.replicate n u0) (by
          simp only [length_mapSys, List.get_eq_getElem, hdk, mkLayer, List.length_replicate]))
      have hg_val : (ds.get ⟨k, hk⟩).2.1 = g := by
        simp only [List.get_eq_getElem, hdk, mkLayer]
      have hin_eq : (affineGateSet.inSys ⟨(ds.get ⟨k, hk⟩).2.1, hvalid.1⟩).map affineGateSet.sys =
          inS :=
        (list_eq_replicate_unit _).trans (congrArg (fun n => List.replicate n u0) (by
          rw [List.length_map, affineGateSet_inSys_length hvalid.1, hg_val]))
      have hout_eq :
          (affineGateSet.outSys ⟨(ds.get ⟨k, hk⟩).2.1, hvalid.1⟩).map affineGateSet.sys =
          outS :=
        (list_eq_replicate_unit _).trans (congrArg (fun n => List.replicate n u0) (by
          rw [List.length_map, affineGateSet_outSys_length hvalid.1, hg_val]))
      have hg_eq : (⟨(ds.get ⟨k, hk⟩).2.1, hvalid.1⟩ : Fin affineGateSet.numGates) =
          ⟨g, hg⟩ := Fin.ext hg_val
      have hlayer_congr :
          ∀ {L₁ L₂ R₁ R₂ I₁ I₂ O₁ O₂ : List affineCircuitTheory.Sys}
            (hL : L₁ = L₂) (hR : R₁ = R₂) (hI : I₁ = I₂) (hO : O₁ = O₂)
            (M₁ : Matrix (Fin (affineCircuitTheory.dim O₁))
              (Fin (affineCircuitTheory.dim I₁)) ℝ)
            (M₂ : Matrix (Fin (affineCircuitTheory.dim O₂))
              (Fin (affineCircuitTheory.dim I₂)) ℝ)
            (hM : ∀ a b, M₁ a b = M₂ (a.cast (congrArg affineCircuitTheory.dim hO))
              (b.cast (congrArg affineCircuitTheory.dim hI)))
            (r₁ : Fin (affineCircuitTheory.dim (L₁ ++ (O₁ ++ R₁))))
            (r₂ : Fin (affineCircuitTheory.dim (L₂ ++ (O₂ ++ R₂))))
            (c₁ : Fin (affineCircuitTheory.dim (L₁ ++ (I₁ ++ R₁))))
            (c₂ : Fin (affineCircuitTheory.dim (L₂ ++ (I₂ ++ R₂)))),
            r₁.val = r₂.val → c₁.val = c₂.val →
            affineCircuitTheory.toGPT.layerTransf L₁ R₁ M₁ r₁ c₁ =
              affineCircuitTheory.toGPT.layerTransf L₂ R₂ M₂ r₂ c₂ := by
        intro L₁ L₂ R₁ R₂ I₁ I₂ O₁ O₂ hL hR hI hO M₁ M₂ hM r₁ r₂ c₁ c₂ hr hc
        subst hL; subst hR; subst hI; subst hO
        have hM' : M₁ = M₂ := by ext a b; exact hM a b
        have hr' : r₁ = r₂ := Fin.ext hr
        have hc' : c₁ = c₂ := Fin.ext hc
        rw [hM', hr', hc']
      refine hlayer_congr hleft_eq hright_eq hin_eq hout_eq _ T' ?_ _ _ _ _ ?_ ?_
      · intro a b
        have hinst_eq :
            ∀ (g₁ g₂ : Fin affineGateSet.numGates) (hg12 : g₁ = g₂)
              (r : Fin (affineGateSet.outcomes g₁))
              (a' : Fin (affineCircuitTheory.dim ((affineGateSet.outSys g₁).map affineGateSet.sys)))
              (b' : Fin (affineCircuitTheory.dim ((affineGateSet.inSys g₁).map affineGateSet.sys))),
              affineGateSet.inst g₁ r a' b' =
                affineGateSet.inst g₂ (r.cast (congrArg affineGateSet.outcomes hg12))
                  (a'.cast (congrArg (fun x => affineCircuitTheory.dim
                    ((affineGateSet.outSys x).map affineGateSet.sys)) hg12))
                  (b'.cast (congrArg (fun x => affineCircuitTheory.dim
                    ((affineGateSet.inSys x).map affineGateSet.sys)) hg12)) := by
          intro g₁ g₂ hg12 r a' b'; subst hg12; rfl
        refine (hinst_eq _ ⟨g, hg⟩ hg_eq _ a b).trans ?_
        have hr_eq : ((z ⟨k, hk⟩).cast rfl).cast (congrArg affineGateSet.outcomes hg_eq) =
            (z ⟨k, hk⟩).cast (congrArg affineGateSet.outcomes hg_eq) := Fin.ext rfl
        refine (congrArg (fun r => affineGateSet.inst ⟨g, hg⟩ r _ _) hr_eq).trans ?_
        exact (hT _ _).trans rfl
      · exact congrArg (fun w => (bitsEquiv (L + (gateOutWidth g + R)) w).val) hu_eq
      · simp only [eqJ, finCongr_apply, Fin.val_cast]
    · have hj_eq : j = (bitsEquiv (L + (gateInWidth g + R))
          ((bitsEquiv (L + (gateInWidth g + R))).symm ((eqJ j).cast hInDim))).cast hWIn.symm := by
        ext
        simp only [Fin.val_cast, Equiv.apply_symm_apply, eqJ, finCongr_apply]
      conv_lhs => rw [hj_eq]
      rw [hf]
      rfl
  refine (hsum_eq.trans hmul).trans ?_
  refine Finset.sum_congr rfl fun yM _ => ?_
  rw [hv_eval]

/-! ### Part 3: Specialized one-layer propagation lemmas for every gate in `affineGateSet` -/

/-- Helper: 1-bit preparation weight function for gates `0` (`prep0`), `1` (`prep1`), and
`2` (`prepCoin`). -/
@[expose] noncomputable def prep1Weight : ℕ → Bool → ℝ
  | 0, b => if b then 0 else 1
  | 1, b => if b then 1 else 0
  | 2, _ => 1 / 2
  | _, _ => 0

/-- Evaluation of `prep1Weight` on gate `0` (`prep0`). -/
@[simp] theorem prep1Weight_zero (b : Bool) : prep1Weight 0 b = if b then 0 else 1 := rfl
/-- Evaluation of `prep1Weight` on gate `1` (`prep1`). -/
@[simp] theorem prep1Weight_one (b : Bool) : prep1Weight 1 b = if b then 1 else 0 := rfl
/-- Evaluation of `prep1Weight` on gate `2` (`prepCoin`). -/
@[simp] theorem prep1Weight_two (b : Bool) : prep1Weight 2 b = 1 / 2 := rfl

/-- Helper: 2-bit preparation weight function for gates `3` (`prepFork`: `![1, 0, 1, -1]`) and
`4` (`prepSignPair`: `![1, -1, 1, 0]`). -/
@[expose] def prep2Weight : ℕ → Bool → Bool → ℝ
  | 3, false, false => 1
  | 3, false, true => 0
  | 3, true, false => 1
  | 3, true, true => -1
  | 4, false, false => 1
  | 4, false, true => -1
  | 4, true, false => 1
  | 4, true, true => 0
  | _, _, _ => 0

/-- Evaluation of `prep2Weight` on gate `3` (`prepFork`). -/
theorem prep2Weight_three (b₀ b₁ : Bool) :
    prep2Weight 3 b₀ b₁ = match b₀, b₁ with
      | false, false => 1 | false, true => 0 | true, false => 1 | true, true => -1 := by
  cases b₀ <;> cases b₁ <;> rfl

/-- Evaluation of `prep2Weight` on gate `4` (`prepSignPair`). -/
theorem prep2Weight_four (b₀ b₁ : Bool) :
    prep2Weight 4 b₀ b₁ = match b₀, b₁ with
      | false, false => 1 | false, true => -1 | true, false => 1 | true, true => 0 := by
  cases b₀ <;> cases b₁ <;> rfl

/-- One-step propagation for single-bit preparation gates `g ∈ {0, 1, 2}` appended on the right. -/
theorem RepresentsState.step_prep1 {ds : List LayerDesc} {hds : affineGateSet.ValidDesc ds}
    {z : (affineGateSet.buildCircuit ds hds).Outcome}
    {k : ℕ} (hk : k < ds.length) {L g : ℕ} (hg : g = 0 ∨ g = 1 ∨ g = 2)
    (hdk : ds[k] = mkLayer L g 0)
    {f : (Fin L → Bool) → ℝ}
    (hprev : RepresentsState hds z k (Nat.le_of_lt hk) L f) :
    RepresentsState hds z (k + 1) hk (L + 1)
      (fun u => prep1Weight g (u ⟨L, by omega⟩) * f (fun i => u ⟨i.val, by omega⟩)) := by
  have hg11 : g < 11 := by omega
  have hin : gateInWidth g = 0 := by rcases hg with rfl | rfl | rfl <;> rfl
  have hout : gateOutWidth g = 1 := by rcases hg with rfl | rfl | rfl <;> rfl
  let T : Matrix (Fin (2 ^ gateOutWidth g)) (Fin (2 ^ gateInWidth g)) ℝ :=
    Matrix.of fun a _ => prep1Weight g (decide (a.val = 1))
  have hT : ∀ (a : Fin (affineCircuitTheory.dim
        ((affineGateSet.outSys ⟨g, hg11⟩).map affineGateSet.sys)))
      (b : Fin (affineCircuitTheory.dim
        ((affineGateSet.inSys ⟨g, hg11⟩).map affineGateSet.sys))),
      affineGateSet.inst ⟨g, hg11⟩
        ((z ⟨k, hk⟩).cast (by
          change affineGateSet.outcomes ⟨(ds[k]).2.1, _⟩ = affineGateSet.outcomes ⟨g, hg11⟩
          congr 1; exact Fin.ext (by simp [hdk, mkLayer]))) a b =
        T (a.cast (by
            change 2 ^ ((affineGateSet.outSys ⟨g, hg11⟩).map affineGateSet.sys).length =
              2 ^ gateOutWidth g
            simp [affineGateSet_outSys_length hg11]))
          (b.cast (by
            change 2 ^ ((affineGateSet.inSys ⟨g, hg11⟩).map affineGateSet.sys).length =
              2 ^ gateInWidth g
            simp [affineGateSet_inSys_length hg11])) := by
    rcases hg with rfl | rfl | rfl
    · intro a b
      have hfin : ∀ (a0 : Fin 2) (b0 : Fin 1),
          stateToMatrix (d := 2) (d0 := 1) ![1, 0] a0 b0 =
            prep1Weight 0 (decide (a0.val = 1)) := fun a0 b0 => by
        rw [stateToMatrix_apply]; fin_cases a0 <;> simp [prep1Weight]
      exact hfin a b
    · intro a b
      have hfin : ∀ (a0 : Fin 2) (b0 : Fin 1),
          stateToMatrix (d := 2) (d0 := 1) ![0, 1] a0 b0 =
            prep1Weight 1 (decide (a0.val = 1)) := fun a0 b0 => by
        rw [stateToMatrix_apply]; fin_cases a0 <;> simp [prep1Weight]
      exact hfin a b
    · intro a b
      have hfin : ∀ (a0 : Fin 2) (b0 : Fin 1),
          stateToMatrix (d := 2) (d0 := 1) ![1 / 2, 1 / 2] a0 b0 =
            prep1Weight 2 (decide (a0.val = 1)) := fun a0 b0 => by
        rw [stateToMatrix_apply]; fin_cases a0 <;> simp [prep1Weight]
      exact hfin a b
  have hprev' : RepresentsState hds z k (Nat.le_of_lt hk) (L + (gateInWidth g + 0))
      (fun u => f (fun i => u (i.cast (by omega)))) :=
    hprev.castWidth (by omega)
  have hstep := (hprev'.step hk hg11 hdk T hT).castWidth (W₂ := L + 1) (by omega)
  refine hstep.congr fun u => ?_
  dsimp only
  have hsum : ∀ (m₀ m₁ : ℕ) (hm₀ : m₀ = 0) (hm₁ : m₁ = 1)
      (hL0 : L = L + (m₀ + 0))
      (T' : Matrix (Fin (2 ^ m₁)) (Fin (2 ^ m₀)) ℝ)
      (hT' : ∀ a b, T' a b = prep1Weight g (decide (a.val = 1)))
      (xL : Fin L → Bool) (xM : Fin m₁ → Bool) (xR : Fin 0 → Bool)
      (hxL : ∀ i : Fin L, xL i = u ⟨i.val, by omega⟩)
      (hxM : xM ⟨0, by omega⟩ = u ⟨L, by omega⟩),
      (∑ yM : Fin m₀ → Bool,
        T' (bitsEquiv m₁ xM) (bitsEquiv m₀ yM) *
          f (fun i => appendBits xL (appendBits yM xR) (i.cast hL0))) =
      prep1Weight g (u ⟨L, by omega⟩) * f (fun i => u ⟨i.val, by omega⟩) := by
    intro m₀ m₁ hm₀ hm₁ hL0 T' hT' xL xM xR hxL hxM
    subst m₀; subst m₁
    have huniq : ∀ yM : Fin 0 → Bool, yM = fun i => i.elim0 := fun yM => funext fun i => i.elim0
    rw [Fintype.sum_eq_single (fun i => i.elim0) (fun yM hy => absurd (huniq yM) hy)]
    rw [hT', bitsEquiv_one_val]
    have hxM0 : xM 0 = u ⟨L, by omega⟩ := hxM
    rw [hxM0]
    congr 1
    · cases u ⟨L, by omega⟩ <;> simp
    · congr 1
      funext i
      rw [appendBits_left _ _ _ (by simp)]
      exact hxL i
  exact hsum (gateInWidth g) (gateOutWidth g) hin hout (by omega) T (fun _ _ => rfl)
    (fun a => u (Fin.cast _ ⟨a.val, by omega⟩))
    (fun b => u (Fin.cast _ ⟨L + b.val, by omega⟩))
    (fun c => u (Fin.cast _ ⟨L + gateOutWidth g + c.val, by omega⟩))
    (fun _ => congrArg u (Fin.ext rfl))
    (congrArg u (Fin.ext (by simp)))

/-- One-step propagation for two-bit preparation gates `g ∈ {3, 4}` (`prepFork`, `prepSignPair`)
appended on the right. -/
theorem RepresentsState.step_prep2 {ds : List LayerDesc} {hds : affineGateSet.ValidDesc ds}
    {z : (affineGateSet.buildCircuit ds hds).Outcome}
    {k : ℕ} (hk : k < ds.length) {L g : ℕ} (hg : g = 3 ∨ g = 4)
    (hdk : ds[k] = mkLayer L g 0)
    {f : (Fin L → Bool) → ℝ}
    (hprev : RepresentsState hds z k (Nat.le_of_lt hk) L f) :
    RepresentsState hds z (k + 1) hk (L + 2)
      (fun u => prep2Weight g (u ⟨L, by omega⟩) (u ⟨L + 1, by omega⟩) *
        f (fun i => u ⟨i.val, by omega⟩)) := by
  have hg11 : g < 11 := by omega
  have hin : gateInWidth g = 0 := by rcases hg with rfl | rfl <;> rfl
  have hout : gateOutWidth g = 2 := by rcases hg with rfl | rfl <;> rfl
  let T : Matrix (Fin (2 ^ gateOutWidth g)) (Fin (2 ^ gateInWidth g)) ℝ :=
    Matrix.of fun a _ => prep2Weight g (decide (2 ≤ a.val)) (decide (a.val % 2 = 1))
  have hT : ∀ (a : Fin (affineCircuitTheory.dim
        ((affineGateSet.outSys ⟨g, hg11⟩).map affineGateSet.sys)))
      (b : Fin (affineCircuitTheory.dim
        ((affineGateSet.inSys ⟨g, hg11⟩).map affineGateSet.sys))),
      affineGateSet.inst ⟨g, hg11⟩
        ((z ⟨k, hk⟩).cast (by
          change affineGateSet.outcomes ⟨(ds[k]).2.1, _⟩ = affineGateSet.outcomes ⟨g, hg11⟩
          congr 1; exact Fin.ext (by simp [hdk, mkLayer]))) a b =
        T (a.cast (by
            change 2 ^ ((affineGateSet.outSys ⟨g, hg11⟩).map affineGateSet.sys).length =
              2 ^ gateOutWidth g
            simp [affineGateSet_outSys_length hg11]))
          (b.cast (by
            change 2 ^ ((affineGateSet.inSys ⟨g, hg11⟩).map affineGateSet.sys).length =
              2 ^ gateInWidth g
            simp [affineGateSet_inSys_length hg11])) := by
    rcases hg with rfl | rfl
    · intro a b
      have hfin : ∀ (a0 : Fin 4) (b0 : Fin 1),
          stateToMatrix (d := 4) (d0 := 1) ![1, 0, 1, -1] a0 b0 =
            prep2Weight 3 (decide (2 ≤ a0.val)) (decide (a0.val % 2 = 1)) := fun a0 b0 => by
        rw [stateToMatrix_apply]; fin_cases a0 <;> simp [prep2Weight]
      exact hfin a b
    · intro a b
      have hfin : ∀ (a0 : Fin 4) (b0 : Fin 1),
          stateToMatrix (d := 4) (d0 := 1) ![1, -1, 1, 0] a0 b0 =
            prep2Weight 4 (decide (2 ≤ a0.val)) (decide (a0.val % 2 = 1)) := fun a0 b0 => by
        rw [stateToMatrix_apply]; fin_cases a0 <;> simp [prep2Weight]
      exact hfin a b
  have hprev' : RepresentsState hds z k (Nat.le_of_lt hk) (L + (gateInWidth g + 0))
      (fun u => f (fun i => u (i.cast (by omega)))) :=
    hprev.castWidth (by omega)
  have hstep := (hprev'.step hk hg11 hdk T hT).castWidth (W₂ := L + 2) (by omega)
  refine hstep.congr fun u => ?_
  dsimp only
  have hsum : ∀ (m₀ m₁ : ℕ) (hm₀ : m₀ = 0) (hm₁ : m₁ = 2)
      (hL0 : L = L + (m₀ + 0))
      (T' : Matrix (Fin (2 ^ m₁)) (Fin (2 ^ m₀)) ℝ)
      (hT' : ∀ a b, T' a b = prep2Weight g (decide (2 ≤ a.val)) (decide (a.val % 2 = 1)))
      (xL : Fin L → Bool) (xM : Fin m₁ → Bool) (xR : Fin 0 → Bool)
      (hxL : ∀ i : Fin L, xL i = u ⟨i.val, by omega⟩)
      (hxM0 : xM ⟨0, by omega⟩ = u ⟨L, by omega⟩)
      (hxM1 : xM ⟨1, by omega⟩ = u ⟨L + 1, by omega⟩),
      (∑ yM : Fin m₀ → Bool,
        T' (bitsEquiv m₁ xM) (bitsEquiv m₀ yM) *
          f (fun i => appendBits xL (appendBits yM xR) (i.cast hL0))) =
      prep2Weight g (u ⟨L, by omega⟩) (u ⟨L + 1, by omega⟩) *
        f (fun i => u ⟨i.val, by omega⟩) := by
    intro m₀ m₁ hm₀ hm₁ hL0 T' hT' xL xM xR hxL hxM0 hxM1
    subst m₀; subst m₁
    have huniq : ∀ yM : Fin 0 → Bool, yM = fun i => i.elim0 := fun yM => funext fun i => i.elim0
    rw [Fintype.sum_eq_single (fun i => i.elim0) (fun yM hy => absurd (huniq yM) hy)]
    rw [hT', bitsEquiv_two_val]
    have h0 : xM 0 = u ⟨L, by omega⟩ := hxM0
    have h1 : xM 1 = u ⟨L + 1, by omega⟩ := hxM1
    rw [h0, h1]
    congr 1
    · cases u ⟨L, by omega⟩ <;> cases u ⟨L + 1, by omega⟩ <;> simp
    · congr 1
      funext i
      rw [appendBits_left _ _ _ (by simp)]
      exact hxL i
  exact hsum (gateInWidth g) (gateOutWidth g) hin hout (by omega) T (fun _ _ => rfl)
    (fun a => u (Fin.cast _ ⟨a.val, by omega⟩))
    (fun b => u (Fin.cast _ ⟨L + b.val, by omega⟩))
    (fun c => u (Fin.cast _ ⟨L + gateOutWidth g + c.val, by omega⟩))
    (fun _ => congrArg u (Fin.ext rfl))
    (congrArg u (Fin.ext (by simp)))
    (congrArg u (Fin.ext (by simp)))

/-- Helper: apply a local `m`-bit permutation `π` to wires `L .. L + m - 1` of a `W`-bit string. -/
private def applyLocalPerm {W L m : ℕ} (hLm : L + m ≤ W)
    (π : (Fin m → Bool) → (Fin m → Bool)) (u : Fin W → Bool) : Fin W → Bool :=
  fun i =>
    if h1 : i.val < L then u i
    else if h2 : i.val - L < m then π (fun b => u ⟨L + b.val, by omega⟩) ⟨i.val - L, h2⟩
    else u i

/-- General propagation lemma for any involution gate `g ∈ {5, 6, 7, 8}` on `m` contiguous wires
starting at `L`. -/
private theorem RepresentsState.step_perm {ds : List LayerDesc} {hds : affineGateSet.ValidDesc ds}
    {z : (affineGateSet.buildCircuit ds hds).Outcome}
    {k : ℕ} (hk : k < ds.length) {W L m g : ℕ} (hg : g < 11) (hLm : L + m ≤ W)
    (hin : gateInWidth g = m) (hout : gateOutWidth g = m)
    (hdk : ds[k] = mkLayer L g (W - m - L))
    (π : (Fin m → Bool) → (Fin m → Bool)) (hinv : ∀ x, π (π x) = x)
    (hinst : ∀ (a : Fin (affineCircuitTheory.dim
          ((affineGateSet.outSys ⟨g, hg⟩).map affineGateSet.sys)))
        (b : Fin (affineCircuitTheory.dim
          ((affineGateSet.inSys ⟨g, hg⟩).map affineGateSet.sys))),
      affineGateSet.inst ⟨g, hg⟩
        ((z ⟨k, hk⟩).cast (by
          change affineGateSet.outcomes ⟨(ds[k]).2.1, _⟩ = affineGateSet.outcomes ⟨g, hg⟩
          congr 1; exact Fin.ext (by simp [hdk, mkLayer]))) a b =
        boolPermMat m π
          (a.cast (by
            change 2 ^ ((affineGateSet.outSys ⟨g, hg⟩).map affineGateSet.sys).length = 2 ^ m
            simp [affineGateSet_outSys_length hg, hout]))
          (b.cast (by
            change 2 ^ ((affineGateSet.inSys ⟨g, hg⟩).map affineGateSet.sys).length = 2 ^ m
            simp [affineGateSet_inSys_length hg, hin])))
    {f : (Fin W → Bool) → ℝ}
    (hprev : RepresentsState hds z k (Nat.le_of_lt hk) W f) :
    RepresentsState hds z (k + 1) hk W (fun u => f (applyLocalPerm hLm π u)) := by
  let R := W - m - L
  have hW_eq : L + (gateInWidth g + R) = W := by omega
  have hW_out : L + (gateOutWidth g + R) = W := by omega
  let T : Matrix (Fin (2 ^ gateOutWidth g)) (Fin (2 ^ gateInWidth g)) ℝ :=
    Matrix.of fun a b => boolPermMat m π (a.cast (by rw [hout])) (b.cast (by rw [hin]))
  have hT : ∀ (a : Fin (affineCircuitTheory.dim
        ((affineGateSet.outSys ⟨g, hg⟩).map affineGateSet.sys)))
      (b : Fin (affineCircuitTheory.dim
        ((affineGateSet.inSys ⟨g, hg⟩).map affineGateSet.sys))),
      affineGateSet.inst ⟨g, hg⟩
        ((z ⟨k, hk⟩).cast (by
          change affineGateSet.outcomes ⟨(ds[k]).2.1, _⟩ = affineGateSet.outcomes ⟨g, hg⟩
          congr 1; exact Fin.ext (by simp [hdk, mkLayer]))) a b =
        T (a.cast (by
            change 2 ^ ((affineGateSet.outSys ⟨g, hg⟩).map affineGateSet.sys).length =
              2 ^ gateOutWidth g
            simp [affineGateSet_outSys_length hg]))
          (b.cast (by
            change 2 ^ ((affineGateSet.inSys ⟨g, hg⟩).map affineGateSet.sys).length =
              2 ^ gateInWidth g
            simp [affineGateSet_inSys_length hg])) := fun a b => by
    rw [hinst a b]
    dsimp only [T, Matrix.of_apply]
    rfl
  have hprev' : RepresentsState hds z k (Nat.le_of_lt hk) (L + (gateInWidth g + R))
      (fun u => f (fun i => u (i.cast hW_eq.symm))) :=
    hprev.castWidth hW_eq.symm
  have hstep := (hprev'.step hk hg hdk T hT).castWidth (W₂ := W) hW_out
  refine hstep.congr fun u => ?_
  dsimp only
  have hsum : ∀ (m₁ m₂ : ℕ) (hm₁ : m₁ = m) (hm₂ : m₂ = m)
      (hL1 : L + (m₁ + R) = W) (hL2 : L + (m₂ + R) = W)
      (T' : Matrix (Fin (2 ^ m₂)) (Fin (2 ^ m₁)) ℝ)
      (hT' : ∀ a b, T' a b = boolPermMat m π (a.cast (by rw [hm₂])) (b.cast (by rw [hm₁])))
      (xL : Fin L → Bool) (xM : Fin m₂ → Bool) (xR : Fin R → Bool)
      (hxL : ∀ a : Fin L, xL a = u ⟨a.val, by omega⟩)
      (hxM : ∀ b : Fin m₂, xM b = u ⟨L + b.val, by omega⟩)
      (hxR : ∀ c : Fin R, xR c = u ⟨L + m₂ + c.val, by omega⟩),
      (∑ yM : Fin m₁ → Bool,
        T' (bitsEquiv m₂ xM) (bitsEquiv m₁ yM) *
          f (fun i => appendBits xL (appendBits yM xR) (i.cast hL1.symm))) =
      f (applyLocalPerm hLm π u) := by
    intro m₁ m₂ hm₁ hm₂ hL1 hL2 T' hT' xL xM xR hxL hxM hxR
    subst m₁; subst m₂
    rw [Fintype.sum_eq_single (π xM)]
    · rw [hT']
      simp only [Fin.cast_refl, id_eq, boolPermMat_apply, Equiv.symm_apply_apply,
        hinv xM, ↓reduceIte, one_mul]
      congr 1
      funext i
      rw [appendBits_apply]
      dsimp only [applyLocalPerm]
      by_cases hi1 : i.val < L
      · simp only [Fin.val_cast, hi1, ↓reduceDIte]
        exact hxL ⟨i.val, hi1⟩
      · simp only [Fin.val_cast, hi1, ↓reduceDIte, appendBits_apply]
        by_cases hi2 : i.val - L < m
        · simp only [hi2, ↓reduceDIte]
          have hxMeq : xM = fun b => u ⟨L + b.val, by omega⟩ := funext hxM
          rw [hxMeq]
        · simp only [hi2, ↓reduceDIte]
          rw [hxR ⟨i.val - L - m, by omega⟩]
          exact congrArg u (Fin.ext (by dsimp only; omega))
    · intro yM hyM
      rw [hT']
      simp only [Fin.cast_refl, id_eq, boolPermMat_apply, Equiv.symm_apply_apply]
      have hne : bitsEquiv m xM ≠ bitsEquiv m (π yM) := fun h => by
        have h1 : xM = π yM := (bitsEquiv m).injective h
        have h2 : π xM = yM := by rw [h1, hinv yM]
        exact hyM h2.symm
      simp only [hne, ↓reduceIte, zero_mul]
  exact hsum (gateInWidth g) (gateOutWidth g) hin hout hW_eq hW_out T (fun _ _ => rfl)
    (fun a => u (Fin.cast hW_out ⟨a.val, by omega⟩))
    (fun b => u (Fin.cast hW_out ⟨L + b.val, by omega⟩))
    (fun c => u (Fin.cast hW_out ⟨L + gateOutWidth g + c.val, by omega⟩))
    (fun _ => congrArg u (Fin.ext rfl))
    (fun _ => congrArg u (Fin.ext rfl))
    (fun _ => congrArg u (Fin.ext rfl))

/-- One-step propagation for `NOT` (gate `5`) on wire `t < W`. -/
theorem RepresentsState.step_not {ds : List LayerDesc} {hds : affineGateSet.ValidDesc ds}
    {z : (affineGateSet.buildCircuit ds hds).Outcome}
    {k : ℕ} (hk : k < ds.length) {W t : ℕ} (ht : t < W)
    (hdk : ds[k] = mkLayer t 5 (W - 1 - t))
    {f : (Fin W → Bool) → ℝ}
    (hprev : RepresentsState hds z k (Nat.le_of_lt hk) W f) :
    RepresentsState hds z (k + 1) hk W (fun u => f (classicalStep (false, t, []) u)) := by
  have hstep := hprev.step_perm hk (m := 1) (g := 5) (by omega) (by omega) rfl rfl hdk notPerm
    notPerm_involutive (fun a b => rfl)
  refine hstep.congr fun u => congrArg f (funext fun i => ?_)
  dsimp only [applyLocalPerm, classicalStep, target_mk, controls_mk]
  simp only [ht, ↓reduceDIte, List.all_nil, Bool.xor_true]
  by_cases hi : i.val = t
  · have hi_fin : i = ⟨t, ht⟩ := Fin.ext hi
    rw [hi_fin]
    simp [notPerm_apply]
  · have hi_ne : i ≠ ⟨t, ht⟩ := fun h => hi (congrArg Fin.val h)
    rw [Function.update_of_ne hi_ne]
    by_cases h1 : i.val < t
    · simp [h1]
    · have h2 : ¬ (i.val - t < 1) := by omega
      simp [h1, h2]

/-- One-step propagation for adjacent `SWAP` (gate `7`) on wires `(a, a + 1)` (`a + 1 < W`). -/
theorem RepresentsState.step_swapAdj {ds : List LayerDesc} {hds : affineGateSet.ValidDesc ds}
    {z : (affineGateSet.buildCircuit ds hds).Outcome}
    {k : ℕ} (hk : k < ds.length) {W a : ℕ} (ha : a + 1 < W)
    (hdk : ds[k] = mkLayer a 7 (W - 2 - a))
    {f : (Fin W → Bool) → ℝ}
    (hprev : RepresentsState hds z k (Nat.le_of_lt hk) W f) :
    RepresentsState hds z (k + 1) hk W
      (fun u => f (u ∘ Equiv.swap (⟨a, by omega⟩ : Fin W) ⟨a + 1, ha⟩)) := by
  have hstep := hprev.step_perm hk (m := 2) (g := 7) (by omega) (by omega) rfl rfl hdk swapPerm
    swapPerm_involutive (fun a' b' => rfl)
  refine hstep.congr fun u => congrArg f (funext fun i => ?_)
  dsimp only [applyLocalPerm, Function.comp_apply]
  by_cases h0 : i.val = a
  · have hi : i = ⟨a, by omega⟩ := Fin.ext h0
    rw [hi]
    have hlt : ¬ (a < a) := Nat.lt_irrefl a
    have hsub : a - a < 2 := by omega
    simp only [hlt, hsub, ↓reduceDIte, Equiv.swap_apply_left]
    have hidx : (⟨a - a, hsub⟩ : Fin 2) = 0 := Fin.ext (by simp)
    rw [hidx, (swapPerm_apply _).1]
    rfl
  · by_cases h1 : i.val = a + 1
    · have hi : i = ⟨a + 1, ha⟩ := Fin.ext h1
      rw [hi]
      have hlt : ¬ (a + 1 < a) := by omega
      have hsub : a + 1 - a < 2 := by omega
      simp only [hlt, hsub, ↓reduceDIte, Equiv.swap_apply_right]
      have hidx : (⟨a + 1 - a, hsub⟩ : Fin 2) = 1 := Fin.ext (by simp)
      rw [hidx, (swapPerm_apply _).2]
      rfl
    · have hne0 : i ≠ ⟨a, by omega⟩ := fun h => h0 (congrArg Fin.val h)
      have hne1 : i ≠ ⟨a + 1, ha⟩ := fun h => h1 (congrArg Fin.val h)
      rw [Equiv.swap_apply_of_ne_of_ne hne0 hne1]
      by_cases hlt : i.val < a
      · simp [hlt]
      · have hsub : ¬ (i.val - a < 2) := by omega
        simp [hlt, hsub]

/-- One-step propagation for local `CNOT` (gate `6`) on wires `(0, 1)` (`2 ≤ W`). -/
theorem RepresentsState.step_cnot01 {ds : List LayerDesc} {hds : affineGateSet.ValidDesc ds}
    {z : (affineGateSet.buildCircuit ds hds).Outcome}
    {k : ℕ} (hk : k < ds.length) {W : ℕ} (hW : 2 ≤ W)
    (hdk : ds[k] = mkLayer 0 6 (W - 2))
    {f : (Fin W → Bool) → ℝ}
    (hprev : RepresentsState hds z k (Nat.le_of_lt hk) W f) :
    RepresentsState hds z (k + 1) hk W (fun u => f (classicalStep (false, 1, [0]) u)) := by
  have hdk' : ds[k] = mkLayer 0 6 (W - 2 - 0) := by simpa using hdk
  have hstep := hprev.step_perm hk (m := 2) (g := 6) (by omega) (by omega) rfl rfl hdk' cnotPerm
    cnotPerm_involutive (fun a' b' => rfl)
  refine hstep.congr fun u => congrArg f (funext fun i => ?_)
  dsimp only [applyLocalPerm, classicalStep, target_mk, controls_mk]
  have h1 : 1 < W := by omega
  simp only [h1, ↓reduceDIte, List.all_cons, List.all_nil, Bool.and_true]
  by_cases hi1 : i.val = 1
  · have hi : i = ⟨1, h1⟩ := Fin.ext hi1
    rw [hi]
    simp only [Nat.not_lt_zero, ↓reduceDIte, Nat.sub_zero, Nat.one_lt_two, Function.update_self]
    have hidx : (⟨1, Nat.one_lt_two⟩ : Fin 2) = 1 := rfl
    rw [hidx, (cnotPerm_apply _).2, readBit_of_lt u (by omega : 0 < W)]
    rfl
  · have hne : i ≠ ⟨1, h1⟩ := fun h => hi1 (congrArg Fin.val h)
    rw [Function.update_of_ne hne]
    by_cases hi0 : i.val = 0
    · have hi : i = ⟨0, by omega⟩ := Fin.ext hi0
      rw [hi]
      simp only [Nat.not_lt_zero, ↓reduceDIte, Nat.sub_zero, Nat.zero_lt_two]
      have hidx : (⟨0, Nat.zero_lt_two⟩ : Fin 2) = 0 := rfl
      rw [hidx, (cnotPerm_apply _).1]
      rfl
    · have h2 : ¬ (i.val < 2) := by omega
      simp [h2]

/-- One-step propagation for local `Toffoli` (gate `8`) on wires `(0, 1, 2)` (`3 ≤ W`). -/
theorem RepresentsState.step_toffoli012 {ds : List LayerDesc} {hds : affineGateSet.ValidDesc ds}
    {z : (affineGateSet.buildCircuit ds hds).Outcome}
    {k : ℕ} (hk : k < ds.length) {W : ℕ} (hW : 3 ≤ W)
    (hdk : ds[k] = mkLayer 0 8 (W - 3))
    {f : (Fin W → Bool) → ℝ}
    (hprev : RepresentsState hds z k (Nat.le_of_lt hk) W f) :
    RepresentsState hds z (k + 1) hk W (fun u => f (classicalStep (false, 2, [0, 1]) u)) := by
  have hdk' : ds[k] = mkLayer 0 8 (W - 3 - 0) := by simpa using hdk
  have hstep := hprev.step_perm hk (m := 3) (g := 8) (by omega) (by omega) rfl rfl hdk'
    toffoliPerm toffoliPerm_involutive (fun a' b' => rfl)
  refine hstep.congr fun u => congrArg f (funext fun i => ?_)
  dsimp only [applyLocalPerm, classicalStep, target_mk, controls_mk]
  have h2 : 2 < W := by omega
  simp only [h2, ↓reduceDIte, List.all_cons, List.all_nil, Bool.and_true]
  by_cases hi2 : i.val = 2
  · have hi : i = ⟨2, h2⟩ := Fin.ext hi2
    rw [hi]
    have hlt2 : 2 < 3 := by omega
    simp only [Nat.not_lt_zero, ↓reduceDIte, Nat.sub_zero, hlt2, Function.update_self]
    have hidx : (⟨2, hlt2⟩ : Fin 3) = 2 := rfl
    rw [hidx, (toffoliPerm_apply _).2.2, readBit_of_lt u (by omega : 0 < W),
      readBit_of_lt u (by omega : 1 < W)]
    rfl
  · have hne : i ≠ ⟨2, h2⟩ := fun h => hi2 (congrArg Fin.val h)
    rw [Function.update_of_ne hne]
    by_cases hi0 : i.val = 0
    · have hi : i = ⟨0, by omega⟩ := Fin.ext hi0
      rw [hi]
      simp only [Nat.not_lt_zero, ↓reduceDIte, Nat.sub_zero, Nat.zero_lt_succ]
      have hidx : (⟨0, Nat.zero_lt_succ 2⟩ : Fin 3) = 0 := rfl
      rw [hidx, (toffoliPerm_apply _).1]
      rfl
    · by_cases hi1 : i.val = 1
      · have hi : i = ⟨1, by omega⟩ := Fin.ext hi1
        rw [hi]
        have hlt1 : 1 < 3 := by omega
        simp only [Nat.not_lt_zero, ↓reduceDIte, Nat.sub_zero, hlt1]
        have hidx : (⟨1, hlt1⟩ : Fin 3) = 1 := rfl
        rw [hidx, (toffoliPerm_apply _).2.1]
        rfl
      · have h3 : ¬ (i.val < 3) := by omega
        simp [h3]

/-- One-step propagation for discarding wire `0` (gate `9` at `(0, m)`): sums over bit `0`. -/
theorem RepresentsState.step_discard0 {ds : List LayerDesc} {hds : affineGateSet.ValidDesc ds}
    {z : (affineGateSet.buildCircuit ds hds).Outcome}
    {k : ℕ} (hk : k < ds.length) {m : ℕ}
    (hdk : ds[k] = mkLayer 0 9 m)
    {f : (Fin (m + 1) → Bool) → ℝ}
    (hprev : RepresentsState hds z k (Nat.le_of_lt hk) (m + 1) f) :
    RepresentsState hds z (k + 1) hk m (fun u => ∑ b : Bool, f (Fin.cases b u)) := by
  have h9 : 9 < 11 := by omega
  have hin : gateInWidth 9 = 1 := rfl
  have hout : gateOutWidth 9 = 0 := rfl
  let T : Matrix (Fin (2 ^ gateOutWidth 9)) (Fin (2 ^ gateInWidth 9)) ℝ :=
    Matrix.of fun _ _ => 1
  have hT : ∀ (a : Fin (affineCircuitTheory.dim
        ((affineGateSet.outSys ⟨9, h9⟩).map affineGateSet.sys)))
      (b : Fin (affineCircuitTheory.dim
        ((affineGateSet.inSys ⟨9, h9⟩).map affineGateSet.sys))),
      affineGateSet.inst ⟨9, h9⟩
        ((z ⟨k, hk⟩).cast (by
          change affineGateSet.outcomes ⟨(ds[k]).2.1, _⟩ = affineGateSet.outcomes ⟨9, h9⟩
          congr 1; exact Fin.ext (by simp [hdk, mkLayer]))) a b =
        T (a.cast (by
            change 2 ^ ((affineGateSet.outSys ⟨9, h9⟩).map affineGateSet.sys).length =
              2 ^ gateOutWidth 9
            simp [affineGateSet_outSys_length h9]))
          (b.cast (by
            change 2 ^ ((affineGateSet.inSys ⟨9, h9⟩).map affineGateSet.sys).length =
              2 ^ gateInWidth 9
            simp [affineGateSet_inSys_length h9])) := by
    intro a b
    have hfin : ∀ (a0 : Fin 1) (b0 : Fin 2),
        effectToMatrix (d := 2) (d0 := 1) ![1, 1] a0 b0 = 1 := fun a0 b0 => by
      rw [effectToMatrix_apply]; fin_cases b0 <;> rfl
    exact hfin a b
  have hprev' : RepresentsState hds z k (Nat.le_of_lt hk) (0 + (gateInWidth 9 + m))
      (fun u => f (fun i => u (i.cast (by omega)))) :=
    hprev.castWidth (by omega)
  have hstep := (hprev'.step hk (g := 9) h9 hdk T hT).castWidth (W₂ := m) (by omega)
  refine hstep.congr fun u => ?_
  dsimp only
  have hsum : ∀ (m₀ m₁ : ℕ) (hm₀ : m₀ = 1) (hm₁ : m₁ = 0)
      (hL0 : m + 1 = 0 + (m₀ + m))
      (T' : Matrix (Fin (2 ^ m₁)) (Fin (2 ^ m₀)) ℝ) (hT' : ∀ a b, T' a b = 1)
      (xL : Fin 0 → Bool) (xM : Fin m₁ → Bool) (xR : Fin m → Bool)
      (hxR : ∀ c : Fin m, xR c = u c),
      (∑ yM : Fin m₀ → Bool,
        T' (bitsEquiv m₁ xM) (bitsEquiv m₀ yM) *
          f (fun i => appendBits xL (appendBits yM xR) (i.cast hL0))) =
      ∑ b : Bool, f (Fin.cases b u) := by
    intro m₀ m₁ hm₀ hm₁ hL0 T' hT' xL xM xR hxR
    subst m₀; subst m₁
    let eB : (Fin 1 → Bool) ≃ Bool :=
      { toFun := fun y => y 0
        invFun := fun b _ => b
        left_inv := fun y => funext fun i => by fin_cases i; rfl
        right_inv := fun _ => rfl }
    refine Fintype.sum_equiv eB _ _ fun yM => ?_
    rw [hT', one_mul]
    congr 1
    funext i
    refine Fin.cases ?_ ?_ i
    · simp [appendBits_apply, eB]
    · intro j
      simp only [Fin.cases_succ, appendBits_apply, Fin.val_cast, Fin.val_succ, Nat.not_lt_zero,
        ↓reduceDIte, Nat.sub_zero]
      have hnot : ¬ (j.val + 1 < 1) := by omega
      simp only [hnot, ↓reduceDIte]
      rw [hxR ⟨j.val + 1 - 1, by omega⟩]
      exact congrArg u (Fin.ext (by dsimp only; omega))
  exact hsum (gateInWidth 9) (gateOutWidth 9) hin hout (by omega) T (fun _ _ => rfl)
    (fun a => u (Fin.cast _ ⟨a.val, by omega⟩))
    (fun b => u (Fin.cast _ ⟨0 + b.val, by omega⟩))
    (fun c => u (Fin.cast _ ⟨0 + gateOutWidth 9 + c.val, by omega⟩))
    (fun c => congrArg u (Fin.ext (by
      change 0 + gateOutWidth 9 + c.val = c.val; rw [gateOutWidth_nine]; omega)))

/-- Insert a bit `b` at position `1` of a bitstring `u : Fin (m + 1) → Bool`. -/
@[expose] def insertAt1 {m : ℕ} (b : Bool) (u : Fin (m + 1) → Bool) : Fin (m + 2) → Bool :=
  fun i =>
    if h0 : i.val = 0 then u ⟨0, Nat.zero_lt_succ m⟩
    else if i.val = 1 then b
    else u ⟨i.val - 1, by omega⟩

/-- Pointwise evaluation of `insertAt1 b u` at index `i`. -/
theorem insertAt1_apply {m : ℕ} (b : Bool) (u : Fin (m + 1) → Bool) (i : Fin (m + 2)) :
    insertAt1 b u i =
      if i.val = 0 then u ⟨0, Nat.zero_lt_succ m⟩
      else if i.val = 1 then b
      else u ⟨i.val - 1, by omega⟩ := rfl

/-- Evaluation of `insertAt1 b u` at index `0`. -/
theorem insertAt1_zero {m : ℕ} (b : Bool) (u : Fin (m + 1) → Bool) :
    insertAt1 b u ⟨0, Nat.zero_lt_succ _⟩ = u ⟨0, Nat.zero_lt_succ m⟩ := rfl

/-- Evaluation of `insertAt1 b u` at index `1`. -/
theorem insertAt1_one {m : ℕ} (b : Bool) (u : Fin (m + 1) → Bool) :
    insertAt1 b u ⟨1, by omega⟩ = b := rfl

/-- One-step propagation for discarding wire `1` (gate `9` at `(1, m)`): sums over bit `1`. -/
theorem RepresentsState.step_discard1 {ds : List LayerDesc} {hds : affineGateSet.ValidDesc ds}
    {z : (affineGateSet.buildCircuit ds hds).Outcome}
    {k : ℕ} (hk : k < ds.length) {m : ℕ}
    (hdk : ds[k] = mkLayer 1 9 m)
    {f : (Fin (m + 2) → Bool) → ℝ}
    (hprev : RepresentsState hds z k (Nat.le_of_lt hk) (m + 2) f) :
    RepresentsState hds z (k + 1) hk (m + 1)
      (fun u => ∑ b : Bool, f (insertAt1 b u)) := by
  have h9 : 9 < 11 := by omega
  have hin : gateInWidth 9 = 1 := rfl
  have hout : gateOutWidth 9 = 0 := rfl
  let T : Matrix (Fin (2 ^ gateOutWidth 9)) (Fin (2 ^ gateInWidth 9)) ℝ :=
    Matrix.of fun _ _ => 1
  have hT : ∀ (a : Fin (affineCircuitTheory.dim
        ((affineGateSet.outSys ⟨9, h9⟩).map affineGateSet.sys)))
      (b : Fin (affineCircuitTheory.dim
        ((affineGateSet.inSys ⟨9, h9⟩).map affineGateSet.sys))),
      affineGateSet.inst ⟨9, h9⟩
        ((z ⟨k, hk⟩).cast (by
          change affineGateSet.outcomes ⟨(ds[k]).2.1, _⟩ = affineGateSet.outcomes ⟨9, h9⟩
          congr 1; exact Fin.ext (by simp [hdk, mkLayer]))) a b =
        T (a.cast (by
            change 2 ^ ((affineGateSet.outSys ⟨9, h9⟩).map affineGateSet.sys).length =
              2 ^ gateOutWidth 9
            simp [affineGateSet_outSys_length h9]))
          (b.cast (by
            change 2 ^ ((affineGateSet.inSys ⟨9, h9⟩).map affineGateSet.sys).length =
              2 ^ gateInWidth 9
            simp [affineGateSet_inSys_length h9])) := by
    intro a b
    have hfin : ∀ (a0 : Fin 1) (b0 : Fin 2),
        effectToMatrix (d := 2) (d0 := 1) ![1, 1] a0 b0 = 1 := fun a0 b0 => by
      rw [effectToMatrix_apply]; fin_cases b0 <;> rfl
    exact hfin a b
  have hprev' : RepresentsState hds z k (Nat.le_of_lt hk) (1 + (gateInWidth 9 + m))
      (fun u => f (fun i => u (i.cast (by omega)))) :=
    hprev.castWidth (by omega)
  have hstep := (hprev'.step hk (g := 9) h9 hdk T hT).castWidth (W₂ := m + 1) (by omega)
  refine hstep.congr fun u => ?_
  dsimp only
  have hsum : ∀ (m₀ m₁ : ℕ) (hm₀ : m₀ = 1) (hm₁ : m₁ = 0)
      (hL0 : m + 2 = 1 + (m₀ + m))
      (T' : Matrix (Fin (2 ^ m₁)) (Fin (2 ^ m₀)) ℝ) (hT' : ∀ a b, T' a b = 1)
      (xL : Fin 1 → Bool) (xM : Fin m₁ → Bool) (xR : Fin m → Bool)
      (hxL : xL 0 = u ⟨0, Nat.zero_lt_succ m⟩)
      (hxR : ∀ c : Fin m, xR c = u ⟨c.val + 1, by omega⟩),
      (∑ yM : Fin m₀ → Bool,
        T' (bitsEquiv m₁ xM) (bitsEquiv m₀ yM) *
          f (fun i => appendBits xL (appendBits yM xR) (i.cast hL0))) =
      ∑ b : Bool, f (insertAt1 b u) := by
    intro m₀ m₁ hm₀ hm₁ hL0 T' hT' xL xM xR hxL hxR
    subst m₀; subst m₁
    let eB : (Fin 1 → Bool) ≃ Bool :=
      { toFun := fun y => y 0
        invFun := fun b _ => b
        left_inv := fun y => funext fun i => by fin_cases i; rfl
        right_inv := fun _ => rfl }
    refine Fintype.sum_equiv eB _ _ fun yM => ?_
    rw [hT', one_mul]
    congr 1
    funext i
    rw [appendBits_apply]
    dsimp only [insertAt1, eB, Equiv.coe_fn_mk]
    by_cases h0 : i.val = 0
    · simp only [Fin.val_cast, h0, Nat.zero_lt_one, ↓reduceDIte]
      exact hxL
    · have hlt : ¬ (i.val < 1) := by omega
      simp only [Fin.val_cast, hlt, h0, ↓reduceDIte, appendBits_apply]
      by_cases h1 : i.val = 1
      · simp only [h1, Nat.sub_self, Nat.zero_lt_one, ↓reduceDIte, ↓reduceIte]
        rfl
      · have hlt1 : ¬ (i.val - 1 < 1) := by omega
        simp only [hlt1, h1, ↓reduceDIte, ↓reduceIte]
        rw [hxR ⟨i.val - 1 - 1, by omega⟩]
        exact congrArg u (Fin.ext (by dsimp only; omega))
  exact hsum (gateInWidth 9) (gateOutWidth 9) hin hout (by omega) T (fun _ _ => rfl)
    (fun a => u (Fin.cast _ ⟨a.val, by omega⟩))
    (fun b => u (Fin.cast _ ⟨1 + b.val, by omega⟩))
    (fun c => u (Fin.cast _ ⟨1 + gateOutWidth 9 + c.val, by omega⟩))
    (congrArg u (Fin.ext rfl))
    (fun c => congrArg u (Fin.ext (by
      change 1 + gateOutWidth 9 + c.val = c.val + 1; rw [gateOutWidth_nine]; omega)))

/-- One-step propagation for final single-bit `Z`-measurement (gate `10` at `(0, 0)`): selects
either `f (fun _ => false)` (outcome `0`) or `f (fun _ => true)` (outcome `1`). -/
theorem RepresentsState.step_measZ {ds : List LayerDesc} {hds : affineGateSet.ValidDesc ds}
    {z : (affineGateSet.buildCircuit ds hds).Outcome}
    {k : ℕ} (hk : k < ds.length)
    (hdk : ds[k] = mkLayer 0 10 0)
    {f : (Fin 1 → Bool) → ℝ}
    (hprev : RepresentsState hds z k (Nat.le_of_lt hk) 1 f) :
    RepresentsState hds z (k + 1) hk 0
      (fun _ => f (fun _ => decide ((z ⟨k, hk⟩).val = 1))) := by
  have h10 : 10 < 11 := by omega
  have hin : gateInWidth 10 = 1 := rfl
  have hout : gateOutWidth 10 = 0 := rfl
  let rBit : Bool := decide ((z ⟨k, hk⟩).val = 1)
  let T : Matrix (Fin (2 ^ gateOutWidth 10)) (Fin (2 ^ gateInWidth 10)) ℝ :=
    Matrix.of fun _ b => if decide (b.val = 1) = rBit then 1 else 0
  have hT : ∀ (a : Fin (affineCircuitTheory.dim
        ((affineGateSet.outSys ⟨10, h10⟩).map affineGateSet.sys)))
      (b : Fin (affineCircuitTheory.dim
        ((affineGateSet.inSys ⟨10, h10⟩).map affineGateSet.sys))),
      affineGateSet.inst ⟨10, h10⟩
        ((z ⟨k, hk⟩).cast (by
          change affineGateSet.outcomes ⟨(ds[k]).2.1, _⟩ = affineGateSet.outcomes ⟨10, h10⟩
          congr 1; exact Fin.ext (by simp [hdk, mkLayer]))) a b =
        T (a.cast (by
            change 2 ^ ((affineGateSet.outSys ⟨10, h10⟩).map affineGateSet.sys).length =
              2 ^ gateOutWidth 10
            simp [affineGateSet_outSys_length h10]))
          (b.cast (by
            change 2 ^ ((affineGateSet.inSys ⟨10, h10⟩).map affineGateSet.sys).length =
              2 ^ gateInWidth 10
            simp [affineGateSet_inSys_length h10])) := by
    intro a b
    have hfin : ∀ (r0 : Fin 2) (a0 : Fin 1) (b0 : Fin 2),
        affineGateSet.inst ⟨10, h10⟩ r0 a0 b0 =
          if decide (b0.val = 1) = decide (r0.val = 1) then 1 else 0 := fun r0 a0 b0 => by
      fin_cases r0
      · change effectToMatrix (d := 2) (d0 := 1) ![1, 0] a0 b0 = _
        rw [effectToMatrix_apply]; fin_cases b0 <;> simp
      · change effectToMatrix (d := 2) (d0 := 1) ![0, 1] a0 b0 = _
        rw [effectToMatrix_apply]; fin_cases b0 <;> simp
    exact hfin _ a b
  have hprev' : RepresentsState hds z k (Nat.le_of_lt hk) (0 + (gateInWidth 10 + 0))
      (fun u => f (fun i => u (i.cast (by omega)))) :=
    hprev.castWidth (by omega)
  have hstep := (hprev'.step hk (g := 10) h10 hdk T hT).castWidth (W₂ := 0) (by omega)
  refine hstep.congr fun u => ?_
  dsimp only
  have hsum : ∀ (m₀ m₁ : ℕ) (hm₀ : m₀ = 1) (hm₁ : m₁ = 0)
      (hL0 : 1 = 0 + (m₀ + 0))
      (T' : Matrix (Fin (2 ^ m₁)) (Fin (2 ^ m₀)) ℝ)
      (hT' : ∀ a b, T' a b = if decide (b.val = 1) = rBit then 1 else 0)
      (xL : Fin 0 → Bool) (xM : Fin m₁ → Bool) (xR : Fin 0 → Bool),
      (∑ yM : Fin m₀ → Bool,
        T' (bitsEquiv m₁ xM) (bitsEquiv m₀ yM) *
          f (fun i => appendBits xL (appendBits yM xR) (i.cast hL0))) =
      f (fun _ => rBit) := by
    intro m₀ m₁ hm₀ hm₁ hL0 T' hT' xL xM xR
    subst m₀; subst m₁
    rw [Fintype.sum_eq_single (fun _ => rBit)]
    · rw [hT', bitsEquiv_one_val]
      have hbit : decide ((if rBit then 1 else 0) = 1) = rBit := by cases rBit <;> simp
      rw [hbit]
      simp only [↓reduceIte, one_mul]
      congr 1
      funext i
      rw [appendBits_apply]
      have h0 : ¬ ((i.cast hL0).val < 0) := Nat.not_lt_zero _
      have h1 : (i.cast hL0).val - 0 < 1 := by simp
      simp only [h0, h1, ↓reduceDIte, appendBits_apply]
    · intro yM hyM
      rw [hT', bitsEquiv_one_val]
      have hne : yM 0 ≠ rBit := fun h => hyM (funext fun i => by fin_cases i; exact h)
      have hbit : decide ((if yM 0 then 1 else 0) = 1) ≠ rBit := by
        cases hy : yM 0 <;> cases hr : rBit
        · exact absurd (hy.trans hr.symm) hne
        · decide
        · decide
        · exact absurd (hy.trans hr.symm) hne
      simp only [hbit, ↓reduceIte, zero_mul]
  exact hsum (gateInWidth 10) (gateOutWidth 10) hin hout (by omega) T (fun _ _ => rfl)
    (fun a => u (Fin.cast _ ⟨a.val, by omega⟩))
    (fun b => u (Fin.cast _ ⟨0 + b.val, by omega⟩))
    (fun c => u (Fin.cast _ ⟨0 + gateOutWidth 10 + c.val, by omega⟩))

end Papers.arxiv_2108_11454
