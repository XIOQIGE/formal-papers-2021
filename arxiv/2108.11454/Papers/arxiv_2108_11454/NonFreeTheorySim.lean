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

public import CslibFrontier.Computability.Complexity.Classes.AWPP
public import CslibFrontier.Computability.Complexity.Classes.BQP
public import Papers.arxiv_2108_11454.NonFreeTheoryRouting
import CslibFrontier.Computability.Circuit.Boolean.Encoding.PolyTime
import CslibFrontier.Computability.Circuit.Boolean.EvaluationTime
import CslibFrontier.Computability.Circuit.Quantum.Reversible
import CslibFrontier.Computability.Complexity.Classes.BQP.Counting
import CslibFrontier.Computability.Complexity.Problems.CircuitValue.Completeness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Papers.arxiv_2108_11454.NonFreeTheoryPrep

/-!
# Achieving `BGP = AWPP` in a Non-Free Theory (Theorem 8) and the New Conjecture

This module completes the formalization of Sections 4 and 5 of Ciarán M. Gilligan-Lee,
*"Computation in a general physical setting"* (`arXiv:2108.11454`).

Using the non-free causal tomographically local GPT `affineCircuitTheory` (`NonFreeTheory.lean`),
its 11-gate rational gate set `affineGateSet`, the layer propagation engine
(`NonFreeTheorySteps.lean`), the polynomial-time classical reversible gate router
(`NonFreeTheoryRouting.lean`), and the preparation/counting lemmas (`NonFreeTheoryPrep.lean`), we
construct for every language `L ∈ AWPP encBits` a polynomially sized uniform circuit family over
`affineGateSet` deciding `L` with bounded error. Combining this with Theorem 6
(`bgp_subset_awpp_of_tomographicLocality`) proves **Theorem 8** (`main.tex:277-279`). We also
formalize the **New Conjecture** (`main.tex:285-287`, refining Conjecture 2 of Barrett 2007) and
record the referenced inclusion `BQP ⊆ AWPP` (`main.tex:143, 284`).

## Main definitions

* `Papers.arxiv_2108_11454.freeNLocalTomographyConjecture`: **New Conjecture**
  (`main.tex:285-287`), stating that a quantum computer can efficiently simulate computation in
  any free GPT satisfying `n`-local tomography.

## Main results

* `Papers.arxiv_2108_11454.awpp_subset_bgp_affineCircuitTheory`:
  `AWPP encBits ⊆ BGP affineCircuitTheory.toGPT`.
* `Papers.arxiv_2108_11454.bgp_affineCircuitTheory_eq_awpp`:
  `BGP affineCircuitTheory.toGPT = AWPP encBits`.
* `Papers.arxiv_2108_11454.exists_nonFree_tomographicLocal_causal_bgp_eq_awpp`: **Theorem 8**
  (`main.tex:277-279`), exhibiting a causal, tomographically local, non-free GPT with `BGP = AWPP`.
* `Papers.arxiv_2108_11454.bqp_subset_awpp_ref`: upstream `BQP ⊆ AWPP` (`main.tex:143, 284`).
-/

public section

namespace Papers.arxiv_2108_11454

open Turing.MultiTapeTM Cslib.Complexity Cslib.Circuits Cslib.Circuits.Boolean
open Cslib.Quantum Cslib.Quantum.GateCode
open scoped BigOperators

/-! ### Part 1: Modular affine-circuit compiler for `AWPP` verifiers -/

/-- Private parameters bundling the polynomials and uniform Boolean circuit family for an `AWPP`
language's combined verifier. -/
private structure SimCfg where
  q₁ : Polynomial ℕ
  q₂ : Polynomial ℕ
  p : Polynomial ℕ
  circuits : ∀ n, Cslib.Circuits.Circuit signature n 1

private def SimCfg.Q (cfg : SimCfg) (x : List Bool) : ℕ :=
  cfg.q₁.eval x.length + cfg.q₂.eval x.length

private def SimCfg.P (cfg : SimCfg) (x : List Bool) : ℕ :=
  cfg.p.eval x.length

private def SimCfg.Lin (cfg : SimCfg) (x : List Bool) : ℕ :=
  (frame x).length + 2 * cfg.Q x + cfg.P x + 2

private def SimCfg.codeOf (cfg : SimCfg) (x : List Bool) : List (Op × List ℕ) × List ℕ :=
  (cfg.circuits (cfg.Lin x)).code

private def SimCfg.gatesOf (cfg : SimCfg) (x : List Bool) : List (Op × List ℕ) :=
  (cfg.codeOf x).1

private def SimCfg.outRaw (cfg : SimCfg) (x : List Bool) : ℕ :=
  (cfg.codeOf x).2.getD 0 0

private def SimCfg.zWire (cfg : SimCfg) (x : List Bool) : ℕ :=
  cfg.Lin x + (cfg.gatesOf x).length

private def SimCfg.W (cfg : SimCfg) (x : List Bool) : ℕ :=
  cfg.zWire x + 1

private def SimCfg.oWire (cfg : SimCfg) (x : List Bool) : ℕ :=
  Reversible.outQubit (cfg.zWire x) (cfg.outRaw x)

private def SimCfg.gsOf (cfg : SimCfg) (x : List Bool) : List GateCode :=
  Reversible.codes (cfg.Lin x) (cfg.zWire x) (cfg.gatesOf x)

private def SimCfg.blkA (x : List Bool) : List LayerDesc :=
  (List.range (frame x).length).map fun i => mkLayer i (if (frame x).getD i false then 1 else 0) 0

private def SimCfg.blkB (cfg : SimCfg) (x : List Bool) : List LayerDesc :=
  (List.range (cfg.Q x)).map fun i => mkLayer ((frame x).length + 2 * i) 3 0

private def SimCfg.blkC (cfg : SimCfg) (x : List Bool) : List LayerDesc :=
  (List.range (cfg.P x)).map fun j => mkLayer ((frame x).length + 2 * cfg.Q x + j) 2 0

private def SimCfg.blkD (cfg : SimCfg) (x : List Bool) : List LayerDesc :=
  [mkLayer ((frame x).length + 2 * cfg.Q x + cfg.P x) 4 0]

private def SimCfg.blkE (cfg : SimCfg) (x : List Bool) : List LayerDesc :=
  (List.range (cfg.W x - cfg.Lin x)).map fun j => mkLayer (cfg.Lin x + j) 0 0

private def SimCfg.blkF (cfg : SimCfg) (x : List Bool) : List LayerDesc :=
  compileGateCodes (cfg.W x) (cfg.gsOf x)

private def SimCfg.blkG (cfg : SimCfg) (x : List Bool) : List LayerDesc :=
  (List.range (cfg.oWire x)).map fun j => mkLayer 0 9 (cfg.W x - 1 - j)

private def SimCfg.blkH (cfg : SimCfg) (x : List Bool) : List LayerDesc :=
  (List.range (cfg.W x - 1 - cfg.oWire x)).map fun j => mkLayer 1 9 (cfg.W x - 2 - cfg.oWire x - j)

private def simBlkI : List LayerDesc := [mkLayer 0 10 0]

private def SimCfg.prefixBlocks (cfg : SimCfg) (x : List Bool) : List LayerDesc :=
  SimCfg.blkA x ++ cfg.blkB x ++ cfg.blkC x ++ cfg.blkD x ++ cfg.blkE x ++ cfg.blkF x ++
    cfg.blkG x ++ cfg.blkH x

private def SimCfg.desc (cfg : SimCfg) (x : List Bool) : List LayerDesc :=
  cfg.prefixBlocks x ++ simBlkI

private theorem SimCfg.oWire_lt_W (cfg : SimCfg) (x : List Bool) : cfg.oWire x < cfg.W x := by
  dsimp only [SimCfg.oWire, SimCfg.W, Reversible.outQubit]
  have := Nat.min_le_left (cfg.zWire x) (cfg.outRaw x)
  omega

private theorem SimCfg.three_le_W (cfg : SimCfg) (x : List Bool) : 3 ≤ cfg.W x := by
  dsimp only [SimCfg.W, SimCfg.zWire, SimCfg.Lin]; omega

private theorem SimCfg.Lin_le_W (cfg : SimCfg) (x : List Bool) : cfg.Lin x ≤ cfg.W x := by
  dsimp only [SimCfg.W, SimCfg.zWire]; omega

private theorem SimCfg.isClassical_gsOf (cfg : SimCfg) (x : List Bool) :
    IsClassical (cfg.W x) (cfg.gsOf x) :=
  Reversible.isClassical_codes le_rfl (by dsimp only [SimCfg.W]; omega)

private theorem SimCfg.desc_polyTime (cfg : SimCfg)
    (hcircPoly : ComputableInPolyTime (fun n => (cfg.circuits n).code) encUnary encCode) :
    ComputableInPolyTime cfg.desc encBits (encList encLayerDesc) := by
  have hxlen : ComputableInPolyTime (fun x : List Bool => x.length) encBits encUnary := by
    fun_prop
  have hQ_poly : ComputableInPolyTime (fun x => cfg.Q x) encBits encUnary :=
    ComputableInPolyTime.unary_add'
      ((ComputableInPolyTime.unary_eval cfg.q₁).comp hxlen)
      ((ComputableInPolyTime.unary_eval cfg.q₂).comp hxlen)
  have hP_poly : ComputableInPolyTime (fun x => cfg.P x) encBits encUnary :=
    (ComputableInPolyTime.unary_eval cfg.p).comp hxlen
  have hfr_poly : ComputableInPolyTime (fun x : List Bool => frame x) encBits encBits :=
    ComputableInPolyTime.bitsFrame encBits
  have hfr_len : ComputableInPolyTime (fun x : List Bool => (frame x).length) encBits encUnary := by
    fun_prop
  have h2Q : ComputableInPolyTime (fun x => 2 * cfg.Q x) encBits encUnary :=
    ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hQ_poly
  have hfr2Q : ComputableInPolyTime (fun x => (frame x).length + 2 * cfg.Q x) encBits encUnary :=
    ComputableInPolyTime.unary_add' hfr_len h2Q
  have hfr2QP : ComputableInPolyTime (fun x => (frame x).length + 2 * cfg.Q x + cfg.P x)
      encBits encUnary :=
    ComputableInPolyTime.unary_add' hfr2Q hP_poly
  have hLin_poly : ComputableInPolyTime (fun x => cfg.Lin x) encBits encUnary :=
    ComputableInPolyTime.unary_add' hfr2QP (ComputableInPolyTime.const 2)
  have hcode_poly : ComputableInPolyTime (fun x => cfg.codeOf x) encBits encCode :=
    hcircPoly.comp hLin_poly
  have hgates_poly : ComputableInPolyTime (fun x => cfg.gatesOf x) encBits (encList encGate) :=
    (ComputableInPolyTime.fst (encList encGate) (encList encNat)).comp hcode_poly
  have hgates_len : ComputableInPolyTime (fun x => (cfg.gatesOf x).length) encBits encUnary := by
    fun_prop
  have houtRaw_poly : ComputableInPolyTime (fun x => cfg.outRaw x) encBits encNat :=
    ComputableInPolyTime.listGetDWithInput
      ((ComputableInPolyTime.snd (encList encGate) (encList encNat)).comp hcode_poly)
      (ComputableInPolyTime.const 0) 0
  have hz_poly : ComputableInPolyTime (fun x => cfg.zWire x) encBits encUnary :=
    ComputableInPolyTime.unary_add' hLin_poly hgates_len
  have hW_poly : ComputableInPolyTime (fun x => cfg.W x) encBits encUnary :=
    ComputableInPolyTime.unary_add' hz_poly (ComputableInPolyTime.const 1)
  have ho_poly : ComputableInPolyTime (fun x => cfg.oWire x) encBits encUnary := by
    unfold SimCfg.oWire Reversible.outQubit
    fun_prop
  have hgs_poly : ComputableInPolyTime (fun x => cfg.gsOf x) encBits (encList encGateCode) :=
    Reversible.computableInPolyTime_codes hLin_poly hz_poly hgates_poly
  have hfst : ComputableInPolyTime (fun z : List Bool × ℕ => z.1)
      (encPair encBits encUnary) encBits := ComputableInPolyTime.fst encBits encUnary
  have hsnd : ComputableInPolyTime (fun z : List Bool × ℕ => z.2)
      (encPair encBits encUnary) encUnary := ComputableInPolyTime.snd encBits encUnary
  have happ : ∀ {f₁ f₂ : List Bool → List LayerDesc},
      ComputableInPolyTime f₁ encBits (encList encLayerDesc) →
      ComputableInPolyTime f₂ encBits (encList encLayerDesc) →
      ComputableInPolyTime (fun x => f₁ x ++ f₂ x) encBits (encList encLayerDesc) := fun h1 h2 =>
    (ComputableInPolyTime.listAppend encLayerDesc).comp (ComputableInPolyTime.pair h1 h2)
  have hA_poly : ComputableInPolyTime SimCfg.blkA encBits (encList encLayerDesc) := by
    refine computableInPolyTime_map_range (n := fun x => (frame x).length)
      (f := fun z : List Bool × ℕ => mkLayer z.2 (if (frame z.1).getD z.2 false then 1 else 0) 0)
      hfr_len ?_
    refine computableInPolyTime_mkLayer hsnd ?_ (ComputableInPolyTime.const 0)
    have hbit : ComputableInPolyTime (fun z : List Bool × ℕ => (frame z.1).getD z.2 false)
        (encPair encBits encUnary) encBool := by fun_prop
    exact ComputableInPolyTime.ite hbit (ComputableInPolyTime.const 1)
      (ComputableInPolyTime.const 0)
  have hB_poly : ComputableInPolyTime cfg.blkB encBits (encList encLayerDesc) := by
    refine computableInPolyTime_map_range (n := fun x => cfg.Q x)
      (f := fun z : List Bool × ℕ => mkLayer ((frame z.1).length + 2 * z.2) 3 0) hQ_poly ?_
    exact computableInPolyTime_mkLayer
      (ComputableInPolyTime.unary_add' (hfr_len.comp hfst)
        (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hsnd))
      (ComputableInPolyTime.const 3) (ComputableInPolyTime.const 0)
  have hC_poly : ComputableInPolyTime cfg.blkC encBits (encList encLayerDesc) := by
    refine computableInPolyTime_map_range (n := fun x => cfg.P x)
      (f := fun z : List Bool × ℕ => mkLayer ((frame z.1).length + 2 * cfg.Q z.1 + z.2) 2 0)
      hP_poly ?_
    exact computableInPolyTime_mkLayer
      (ComputableInPolyTime.unary_add' (hfr2Q.comp hfst) hsnd)
      (ComputableInPolyTime.const 2) (ComputableInPolyTime.const 0)
  have hD_poly : ComputableInPolyTime cfg.blkD encBits (encList encLayerDesc) :=
    ComputableInPolyTime.replicate (ComputableInPolyTime.const 1)
      (computableInPolyTime_mkLayer hfr2QP (ComputableInPolyTime.const 4)
        (ComputableInPolyTime.const 0))
  have hE_poly : ComputableInPolyTime cfg.blkE encBits (encList encLayerDesc) := by
    refine computableInPolyTime_map_range (n := fun x => cfg.W x - cfg.Lin x)
      (f := fun z : List Bool × ℕ => mkLayer (cfg.Lin z.1 + z.2) 0 0)
      (ComputableInPolyTime.unary_sub' hW_poly hLin_poly) ?_
    exact computableInPolyTime_mkLayer
      (ComputableInPolyTime.unary_add' (hLin_poly.comp hfst) hsnd)
      (ComputableInPolyTime.const 0) (ComputableInPolyTime.const 0)
  have hF_poly : ComputableInPolyTime cfg.blkF encBits (encList encLayerDesc) :=
    computableInPolyTime_compileGateCodes hW_poly hgs_poly
  have hG_poly : ComputableInPolyTime cfg.blkG encBits (encList encLayerDesc) := by
    refine computableInPolyTime_map_range (n := fun x => cfg.oWire x)
      (f := fun z : List Bool × ℕ => mkLayer 0 9 (cfg.W z.1 - 1 - z.2)) ho_poly ?_
    exact computableInPolyTime_mkLayer (ComputableInPolyTime.const 0)
      (ComputableInPolyTime.const 9)
      (ComputableInPolyTime.unary_sub'
        (ComputableInPolyTime.unary_sub' (hW_poly.comp hfst) (ComputableInPolyTime.const 1)) hsnd)
  have hH_poly : ComputableInPolyTime cfg.blkH encBits (encList encLayerDesc) := by
    refine computableInPolyTime_map_range (n := fun x => cfg.W x - 1 - cfg.oWire x)
      (f := fun z : List Bool × ℕ => mkLayer 1 9 (cfg.W z.1 - 2 - cfg.oWire z.1 - z.2))
      (ComputableInPolyTime.unary_sub'
        (ComputableInPolyTime.unary_sub' hW_poly (ComputableInPolyTime.const 1)) ho_poly) ?_
    exact computableInPolyTime_mkLayer (ComputableInPolyTime.const 1)
      (ComputableInPolyTime.const 9)
      (ComputableInPolyTime.unary_sub'
        (ComputableInPolyTime.unary_sub'
          (ComputableInPolyTime.unary_sub' (hW_poly.comp hfst) (ComputableInPolyTime.const 2))
          (ho_poly.comp hfst))
        hsnd)
  exact happ (happ (happ (happ (happ (happ (happ (happ hA_poly hB_poly) hC_poly) hD_poly) hE_poly)
    hF_poly) hG_poly) hH_poly) (ComputableInPolyTime.const simBlkI)

private theorem SimCfg.block_spec (cfg : SimCfg) (x : List Bool) :
    (∀ d ∈ cfg.prefixBlocks x, IsAffineLayer d ∧ d.2.1 < 10) ∧
    IsAffineLayer (mkLayer 0 10 0) := by
  refine ⟨fun d hd => ?_, isAffineLayer_mkLayer (by omega)⟩
  simp only [SimCfg.prefixBlocks, List.mem_append] at hd
  rcases hd with (((((((h | h) | h) | h) | h) | h) | h) | h)
  · rcases List.mem_map.mp h with ⟨i, _, rfl⟩
    cases (frame x).getD i false <;>
      exact ⟨isAffineLayer_mkLayer (by simp), by rw [mkLayer_gate]; simp⟩
  · rcases List.mem_map.mp h with ⟨i, _, rfl⟩
    exact ⟨isAffineLayer_mkLayer (by omega), by rw [mkLayer_gate]; omega⟩
  · rcases List.mem_map.mp h with ⟨j, _, rfl⟩
    exact ⟨isAffineLayer_mkLayer (by omega), by rw [mkLayer_gate]; omega⟩
  · rcases List.mem_singleton.mp h with rfl
    exact ⟨isAffineLayer_mkLayer (by omega), by rw [mkLayer_gate]; omega⟩
  · rcases List.mem_map.mp h with ⟨j, _, rfl⟩
    exact ⟨isAffineLayer_mkLayer (by omega), by rw [mkLayer_gate]; omega⟩
  · have hs := compileGateCodes_layers_spec (cfg.three_le_W x) (cfg.isClassical_gsOf x) d h
    exact ⟨hs.1, hs.2.1⟩
  · rcases List.mem_map.mp h with ⟨j, _, rfl⟩
    exact ⟨isAffineLayer_mkLayer (by omega), by rw [mkLayer_gate]; omega⟩
  · rcases List.mem_map.mp h with ⟨j, _, rfl⟩
    exact ⟨isAffineLayer_mkLayer (by omega), by rw [mkLayer_gate]; omega⟩

/-- Width-chaining predicate for composing blocks of `LayerDesc`. -/
private def IsWidthChain (l : List LayerDesc) (wIn wOut : ℕ) : Prop :=
  (l = [] → wIn = wOut) ∧
  (∀ hpos : 0 < l.length, layerInWidth (l[0]'hpos) = wIn) ∧
  (∀ t (ht : t + 1 < l.length),
    layerOutWidth (l[t]'(by omega)) = layerInWidth (l[t + 1]'ht)) ∧
  (∀ hpos : 0 < l.length, layerOutWidth (l[l.length - 1]'(by omega)) = wOut)

private theorem IsWidthChain.append {l₁ l₂ : List LayerDesc} {w₀ w₁ w₂ : ℕ}
    (h1 : IsWidthChain l₁ w₀ w₁) (h2 : IsWidthChain l₂ w₁ w₂) :
    IsWidthChain (l₁ ++ l₂) w₀ w₂ := by
  rcases h1 with ⟨he1, h01, hm1, hl1⟩
  rcases h2 with ⟨he2, h02, hm2, hl2⟩
  refine ⟨fun h => ?_, fun hpos => ?_, fun t ht => ?_, fun hpos => ?_⟩
  · rcases List.append_eq_nil_iff.mp h with ⟨rfl, rfl⟩
    exact (he1 rfl).trans (he2 rfl)
  · by_cases h1 : 0 < l₁.length
    · rw [List.getElem_append_left h1]; exact h01 h1
    · have hl10 : l₁ = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hl10
      rw [he1 rfl]
      simpa using h02 (by simpa using hpos)
  · by_cases h1 : t + 1 < l₁.length
    · rw [List.getElem_append_left (by omega), List.getElem_append_left h1]
      exact hm1 t h1
    · by_cases h2 : t < l₁.length
      · have ht_eq : t = l₁.length - 1 := by omega
        rw [List.getElem_append_left h2, List.getElem_append_right (by omega)]
        have hget1 : l₁[t]'h2 = l₁[l₁.length - 1]'(by omega) := getElem_congr_sim l₁ _ _ ht_eq
        have hget2 : l₂[t + 1 - l₁.length]'(by simp at ht; omega) = l₂[0]'(by simp at ht; omega) :=
          getElem_congr_sim l₂ _ _ (by omega)
        rw [hget1, hget2, hl1 (by omega), h02 (by simp at ht; omega)]
      · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
        have hget2 : l₂[t + 1 - l₁.length]'(by simp at ht; omega) =
            l₂[(t - l₁.length) + 1]'(by simp at ht; omega) :=
          getElem_congr_sim l₂ _ _ (by omega)
        rw [hget2]
        exact hm2 (t - l₁.length) (by simp at ht; omega)
  · by_cases h2 : 0 < l₂.length
    · rw [List.getElem_append_right (by simp; omega)]
      have hget : l₂[(l₁ ++ l₂).length - 1 - l₁.length]'(by simp; omega) =
          l₂[l₂.length - 1]'(by omega) := getElem_congr_sim l₂ _ _ (by simp; omega)
      rw [hget]; exact hl2 h2
    · have hl20 : l₂ = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hl20
      rw [← he2 rfl]
      simpa using hl1 (by simpa using hpos)

private theorem SimCfg.desc_valid (cfg : SimCfg) (x : List Bool) :
    affineGateSet.ValidDesc (cfg.desc x) := by
  have hchA : IsWidthChain (SimCfg.blkA x) 0 (frame x).length := by
    refine ⟨fun h => by simp [SimCfg.blkA] at h, fun _ => ?_, fun t _ => ?_, fun hpos => ?_⟩
    · simp only [SimCfg.blkA, List.getElem_map, List.getElem_range, layerInWidth_mkLayer]
      cases (frame x).getD 0 false <;> simp
    · simp only [SimCfg.blkA, List.getElem_map, List.getElem_range, layerOutWidth_mkLayer,
        layerInWidth_mkLayer]
      cases (frame x).getD t false <;> cases (frame x).getD (t + 1) false <;> simp
    · have hlenA : (SimCfg.blkA x).length = (frame x).length := by simp [SimCfg.blkA]
      have hgetA : (SimCfg.blkA x)[(SimCfg.blkA x).length - 1]'(by omega) =
          mkLayer ((frame x).length - 1)
            (if (frame x).getD ((frame x).length - 1) false then 1 else 0) 0 := by
        simp only [SimCfg.blkA, List.length_map, List.length_range, List.getElem_map,
          List.getElem_range]
      rw [hgetA, layerOutWidth_mkLayer]
      cases (frame x).getD ((frame x).length - 1) false <;> simp
  have hchB : IsWidthChain (cfg.blkB x) (frame x).length ((frame x).length + 2 * cfg.Q x) := by
    refine ⟨fun h => by simp [SimCfg.blkB] at h; omega, fun _ => ?_, fun _ _ => ?_, fun hpos => ?_⟩
    · simp [SimCfg.blkB]
    · simp [SimCfg.blkB]; omega
    · simp only [SimCfg.blkB, List.length_map, List.length_range] at hpos ⊢
      simp; omega
  have hchC : IsWidthChain (cfg.blkC x) ((frame x).length + 2 * cfg.Q x)
      ((frame x).length + 2 * cfg.Q x + cfg.P x) := by
    refine ⟨fun h => by simp [SimCfg.blkC] at h; omega, fun _ => ?_, fun _ _ => ?_, fun hpos => ?_⟩
    · simp [SimCfg.blkC]
    · simp [SimCfg.blkC]; omega
    · simp only [SimCfg.blkC, List.length_map, List.length_range] at hpos ⊢
      simp; omega
  have hchD : IsWidthChain (cfg.blkD x) ((frame x).length + 2 * cfg.Q x + cfg.P x)
      (cfg.Lin x) := by
    refine ⟨fun h => by simp [SimCfg.blkD] at h, fun _ => ?_,
      fun _ ht => by simp [SimCfg.blkD] at ht, fun _ => ?_⟩
    · simp [SimCfg.blkD]
    · simp [SimCfg.blkD, SimCfg.Lin]
  have hchE : IsWidthChain (cfg.blkE x) (cfg.Lin x) (cfg.W x) := by
    refine ⟨fun h => by simp [SimCfg.blkE] at h; have := cfg.Lin_le_W x; omega,
      fun _ => ?_, fun _ _ => ?_, fun hpos => ?_⟩
    · simp [SimCfg.blkE]
    · simp [SimCfg.blkE]; omega
    · simp only [SimCfg.blkE, List.length_map, List.length_range] at hpos ⊢
      simp; omega
  have hchF : IsWidthChain (cfg.blkF x) (cfg.W x) (cfg.W x) := by
    have hsp := compileGateCodes_layers_spec (cfg.three_le_W x) (cfg.isClassical_gsOf x)
    dsimp only [SimCfg.blkF]
    refine ⟨fun _ => rfl,
      fun hpos => (hsp _ (List.getElem_mem hpos)).2.2.1,
      fun t ht => ((hsp _ (List.getElem_mem (by omega))).2.2.2).trans
        ((hsp _ (List.getElem_mem ht)).2.2.1).symm,
      fun hpos => (hsp _ (List.getElem_mem (by omega))).2.2.2⟩
  have hchG : IsWidthChain (cfg.blkG x) (cfg.W x) (cfg.W x - cfg.oWire x) := by
    have hoW := cfg.oWire_lt_W x
    refine ⟨fun h => by simp [SimCfg.blkG] at h; omega, fun hpos => ?_, fun _ ht => ?_,
      fun hpos => ?_⟩
    · simp only [SimCfg.blkG, List.length_map, List.length_range] at hpos ⊢
      simp; omega
    · simp only [SimCfg.blkG, List.length_map, List.length_range] at ht ⊢
      simp; omega
    · simp only [SimCfg.blkG, List.length_map, List.length_range] at hpos ⊢
      simp; omega
  have hchH : IsWidthChain (cfg.blkH x) (cfg.W x - cfg.oWire x) 1 := by
    have hoW := cfg.oWire_lt_W x
    refine ⟨fun h => by simp [SimCfg.blkH] at h; omega, fun hpos => ?_, fun _ ht => ?_,
      fun hpos => ?_⟩
    · simp only [SimCfg.blkH, List.length_map, List.length_range] at hpos ⊢
      simp; omega
    · simp only [SimCfg.blkH, List.length_map, List.length_range] at ht ⊢
      simp; omega
    · simp only [SimCfg.blkH, List.length_map, List.length_range] at hpos ⊢
      simp; omega
  have hchI : IsWidthChain simBlkI 1 0 := by
    refine ⟨fun h => by simp [simBlkI] at h, fun _ => ?_, fun _ ht => by simp [simBlkI] at ht,
      fun _ => ?_⟩
    · simp [simBlkI]
    · simp [simBlkI]
  have hchAll : IsWidthChain (cfg.desc x) 0 0 :=
    ((((((((hchA.append hchB).append hchC).append hchD).append hchE).append hchF).append
      hchG).append hchH).append hchI)
  refine validDesc_of_widths (cfg.desc x) ?_ ?_ ?_ ?_
  · intro t
    have hmem : (cfg.desc x).get t ∈ cfg.desc x := List.get_mem _ _
    rcases List.mem_append.mp hmem with h1 | h2
    · exact ((cfg.block_spec x).1 _ h1).1
    · rcases List.mem_singleton.mp h2 with h3
      rw [h3]; exact (cfg.block_spec x).2
  · intro hpos; exact hchAll.2.1 hpos
  · intro t ht; exact hchAll.2.2.1 t ht
  · intro hpos; exact hchAll.2.2.2 hpos

private theorem affineGateSet_outcomes_ten :
    affineGateSet.outcomes ⟨10, by change 10 < 11; omega⟩ = 2 := rfl

private theorem buildCircuit_outcomes_eq {ds : List LayerDesc} (hds : affineGateSet.ValidDesc ds)
    (t : Fin (affineGateSet.buildCircuit ds hds).len) {g : ℕ} (hg : g < 11)
    (hget : (ds[t.val]'(t.isLt.trans_eq (buildCircuit_len_eq ds hds))).2.1 = g) :
    (affineGateSet.buildCircuit ds hds).outcomes t = affineGateSet.outcomes ⟨g, hg⟩ := by
  change affineGateSet.outcomes ⟨(ds.get t).2.1, (hds.choose t).1⟩ = affineGateSet.outcomes ⟨g, hg⟩
  congr 1
  exact Fin.ext ((congrArg (fun d : LayerDesc => d.2.1) List.get_eq_getElem).trans hget)

private theorem buildCircuit_outcomes_last_ten {ds : List LayerDesc}
    (hds : affineGateSet.ValidDesc ds) (hpos : 0 < ds.length)
    (hget : ds[ds.length - 1]'(Nat.sub_lt hpos Nat.zero_lt_one) = mkLayer 0 10 0) :
    (affineGateSet.buildCircuit ds hds).outcomes
      ⟨ds.length - 1, (Nat.sub_lt hpos Nat.zero_lt_one).trans_eq
        (buildCircuit_len_eq ds hds).symm⟩ = 2 := by
  have hg10 : (ds[ds.length - 1]'(Nat.sub_lt hpos Nat.zero_lt_one)).2.1 = 10 := by
    rw [hget]; rfl
  rw [buildCircuit_outcomes_eq hds
    ⟨ds.length - 1, (Nat.sub_lt hpos Nat.zero_lt_one).trans_eq (buildCircuit_len_eq ds hds).symm⟩
    (by omega : 10 < 11) hg10]
  exact affineGateSet_outcomes_ten

private noncomputable def buildCircuit_outEquiv {ds : List LayerDesc}
    (hds : affineGateSet.ValidDesc ds) (hpos : 0 < ds.length)
    (hlt : ∀ t : Fin (affineGateSet.buildCircuit ds hds).len, t.val < ds.length - 1 →
      (affineGateSet.buildCircuit ds hds).outcomes t = 1)
    (hlast : (affineGateSet.buildCircuit ds hds).outcomes
      ⟨ds.length - 1, (Nat.sub_lt hpos Nat.zero_lt_one).trans_eq
        (buildCircuit_len_eq ds hds).symm⟩ = 2) :
    (affineGateSet.buildCircuit ds hds).Outcome ≃ Fin 2 where
  toFun z :=
    (z ⟨ds.length - 1, (Nat.sub_lt hpos Nat.zero_lt_one).trans_eq
      (buildCircuit_len_eq ds hds).symm⟩).cast hlast
  invFun b t :=
    if ht : t.val < ds.length - 1 then
      (⟨0, Nat.zero_lt_one⟩ : Fin 1).cast (hlt t ht).symm
    else
      have hlen := buildCircuit_len_eq ds hds
      have ht_eq : t = ⟨ds.length - 1, (Nat.sub_lt hpos Nat.zero_lt_one).trans_eq hlen.symm⟩ :=
        Fin.ext (by have := t.isLt; dsimp only; omega)
      ht_eq ▸ (b.cast hlast.symm)
  left_inv z := funext fun t => by
    by_cases ht : t.val < ds.length - 1
    · simp only [ht, ↓reduceDIte]
      apply Fin.ext
      have hlt1 : (z t).val < 1 := (z t).isLt.trans_eq (hlt t ht)
      simp only [Fin.val_cast]; omega
    · simp only [ht, ↓reduceDIte]
      have hlen := buildCircuit_len_eq ds hds
      have ht_eq : t = ⟨ds.length - 1, (Nat.sub_lt hpos Nat.zero_lt_one).trans_eq hlen.symm⟩ :=
        Fin.ext (by have := t.isLt; dsimp only; omega)
      subst ht_eq
      exact Fin.ext rfl
  right_inv _ := by
    have hnot : ¬ (ds.length - 1 < ds.length - 1) := Nat.lt_irrefl _
    simp only [hnot, ↓reduceDIte]
    exact Fin.ext rfl

private theorem buildCircuit_outEquiv_val {ds : List LayerDesc}
    (hds : affineGateSet.ValidDesc ds) (hpos : 0 < ds.length)
    (hlt : ∀ t : Fin (affineGateSet.buildCircuit ds hds).len, t.val < ds.length - 1 →
      (affineGateSet.buildCircuit ds hds).outcomes t = 1)
    (hlast : (affineGateSet.buildCircuit ds hds).outcomes
      ⟨ds.length - 1, (Nat.sub_lt hpos Nat.zero_lt_one).trans_eq
        (buildCircuit_len_eq ds hds).symm⟩ = 2)
    (z : (affineGateSet.buildCircuit ds hds).Outcome) :
    (buildCircuit_outEquiv hds hpos hlt hlast z).val =
      (z ⟨ds.length - 1, (Nat.sub_lt hpos Nat.zero_lt_one).trans_eq
        (buildCircuit_len_eq ds hds).symm⟩).val := rfl

private theorem SimCfg.desc_len_pos (cfg : SimCfg) (x : List Bool) :
    0 < (cfg.desc x).length := by
  simp [SimCfg.desc, simBlkI]

private theorem SimCfg.outcomes_lt_one (cfg : SimCfg) (x : List Bool)
    (t : Fin (affineGateSet.buildCircuit (cfg.desc x) (cfg.desc_valid x)).len)
    (ht : t.val < (cfg.desc x).length - 1) :
    (affineGateSet.buildCircuit (cfg.desc x) (cfg.desc_valid x)).outcomes t = 1 := by
  have hlt_pref : t.val < (cfg.prefixBlocks x).length := by
    have : (cfg.desc x).length = (cfg.prefixBlocks x).length + 1 := by
      simp [SimCfg.desc, simBlkI]
    omega
  have hmem : (cfg.desc x)[t.val]'(t.isLt.trans_eq (buildCircuit_len_eq _ _)) ∈
      cfg.prefixBlocks x := by
    have hget : (cfg.desc x)[t.val]'(t.isLt.trans_eq (buildCircuit_len_eq _ _)) =
        (cfg.prefixBlocks x)[t.val]'hlt_pref := by
      simp only [SimCfg.desc, List.getElem_append_left hlt_pref]
    rw [hget]
    exact List.getElem_mem hlt_pref
  have hspec := (cfg.block_spec x).1 _ hmem
  rw [buildCircuit_outcomes_eq (cfg.desc_valid x) t hspec.1.1 rfl]
  exact affineGateSet_outcomes_of_lt_ten hspec.1.1 hspec.2

private theorem getElem_of_split {ds P₁ P₂ S : List LayerDesc} (hrew : ds = P₁ ++ P₂ ++ S)
    {k j : ℕ} (hk : k = P₁.length + j) (hj : j < P₂.length) (hds : k < ds.length) :
    ds[k]'hds = P₂[j]'hj := by
  subst hrew; subst hk
  rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by omega)]
  exact getElem_congr_sim P₂ _ _ (by omega)

private theorem getElem_append_singleton_last {α : Type*} (pref : List α) (a : α)
    (hpos : 0 < (pref ++ [a]).length) :
    (pref ++ [a])[(pref ++ [a]).length - 1]'(Nat.sub_lt hpos Nat.zero_lt_one) = a := by
  simp

private theorem SimCfg.outcomes_last_two (cfg : SimCfg) (x : List Bool) :
    (affineGateSet.buildCircuit (cfg.desc x) (cfg.desc_valid x)).outcomes
      ⟨(cfg.desc x).length - 1, (Nat.sub_lt (cfg.desc_len_pos x) Nat.zero_lt_one).trans_eq
        (buildCircuit_len_eq (cfg.desc x) (cfg.desc_valid x)).symm⟩ = 2 :=
  buildCircuit_outcomes_last_ten (cfg.desc_valid x) (cfg.desc_len_pos x)
    (getElem_append_singleton_last (cfg.prefixBlocks x) (mkLayer 0 10 0) (cfg.desc_len_pos x))

private noncomputable def SimCfg.outEquiv (cfg : SimCfg) (x : List Bool) :
    (affineGateSet.buildCircuit (cfg.desc x) (cfg.desc_valid x)).Outcome ≃ Fin 2 :=
  buildCircuit_outEquiv (cfg.desc_valid x) (cfg.desc_len_pos x)
    (cfg.outcomes_lt_one x) (cfg.outcomes_last_two x)

private theorem SimCfg.outEquiv_val (cfg : SimCfg) (x : List Bool)
    (z : (affineGateSet.buildCircuit (cfg.desc x) (cfg.desc_valid x)).Outcome) :
    (cfg.outEquiv x z).val =
      (z ⟨(cfg.desc x).length - 1, (Nat.sub_lt (cfg.desc_len_pos x) Nat.zero_lt_one).trans_eq
        (buildCircuit_len_eq _ _).symm⟩).val :=
  buildCircuit_outEquiv_val (cfg.desc_valid x) (cfg.desc_len_pos x)
    (cfg.outcomes_lt_one x) (cfg.outcomes_last_two x) z

private theorem lastBitAcceptor_eq {G : GPT} (F : UniformCircuitFamily G)
    (hacc : F.acceptor = fun arg => decide (arg.2.getD (arg.2.length - 1) 0 = 1))
    (x : List Bool) (hpos : 0 < (F.desc x).length)
    (hlen_c : (F.circuit x).len = (F.desc x).length) (z : (F.circuit x).Outcome) :
    F.acceptor (x, F.outcomeList x z) =
      decide ((z ⟨(F.desc x).length - 1,
        (Nat.sub_lt hpos Nat.zero_lt_one).trans_eq hlen_c.symm⟩).val = 1) := by
  rw [hacc]
  dsimp only
  have hlen : (F.outcomeList x z).length = (F.desc x).length :=
    (F.length_outcomeList x z).trans hlen_c
  have hlt : (F.outcomeList x z).length - 1 < (F.outcomeList x z).length := by omega
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some,
    UniformCircuitFamily.getElem_outcomeList]
  congr 2
  exact congrArg (fun idx => (z idx).val) (Fin.ext (by dsimp only; omega))

/-- Propagate `RepresentsState` through Blocks A–F (state preparation and reversible evaluation). -/
private theorem SimCfg.step_A_to_F (cfg : SimCfg) (x : List Bool)
    {ds : List LayerDesc} (hds : affineGateSet.ValidDesc ds) (hds_eq : ds = cfg.desc x)
    (z : (affineGateSet.buildCircuit ds hds).Outcome) :
    RepresentsState hds z
      ((SimCfg.blkA x).length + (cfg.blkB x).length + (cfg.blkC x).length + (cfg.blkD x).length +
        (cfg.blkE x).length + (cfg.blkF x).length)
      (by rw [hds_eq]; simp [SimCfg.desc, SimCfg.prefixBlocks, simBlkI]; omega)
      (cfg.W x)
      (fun u => prepState x (cfg.Q x) (cfg.P x) (cfg.W x) (cfg.Lin_le_W x)
        (classicalUnrun (cfg.gsOf x) u)) := by
  set nA := (SimCfg.blkA x).length
  set nB := (cfg.blkB x).length
  set nC := (cfg.blkC x).length
  set nD := (cfg.blkD x).length
  set nE := (cfg.blkE x).length
  set nF := (cfg.blkF x).length
  have hLin_def : cfg.Lin x = (frame x).length + 2 * cfg.Q x + cfg.P x + 2 := rfl
  have hnA : nA = (frame x).length := by simp [nA, SimCfg.blkA]
  have hnB : nB = cfg.Q x := by simp [nB, SimCfg.blkB]
  have hnC : nC = cfg.P x := by simp [nC, SimCfg.blkC]
  have hnD : nD = 1 := by simp [nD, SimCfg.blkD]
  have hnE : nE = cfg.W x - cfg.Lin x := by simp [nE, SimCfg.blkE]
  have hds_len : nA + nB + nC + nD + nE + nF ≤ ds.length := by
    rw [hds_eq]; simp [SimCfg.desc, SimCfg.prefixBlocks, nA, nB, nC, nD, nE, nF, simBlkI]; omega
  have hA_step : RepresentsState hds z nA (by omega) (frame x).length
      (fun u => if ∀ i : Fin (frame x).length, u i = (frame x)[i.val] then 1 else 0) := by
    have hrew : ds = [] ++ SimCfg.blkA x ++
        (cfg.blkB x ++ cfg.blkC x ++ cfg.blkD x ++ cfg.blkE x ++ cfg.blkF x ++
          cfg.blkG x ++ cfg.blkH x ++ simBlkI) := by
      simp only [hds_eq, SimCfg.desc, SimCfg.prefixBlocks, List.append_assoc, List.nil_append]
    have hsub : ∀ j (hj : j < (frame x).length),
        ds[j]'(by omega) = mkLayer j (if (frame x)[j] then 1 else 0) 0 := fun j hj => by
      rw [getElem_of_split hrew (j := j) (by simp) (by change j < nA; omega)]
      simp [SimCfg.blkA, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
    exact (representsState_prepBits le_rfl (by omega) hsub).castIdxSim hnA.symm
  have hB_step : RepresentsState hds z (nA + nB) (by omega) ((frame x).length + 2 * cfg.Q x)
      (fun u =>
        (∏ j : Fin (cfg.Q x), prep2Weight 3 (u ⟨(frame x).length + 2 * j.val, by omega⟩)
            (u ⟨(frame x).length + 2 * j.val + 1, by omega⟩)) *
          (if ∀ i : Fin (frame x).length, u ⟨i.val, by omega⟩ = (frame x)[i.val]
            then 1 else 0)) := by
    have hrew : ds = SimCfg.blkA x ++ cfg.blkB x ++
        (cfg.blkC x ++ cfg.blkD x ++ cfg.blkE x ++ cfg.blkF x ++
          cfg.blkG x ++ cfg.blkH x ++ simBlkI) := by
      simp only [hds_eq, SimCfg.desc, SimCfg.prefixBlocks, List.append_assoc]
    have hsub : ∀ j (hj : j < cfg.Q x),
        ds[nA + j]'(by omega) = mkLayer ((frame x).length + 2 * j) 3 0 := fun j hj => by
      rw [getElem_of_split hrew (j := j) rfl (by change j < nB; omega)]
      simp [SimCfg.blkB]
    exact (representsState_prepForks (by omega) hsub hA_step).castIdxSim (by omega)
  have hC_step : RepresentsState hds z (nA + nB + nC) (by omega)
      ((frame x).length + 2 * cfg.Q x + cfg.P x)
      (fun u => (1 / 2 : ℝ) ^ (cfg.P x) *
        ((∏ j : Fin (cfg.Q x), prep2Weight 3 (u ⟨(frame x).length + 2 * j.val, by omega⟩)
            (u ⟨(frame x).length + 2 * j.val + 1, by omega⟩)) *
          (if ∀ i : Fin (frame x).length, u ⟨i.val, by omega⟩ = (frame x)[i.val]
            then 1 else 0))) := by
    have hrew : ds = (SimCfg.blkA x ++ cfg.blkB x) ++ cfg.blkC x ++
        (cfg.blkD x ++ cfg.blkE x ++ cfg.blkF x ++ cfg.blkG x ++ cfg.blkH x ++ simBlkI) := by
      simp only [hds_eq, SimCfg.desc, SimCfg.prefixBlocks, List.append_assoc]
    have hsub : ∀ j (hj : j < cfg.P x),
        ds[nA + nB + j]'(by omega) = mkLayer ((frame x).length + 2 * cfg.Q x + j) 2 0 :=
      fun j hj => by
        rw [getElem_of_split hrew (j := j) (by simp [nA, nB]) (by change j < nC; omega)]
        simp [SimCfg.blkC]
    exact (representsState_prepCoins (by omega) hsub hB_step).castIdxSim (by omega)
  have hD_step : RepresentsState hds z (nA + nB + nC + nD) (by omega) (cfg.Lin x)
      (fun u =>
        prep2Weight 4 (u ⟨(frame x).length + 2 * cfg.Q x + cfg.P x, by omega⟩)
          (u ⟨(frame x).length + 2 * cfg.Q x + cfg.P x + 1, by omega⟩) *
          ((1 / 2 : ℝ) ^ (cfg.P x) *
            ((∏ j : Fin (cfg.Q x), prep2Weight 3 (u ⟨(frame x).length + 2 * j.val, by omega⟩)
                (u ⟨(frame x).length + 2 * j.val + 1, by omega⟩)) *
              (if ∀ i : Fin (frame x).length, u ⟨i.val, by omega⟩ = (frame x)[i.val]
                then 1 else 0)))) := by
    have hrew : ds = (SimCfg.blkA x ++ cfg.blkB x ++ cfg.blkC x) ++ cfg.blkD x ++
        (cfg.blkE x ++ cfg.blkF x ++ cfg.blkG x ++ cfg.blkH x ++ simBlkI) := by
      simp only [hds_eq, SimCfg.desc, SimCfg.prefixBlocks, List.append_assoc]
    have hdk : ds[nA + nB + nC]'(by omega) =
        mkLayer ((frame x).length + 2 * cfg.Q x + cfg.P x) 4 0 := by
      rw [getElem_of_split hrew (j := 0) (by simp [nA, nB, nC]; omega) (by change 0 < nD; omega)]
      simp [SimCfg.blkD]
    exact (hC_step.step_prep2 (by omega) (g := 4) (Or.inr rfl) hdk).castIdxSim (by omega)
  have hE_step : RepresentsState hds z (nA + nB + nC + nD + nE) (by omega) (cfg.W x)
      (prepState x (cfg.Q x) (cfg.P x) (cfg.W x) (cfg.Lin_le_W x)) := by
    have hrew : ds = (SimCfg.blkA x ++ cfg.blkB x ++ cfg.blkC x ++ cfg.blkD x) ++ cfg.blkE x ++
        (cfg.blkF x ++ cfg.blkG x ++ cfg.blkH x ++ simBlkI) := by
      simp only [hds_eq, SimCfg.desc, SimCfg.prefixBlocks, List.append_assoc]
    have hsub : ∀ j (hj : j < cfg.W x - cfg.Lin x),
        ds[nA + nB + nC + nD + j]'(by omega) = mkLayer (cfg.Lin x + j) 0 0 := fun j hj => by
      rw [getElem_of_split hrew (j := j) (by simp [nA, nB, nC, nD]; omega)
        (by change j < nE; omega)]
      simp [SimCfg.blkE]
    have h1 := representsState_prepAnc (by omega) hsub hD_step
    have hLinW := cfg.Lin_le_W x
    have h2 := (h1.castWidth (W₂ := cfg.W x) (by omega)).castIdxSim
      (k₂ := nA + nB + nC + nD + nE) (hk₂ := by omega) (by omega)
    refine h2.congr fun u => ?_
    exact (prepState_apply x (cfg.Q x) (cfg.P x) (cfg.W x) (cfg.Lin_le_W x) u).symm
  have hnF : nF = (compileGateCodes (cfg.W x) (cfg.gsOf x)).length := rfl
  have hrewF : ds = (SimCfg.blkA x ++ cfg.blkB x ++ cfg.blkC x ++ cfg.blkD x ++ cfg.blkE x) ++
      cfg.blkF x ++ (cfg.blkG x ++ cfg.blkH x ++ simBlkI) := by
    simp only [hds_eq, SimCfg.desc, SimCfg.prefixBlocks, List.append_assoc]
  have hsubF : ∀ j (hj : j < (compileGateCodes (cfg.W x) (cfg.gsOf x)).length),
      ds[nA + nB + nC + nD + nE + j]'(by omega) =
        (compileGateCodes (cfg.W x) (cfg.gsOf x))[j] :=
    fun j hj => getElem_of_split hrewF (j := j) (by simp [nA, nB, nC, nD, nE]; omega) hj _
  exact hE_step.step_compileGateCodes (cfg.three_le_W x) (cfg.isClassical_gsOf x) (by omega) hsubF

/-- Propagate `RepresentsState` through Blocks G–I (discards + final `measZ`) to `prob`. -/
private theorem SimCfg.prob_eq_sum (cfg : SimCfg) (x : List Bool)
    {ds : List LayerDesc} (hds : affineGateSet.ValidDesc ds) (hds_eq : ds = cfg.desc x)
    (z : (affineGateSet.buildCircuit ds hds).Outcome) :
    (affineGateSet.buildCircuit ds hds).prob affineCircuitTheory.dim_nil z =
      ∑ v : Fin (cfg.W x) → Bool,
        if (classicalRun (cfg.gsOf x) v) ⟨cfg.oWire x, cfg.oWire_lt_W x⟩ =
            decide ((z ⟨ds.length - 1,
              (Nat.sub_lt (by rw [hds_eq]; exact cfg.desc_len_pos x) Nat.zero_lt_one).trans_eq
                (buildCircuit_len_eq ds hds).symm⟩).val = 1)
        then prepState x (cfg.Q x) (cfg.P x) (cfg.W x) (cfg.Lin_le_W x) v else 0 := by
  set nA := (SimCfg.blkA x).length
  set nB := (cfg.blkB x).length
  set nC := (cfg.blkC x).length
  set nD := (cfg.blkD x).length
  set nE := (cfg.blkE x).length
  set nF := (cfg.blkF x).length
  set nG := (cfg.blkG x).length
  set nH := (cfg.blkH x).length
  have hnG : nG = cfg.oWire x := by simp [nG, SimCfg.blkG]
  have hnH : nH = cfg.W x - 1 - cfg.oWire x := by simp [nH, SimCfg.blkH]
  have hds_len : ds.length = nA + nB + nC + nD + nE + nF + nG + nH + 1 := by
    rw [hds_eq]; simp [SimCfg.desc, SimCfg.prefixBlocks, nA, nB, nC, nD, nE, nF, nG, nH, simBlkI]
    omega
  have hF_step := cfg.step_A_to_F x hds hds_eq z
  have hG_step : RepresentsState hds z (nA + nB + nC + nD + nE + nF + nG) (by omega)
      (cfg.W x - cfg.oWire x)
      (fun u => ∑ v : Fin (cfg.W x) → Bool,
        if ∀ j : Fin (cfg.W x - cfg.oWire x), v ⟨cfg.oWire x + j.val, by omega⟩ = u j
        then prepState x (cfg.Q x) (cfg.P x) (cfg.W x) (cfg.Lin_le_W x)
          (classicalUnrun (cfg.gsOf x) v)
        else 0) := by
    have hrew : ds = (SimCfg.blkA x ++ cfg.blkB x ++ cfg.blkC x ++ cfg.blkD x ++
        cfg.blkE x ++ cfg.blkF x) ++ cfg.blkG x ++ (cfg.blkH x ++ simBlkI) := by
      simp only [hds_eq, SimCfg.desc, SimCfg.prefixBlocks, List.append_assoc]
    have hsub : ∀ j (hj : j < cfg.oWire x),
        ds[nA + nB + nC + nD + nE + nF + j]'(by omega) = mkLayer 0 9 (cfg.W x - 1 - j) :=
      fun j hj => by
        rw [getElem_of_split hrew (j := j) (by simp [nA, nB, nC, nD, nE, nF]; omega)
          (by change j < nG; omega)]
        simp [SimCfg.blkG]
    exact (representsState_discardLeft (cfg.oWire_lt_W x) (by omega) hsub hF_step).castIdxSim
      (by omega)
  have hH_step : RepresentsState hds z (nA + nB + nC + nD + nE + nF + nG + nH) (by omega) 1
      (fun u => ∑ v : Fin (cfg.W x) → Bool,
        if (classicalRun (cfg.gsOf x) v) ⟨cfg.oWire x, cfg.oWire_lt_W x⟩ = u 0
        then prepState x (cfg.Q x) (cfg.P x) (cfg.W x) (cfg.Lin_le_W x) v else 0) := by
    have hoW := cfg.oWire_lt_W x
    have hG' := hG_step.castWidth (W₂ := (cfg.W x - 1 - cfg.oWire x) + 1) (by omega)
    have hrew : ds = (SimCfg.blkA x ++ cfg.blkB x ++ cfg.blkC x ++ cfg.blkD x ++
        cfg.blkE x ++ cfg.blkF x ++ cfg.blkG x) ++ cfg.blkH x ++ simBlkI := by
      simp only [hds_eq, SimCfg.desc, SimCfg.prefixBlocks, List.append_assoc]
    have hsub : ∀ j (hj : j < cfg.W x - 1 - cfg.oWire x),
        ds[nA + nB + nC + nD + nE + nF + nG + j]'(by omega) =
          mkLayer 1 9 (cfg.W x - 1 - cfg.oWire x - 1 - j) := fun j hj => by
      rw [getElem_of_split hrew (j := j) (by simp [nA, nB, nC, nD, nE, nF, nG]; omega)
        (by change j < nH; omega)]
      simp only [SimCfg.blkH, List.getElem_map, List.getElem_range]
      congr 1; omega
    have hH0 := representsState_discardRight (M := cfg.W x - 1 - cfg.oWire x)
      (k := nA + nB + nC + nD + nE + nF + nG) (m := cfg.W x - 1 - cfg.oWire x) le_rfl
      (by omega) hsub hG'
    have hH1 := (hH0.castWidth (W₂ := 1) (by omega)).castIdxSim
      (k₂ := nA + nB + nC + nD + nE + nF + nG + nH) (hk₂ := by omega) (by omega)
    refine hH1.congr fun u => ?_
    have hcollapse :
        (∑ w : Fin (cfg.W x - 1 - cfg.oWire x + 1) → Bool,
          if w 0 = u 0 ∧ True then
            ∑ v : Fin (cfg.W x) → Bool,
              if ∀ j : Fin (cfg.W x - cfg.oWire x),
                  v ⟨cfg.oWire x + j.val, by omega⟩ = w (j.cast (by omega))
              then prepState x (cfg.Q x) (cfg.P x) (cfg.W x) (cfg.Lin_le_W x)
                (classicalUnrun (cfg.gsOf x) v)
              else 0
          else 0) =
        ∑ v : Fin (cfg.W x) → Bool,
          if v ⟨cfg.oWire x, hoW⟩ = u 0
          then prepState x (cfg.Q x) (cfg.P x) (cfg.W x) (cfg.Lin_le_W x)
            (classicalUnrun (cfg.gsOf x) v)
          else 0 := by
      have hpush :
          (∑ w : Fin (cfg.W x - 1 - cfg.oWire x + 1) → Bool,
            if w 0 = u 0 ∧ True then
              ∑ v : Fin (cfg.W x) → Bool,
                if ∀ j : Fin (cfg.W x - cfg.oWire x),
                    v ⟨cfg.oWire x + j.val, by omega⟩ = w (j.cast (by omega))
                then prepState x (cfg.Q x) (cfg.P x) (cfg.W x) (cfg.Lin_le_W x)
                  (classicalUnrun (cfg.gsOf x) v)
                else 0
            else 0) =
          ∑ w : Fin (cfg.W x - 1 - cfg.oWire x + 1) → Bool, ∑ v : Fin (cfg.W x) → Bool,
            if w 0 = u 0 ∧ True then
              if ∀ j : Fin (cfg.W x - cfg.oWire x),
                  v ⟨cfg.oWire x + j.val, by omega⟩ = w (j.cast (by omega))
              then prepState x (cfg.Q x) (cfg.P x) (cfg.W x) (cfg.Lin_le_W x)
                (classicalUnrun (cfg.gsOf x) v)
              else 0
            else 0 := by
        refine Finset.sum_congr rfl fun w _ => ?_
        split_ifs <;> simp
      rw [hpush, Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => ?_
      let wv : Fin (cfg.W x - 1 - cfg.oWire x + 1) → Bool :=
        fun j => v ⟨cfg.oWire x + j.val, by omega⟩
      have hwv_uniq : ∀ w : Fin (cfg.W x - 1 - cfg.oWire x + 1) → Bool,
          (∀ j : Fin (cfg.W x - cfg.oWire x),
            v ⟨cfg.oWire x + j.val, by omega⟩ = w (j.cast (by omega))) →
          w = wv := fun w hw => funext fun j => by
        have hj := hw ⟨j.val, by omega⟩
        exact hj.symm
      rw [Fintype.sum_eq_single wv]
      · have hall : ∀ j : Fin (cfg.W x - cfg.oWire x),
            v ⟨cfg.oWire x + j.val, by omega⟩ = wv (j.cast (by omega)) := fun _ => rfl
        have h0 : wv 0 = v ⟨cfg.oWire x, hoW⟩ :=
          congrArg v (Fin.ext (by simp only [Fin.val_zero, add_zero]))
        simp only [h0, and_true, hall, implies_true, ↓reduceIte]
      · intro w hw
        split_ifs with h1 h2
        · exact absurd (hwv_uniq w h2) hw
        · rfl
        · rfl
    have hstep_eq :
        (∑ w : Fin (cfg.W x - 1 - cfg.oWire x + 1) → Bool,
          if w 0 = u ((0 : Fin (cfg.W x - 1 - cfg.oWire x - (cfg.W x - 1 - cfg.oWire x) + 1)).cast
                (by omega)) ∧
              ∀ j : Fin (cfg.W x - 1 - cfg.oWire x - (cfg.W x - 1 - cfg.oWire x)),
                w ⟨cfg.W x - 1 - cfg.oWire x + 1 + j.val, by omega⟩ =
                  u ((⟨1 + j.val, by omega⟩ :
                    Fin (cfg.W x - 1 - cfg.oWire x - (cfg.W x - 1 - cfg.oWire x) + 1)).cast
                      (by omega)) then
            ∑ v : Fin (cfg.W x) → Bool,
              if ∀ j : Fin (cfg.W x - cfg.oWire x),
                  v ⟨cfg.oWire x + j.val, by omega⟩ = w (j.cast (by omega))
              then prepState x (cfg.Q x) (cfg.P x) (cfg.W x) (cfg.Lin_le_W x)
                (classicalUnrun (cfg.gsOf x) v)
              else 0
          else 0) =
        ∑ v : Fin (cfg.W x) → Bool,
          if v ⟨cfg.oWire x, hoW⟩ = u 0
          then prepState x (cfg.Q x) (cfg.P x) (cfg.W x) (cfg.Lin_le_W x)
            (classicalUnrun (cfg.gsOf x) v)
          else 0 := by
      convert hcollapse using 2 with w
      have hzero : ∀ j : Fin (cfg.W x - 1 - cfg.oWire x - (cfg.W x - 1 - cfg.oWire x)),
          w ⟨cfg.W x - 1 - cfg.oWire x + 1 + j.val, by omega⟩ =
            u ((⟨1 + j.val, by omega⟩ :
              Fin (cfg.W x - 1 - cfg.oWire x - (cfg.W x - 1 - cfg.oWire x) + 1)).cast
                (by omega)) := fun j => by
        exfalso; have := j.isLt; omega
      simp [hzero]
    rw [hstep_eq]
    let eRun : (Fin (cfg.W x) → Bool) ≃ (Fin (cfg.W x) → Bool) :=
      { toFun := classicalUnrun (cfg.gsOf x)
        invFun := classicalRun (cfg.gsOf x)
        left_inv := classicalRun_classicalUnrun (cfg.isClassical_gsOf x)
        right_inv := classicalUnrun_classicalRun (cfg.isClassical_gsOf x) }
    refine Fintype.sum_equiv eRun _ _ fun v => ?_
    have hrun : (classicalRun (cfg.gsOf x) (eRun v)) ⟨cfg.oWire x, cfg.oWire_lt_W x⟩ =
        v ⟨cfg.oWire x, hoW⟩ :=
      congrFun (classicalRun_classicalUnrun (cfg.isClassical_gsOf x) v) ⟨cfg.oWire x, hoW⟩
    exact ite_congr (congrArg (· = u 0) hrun.symm) (fun _ => rfl) (fun _ => rfl)
  have hrewI : ds = cfg.prefixBlocks x ++ simBlkI ++ [] := by
    simp only [hds_eq, SimCfg.desc, List.append_nil]
  have hdk_last : ds[nA + nB + nC + nD + nE + nF + nG + nH]'(by omega) = mkLayer 0 10 0 := by
    rw [getElem_of_split hrewI (j := 0)
      (by simp [SimCfg.prefixBlocks, nA, nB, nC, nD, nE, nF, nG, nH]; omega) (by simp [simBlkI])]
    rfl
  have hI_step := (hH_step.step_measZ (by omega) hdk_last).castIdxSim (hk₂ := le_rfl) (by omega)
  have hprob := hI_step.prob_eq
  have hz_last_eq :
      (z ⟨nA + nB + nC + nD + nE + nF + nG + nH,
        (by omega : nA + nB + nC + nD + nE + nF + nG + nH < ds.length).trans_eq
          (buildCircuit_len_eq ds hds).symm⟩).val =
      (z ⟨ds.length - 1,
        (Nat.sub_lt (by rw [hds_eq]; exact cfg.desc_len_pos x) Nat.zero_lt_one).trans_eq
          (buildCircuit_len_eq ds hds).symm⟩).val :=
    congrArg (fun idx => (z idx).val) (Fin.ext (by dsimp only; omega))
  rw [hprob, hz_last_eq]

private theorem SimCfg.frame_add_lt_W (cfg : SimCfg) (x : List Bool) {k : ℕ}
    (hk : k < 2 * cfg.Q x + cfg.P x + 2) : (frame x).length + k < cfg.W x := by
  have := cfg.Lin_le_W x; dsimp only [SimCfg.Lin] at this; omega

private theorem SimCfg.frame_lt_W (cfg : SimCfg) (x : List Bool) {k : ℕ}
    (hk : k < (frame x).length) : k < cfg.W x := by
  have := cfg.Lin_le_W x; dsimp only [SimCfg.Lin] at this; omega

/-- On the support of `prepState`, the reversible classical circuit computes `combinedVerifier`. -/
private theorem SimCfg.bit_eval (cfg : SimCfg) (V₁ V₂ : List Bool × List Bool → Bool)
    (hcircEval : ∀ arg : List Bool × List Bool,
      (cfg.circuits (encPair encBits encBits arg).length).eval interpretation
        (fun i => (encPair encBits encBits arg)[i]) 0 =
      combinedVerifier cfg.q₁ cfg.q₂ cfg.p V₁ V₂ arg)
    (x : List Bool) (v : Fin (cfg.W x) → Bool)
    (hnz : prepState x (cfg.Q x) (cfg.P x) (cfg.W x) (cfg.Lin_le_W x) v ≠ 0) :
    (classicalRun (cfg.gsOf x) v) ⟨cfg.oWire x, cfg.oWire_lt_W x⟩ =
      combinedVerifier cfg.q₁ cfg.q₂ cfg.p V₁ V₂
        (x, List.ofFn fun j : Fin (2 * cfg.Q x + cfg.P x + 2) =>
          v ⟨(frame x).length + j.val, cfg.frame_add_lt_W x j.isLt⟩) := by
  have hLin_def : cfg.Lin x = (frame x).length + 2 * cfg.Q x + cfg.P x + 2 := rfl
  have hLinW : cfg.Lin x ≤ cfg.W x := cfg.Lin_le_W x
  have hanc : ∀ j : Fin (cfg.W x - cfg.Lin x), v ⟨cfg.Lin x + j.val, by omega⟩ = false :=
    prepState_anc_eq_false hnz
  have hfr : ∀ i : Fin (frame x).length, v ⟨i.val, cfg.frame_lt_W x i.isLt⟩ = (frame x)[i.val] :=
    prepState_frame_eq hnz
  let rest : List Bool :=
    List.ofFn fun j : Fin (2 * cfg.Q x + cfg.P x + 2) =>
      v ⟨(frame x).length + j.val, cfg.frame_add_lt_W x j.isLt⟩
  let xs : List Bool := encPair encBits encBits (x, rest)
  have hxs_len : xs.length = cfg.Lin x := by
    simp [xs, encPair_apply, rest, SimCfg.Lin]; omega
  have hX : ∀ k : ℕ, readBit v k = xs.getD k false := fun k => by
    by_cases hk1 : k < (frame x).length
    · rw [readBit_of_lt v (cfg.frame_lt_W x hk1)]
      have h1 := hfr ⟨k, hk1⟩
      simp only [xs, encPair_apply, encBits_apply, List.getD_eq_getElem?_getD,
        List.getElem?_append_left hk1, List.getElem?_eq_getElem hk1, Option.getD_some]
      exact h1
    · by_cases hk2 : k < cfg.Lin x
      · rw [readBit_of_lt v (by omega)]
        have hk_rest : k - (frame x).length < rest.length := by
          simp only [rest, List.length_ofFn]; omega
        simp only [xs, encPair_apply, encBits_apply, List.getD_eq_getElem?_getD,
          List.getElem?_append_right (by omega : (frame x).length ≤ k),
          List.getElem?_eq_getElem hk_rest, Option.getD_some]
        simp only [rest, List.getElem_ofFn]
        exact congrArg v (Fin.ext (by dsimp only; omega))
      · by_cases hk3 : k < cfg.W x
        · rw [readBit_of_lt v hk3]
          have ha := hanc ⟨k - cfg.Lin x, by omega⟩
          simp only [List.getD_eq_getElem?_getD,
            List.getElem?_eq_none (by omega : xs.length ≤ k), Option.getD_none]
          exact (congrArg v (Fin.ext (by dsimp only; omega))).trans ha
        · rw [readBit_of_le v (by omega : cfg.W x ≤ k)]
          simp only [List.getD_eq_getElem?_getD,
            List.getElem?_eq_none (by omega : xs.length ≤ k), Option.getD_none]
  have hrun := Reversible.readBit_classicalRun_codes (n := cfg.Lin x) (z := cfg.zWire x)
    (gates := cfg.gatesOf x) le_rfl (by dsimp only [SimCfg.W]; omega) hxs_len hX (cfg.oWire x)
  rw [readBit_of_lt _ (cfg.oWire_lt_W x)] at hrun
  dsimp only [SimCfg.gsOf]
  rw [hrun]
  have hq : cfg.oWire x =
      Reversible.outQubit (xs.length + (cfg.gatesOf x).length) (cfg.outRaw x) := by
    simp [SimCfg.oWire, SimCfg.zWire, hxs_len]
  rw [hq, evalCode_getD_outQubit]
  have heval_c := hcircEval (x, rest)
  have hof : evalOutput xs (cfg.gatesOf x) (cfg.outRaw x) =
      (cfg.circuits (cfg.Lin x)).eval interpretation (Cslib.BitString.ofList (cfg.Lin x) xs) 0 := by
    rw [Circuit.eval_ofList_eq_evalOutput]
    have hpad : (xs ++ List.replicate (cfg.Lin x) false).take (cfg.Lin x) = xs := by
      rw [← hxs_len, List.take_left]
    rw [hpad]; rfl
  rw [hof]
  have heq_in : ∀ (m : ℕ) (hm : (encPair encBits encBits (x, rest)).length = m),
      (cfg.circuits m).eval interpretation
        (Cslib.BitString.ofList m (encPair encBits encBits (x, rest))) 0 =
      (cfg.circuits (encPair encBits encBits (x, rest)).length).eval interpretation
        (fun i => (encPair encBits encBits (x, rest))[i]) 0 := by
    intro m hm
    subst hm
    congr 1
    funext i
    simp only [Cslib.BitString.ofList, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem i.isLt, Option.getD_some]
    rfl
  rw [heq_in (cfg.Lin x) hxs_len, heval_c]

private theorem SimCfg.prob_eval (cfg : SimCfg)
    (V₁ V₂ : List Bool × List Bool → Bool) (f₁ f₂ : List Bool → ℕ) (g : List Bool → ℤ)
    (hf₁ : ∀ x, f₁ x = acceptCount V₁ x (cfg.q₁.eval x.length))
    (hf₂ : ∀ x, f₂ x = acceptCount V₂ x (cfg.q₂.eval x.length))
    (hgDiff : ∀ x, g x = (f₁ x : ℤ) - (f₂ x : ℤ))
    (hcircEval : ∀ arg : List Bool × List Bool,
      (cfg.circuits (encPair encBits encBits arg).length).eval interpretation
        (fun i => (encPair encBits encBits arg)[i]) 0 =
      combinedVerifier cfg.q₁ cfg.q₂ cfg.p V₁ V₂ arg)
    (x : List Bool)
    (z : (affineGateSet.buildCircuit (cfg.desc x) (cfg.desc_valid x)).Outcome) :
    (affineGateSet.buildCircuit (cfg.desc x) (cfg.desc_valid x)).prob
        affineCircuitTheory.dim_nil z =
      if (cfg.outEquiv x z).val = 1 then
        (g x : ℝ) / (2 : ℝ) ^ (cfg.P x)
      else
        1 - (g x : ℝ) / (2 : ℝ) ^ (cfg.P x) := by
  rw [cfg.prob_eq_sum x (cfg.desc_valid x) rfl z]
  have hLin_le_W : (frame x).length + 2 * (cfg.q₁.eval x.length + cfg.q₂.eval x.length) +
      cfg.p.eval x.length + 2 ≤ cfg.W x := cfg.Lin_le_W x
  have htrue_val :
      (∑ v : Fin (cfg.W x) → Bool,
        if (classicalRun (cfg.gsOf x) v) ⟨cfg.oWire x, cfg.oWire_lt_W x⟩ = true
        then prepState x (cfg.Q x) (cfg.P x) (cfg.W x) (cfg.Lin_le_W x) v else 0) =
      (g x : ℝ) / (2 : ℝ) ^ (cfg.P x) := by
    have hrew :
        (∑ v : Fin (cfg.W x) → Bool,
          if (classicalRun (cfg.gsOf x) v) ⟨cfg.oWire x, cfg.oWire_lt_W x⟩ = true
          then prepState x (cfg.Q x) (cfg.P x) (cfg.W x) (cfg.Lin_le_W x) v else 0) =
        ∑ v : Fin (cfg.W x) → Bool,
          if combinedVerifier cfg.q₁ cfg.q₂ cfg.p V₁ V₂
              (x, List.ofFn fun j : Fin (2 * (cfg.q₁.eval x.length + cfg.q₂.eval x.length) +
                  cfg.p.eval x.length + 2) =>
                v ⟨(frame x).length + j.val, by omega⟩) = true
          then prepState x (cfg.q₁.eval x.length + cfg.q₂.eval x.length) (cfg.p.eval x.length)
            (cfg.W x) hLin_le_W v else 0 := by
      refine Finset.sum_congr rfl fun v _ => ?_
      by_cases hnz : prepState x (cfg.Q x) (cfg.P x) (cfg.W x) (cfg.Lin_le_W x) v = 0
      · have hnz' : prepState x (cfg.q₁.eval x.length + cfg.q₂.eval x.length)
            (cfg.p.eval x.length) (cfg.W x) hLin_le_W v = 0 := hnz
        simp only [hnz, hnz', ite_self]
      · rw [cfg.bit_eval V₁ V₂ hcircEval x v hnz]
        rfl
    rw [hrew, sum_prepState_filter_verifier, ← hf₁ x, ← hf₂ x]
    have hg_r : (g x : ℝ) = (f₁ x : ℝ) - (f₂ x : ℝ) := by exact_mod_cast hgDiff x
    rw [hg_r, one_div, inv_pow, div_eq_inv_mul]
    rfl
  have hsum_split :
      (∑ v : Fin (cfg.W x) → Bool,
        if (classicalRun (cfg.gsOf x) v) ⟨cfg.oWire x, cfg.oWire_lt_W x⟩ = false
        then prepState x (cfg.Q x) (cfg.P x) (cfg.W x) (cfg.Lin_le_W x) v else 0) +
      (∑ v : Fin (cfg.W x) → Bool,
        if (classicalRun (cfg.gsOf x) v) ⟨cfg.oWire x, cfg.oWire_lt_W x⟩ = true
        then prepState x (cfg.Q x) (cfg.P x) (cfg.W x) (cfg.Lin_le_W x) v else 0) = 1 := by
    rw [← Finset.sum_add_distrib]
    calc ∑ v : Fin (cfg.W x) → Bool,
          ((if (classicalRun (cfg.gsOf x) v) ⟨cfg.oWire x, cfg.oWire_lt_W x⟩ = false
            then prepState x (cfg.Q x) (cfg.P x) (cfg.W x) (cfg.Lin_le_W x) v else 0) +
          (if (classicalRun (cfg.gsOf x) v) ⟨cfg.oWire x, cfg.oWire_lt_W x⟩ = true
            then prepState x (cfg.Q x) (cfg.P x) (cfg.W x) (cfg.Lin_le_W x) v else 0))
        = ∑ v : Fin (cfg.W x) → Bool,
            prepState x (cfg.Q x) (cfg.P x) (cfg.W x) (cfg.Lin_le_W x) v := by
          refine Finset.sum_congr rfl fun v _ => ?_
          cases (classicalRun (cfg.gsOf x) v) ⟨cfg.oWire x, cfg.oWire_lt_W x⟩ <;> simp
      _ = 1 := sum_prepState_eq_one x (cfg.Q x) (cfg.P x) (cfg.W x) (cfg.Lin_le_W x)
  rw [← cfg.outEquiv_val x z]
  by_cases hr1 : (cfg.outEquiv x z).val = 1
  · simp only [hr1, decide_true, ↓reduceIte]
    exact htrue_val
  · simp only [hr1, decide_false, ↓reduceIte]
    linarith

private def simAcceptor (arg : List Bool × List ℕ) : Bool :=
  decide (arg.2.getD (arg.2.length - 1) 0 = 1)

private theorem computableInPolyTime_simAcceptor :
    ComputableInPolyTime simAcceptor (encPair encBits (encList encUnary)) encBool := by
  unfold simAcceptor
  have hlist : ComputableInPolyTime (fun arg : List Bool × List ℕ => arg.2)
      (encPair encBits (encList encUnary)) (encList encUnary) := by fun_prop
  have hidx : ComputableInPolyTime (fun arg : List Bool × List ℕ => arg.2.length - 1)
      (encPair encBits (encList encUnary)) encUnary := by fun_prop
  have hget : ComputableInPolyTime
      (fun arg : List Bool × List ℕ => arg.2.getD (arg.2.length - 1) 0)
      (encPair encBits (encList encUnary)) encUnary :=
    ComputableInPolyTime.listGetDWithInput hlist hidx 0
  fun_prop

private noncomputable def SimCfg.mkFamily (cfg : SimCfg)
    (hdesc_poly : ComputableInPolyTime cfg.desc encBits (encList encLayerDesc))
    (hlen_poly : ∃ qLen : Polynomial ℕ, ∀ x, (cfg.desc x).length ≤ qLen.eval x.length)
    (hallowed : ∀ x, affineCircuitTheory.toGPT.AllowedCircuit
      (affineGateSet.buildCircuit (cfg.desc x) (cfg.desc_valid x))) :
    UniformCircuitFamily affineCircuitTheory.toGPT where
  gates := affineGateSet
  desc := cfg.desc
  desc_polyTime := hdesc_poly
  len_poly := hlen_poly
  desc_valid := cfg.desc_valid
  circuit_allowed := hallowed
  acceptor := simAcceptor
  acceptor_polyTime := computableInPolyTime_simAcceptor

private theorem affineCircuitTheory_allowed_of_prob
    (C : ClosedCircuit affineCircuitTheory.dim)
    (hnn : ∀ z : C.Outcome, 0 ≤ C.prob affineCircuitTheory.dim_nil z)
    (hsum : ∑ z : C.Outcome, C.prob affineCircuitTheory.dim_nil z = 1) :
    affineCircuitTheory.toGPT.AllowedCircuit C :=
  affineCircuitGPT_allowed_iff.mpr ⟨hnn, hsum⟩

private theorem acceptProb_of_outEquiv {G : GPT} (F : UniformCircuitFamily G)
    (hacc : F.acceptor = fun arg => decide (arg.2.getD (arg.2.length - 1) 0 = 1))
    (x : List Bool) (C : ClosedCircuit G.dim) (hC : F.circuit x = C)
    (hpos : 0 < (F.desc x).length) (hlen_c : C.len = (F.desc x).length)
    (e : C.Outcome ≃ Fin 2)
    (he_val : ∀ z, (e z).val =
      (z ⟨(F.desc x).length - 1, (Nat.sub_lt hpos Nat.zero_lt_one).trans_eq hlen_c.symm⟩).val)
    (r : ℝ)
    (hprob : ∀ z : C.Outcome, C.prob G.dim_nil z = if (e z).val = 1 then r else 1 - r) :
    F.acceptProb x = r := by
  rw [UniformCircuitFamily.acceptProb_eq]
  have hstep : ∀ (C' : ClosedCircuit G.dim) (hEq : F.circuit x = C')
      (hlen' : C'.len = (F.desc x).length) (e' : C'.Outcome ≃ Fin 2)
      (he' : ∀ z, (e' z).val =
        (z ⟨(F.desc x).length - 1, (Nat.sub_lt hpos Nat.zero_lt_one).trans_eq hlen'.symm⟩).val)
      (hprob' : ∀ z : C'.Outcome, C'.prob G.dim_nil z = if (e' z).val = 1 then r else 1 - r),
      (∑ z : (F.circuit x).Outcome,
        if F.acceptor (x, F.outcomeList x z) then (F.circuit x).prob G.dim_nil z else 0) = r := by
    intro C' hEq
    subst hEq
    intro hlen' e' he' hprob'
    have hacc_eq : ∀ z : (F.circuit x).Outcome,
        F.acceptor (x, F.outcomeList x z) = decide ((e' z).val = 1) := fun z => by
      rw [lastBitAcceptor_eq F hacc x hpos hlen' z, ← he' z]
    have hsum :
        (∑ z : (F.circuit x).Outcome,
          if F.acceptor (x, F.outcomeList x z) then (F.circuit x).prob G.dim_nil z else 0) =
        ∑ b : Fin 2, if b.val = 1 then (if b.val = 1 then r else 1 - r) else 0 := by
      refine Fintype.sum_equiv e' _ _ fun z => ?_
      simp only [hacc_eq z, decide_eq_true_eq]
      split_ifs with h1
      · simpa only [h1, ↓reduceIte] using hprob' z
      · rfl
    rw [hsum, Fin.sum_univ_two]
    norm_num
  exact hstep C hC hlen_c e he_val hprob

private theorem SimCfg.mkFamily_acceptProb (cfg : SimCfg)
    (hdesc_poly : ComputableInPolyTime cfg.desc encBits (encList encLayerDesc))
    (hlen_poly : ∃ qLen : Polynomial ℕ, ∀ x, (cfg.desc x).length ≤ qLen.eval x.length)
    (hallowed : ∀ x, affineCircuitTheory.toGPT.AllowedCircuit
      (affineGateSet.buildCircuit (cfg.desc x) (cfg.desc_valid x)))
    (x : List Bool) (r : ℝ)
    (hprob : ∀ z : (affineGateSet.buildCircuit (cfg.desc x) (cfg.desc_valid x)).Outcome,
      (affineGateSet.buildCircuit (cfg.desc x) (cfg.desc_valid x)).prob
        affineCircuitTheory.dim_nil z =
        if (cfg.outEquiv x z).val = 1 then r else 1 - r) :
    (cfg.mkFamily hdesc_poly hlen_poly hallowed).acceptProb x = r :=
  acceptProb_of_outEquiv (cfg.mkFamily hdesc_poly hlen_poly hallowed) rfl x
    (affineGateSet.buildCircuit (cfg.desc x) (cfg.desc_valid x)) rfl (cfg.desc_len_pos x)
    (buildCircuit_len_eq (cfg.desc x) (cfg.desc_valid x)) (cfg.outEquiv x) (cfg.outEquiv_val x)
    r hprob

/-! ### Part 2: `AWPP ⊆ BGP`, Theorem 8, New Conjecture, and `BQP ⊆ AWPP` -/

/-- **Converse inclusion (`AWPP ⊆ BGP affineCircuitTheory`, `main.tex:277-280`)**: every language
in `AWPP encBits` is decided with bounded error by a polynomially sized uniform circuit family over
the 11-gate rational gate set `affineGateSet` of `affineCircuitTheory`. -/
theorem awpp_subset_bgp_affineCircuitTheory :
    AWPP encBits ⊆ BGP affineCircuitTheory.toGPT := by
  rintro L hL
  rw [mem_AWPP] at hL
  obtain ⟨g, hgGap, p, hgBounds⟩ := hL
  rw [mem_GapP] at hgGap
  obtain ⟨f₁, hf₁Sharp, f₂, hf₂Sharp, hgDiff⟩ := hgGap
  rw [mem_SharpP] at hf₁Sharp hf₂Sharp
  obtain ⟨q₁, V₁, hV₁, hf₁⟩ := hf₁Sharp
  obtain ⟨q₂, V₂, hV₂, hf₂⟩ := hf₂Sharp
  have hVcomb : ComputableInPolyTime (combinedVerifier q₁ q₂ p V₁ V₂)
      (encPair encBits encBits) encBool :=
    computableInPolyTime_combinedVerifier q₁ q₂ p hV₁ hV₂
  obtain ⟨circuits, hcircPoly, hcircEval⟩ := CircuitValue.exists_uniformCircuits hVcomb
  let cfg : SimCfg := ⟨q₁, q₂, p, circuits⟩
  have hdesc_poly : ComputableInPolyTime cfg.desc encBits (encList encLayerDesc) :=
    cfg.desc_polyTime hcircPoly
  have hlen_poly : ∃ qLen : Polynomial ℕ, ∀ x, (cfg.desc x).length ≤ qLen.eval x.length :=
    exists_poly_length_of_polyTime hdesc_poly
  have hprob_eval : ∀ (x : List Bool)
      (z : (affineGateSet.buildCircuit (cfg.desc x) (cfg.desc_valid x)).Outcome),
      (affineGateSet.buildCircuit (cfg.desc x) (cfg.desc_valid x)).prob
          affineCircuitTheory.dim_nil z =
        if (cfg.outEquiv x z).val = 1 then (g x : ℝ) / (2 : ℝ) ^ (cfg.P x)
        else 1 - (g x : ℝ) / (2 : ℝ) ^ (cfg.P x) :=
    cfg.prob_eval V₁ V₂ f₁ f₂ g hf₁ hf₂ hgDiff hcircEval
  have hcircuit_allowed : ∀ x,
      affineCircuitTheory.toGPT.AllowedCircuit
        (affineGateSet.buildCircuit (cfg.desc x) (cfg.desc_valid x)) := by
    intro x
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ (cfg.P x) := by positivity
    have h0 : 0 ≤ (g x : ℝ) / (2 : ℝ) ^ (cfg.P x) := by
      have hg0 : (0 : ℝ) ≤ g x := by exact_mod_cast (hgBounds x).1.1
      exact div_nonneg hg0 h2pos.le
    have h1 : (g x : ℝ) / (2 : ℝ) ^ (cfg.P x) ≤ 1 := by
      have hg1 : (g x : ℝ) ≤ (2 : ℝ) ^ (cfg.P x) := by exact_mod_cast (hgBounds x).1.2
      exact (div_le_one h2pos).mpr hg1
    refine affineCircuitTheory_allowed_of_prob _ (fun z => ?_) ?_
    · rw [hprob_eval x z]
      split_ifs <;> linarith
    · have hsum :
          ∑ z : (affineGateSet.buildCircuit (cfg.desc x) (cfg.desc_valid x)).Outcome,
            (affineGateSet.buildCircuit (cfg.desc x) (cfg.desc_valid x)).prob
              affineCircuitTheory.dim_nil z =
          ∑ b : Fin 2,
            if b.val = 1 then (g x : ℝ) / (2 : ℝ) ^ (cfg.P x)
            else 1 - (g x : ℝ) / (2 : ℝ) ^ (cfg.P x) := by
        refine Fintype.sum_equiv (cfg.outEquiv x) _ _ fun z => ?_
        rw [hprob_eval x z]
      rw [hsum, Fin.sum_univ_two]
      norm_num
  let F := cfg.mkFamily hdesc_poly hlen_poly hcircuit_allowed
  have hF_prob : ∀ x, F.acceptProb x = (g x : ℝ) / (2 : ℝ) ^ (cfg.P x) := fun x =>
    cfg.mkFamily_acceptProb hdesc_poly hlen_poly hcircuit_allowed x _ (hprob_eval x)
  refine ⟨F, fun x hx => ?_, fun x hx => ?_⟩
  · rw [hF_prob x]
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ (cfg.P x) := by positivity
    have hge : 2 * (2 : ℝ) ^ (cfg.P x) ≤ 3 * (g x : ℝ) := by exact_mod_cast (hgBounds x).2.1 hx
    rw [le_div_iff₀ h2pos]; linarith
  · rw [hF_prob x]
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ (cfg.P x) := by positivity
    have hle : 3 * (g x : ℝ) ≤ (2 : ℝ) ^ (cfg.P x) := by exact_mod_cast (hgBounds x).2.2 hx
    rw [div_le_iff₀ h2pos]; linarith

/-- Exact equality `BGP affineCircuitTheory = AWPP` (`main.tex:277-279`). -/
theorem bgp_affineCircuitTheory_eq_awpp :
    BGP affineCircuitTheory.toGPT = AWPP encBits :=
  Set.Subset.antisymm
    (bgp_subset_awpp_of_tomographicLocality affineCircuitTheory)
    awpp_subset_bgp_affineCircuitTheory

/-- **Theorem 8 (`main.tex:277-279`)**: there exists a non-free
theory `G`, satisfying tomographic locality (`TomographicallyLocalGPT`) and causality
(`G.toGPT.IsCausal`), such that `BGP G = AWPP`. -/
theorem exists_nonFree_tomographicLocal_causal_bgp_eq_awpp :
    ∃ G : TomographicallyLocalGPT,
      G.toGPT.IsCausal ∧
      (¬ ∃ F : FreeGPT, F.toGPT = G.toGPT) ∧
      BGP G.toGPT = AWPP encBits :=
  ⟨affineCircuitTheory,
    affineCircuitTheory_isCausal,
    affineCircuitTheory_nonFree,
    bgp_affineCircuitTheory_eq_awpp⟩

/-- **New Conjecture (`main.tex:285-287`, Refinement of Conjecture 2 from Barrett 2007)**:
a quantum computer can simulate computation in any free GPT satisfying `n`-local tomography,
for `n` a fixed constant, with at most polynomial overhead (`BGP G ⊆ BQP`). -/
@[expose] def freeNLocalTomographyConjecture : Prop :=
  ∀ (n : ℕ) (G : FreeGPT), G.toGPT.SatisfiesNLocalTomography n → BGP G.toGPT ⊆ BQP encBits

/-- Referenced upper bound on quantum computation (`main.tex:143, 284`, Fortnow & Rogers 1999):
`BQP ⊆ AWPP`, imported directly from `Cslib.Complexity.BQP_subset_AWPP`. -/
theorem bqp_subset_awpp_ref : BQP encBits ⊆ AWPP encBits :=
  BQP_subset_AWPP

end Papers.arxiv_2108_11454
