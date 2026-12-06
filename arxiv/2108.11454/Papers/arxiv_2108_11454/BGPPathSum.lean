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
public import CslibFrontier.Computability.Complexity.Classes.Space
public import Papers.arxiv_2108_11454.BGP
import CslibFrontier.Computability.Complexity.Classes.Counting.Space
import CslibFrontier.Computability.Complexity.Classes.SharpP.Aggregation
import CslibFrontier.Computability.Complexity.Classes.SharpP.Closure
import CslibFrontier.Computability.Complexity.Classes.SharpP.PolyTime
import CslibFrontier.Computability.Complexity.Classes.SharpP.Products
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Foundations.Data.BitString.List.Binary
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Path-Sum `AWPP` Engine and New Theorem (Section 3.1, `n`-Local Tomography)

This module proves the Feynman path-sum reduction from uniform GPT circuits into
`Cslib.Complexity.AWPP encBits` and derives the Section 3.1 **New Theorem** (`main.tex:186-199`) of
Ciarán M. Gilligan-Lee, *"Computation in a general physical setting"* (`arXiv:2108.11454`).

## Main definitions

* `Papers.arxiv_2108_11454.NLocalTomographicGPT`: an `n`-locally tomographic GPT
  (`SatisfiesNLocalTomography n`) together with its polynomial-time `n`-local fiducial-statistics
  transducer (`main.tex:188-195`).

## Main results

* `Papers.arxiv_2108_11454.mem_awpp_of_uniformCircuit_layerApprox`: general path-sum engine
  lifting any uniform GPT circuit family with polynomial-time approximable foliated layer
  matrices into `Cslib.Complexity.AWPP encBits`.
* `Papers.arxiv_2108_11454.bgp_subset_awpp_of_nLocalTomography`: **New Theorem (Section 3.1)**
  (`BGP G ⊆ AWPP` for every `NLocalTomographicGPT n`).
* `Papers.arxiv_2108_11454.bgp_subset_pp_of_nLocalTomography`,
  `Papers.arxiv_2108_11454.bgp_subset_pspace_of_nLocalTomography`: the `PP` and `PSPACE`
  inclusions (`main.tex:198`).
-/

public section

namespace Papers.arxiv_2108_11454

open Turing.MultiTapeTM Cslib.Complexity
open scoped BigOperators Matrix

/-! ### Part 1: Core path-sum engine (`mem_awpp_of_uniformCircuit_layerApprox`) -/

/-- Exact bijection lifting `F.acceptProb x` to a fixed-width bitstring sum over
`Fin (L * wOut + (L + 1) * wDim) → Bool`. -/
private theorem acceptProb_eq_bitstring_sum {G : GPT} (F : UniformCircuitFamily G)
    (x : List Bool) (wOut wDim : ℕ)
    (hwOut : ∀ t : Fin (F.circuit x).len, (F.circuit x).outcomes t ≤ 2 ^ wOut)
    (hwDim : ∀ t : Fin ((F.circuit x).len + 1), G.dim ((F.circuit x).wires t) ≤ 2 ^ wDim)
    (validPath : List Bool → Bool)
    (hvalid_iff : ∀ w : List Bool, validPath w = true ↔
      (∀ t : Fin (F.circuit x).len, sliceVal w (t.val * wOut) wOut < (F.circuit x).outcomes t) ∧
      (∀ t : Fin ((F.circuit x).len + 1),
        sliceVal w ((F.circuit x).len * wOut + t.val * wDim) wDim <
          G.dim ((F.circuit x).wires t)) ∧
      F.acceptor (x, (List.range (F.circuit x).len).map fun t => sliceVal w (t * wOut) wOut) =
        true) :
    let C := F.circuit x
    let totalBits := C.len * wOut + (C.len + 1) * wDim
    F.acceptProb x = ∑ w : Fin totalBits → Bool,
      if hval : validPath (List.ofFn w) = true then
        ∏ t : Fin C.len,
          C.layerMat t
            ⟨sliceVal (List.ofFn w) (t.val * wOut) wOut, ((hvalid_iff _).mp hval).1 t⟩
            ⟨sliceVal (List.ofFn w) (C.len * wOut + t.succ.val * wDim) wDim,
              ((hvalid_iff _).mp hval).2.1 t.succ⟩
            ⟨sliceVal (List.ofFn w) (C.len * wOut + t.castSucc.val * wDim) wDim,
              ((hvalid_iff _).mp hval).2.1 t.castSucc⟩
      else 0 := by
  intro C totalBits
  let outBits := C.len * wOut
  let ValidPair := { qp : C.Outcome × ((t : Fin (C.len + 1)) → Fin (G.dim (C.wires t))) //
    F.acceptor (x, F.outcomeList x qp.1) = true }
  let ValidW := { w : Fin totalBits → Bool // validPath (List.ofFn w) = true }
  let encodeBits (z : C.Outcome) (p : (t : Fin (C.len + 1)) → Fin (G.dim (C.wires t))) :
      List Bool :=
    (List.ofFn fun t : Fin C.len => Cslib.BitString.binaryWord wOut (z t).val).flatten ++
    (List.ofFn fun t : Fin (C.len + 1) => Cslib.BitString.binaryWord wDim (p t).val).flatten
  have henc_len : ∀ z p, (encodeBits z p).length = totalBits := fun z p => by
    simp only [encodeBits, List.length_append]
    rw [length_flatten_fixedWidth _ (fun t => Cslib.BitString.length_binaryWord
          (lt_of_lt_of_le (z t).isLt (hwOut t))),
      length_flatten_fixedWidth _ (fun t => Cslib.BitString.length_binaryWord
          (lt_of_lt_of_le (p t).isLt (hwDim t)))]
  let encFn (z : C.Outcome) (p : (t : Fin (C.len + 1)) → Fin (G.dim (C.wires t))) :
      Fin totalBits → Bool := fun k => (encodeBits z p).get (k.cast (henc_len z p).symm)
  have hofFn_enc : ∀ z p, List.ofFn (encFn z p) = encodeBits z p := fun z p => by
    apply List.ext_getElem
    · simp [henc_len]
    · intro i hi1 hi2
      simp [encFn]
  have hslice_out : ∀ z p (t : Fin C.len),
      sliceVal (List.ofFn (encFn z p)) (t.val * wOut) wOut = (z t).val := fun z p t => by
    rw [hofFn_enc]
    dsimp only [encodeBits]
    have hlenL : (List.ofFn fun s : Fin C.len =>
        Cslib.BitString.binaryWord wOut (z s).val).flatten.length = outBits :=
      length_flatten_fixedWidth _ (fun s => Cslib.BitString.length_binaryWord
        (lt_of_lt_of_le (z s).isLt (hwOut s)))
    have hle : t.val * wOut + wOut ≤ outBits := by
      have h1 : (t.val + 1) * wOut ≤ C.len * wOut := Nat.mul_le_mul_right wOut t.isLt
      rw [Nat.add_mul, Nat.one_mul] at h1
      exact h1
    rw [sliceVal_append_left (by omega)]
    exact sliceVal_flatten_binaryWord (fun s => (z s).val)
      (fun s => lt_of_lt_of_le (z s).isLt (hwOut s)) t
  have hslice_dim : ∀ z p (t : Fin (C.len + 1)),
      sliceVal (List.ofFn (encFn z p)) (outBits + t.val * wDim) wDim = (p t).val := fun z p t => by
    rw [hofFn_enc]
    dsimp only [encodeBits]
    have hlenL : (List.ofFn fun s : Fin C.len =>
        Cslib.BitString.binaryWord wOut (z s).val).flatten.length = outBits :=
      length_flatten_fixedWidth _ (fun s => Cslib.BitString.length_binaryWord
        (lt_of_lt_of_le (z s).isLt (hwOut s)))
    rw [← hlenL, sliceVal_append_right]
    exact sliceVal_flatten_binaryWord (fun s => (p s).val)
      (fun s => lt_of_lt_of_le (p s).isLt (hwDim s)) t
  have hdecoded_enc : ∀ z p,
      ((List.range C.len).map fun t => sliceVal (List.ofFn (encFn z p)) (t * wOut) wOut) =
        F.outcomeList x z := fun z p => by
    apply List.ext_getElem
    · simp [C]
    · intro i hi1 hi2
      simp only [List.getElem_map, List.getElem_range, UniformCircuitFamily.getElem_outcomeList]
      exact hslice_out z p ⟨i, by simpa using hi1⟩
  have hvalid_enc : ∀ z p, F.acceptor (x, F.outcomeList x z) = true →
      validPath (List.ofFn (encFn z p)) = true := fun z p hacc => by
    rw [hvalid_iff]
    refine ⟨fun t => by rw [hslice_out]; exact (z t).isLt,
      fun t => by rw [hslice_dim]; exact (p t).isLt,
      by rw [hdecoded_enc]; exact hacc⟩
  have hAcc_vp : F.acceptProb x =
      ∑ vp : ValidPair,
        ∏ t : Fin C.len, C.layerMat t (vp.1.1 t) (vp.1.2 t.succ) (vp.1.2 t.castSucc) := by
    rw [UniformCircuitFamily.acceptProb_eq]
    simp_rw [ClosedCircuit.prob_eq_sum_paths (F.circuit x) G.dim_nil]
    have hite : ∀ z : (F.circuit x).Outcome,
        (if F.acceptor (x, F.outcomeList x z) = true then
          ∑ p : (t : Fin ((F.circuit x).len + 1)) → Fin (G.dim ((F.circuit x).wires t)),
            ∏ t : Fin (F.circuit x).len, (F.circuit x).layerMat t (z t) (p t.succ) (p t.castSucc)
        else 0) =
        ∑ p : (t : Fin ((F.circuit x).len + 1)) → Fin (G.dim ((F.circuit x).wires t)),
          if F.acceptor (x, F.outcomeList x z) = true then
            ∏ t : Fin (F.circuit x).len, (F.circuit x).layerMat t (z t) (p t.succ) (p t.castSucc)
          else 0 := fun z => by split_ifs <;> simp
    simp_rw [hite]
    rw [← Fintype.sum_prod_type', ← Finset.sum_filter, ← Finset.sum_coe_sort]
    refine Fintype.sum_equiv
      { toFun := fun s => ⟨s.1, (Finset.mem_filter.mp s.2).2⟩
        invFun := fun s => ⟨s.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, s.2⟩⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl } _ _ fun _ => rfl
  have hW_vw : (∑ w : Fin totalBits → Bool,
        if hval : validPath (List.ofFn w) = true then
          ∏ t : Fin C.len,
            C.layerMat t
              ⟨sliceVal (List.ofFn w) (t.val * wOut) wOut, ((hvalid_iff _).mp hval).1 t⟩
              ⟨sliceVal (List.ofFn w) (outBits + t.succ.val * wDim) wDim,
                ((hvalid_iff _).mp hval).2.1 t.succ⟩
              ⟨sliceVal (List.ofFn w) (outBits + t.castSucc.val * wDim) wDim,
                ((hvalid_iff _).mp hval).2.1 t.castSucc⟩
        else 0) =
      ∑ w : ValidW,
        ∏ t : Fin C.len,
          C.layerMat t
            ⟨sliceVal (List.ofFn w.1) (t.val * wOut) wOut, ((hvalid_iff _).mp w.2).1 t⟩
            ⟨sliceVal (List.ofFn w.1) (outBits + t.succ.val * wDim) wDim,
              ((hvalid_iff _).mp w.2).2.1 t.succ⟩
            ⟨sliceVal (List.ofFn w.1) (outBits + t.castSucc.val * wDim) wDim,
              ((hvalid_iff _).mp w.2).2.1 t.castSucc⟩ := by
    have h1 : (∑ w : Fin totalBits → Bool,
          if hval : validPath (List.ofFn w) = true then
            ∏ t : Fin C.len,
              C.layerMat t
                ⟨sliceVal (List.ofFn w) (t.val * wOut) wOut, ((hvalid_iff _).mp hval).1 t⟩
                ⟨sliceVal (List.ofFn w) (outBits + t.succ.val * wDim) wDim,
                  ((hvalid_iff _).mp hval).2.1 t.succ⟩
                ⟨sliceVal (List.ofFn w) (outBits + t.castSucc.val * wDim) wDim,
                  ((hvalid_iff _).mp hval).2.1 t.castSucc⟩
          else 0) =
        ∑ w ∈ Finset.univ.filter (fun w : Fin totalBits → Bool =>
            validPath (List.ofFn w) = true),
          if hval : validPath (List.ofFn w) = true then
            ∏ t : Fin C.len,
              C.layerMat t
                ⟨sliceVal (List.ofFn w) (t.val * wOut) wOut, ((hvalid_iff _).mp hval).1 t⟩
                ⟨sliceVal (List.ofFn w) (outBits + t.succ.val * wDim) wDim,
                  ((hvalid_iff _).mp hval).2.1 t.succ⟩
                ⟨sliceVal (List.ofFn w) (outBits + t.castSucc.val * wDim) wDim,
                  ((hvalid_iff _).mp hval).2.1 t.castSucc⟩
          else 0 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun w _ => by
        by_cases hval : validPath (List.ofFn w) = true <;> simp [hval]
    rw [h1, ← Finset.sum_coe_sort]
    refine Fintype.sum_equiv
      { toFun := fun s => ⟨s.1, (Finset.mem_filter.mp s.2).2⟩
        invFun := fun s => ⟨s.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, s.2⟩⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl } _ _ fun s => ?_
    have hval : validPath (List.ofFn s.1) = true := (Finset.mem_filter.mp s.2).2
    simp only [hval, ↓reduceDIte]
    rfl
  rw [hAcc_vp, hW_vw]
  let bij : ValidPair ≃ ValidW :=
    { toFun := fun vp => ⟨encFn vp.1.1 vp.1.2, hvalid_enc vp.1.1 vp.1.2 vp.2⟩
      invFun := fun vw =>
        let z : C.Outcome := fun t =>
          ⟨sliceVal (List.ofFn vw.1) (t.val * wOut) wOut, ((hvalid_iff _).mp vw.2).1 t⟩
        let p : (t : Fin (C.len + 1)) → Fin (G.dim (C.wires t)) := fun t =>
          ⟨sliceVal (List.ofFn vw.1) (outBits + t.val * wDim) wDim,
            ((hvalid_iff _).mp vw.2).2.1 t⟩
        have hacc : F.acceptor (x, F.outcomeList x z) = true := by
          have heq : ((List.range C.len).map fun t =>
              sliceVal (List.ofFn vw.1) (t * wOut) wOut) = F.outcomeList x z := by
            apply List.ext_getElem
            · simp [C]
            · intro i hi1 hi2
              simp [z]
          rw [← heq]
          exact ((hvalid_iff _).mp vw.2).2.2
        ⟨(z, p), hacc⟩
      left_inv := fun ⟨⟨z, p⟩, hacc⟩ => by
        apply Subtype.ext
        apply Prod.ext
        · funext t; apply Fin.ext; exact hslice_out z p t
        · funext t; apply Fin.ext; exact hslice_dim z p t
      right_inv := fun ⟨w, hval⟩ => by
        apply Subtype.ext
        have hListEq : List.ofFn (encFn
            (fun t => ⟨sliceVal (List.ofFn w) (t.val * wOut) wOut, ((hvalid_iff _).mp hval).1 t⟩)
            (fun t => ⟨sliceVal (List.ofFn w) (outBits + t.val * wDim) wDim,
              ((hvalid_iff _).mp hval).2.1 t⟩)) = List.ofFn w := by
          rw [hofFn_enc]
          have hWlen : (List.ofFn w).length = outBits + (C.len + 1) * wDim := by
            simp [totalBits, outBits]
          have hsplitW : List.ofFn w =
              (List.ofFn w).take outBits ++ (List.ofFn w).drop outBits :=
            (List.take_append_drop _ _).symm
          conv_rhs => rw [hsplitW]
          unfold encodeBits
          congr 1
          · apply list_eq_of_slice_eq (n := C.len) (width := wOut)
            · exact length_flatten_fixedWidth _ (fun t => Cslib.BitString.length_binaryWord
                (lt_of_lt_of_le (((hvalid_iff _).mp hval).1 t) (hwOut t)))
            · rw [List.length_take, hWlen]; exact min_eq_left (by omega)
            · intro t
              rw [drop_take_flatten_fixedWidth _ (fun s => Cslib.BitString.length_binaryWord
                (lt_of_lt_of_le (((hvalid_iff _).mp hval).1 s) (hwOut s))) t]
              have hlen1 : (Cslib.BitString.binaryWord wOut
                  (sliceVal (List.ofFn w) (t.val * wOut) wOut)).length = wOut :=
                Cslib.BitString.length_binaryWord
                  (lt_of_lt_of_le (((hvalid_iff _).mp hval).1 t) (hwOut t))
              have hdt : (((List.ofFn w).take outBits).drop (t.val * wOut)).take wOut =
                  ((List.ofFn w).drop (t.val * wOut)).take wOut := by
                have h1 : (t.val + 1) * wOut ≤ outBits := Nat.mul_le_mul_right wOut t.isLt
                rw [List.drop_take, List.take_take]
                congr 1
                rw [Nat.add_mul, Nat.one_mul] at h1
                omega
              rw [hdt]
              have hlen2 : (((List.ofFn w).drop (t.val * wOut)).take wOut).length = wOut := by
                rw [List.length_take, List.length_drop, hWlen]
                have h1 : (t.val + 1) * wOut ≤ outBits := Nat.mul_le_mul_right wOut t.isLt
                rw [Nat.add_mul, Nat.one_mul] at h1
                exact min_eq_left (by omega)
              exact Cslib.BitString.binaryValue_injective_of_length_eq
                (hlen1.trans hlen2.symm)
                (by rw [Cslib.BitString.binaryValue_binaryWord]; rfl)
          · apply list_eq_of_slice_eq (n := C.len + 1) (width := wDim)
            · exact length_flatten_fixedWidth _ (fun t => Cslib.BitString.length_binaryWord
                (lt_of_lt_of_le (((hvalid_iff _).mp hval).2.1 t) (hwDim t)))
            · rw [List.length_drop, hWlen]; omega
            · intro t
              rw [drop_take_flatten_fixedWidth _ (fun s => Cslib.BitString.length_binaryWord
                (lt_of_lt_of_le (((hvalid_iff _).mp hval).2.1 s) (hwDim s))) t]
              rw [List.drop_drop]
              have hlen1 : (Cslib.BitString.binaryWord wDim
                  (sliceVal (List.ofFn w) (outBits + t.val * wDim) wDim)).length = wDim :=
                Cslib.BitString.length_binaryWord
                  (lt_of_lt_of_le (((hvalid_iff _).mp hval).2.1 t) (hwDim t))
              have hlen2 : (((List.ofFn w).drop (outBits + t.val * wDim)).take wDim).length =
                  wDim := by
                rw [List.length_take, List.length_drop, hWlen]
                have h1 : (t.val + 1) * wDim ≤ (C.len + 1) * wDim :=
                  Nat.mul_le_mul_right wDim t.isLt
                rw [Nat.add_mul, Nat.one_mul] at h1
                exact min_eq_left (by omega)
              exact Cslib.BitString.binaryValue_injective_of_length_eq
                (hlen1.trans hlen2.symm)
                (by rw [Cslib.BitString.binaryValue_binaryWord]; rfl)
        funext k
        have hk := congrArg (fun l => l.getD k.val false) hListEq
        simpa [List.getD_eq_getElem?_getD, k.isLt] using hk }
  refine Fintype.sum_equiv bij _ _ fun vp => ?_
  refine Finset.prod_congr rfl fun t _ => ?_
  congr 1
  · exact Fin.ext (hslice_out vp.1.1 vp.1.2 t).symm
  · exact Fin.ext (hslice_dim vp.1.1 vp.1.2 t.succ).symm
  · exact Fin.ext (hslice_dim vp.1.1 vp.1.2 t.castSucc).symm

/-- Core path-sum complexity engine: if a uniform circuit family `F` has poly-time unary
bit-width bounds (`wDim`) and entry-magnitude bounds (`boundExp`), poly-time binary wire
dimensions (`dimFun`), and a poly-time dyadic approximator (`layerNum`) for its foliated
layer matrix entries, then any language decided by `F` with bounded error belongs to
`Cslib.Complexity.AWPP encBits`. -/
theorem mem_awpp_of_uniformCircuit_layerApprox {G : GPT} (F : UniformCircuitFamily G)
    {L : Set (List Bool)}
    (hL_yes : ∀ x ∈ L, (2 / 3 : ℝ) ≤ F.acceptProb x)
    (hL_no : ∀ x ∉ L, F.acceptProb x ≤ (1 / 3 : ℝ))
    (wDim : List Bool → ℕ)
    (hwDim_poly : ComputableInPolyTime wDim encBits encUnary)
    (hwDim_bound : ∀ x (t : Fin ((F.circuit x).len + 1)),
      G.dim ((F.circuit x).wires t) ≤ 2 ^ wDim x)
    (dimFun : List Bool × ℕ → ℕ)
    (hdimFun_poly : ComputableInPolyTime dimFun (encPair encBits encUnary) encNat)
    (hdimFun_eq : ∀ x (t : Fin ((F.circuit x).len + 1)),
      dimFun (x, t.val) = G.dim ((F.circuit x).wires t))
    (boundExp : List Bool → ℕ)
    (hboundExp_poly : ComputableInPolyTime boundExp encBits encUnary)
    (layerNum : ((List Bool × ℕ × ℕ × ℕ × ℕ) × ℕ) → ℤ)
    (hlayerNum_poly : ComputableInPolyTime layerNum
      (encPair (encPair encBits (encPair encUnary (encPair encUnary (encPair encNat encNat))))
        encUnary) encIntBin)
    (hlayer_bound : ∀ x (t : Fin (F.circuit x).len) (r : Fin ((F.circuit x).outcomes t))
      (i : Fin (G.dim ((F.circuit x).wires t.succ)))
      (j : Fin (G.dim ((F.circuit x).wires t.castSucc))),
      |(F.circuit x).layerMat t r i j| ≤ (2 : ℝ) ^ boundExp x)
    (hlayer_approx : ∀ x (t : Fin (F.circuit x).len) (r : Fin ((F.circuit x).outcomes t))
      (i : Fin (G.dim ((F.circuit x).wires t.succ)))
      (j : Fin (G.dim ((F.circuit x).wires t.castSucc))) (m : ℕ),
      |(F.circuit x).layerMat t r i j -
        (layerNum ((x, t.val, r.val, i.val, j.val), m) : ℝ) / (2 : ℝ) ^ m| ≤ (1 / 2 : ℝ) ^ m) :
    L ∈ AWPP encBits := by
  let maxOut : ℕ :=
    (Finset.univ : Finset (Fin F.gates.numGates)).sup F.gates.outcomes + 1
  let wOut : ℕ := Nat.size maxOut
  have hwOut_bound : ∀ x (t : Fin (F.circuit x).len), (F.circuit x).outcomes t ≤ 2 ^ wOut := by
    intro x t
    have hle_sup : (F.circuit x).outcomes t ≤
        (Finset.univ : Finset (Fin F.gates.numGates)).sup F.gates.outcomes := by
      have hgate : ((F.desc x).get t).2.1 < F.gates.numGates := ((F.desc_valid x).choose t).1
      exact Finset.le_sup (f := F.gates.outcomes)
        (Finset.mem_univ (⟨((F.desc x).get t).2.1, hgate⟩ : Fin F.gates.numGates))
    have hlt : maxOut < 2 ^ wOut := Nat.lt_size_self maxOut
    omega
  let lenFun : List Bool → ℕ := fun x => (F.desc x).length
  have hlen_poly : ComputableInPolyTime lenFun encBits encUnary :=
    (ComputableInPolyTime.length_list encLayerDesc).comp F.desc_polyTime
  let outBits : List Bool → ℕ := fun x => lenFun x * wOut
  have houtBits_poly : ComputableInPolyTime outBits encBits encUnary :=
    ComputableInPolyTime.unary_mul' hlen_poly (ComputableInPolyTime.const wOut)
  let totalBits : List Bool → ℕ := fun x => outBits x + (lenFun x + 1) * wDim x
  have htotalBits_poly : ComputableInPolyTime totalBits encBits encUnary :=
    ComputableInPolyTime.unary_add' houtBits_poly
      (ComputableInPolyTime.unary_mul'
        (ComputableInPolyTime.unary_add' hlen_poly (ComputableInPolyTime.const 1)) hwDim_poly)
  let prec : List Bool → ℕ := fun x => totalBits x + lenFun x * (boundExp x + 2) + 6
  have hprec_poly : ComputableInPolyTime prec encBits encUnary :=
    ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_add' htotalBits_poly
        (ComputableInPolyTime.unary_mul' hlen_poly
          (ComputableInPolyTime.unary_add' hboundExp_poly (ComputableInPolyTime.const 2))))
      (ComputableInPolyTime.const 6)
  let gateOutFun : ℕ → ℕ := fun g =>
    if hg : g < F.gates.numGates then F.gates.outcomes ⟨g, hg⟩ else 0
  have hgateOut_poly : ComputableInPolyTime gateOutFun encUnary encUnary := by
    have hfin : ∀ K : ℕ, ∀ f : ℕ → ℕ, (∀ n, K ≤ n → f n = 0) →
        ComputableInPolyTime f encUnary encUnary := by
      intro K
      induction K with
      | zero =>
        intro f hf
        exact (ComputableInPolyTime.const 0).of_enc_eq fun n => by rw [hf n (Nat.zero_le n)]
      | succ K ih =>
        intro f hf
        let fTail : ℕ → ℕ := fun n => if n < K then f n else 0
        have hTail := ih fTail (fun n hn => by simp [fTail, not_lt.mpr hn])
        have hcond : ComputableInPolyTime (fun n : ℕ => n == K) encUnary encBool :=
          ComputableInPolyTime.unary_beq ComputableInPolyTime.id' (ComputableInPolyTime.const K)
        refine (ComputableInPolyTime.ite' hcond (ComputableInPolyTime.const (f K)) hTail).of_enc_eq
          fun n => ?_
        congr 1
        by_cases hEq : n = K
        · subst hEq; simp
        · have hbeq : (n == K) = false := beq_false_of_ne hEq
          simp only [hbeq, Bool.false_eq_true, ↓reduceIte, fTail]
          by_cases hlt : n < K
          · simp [hlt]
          · simp [hlt, hf n (by omega)]
    exact hfin F.gates.numGates gateOutFun (fun n hn => by simp [gateOutFun, not_lt.mpr hn])
  let layerOutCount : List Bool × ℕ → ℕ := fun p =>
    gateOutFun ((F.desc p.1).getD p.2 ([], 0, [])).2.1
  have hlayerOutCount_poly :
      ComputableInPolyTime layerOutCount (encPair encBits encUnary) encUnary := by
    have hget : ComputableInPolyTime
        (fun p : List Bool × ℕ => (F.desc p.1).getD p.2 ([], 0, []))
        (encPair encBits encUnary) encLayerDesc :=
      ComputableInPolyTime.listGetDWithInput
        (F.desc_polyTime.comp (ComputableInPolyTime.fst encBits encUnary))
        (ComputableInPolyTime.snd encBits encUnary) ([], 0, [])
    have hg : ComputableInPolyTime
        (fun p : List Bool × ℕ => ((F.desc p.1).getD p.2 ([], 0, [])).2.1)
        (encPair encBits encUnary) encUnary :=
      (ComputableInPolyTime.fst encUnary (encList encUnary)).comp
        ((ComputableInPolyTime.snd (encList encUnary)
          (encPair encUnary (encList encUnary))).comp hget)
    exact hgateOut_poly.comp hg
  let encXW := encPair encBits encBits
  let encXWT := encPair encXW encUnary
  let getR_nat : (List Bool × List Bool) × ℕ → ℕ := fun q =>
    sliceVal q.1.2 (q.2 * wOut) wOut
  have hgetR_nat_poly : ComputableInPolyTime getR_nat encXWT encNat :=
    computableInPolyTime_sliceVal
      ((ComputableInPolyTime.snd encBits encBits).comp (ComputableInPolyTime.fst encXW encUnary))
      (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.snd encXW encUnary)
        (ComputableInPolyTime.const wOut))
      (ComputableInPolyTime.const wOut)
  let getR_unary : (List Bool × List Bool) × ℕ → ℕ := fun q => getR_nat q
  have hgetR_unary_poly : ComputableInPolyTime getR_unary encXWT encUnary :=
    ComputableInPolyTime.binary_to_unary_bounded hgetR_nat_poly
      (ComputableInPolyTime.const (2 ^ wOut))
      (fun q => le_of_lt (sliceVal_lt_two_pow _ _ _))
  let getV : (List Bool × List Bool) × ℕ → ℕ := fun q =>
    sliceVal q.1.2 (outBits q.1.1 + q.2 * wDim q.1.1) (wDim q.1.1)
  have hgetV_poly : ComputableInPolyTime getV encXWT encNat :=
    computableInPolyTime_sliceVal
      ((ComputableInPolyTime.snd encBits encBits).comp (ComputableInPolyTime.fst encXW encUnary))
      (ComputableInPolyTime.unary_add'
        (houtBits_poly.comp
          ((ComputableInPolyTime.fst encBits encBits).comp
            (ComputableInPolyTime.fst encXW encUnary)))
        (ComputableInPolyTime.unary_mul'
          (ComputableInPolyTime.snd encXW encUnary)
          (hwDim_poly.comp
            ((ComputableInPolyTime.fst encBits encBits).comp
              (ComputableInPolyTime.fst encXW encUnary)))))
      (hwDim_poly.comp
        ((ComputableInPolyTime.fst encBits encBits).comp
          (ComputableInPolyTime.fst encXW encUnary)))
  let validOut : List Bool × List Bool → Bool := fun p =>
    (List.range (lenFun p.1)).all fun t =>
      decide (getR_unary (p, t) < layerOutCount (p.1, t))
  have hvalidOut_poly : ComputableInPolyTime validOut encXW encBool :=
    computableInPolyTime_all_range (hlen_poly.comp (ComputableInPolyTime.fst encBits encBits))
      (computableInPolyTime_unary_lt' hgetR_unary_poly
        (hlayerOutCount_poly.comp
          (((ComputableInPolyTime.fst encBits encBits).comp
            (ComputableInPolyTime.fst encXW encUnary)).prod
            (ComputableInPolyTime.snd encXW encUnary))))
  let validDim : List Bool × List Bool → Bool := fun p =>
    (List.range (lenFun p.1 + 1)).all fun t =>
      decide (getV (p, t) < dimFun (p.1, t))
  have hvalidDim_poly : ComputableInPolyTime validDim encXW encBool :=
    computableInPolyTime_all_range
      (ComputableInPolyTime.unary_add'
        (hlen_poly.comp (ComputableInPolyTime.fst encBits encBits))
        (ComputableInPolyTime.const 1))
      (ComputableInPolyTime.binary_lt' hgetV_poly
        (hdimFun_poly.comp
          (((ComputableInPolyTime.fst encBits encBits).comp
            (ComputableInPolyTime.fst encXW encUnary)).prod
            (ComputableInPolyTime.snd encXW encUnary))))
  let decodedOutList : List Bool × List Bool → List ℕ := fun p =>
    (List.range (lenFun p.1)).map fun t => getR_unary (p, t)
  have hdecodedOutList_poly : ComputableInPolyTime decodedOutList encXW (encList encUnary) :=
    computableInPolyTime_map_range (hlen_poly.comp (ComputableInPolyTime.fst encBits encBits))
      hgetR_unary_poly
  let validAcc : List Bool × List Bool → Bool := fun p =>
    F.acceptor (p.1, decodedOutList p)
  have hvalidAcc_poly : ComputableInPolyTime validAcc encXW encBool :=
    F.acceptor_polyTime.comp
      ((ComputableInPolyTime.fst encBits encBits).prod hdecodedOutList_poly)
  let validPath : List Bool × List Bool → Bool := fun p =>
    validOut p && (validDim p && validAcc p)
  have hvalidPath_poly : ComputableInPolyTime validPath encXW encBool := by
    have hand : ComputableInPolyTime (fun b : Bool × Bool => b.1 && b.2)
        (encPair encBool encBool) encBool := ComputableInPolyTime.of_finite _
    exact hand.comp (hvalidOut_poly.prod (hand.comp (hvalidDim_poly.prod hvalidAcc_poly)))
  let layerFactor : (List Bool × List Bool) × ℕ → ℤ := fun q =>
    layerNum ((q.1.1, q.2, getR_unary q, getV (q.1, q.2 + 1), getV q), prec q.1.1)
  have hlayerFactor_poly : ComputableInPolyTime layerFactor encXWT encIntBin := by
    have hx := (ComputableInPolyTime.fst encBits encBits).comp
      (ComputableInPolyTime.fst encXW encUnary)
    have ht := ComputableInPolyTime.snd encXW encUnary
    have ht1 : ComputableInPolyTime (fun q : (List Bool × List Bool) × ℕ => q.2 + 1)
        encXWT encUnary :=
      ComputableInPolyTime.unary_add' ht (ComputableInPolyTime.const 1)
    have hV1 : ComputableInPolyTime (fun q : (List Bool × List Bool) × ℕ => getV (q.1, q.2 + 1))
        encXWT encNat :=
      hgetV_poly.comp ((ComputableInPolyTime.fst encXW encUnary).prod ht1)
    have harg := (hx.prod (ht.prod (hgetR_unary_poly.prod (hV1.prod hgetV_poly)))).prod
      (hprec_poly.comp hx)
    exact hlayerNum_poly.comp harg
  let pathProd : List Bool × List Bool → ℤ := fun p =>
    ∏ t ∈ Finset.range (lenFun p.1), layerFactor (p, t)
  have hpathProd_GapP : pathProd ∈ GapP encXW :=
    GapP.prod_range_mem (mem_GapP_of_polyTime hlayerFactor_poly)
      (hlen_poly.comp (ComputableInPolyTime.fst encBits encBits))
  let pathTerm : List Bool × List Bool → ℤ := fun p =>
    if validPath p then pathProd p else 0
  have hpathTerm_GapP : pathTerm ∈ GapP encXW :=
    GapP.ite_mem hvalidPath_poly hpathProd_GapP (GapP.natCast_mem 0)
  let gRaw : List Bool → ℤ := fun x =>
    ∑ w : Fin (totalBits x) → Bool, pathTerm (x, List.ofFn w)
  have hgRaw_GapP : gRaw ∈ GapP encBits :=
    GapP.sum_bits_mem hpathTerm_GapP htotalBits_poly
  let R : List Bool → ℕ := fun x => lenFun x * prec x
  have hR_poly : ComputableInPolyTime R encBits encUnary :=
    ComputableInPolyTime.unary_mul' hlen_poly hprec_poly
  refine mem_awpp_of_gapP_approx hgRaw_GapP hR_poly fun x => ?_
  have hacc_bounds := F.acceptProb_mem_Icc x
  refine ⟨F.acceptProb x, hacc_bounds.1, hacc_bounds.2, ?_,
    fun hx => hL_yes x hx, fun hx => hL_no x hx⟩
  let C := F.circuit x
  have hClen : C.len = lenFun x := rfl
  have hout_eq : ∀ t : Fin C.len, layerOutCount (x, t.val) = C.outcomes t := fun t => by
    have hget_eq : (F.desc x).getD t.val ([], 0, []) = (F.desc x).get t := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem t.isLt]; rfl
    have hgate_lt : ((F.desc x).get t).2.1 < F.gates.numGates := ((F.desc_valid x).choose t).1
    simp only [layerOutCount, hget_eq, gateOutFun, hgate_lt, ↓reduceDIte, C,
      UniformCircuitFamily.circuit_outcomes]
  have hvalid_iff : ∀ w : List Bool, validPath (x, w) = true ↔
      (∀ t : Fin C.len, sliceVal w (t.val * wOut) wOut < C.outcomes t) ∧
      (∀ t : Fin (C.len + 1),
        sliceVal w (C.len * wOut + t.val * wDim x) (wDim x) < G.dim (C.wires t)) ∧
      F.acceptor (x, (List.range C.len).map fun t => sliceVal w (t * wOut) wOut) = true := by
    intro w
    simp only [validPath, validOut, validDim, validAcc, decodedOutList, Bool.and_eq_true,
      List.all_eq_true, List.mem_range, decide_eq_true_eq]
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨fun t => ?_, fun t => ?_, h3⟩
      · simpa [getR_unary, getR_nat, hout_eq t] using h1 t.val t.isLt
      · simpa [getV, outBits, hdimFun_eq x t, hClen] using h2 t.val t.isLt
    · rintro ⟨h1, h2, h3⟩
      refine ⟨fun t ht => ?_, fun t ht => ?_, h3⟩
      · simpa [getR_unary, getR_nat, hout_eq ⟨t, ht⟩] using h1 ⟨t, ht⟩
      · simpa [getV, outBits, hdimFun_eq x ⟨t, ht⟩, hClen] using h2 ⟨t, ht⟩
  have hAccept_eq_sum := acceptProb_eq_bitstring_sum F x wOut (wDim x) (hwOut_bound x)
    (hwDim_bound x) (fun w => validPath (x, w)) hvalid_iff
  dsimp only at hAccept_eq_sum
  rw [hAccept_eq_sum]
  have hgRaw_div : ((gRaw x : ℝ) / (2 : ℝ) ^ (R x)) =
      ∑ w : Fin (totalBits x) → Bool, (pathTerm (x, List.ofFn w) : ℝ) / (2 : ℝ) ^ (R x) := by
    simp only [gRaw, Int.cast_sum, Finset.sum_div]
  rw [hgRaw_div]
  change |(∑ w : Fin (totalBits x) → Bool,
      if hval : validPath (x, List.ofFn w) = true then
        ∏ t : Fin C.len,
          C.layerMat t
            ⟨sliceVal (List.ofFn w) (t.val * wOut) wOut, ((hvalid_iff _).mp hval).1 t⟩
            ⟨sliceVal (List.ofFn w) (C.len * wOut + t.succ.val * wDim x) (wDim x),
              ((hvalid_iff _).mp hval).2.1 t.succ⟩
            ⟨sliceVal (List.ofFn w) (C.len * wOut + t.castSucc.val * wDim x) (wDim x),
              ((hvalid_iff _).mp hval).2.1 t.castSucc⟩
      else 0) -
    ∑ w : Fin (totalBits x) → Bool, (pathTerm (x, List.ofFn w) : ℝ) / (2 : ℝ) ^ (R x)| ≤ 1 / 64
  rw [← Finset.sum_sub_distrib]
  have hper_w : ∀ w : Fin (totalBits x) → Bool,
      |(if hval : validPath (x, List.ofFn w) = true then
          ∏ t : Fin C.len,
            C.layerMat t
              ⟨sliceVal (List.ofFn w) (t.val * wOut) wOut, ((hvalid_iff _).mp hval).1 t⟩
              ⟨sliceVal (List.ofFn w) (C.len * wOut + t.succ.val * wDim x) (wDim x),
                ((hvalid_iff _).mp hval).2.1 t.succ⟩
              ⟨sliceVal (List.ofFn w) (C.len * wOut + t.castSucc.val * wDim x) (wDim x),
                ((hvalid_iff _).mp hval).2.1 t.castSucc⟩
        else 0) - (pathTerm (x, List.ofFn w) : ℝ) / (2 : ℝ) ^ (R x)| ≤
        (1 / 64 : ℝ) / (2 : ℝ) ^ (totalBits x) := by
    intro w
    by_cases hval : validPath (x, List.ofFn w) = true
    · simp only [hval, ↓reduceDIte, pathTerm, ↓reduceIte, pathProd]
      have hpowR : (2 : ℝ) ^ (R x) = ∏ _t ∈ Finset.range (lenFun x), (2 : ℝ) ^ (prec x) := by
        rw [Finset.prod_const, Finset.card_range, ← pow_mul, mul_comm]
      have hdiv_prod : ((∏ t ∈ Finset.range (lenFun x),
            layerFactor ((x, List.ofFn w), t) : ℤ) : ℝ) / (2 : ℝ) ^ (R x) =
          ∏ t ∈ Finset.range (lenFun x),
            (layerFactor ((x, List.ofFn w), t) : ℝ) / (2 : ℝ) ^ (prec x) := by
        rw [hpowR, Int.cast_prod, Finset.prod_div_distrib]
      rw [hdiv_prod]
      let a : ℕ → ℝ := fun t =>
        if ht : t < C.len then
          C.layerMat ⟨t, ht⟩
            ⟨sliceVal (List.ofFn w) (t * wOut) wOut, ((hvalid_iff _).mp hval).1 ⟨t, ht⟩⟩
            ⟨sliceVal (List.ofFn w) (C.len * wOut + (t + 1) * wDim x) (wDim x),
              ((hvalid_iff _).mp hval).2.1 ⟨t + 1, Nat.succ_lt_succ ht⟩⟩
            ⟨sliceVal (List.ofFn w) (C.len * wOut + t * wDim x) (wDim x),
              ((hvalid_iff _).mp hval).2.1 ⟨t, Nat.lt_succ_of_lt ht⟩⟩
        else 0
      let b : ℕ → ℝ := fun t =>
        (layerFactor ((x, List.ofFn w), t) : ℝ) / (2 : ℝ) ^ (prec x)
      have ha_prod : (∏ t : Fin C.len,
            C.layerMat t
              ⟨sliceVal (List.ofFn w) (t.val * wOut) wOut, ((hvalid_iff _).mp hval).1 t⟩
              ⟨sliceVal (List.ofFn w) (C.len * wOut + t.succ.val * wDim x) (wDim x),
                ((hvalid_iff _).mp hval).2.1 t.succ⟩
              ⟨sliceVal (List.ofFn w) (C.len * wOut + t.castSucc.val * wDim x) (wDim x),
                ((hvalid_iff _).mp hval).2.1 t.castSucc⟩) =
          ∏ t ∈ Finset.range (lenFun x), a t := by
        rw [← hClen, ← Fin.prod_univ_eq_prod_range a]
        refine Finset.prod_congr rfl fun t _ => ?_
        simp [a, t.isLt]
      rw [ha_prod]
      have htele := abs_prod_sub_prod_le (L := lenFun x) (a := a) (b := b)
        (C := (2 : ℝ) ^ (boundExp x + 1)) (δ := (1 / 2 : ℝ) ^ (prec x))
        (by exact_mod_cast Nat.one_le_pow (boundExp x + 1) 2 (by norm_num))
        (fun t ht => by
          have hlt : t < C.len := ht
          simp only [a, hlt, ↓reduceDIte]
          calc |C.layerMat ⟨t, hlt⟩ _ _ _| ≤ (2 : ℝ) ^ boundExp x := hlayer_bound x _ _ _ _
            _ ≤ (2 : ℝ) ^ (boundExp x + 1) := by
                rw [pow_succ]; linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (boundExp x)])
        (fun t ht => by
          have hlt : t < C.len := ht
          have hdiff := hlayer_approx x ⟨t, hlt⟩
            ⟨sliceVal (List.ofFn w) (t * wOut) wOut, ((hvalid_iff _).mp hval).1 ⟨t, hlt⟩⟩
            ⟨sliceVal (List.ofFn w) (C.len * wOut + (t + 1) * wDim x) (wDim x),
              ((hvalid_iff _).mp hval).2.1 ⟨t + 1, Nat.succ_lt_succ hlt⟩⟩
            ⟨sliceVal (List.ofFn w) (C.len * wOut + t * wDim x) (wDim x),
              ((hvalid_iff _).mp hval).2.1 ⟨t, Nat.lt_succ_of_lt hlt⟩⟩
            (prec x)
          have hbound : |C.layerMat ⟨t, hlt⟩
              ⟨sliceVal (List.ofFn w) (t * wOut) wOut, ((hvalid_iff _).mp hval).1 ⟨t, hlt⟩⟩
              ⟨sliceVal (List.ofFn w) (C.len * wOut + (t + 1) * wDim x) (wDim x),
                ((hvalid_iff _).mp hval).2.1 ⟨t + 1, Nat.succ_lt_succ hlt⟩⟩
              ⟨sliceVal (List.ofFn w) (C.len * wOut + t * wDim x) (wDim x),
                ((hvalid_iff _).mp hval).2.1 ⟨t, Nat.lt_succ_of_lt hlt⟩⟩| ≤
              (2 : ℝ) ^ boundExp x :=
            hlayer_bound x ⟨t, hlt⟩
              ⟨sliceVal (List.ofFn w) (t * wOut) wOut, ((hvalid_iff _).mp hval).1 ⟨t, hlt⟩⟩
              ⟨sliceVal (List.ofFn w) (C.len * wOut + (t + 1) * wDim x) (wDim x),
                ((hvalid_iff _).mp hval).2.1 ⟨t + 1, Nat.succ_lt_succ hlt⟩⟩
              ⟨sliceVal (List.ofFn w) (C.len * wOut + t * wDim x) (wDim x),
                ((hvalid_iff _).mp hval).2.1 ⟨t, Nat.lt_succ_of_lt hlt⟩⟩
          have hb_eq : b t =
              (layerNum ((x, t, sliceVal (List.ofFn w) (t * wOut) wOut,
                sliceVal (List.ofFn w) (C.len * wOut + (t + 1) * wDim x) (wDim x),
                sliceVal (List.ofFn w) (C.len * wOut + t * wDim x) (wDim x)), prec x) : ℝ) /
              (2 : ℝ) ^ (prec x) := rfl
          rw [hb_eq]
          have hhalf : (1 / 2 : ℝ) ^ (prec x) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
          have h1le : (1 : ℝ) ≤ (2 : ℝ) ^ (boundExp x) :=
            one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
          have htri' : |(layerNum ((x, t, sliceVal (List.ofFn w) (t * wOut) wOut,
              sliceVal (List.ofFn w) (C.len * wOut + (t + 1) * wDim x) (wDim x),
              sliceVal (List.ofFn w) (C.len * wOut + t * wDim x) (wDim x)), prec x) : ℝ) /
              (2 : ℝ) ^ (prec x)| ≤
              |C.layerMat ⟨t, hlt⟩
                ⟨sliceVal (List.ofFn w) (t * wOut) wOut, ((hvalid_iff _).mp hval).1 ⟨t, hlt⟩⟩
                ⟨sliceVal (List.ofFn w) (C.len * wOut + (t + 1) * wDim x) (wDim x),
                  ((hvalid_iff _).mp hval).2.1 ⟨t + 1, Nat.succ_lt_succ hlt⟩⟩
                ⟨sliceVal (List.ofFn w) (C.len * wOut + t * wDim x) (wDim x),
                  ((hvalid_iff _).mp hval).2.1 ⟨t, Nat.lt_succ_of_lt hlt⟩⟩| +
              (1 / 2 : ℝ) ^ (prec x) := by
            have := abs_sub_le
              ((layerNum ((x, t, sliceVal (List.ofFn w) (t * wOut) wOut,
                sliceVal (List.ofFn w) (C.len * wOut + (t + 1) * wDim x) (wDim x),
                sliceVal (List.ofFn w) (C.len * wOut + t * wDim x) (wDim x)), prec x) : ℝ) /
                (2 : ℝ) ^ (prec x))
              (C.layerMat ⟨t, hlt⟩
                ⟨sliceVal (List.ofFn w) (t * wOut) wOut, ((hvalid_iff _).mp hval).1 ⟨t, hlt⟩⟩
                ⟨sliceVal (List.ofFn w) (C.len * wOut + (t + 1) * wDim x) (wDim x),
                  ((hvalid_iff _).mp hval).2.1 ⟨t + 1, Nat.succ_lt_succ hlt⟩⟩
                ⟨sliceVal (List.ofFn w) (C.len * wOut + t * wDim x) (wDim x),
                  ((hvalid_iff _).mp hval).2.1 ⟨t, Nat.lt_succ_of_lt hlt⟩⟩) 0
            rw [sub_zero, sub_zero, abs_sub_comm] at this
            linarith
          have hpow2 : (2 : ℝ) ^ (boundExp x + 1) = (2 : ℝ) ^ (boundExp x) * 2 := pow_succ _ _
          linarith)
        (fun t ht => by
          have hlt : t < C.len := ht
          simp only [a, hlt, ↓reduceDIte]
          exact hlayer_approx x ⟨t, hlt⟩ _ _ _ (prec x))
      refine htele.trans ?_
      have hlen_le : (lenFun x : ℝ) ≤ (2 : ℝ) ^ (lenFun x) := by
        exact_mod_cast le_of_lt (Nat.lt_two_pow_self (n := lenFun x))
      have hpow_comb : (2 : ℝ) ^ (lenFun x) * ((2 : ℝ) ^ (boundExp x + 1)) ^ (lenFun x) =
          (2 : ℝ) ^ (lenFun x * (boundExp x + 2)) := by
        rw [← pow_mul, ← pow_add]
        congr 1; ring
      calc (lenFun x : ℝ) * ((2 : ℝ) ^ (boundExp x + 1)) ^ (lenFun x) * (1 / 2 : ℝ) ^ (prec x)
          ≤ (2 : ℝ) ^ (lenFun x) * ((2 : ℝ) ^ (boundExp x + 1)) ^ (lenFun x) *
              (1 / 2 : ℝ) ^ (prec x) := by
            gcongr
        _ = (2 : ℝ) ^ (lenFun x * (boundExp x + 2)) * (1 / 2 : ℝ) ^ (prec x) := by
            rw [hpow_comb]
        _ = (1 / 64 : ℝ) / (2 : ℝ) ^ (totalBits x) := by
            simp only [prec, one_div, inv_pow, pow_add]
            have h6 : (2 : ℝ) ^ (6 : ℕ) = 64 := by norm_num
            rw [h6]
            have h1 : (2 : ℝ) ^ (totalBits x) ≠ 0 := by positivity
            have h2 : (2 : ℝ) ^ (lenFun x * (boundExp x + 2)) ≠ 0 := by positivity
            field_simp [h1, h2]
    · dsimp only [pathTerm]
      rw [dite_eq_right_iff.mpr fun h => (hval h).elim,
        ite_eq_right_iff.mpr fun h => (hval h).elim]
      simp only [Int.cast_zero, zero_div, sub_self, abs_zero]
      positivity
  calc |∑ w : Fin (totalBits x) → Bool,
        ((if hval : validPath (x, List.ofFn w) = true then
            ∏ t : Fin C.len,
              C.layerMat t
                ⟨sliceVal (List.ofFn w) (t.val * wOut) wOut, ((hvalid_iff _).mp hval).1 t⟩
                ⟨sliceVal (List.ofFn w) (C.len * wOut + t.succ.val * wDim x) (wDim x),
                  ((hvalid_iff _).mp hval).2.1 t.succ⟩
                ⟨sliceVal (List.ofFn w) (C.len * wOut + t.castSucc.val * wDim x) (wDim x),
                  ((hvalid_iff _).mp hval).2.1 t.castSucc⟩
          else 0) - (pathTerm (x, List.ofFn w) : ℝ) / (2 : ℝ) ^ (R x))|
      ≤ ∑ w : Fin (totalBits x) → Bool,
          |(if hval : validPath (x, List.ofFn w) = true then
              ∏ t : Fin C.len,
                C.layerMat t
                  ⟨sliceVal (List.ofFn w) (t.val * wOut) wOut, ((hvalid_iff _).mp hval).1 t⟩
                  ⟨sliceVal (List.ofFn w) (C.len * wOut + t.succ.val * wDim x) (wDim x),
                    ((hvalid_iff _).mp hval).2.1 t.succ⟩
                  ⟨sliceVal (List.ofFn w) (C.len * wOut + t.castSucc.val * wDim x) (wDim x),
                    ((hvalid_iff _).mp hval).2.1 t.castSucc⟩
            else 0) - (pathTerm (x, List.ofFn w) : ℝ) / (2 : ℝ) ^ (R x)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _w : Fin (totalBits x) → Bool, (1 / 64 : ℝ) / (2 : ℝ) ^ (totalBits x) :=
        Finset.sum_le_sum fun w _ => hper_w w
    _ = (1 / 64 : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
          Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
        have hpos : (2 : ℝ) ^ (totalBits x) ≠ 0 := by positivity
        field_simp [hpos]

/-! ### Part 2: New Theorem (Section 3.1, `NLocalTomographicGPT` and `BGP ⊆ AWPP ⊆ PP ⊆ PSPACE`) -/

/-- An `n`-locally tomographic GPT (`main.tex:186-199`): satisfies Definition 4
(`SatisfiesNLocalTomography n`), and for every finite gate set `𝒢` carries the polynomial-time
`n`-local tomographic transducer reconstructing composite dimensions and foliated layer matrix
entries from the polynomially many fiducial statistics (`main.tex:188-195`). -/
structure NLocalTomographicGPT (n : ℕ) extends GPT where
  /-- Definition 4: `n`-local tomography for states (`main.tex:104-106`). -/
  nLocal : toGPT.SatisfiesNLocalTomography n
  /-- Polynomial-time `n`-local tomographic transducer for every finite gate set `𝒢`
  (`main.tex:188-195`): from the `≤ k * Nat.choose N n` fiducial statistics of an `N`-wire
  layer, a polynomial-time Turing machine computes composite dimensions (with polynomial bit
  width `dimBitScale * N`) and dyadic approximations to every foliated layer matrix entry. -/
  tomographicTransducer : ∀ (gates : GateSet toGPT),
    ∃ (dimBitScale boundScale : ℕ)
      (dimComp : List ℕ → ℕ)
      (num : ((LayerDesc × ℕ × ℕ × ℕ) × ℕ) → ℤ),
      ComputableInPolyTime dimComp (encList encUnary) encNat ∧
      (∀ (idxs : List ℕ) (hidxs : ∀ s ∈ idxs, s < gates.numSys),
        dimComp idxs = dim (gates.mapSys idxs hidxs) ∧
        dim (gates.mapSys idxs hidxs) ≤ 2 ^ (dimBitScale * idxs.length)) ∧
      ComputableInPolyTime num
        (encPair (encPair encLayerDesc (encPair encUnary (encPair encNat encNat))) encUnary)
        encIntBin ∧
      (∀ (d : LayerDesc) (hd : gates.ValidLayer d)
        (r : Fin (gates.outcomes ⟨d.2.1, hd.1⟩))
        (i : Fin (dim (gates.layerOutSys d hd)))
        (j : Fin (dim (gates.layerInSys d hd))),
        |gates.layerMat d hd r i j| ≤
          (2 : ℝ) ^ (boundScale * (d.1.length + d.2.2.length + 1)) ∧
        ∀ m, |gates.layerMat d hd r i j -
          (num ((d, r.val, i.val, j.val), m) : ℝ) / (2 : ℝ) ^ m| ≤ (1 / 2 : ℝ) ^ m)

/-- **New Theorem (Section 3.1, `main.tex:197-199`)**: for any fixed constant `n` and any
`n`-locally tomographic GPT `G`, `BGP G ⊆ AWPP`. -/
theorem bgp_subset_awpp_of_nLocalTomography {n : ℕ} (G : NLocalTomographicGPT n) :
    BGP G.toGPT ⊆ AWPP encBits := by
  rintro L ⟨F, hL_yes, hL_no⟩
  rcases G.tomographicTransducer F.gates with
    ⟨dimBitScale, boundScale, dimComp, num, hdimComp_poly, hdimComp_spec, hnum_poly, hnum_spec⟩
  let maxArity : ℕ :=
    (Finset.univ : Finset (Fin F.gates.numGates)).sup
      (fun g => max (F.gates.inSys g).length (F.gates.outSys g).length)
  let flatLeft : List Bool → List ℕ := fun x => ((F.desc x).map fun d => d.1).flatten
  let flatRight : List Bool → List ℕ := fun x => ((F.desc x).map fun d => d.2.2).flatten
  have hflatLeft_poly : ComputableInPolyTime flatLeft encBits (encList encUnary) :=
    (ComputableInPolyTime.flatten encUnary).comp
      ((ComputableInPolyTime.map
        (ComputableInPolyTime.fst (encList encUnary)
          (encPair encUnary (encList encUnary)))).comp F.desc_polyTime)
  have hflatRight_poly : ComputableInPolyTime flatRight encBits (encList encUnary) :=
    (ComputableInPolyTime.flatten encUnary).comp
      ((ComputableInPolyTime.map
        ((ComputableInPolyTime.snd encUnary (encList encUnary)).comp
          (ComputableInPolyTime.snd (encList encUnary)
            (encPair encUnary (encList encUnary))))).comp F.desc_polyTime)
  let maxWire : List Bool → ℕ := fun x =>
    (flatLeft x).length + (flatRight x).length + maxArity + 1
  have hmaxWire_poly : ComputableInPolyTime maxWire encBits encUnary :=
    ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_add'
          ((ComputableInPolyTime.length_list encUnary).comp hflatLeft_poly)
          ((ComputableInPolyTime.length_list encUnary).comp hflatRight_poly))
        (ComputableInPolyTime.const maxArity))
      (ComputableInPolyTime.const 1)
  have hlen_le_flat : ∀ {α : Type} (ls : List (List α)) (l : List α),
      l ∈ ls → l.length ≤ ls.flatten.length := by
    intro α ls l hl
    induction ls with
    | nil => cases hl
    | cons a ls ih =>
      simp only [List.flatten_cons, List.length_append]
      rcases List.mem_cons.mp hl with rfl | hmem
      · omega
      · have := ih hmem; omega
  have hlayer_width_le : ∀ x (t : Fin (F.desc x).length),
      ((F.desc x).get t).1.length + ((F.desc x).get t).2.2.length + 1 ≤ maxWire x := fun x t => by
    have hmem : (F.desc x).get t ∈ F.desc x := List.get_mem _ _
    have hL := hlen_le_flat ((F.desc x).map fun d => d.1) ((F.desc x).get t).1
      (List.mem_map_of_mem hmem)
    have hR := hlen_le_flat ((F.desc x).map fun d => d.2.2) ((F.desc x).get t).2.2
      (List.mem_map_of_mem hmem)
    dsimp only [maxWire, flatLeft, flatRight]
    omega
  let gateInIdxs : ℕ → List ℕ := fun g =>
    if hg : g < F.gates.numGates then (F.gates.inSys ⟨g, hg⟩).map Fin.val else []
  have hgateInIdxs_poly : ComputableInPolyTime gateInIdxs encUnary (encList encUnary) := by
    have hfin : ∀ K : ℕ, ∀ f : ℕ → List ℕ, (∀ k, K ≤ k → f k = []) →
        ComputableInPolyTime f encUnary (encList encUnary) := by
      intro K
      induction K with
      | zero =>
        intro f hf
        exact (ComputableInPolyTime.const []).of_enc_eq fun n => by rw [hf n (Nat.zero_le n)]
      | succ K ih =>
        intro f hf
        let fTail : ℕ → List ℕ := fun n => if n < K then f n else []
        have hTail := ih fTail (fun n hn => by simp [fTail, not_lt.mpr hn])
        have hcond : ComputableInPolyTime (fun n : ℕ => n == K) encUnary encBool :=
          ComputableInPolyTime.unary_beq ComputableInPolyTime.id' (ComputableInPolyTime.const K)
        refine (ComputableInPolyTime.ite' hcond (ComputableInPolyTime.const (f K)) hTail).of_enc_eq
          fun n => ?_
        congr 1
        by_cases hEq : n = K
        · subst hEq; simp
        · have hbeq : (n == K) = false := beq_false_of_ne hEq
          simp only [hbeq, Bool.false_eq_true, ↓reduceIte, fTail]
          by_cases hlt : n < K
          · simp [hlt]
          · simp [hlt, hf n (by omega)]
    exact hfin F.gates.numGates gateInIdxs (fun k hk => by simp [gateInIdxs, not_lt.mpr hk])
  let wireIdxs : List Bool × ℕ → List ℕ := fun p =>
    if decide (p.2 < (F.desc p.1).length) then
      let d := (F.desc p.1).getD p.2 ([], 0, [])
      d.1 ++ (gateInIdxs d.2.1 ++ d.2.2)
    else []
  have hwireIdxs_poly : ComputableInPolyTime wireIdxs (encPair encBits encUnary)
      (encList encUnary) := by
    have hlen := (ComputableInPolyTime.length_list encLayerDesc).comp
      (F.desc_polyTime.comp (ComputableInPolyTime.fst encBits encUnary))
    have hcond := computableInPolyTime_unary_lt' (ComputableInPolyTime.snd encBits encUnary) hlen
    have hget : ComputableInPolyTime
        (fun p : List Bool × ℕ => (F.desc p.1).getD p.2 ([], 0, []))
        (encPair encBits encUnary) encLayerDesc :=
      ComputableInPolyTime.listGetDWithInput
        (F.desc_polyTime.comp (ComputableInPolyTime.fst encBits encUnary))
        (ComputableInPolyTime.snd encBits encUnary) ([], 0, [])
    have hd1 := (ComputableInPolyTime.fst (encList encUnary)
      (encPair encUnary (encList encUnary))).comp hget
    have hd2 := (ComputableInPolyTime.snd (encList encUnary)
      (encPair encUnary (encList encUnary))).comp hget
    have hdg := (ComputableInPolyTime.fst encUnary (encList encUnary)).comp hd2
    have hdr := (ComputableInPolyTime.snd encUnary (encList encUnary)).comp hd2
    have happ := ComputableInPolyTime.listAppend encUnary
    have hbody := happ.comp (hd1.prod (happ.comp ((hgateInIdxs_poly.comp hdg).prod hdr)))
    exact ComputableInPolyTime.ite' hcond hbody (ComputableInPolyTime.const [])
  have hmapSys_eq_wires : ∀ x (t : Fin ((F.circuit x).len + 1)),
      ∃ hidxs : ∀ s ∈ wireIdxs (x, t.val), s < F.gates.numSys,
        F.gates.mapSys (wireIdxs (x, t.val)) hidxs = (F.circuit x).wires t ∧
        (wireIdxs (x, t.val)).length ≤ maxWire x := by
    intro x t
    by_cases hlt : t.val < (F.desc x).length
    · have hvalid := (F.desc_valid x).choose ⟨t.val, hlt⟩
      have hget : (F.desc x).getD t.val ([], 0, []) = (F.desc x).get ⟨t.val, hlt⟩ := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]; rfl
      have hW_eq : wireIdxs (x, t.val) =
          ((F.desc x).get ⟨t.val, hlt⟩).1 ++
            ((F.gates.inSys ⟨((F.desc x).get ⟨t.val, hlt⟩).2.1, hvalid.1⟩).map Fin.val ++
             ((F.desc x).get ⟨t.val, hlt⟩).2.2) := by
        simp only [wireIdxs, hlt, decide_true, ↓reduceIte, hget, gateInIdxs, hvalid.1, ↓reduceDIte]
      have hidxs : ∀ s ∈ wireIdxs (x, t.val), s < F.gates.numSys := by
        rw [hW_eq]
        intro s hs
        simp only [List.mem_append, List.mem_map] at hs
        rcases hs with h1 | ⟨⟨a, _, rfl⟩ | h2⟩
        · exact hvalid.2.1 s h1
        · exact a.isLt
        · exact hvalid.2.2 s h2
      refine ⟨hidxs, ?_, ?_⟩
      · have h1 : F.gates.mapSys (wireIdxs (x, t.val)) hidxs =
            F.gates.layerInSys ((F.desc x).get ⟨t.val, hlt⟩) hvalid := by
          have hsub : ∀ {l₁ l₂ : List ℕ} (heq : l₁ = l₂) (h1 : ∀ s ∈ l₁, s < F.gates.numSys)
              (h2 : ∀ s ∈ l₂, s < F.gates.numSys),
              F.gates.mapSys l₁ h1 = F.gates.mapSys l₂ h2 := by
            intro l₁ l₂ heq _ _; subst heq; rfl
          rw [hsub hW_eq hidxs (by rw [← hW_eq]; exact hidxs)]
          rw [F.gates.mapSys_append _ _ hvalid.2.1 (by
                intro s hs; simp only [List.mem_append, List.mem_map] at hs
                rcases hs with ⟨a, _, rfl⟩ | h2
                · exact a.isLt
                · exact hvalid.2.2 s h2),
            F.gates.mapSys_append _ _
              (by intro s hs; rcases List.mem_map.mp hs with ⟨a, _, rfl⟩; exact a.isLt)
              hvalid.2.2,
            F.gates.mapSys_map_val]
          rfl
        rw [h1]
        have htCast : (F.circuit x).wires t =
            (F.circuit x).wires (⟨t.val, hlt⟩ : Fin (F.desc x).length).castSucc :=
          congrArg (F.circuit x).wires (Fin.ext rfl)
        rw [htCast]
        exact (F.gates.buildCircuit_wires_lt (F.desc x) (F.desc_valid x) ⟨t.val, hlt⟩ hvalid).symm
      · rw [hW_eq, List.length_append, List.length_append, List.length_map]
        have hmem := List.get_mem (F.desc x) ⟨t.val, hlt⟩
        have hL := hlen_le_flat ((F.desc x).map fun d => d.1)
          ((F.desc x).get ⟨t.val, hlt⟩).1 (List.mem_map_of_mem hmem)
        have hR := hlen_le_flat ((F.desc x).map fun d => d.2.2)
          ((F.desc x).get ⟨t.val, hlt⟩).2.2 (List.mem_map_of_mem hmem)
        have hAr : (F.gates.inSys ⟨((F.desc x).get ⟨t.val, hlt⟩).2.1, hvalid.1⟩).length ≤
            maxArity := by
          have h1 := Finset.le_sup
            (f := fun g => max (F.gates.inSys g).length (F.gates.outSys g).length)
            (Finset.mem_univ ⟨((F.desc x).get ⟨t.val, hlt⟩).2.1, hvalid.1⟩)
          exact (le_max_left _ _).trans h1
        dsimp only [maxWire, flatLeft, flatRight]
        omega
    · have hW_eq : wireIdxs (x, t.val) = [] := by simp [wireIdxs, hlt]
      refine ⟨(fun s hs => by rw [hW_eq] at hs; cases hs), ?_, ?_⟩
      · have htval : t.val = (F.circuit x).len := by
          have ht : t.val < (F.desc x).length + 1 := by
            simpa only [F.circuit_len] using t.isLt
          exact (show t.val = (F.desc x).length by omega).trans (F.circuit_len x).symm
        have hlast : (F.circuit x).wires t = (F.circuit x).wires (Fin.last (F.circuit x).len) :=
          congrArg (F.circuit x).wires (Fin.ext htval)
        rw [hlast, (F.circuit x).wires_end]
        have hmap_nil : ∀ (l : List ℕ) (hl : ∀ s ∈ l, s < F.gates.numSys),
            l = [] → F.gates.mapSys l hl = [] := by
          intro l hl hnil; subst hnil; rfl
        exact hmap_nil _ _ hW_eq
      · rw [hW_eq]; simp
  let wDim : List Bool → ℕ := fun x => dimBitScale * maxWire x
  have hwDim_poly : ComputableInPolyTime wDim encBits encUnary :=
    ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const dimBitScale) hmaxWire_poly
  let dimFun : List Bool × ℕ → ℕ := fun p => dimComp (wireIdxs p)
  have hdimFun_poly : ComputableInPolyTime dimFun (encPair encBits encUnary) encNat :=
    hdimComp_poly.comp hwireIdxs_poly
  let boundExp : List Bool → ℕ := fun x => boundScale * maxWire x
  have hboundExp_poly : ComputableInPolyTime boundExp encBits encUnary :=
    ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const boundScale) hmaxWire_poly
  let encQuery :=
    encPair (encPair encBits (encPair encUnary (encPair encUnary (encPair encNat encNat)))) encUnary
  let layerNum : ((List Bool × ℕ × ℕ × ℕ × ℕ) × ℕ) → ℤ := fun q =>
    num (((F.desc q.1.1).getD q.1.2.1 ([], 0, []), q.1.2.2.1, q.1.2.2.2.1, q.1.2.2.2.2), q.2)
  have hlayerNum_poly : ComputableInPolyTime layerNum encQuery encIntBin := by
    have hq1 := ComputableInPolyTime.fst
      (encPair encBits (encPair encUnary (encPair encUnary (encPair encNat encNat)))) encUnary
    have hm := ComputableInPolyTime.snd
      (encPair encBits (encPair encUnary (encPair encUnary (encPair encNat encNat)))) encUnary
    have hx := (ComputableInPolyTime.fst encBits
      (encPair encUnary (encPair encUnary (encPair encNat encNat)))).comp hq1
    have hrest1 := (ComputableInPolyTime.snd encBits
      (encPair encUnary (encPair encUnary (encPair encNat encNat)))).comp hq1
    have ht := (ComputableInPolyTime.fst encUnary (encPair encUnary (encPair encNat encNat))).comp
      hrest1
    have hrest2 := (ComputableInPolyTime.snd encUnary
      (encPair encUnary (encPair encNat encNat))).comp hrest1
    have hd : ComputableInPolyTime
        (fun q : (List Bool × ℕ × ℕ × ℕ × ℕ) × ℕ => (F.desc q.1.1).getD q.1.2.1 ([], 0, []))
        encQuery encLayerDesc :=
      ComputableInPolyTime.listGetDWithInput (F.desc_polyTime.comp hx) ht ([], 0, [])
    exact hnum_poly.comp ((hd.prod hrest2).prod hm)
  refine mem_awpp_of_uniformCircuit_layerApprox F hL_yes hL_no
    wDim hwDim_poly ?_ dimFun hdimFun_poly ?_ boundExp hboundExp_poly layerNum hlayerNum_poly ?_ ?_
  · intro x t
    rcases hmapSys_eq_wires x t with ⟨hidxs, hmap, hlen⟩
    have hspec := (hdimComp_spec _ hidxs).2
    rw [hmap] at hspec
    exact hspec.trans (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left dimBitScale hlen))
  · intro x t
    rcases hmapSys_eq_wires x t with ⟨hidxs, hmap, _⟩
    dsimp only [dimFun]
    rw [(hdimComp_spec _ hidxs).1, hmap]
  · intro x t r i j
    have hvalid := (F.desc_valid x).choose t
    have hentry := F.gates.buildCircuit_layerMat_entry (F.desc x) (F.desc_valid x) t hvalid r i j
    rw [show (F.circuit x).layerMat t r i j = _ from hentry]
    have hb := (hnum_spec ((F.desc x).get t) hvalid
      (r.cast rfl)
      (i.cast (congrArg G.dim
        (F.gates.buildCircuit_wires_succ (F.desc x) (F.desc_valid x) t hvalid)))
      (j.cast (congrArg G.dim
        (F.gates.buildCircuit_wires_lt (F.desc x) (F.desc_valid x) t hvalid)))).1
    have hpow : (2 : ℝ) ^ (boundScale *
        (((F.desc x).get t).1.length + ((F.desc x).get t).2.2.length + 1)) ≤
        (2 : ℝ) ^ (boundExp x) := by
      exact pow_le_pow_right₀ (by norm_num)
        (Nat.mul_le_mul_left boundScale (hlayer_width_le x t))
    exact hb.trans hpow
  · intro x t r i j m
    have hvalid := (F.desc_valid x).choose t
    have hentry := F.gates.buildCircuit_layerMat_entry (F.desc x) (F.desc_valid x) t hvalid r i j
    rw [show (F.circuit x).layerMat t r i j = _ from hentry]
    have hget : (F.desc x).getD t.val ([], 0, []) = (F.desc x).get t := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem t.isLt]; rfl
    have hspec := (hnum_spec ((F.desc x).get t) hvalid
      (r.cast rfl)
      (i.cast (congrArg G.dim
        (F.gates.buildCircuit_wires_succ (F.desc x) (F.desc_valid x) t hvalid)))
      (j.cast (congrArg G.dim
        (F.gates.buildCircuit_wires_lt (F.desc x) (F.desc_valid x) t hvalid)))).2 m
    have hnum_eq : layerNum ((x, t.val, r.val, i.val, j.val), m) =
        num (((F.desc x).get t, (r.cast rfl).val,
          (i.cast (congrArg G.dim
            (F.gates.buildCircuit_wires_succ (F.desc x) (F.desc_valid x) t hvalid))).val,
          (j.cast (congrArg G.dim
            (F.gates.buildCircuit_wires_lt (F.desc x) (F.desc_valid x) t hvalid))).val), m) := by
      dsimp only [layerNum]
      rw [hget]
      rfl
    rw [hnum_eq]
    exact hspec

/-- **New Theorem (Section 3.1, `PP` corollary, `main.tex:198`)**: `BGP G ⊆ PP` for any
`n`-locally tomographic GPT `G`. -/
theorem bgp_subset_pp_of_nLocalTomography {n : ℕ} (G : NLocalTomographicGPT n) :
    BGP G.toGPT ⊆ PP encBits :=
  (bgp_subset_awpp_of_nLocalTomography G).trans AWPP_subset_PP

/-- **New Theorem (Section 3.1, `PSPACE` corollary, `main.tex:198`)**: `BGP G ⊆ PSPACE` for any
`n`-locally tomographic GPT `G`. -/
theorem bgp_subset_pspace_of_nLocalTomography {n : ℕ} (G : NLocalTomographicGPT n) :
    BGP G.toGPT ⊆ PSPACE encBits :=
  (bgp_subset_pp_of_nLocalTomography G).trans PP_subset_PSPACE

end Papers.arxiv_2108_11454
