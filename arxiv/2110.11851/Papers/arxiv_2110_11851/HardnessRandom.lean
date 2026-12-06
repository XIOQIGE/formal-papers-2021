module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antoine Méot, Arnaud de Mesmay, Moritz
   Mühlenthaler, Alantha Newman, "Voting algorithms for unique games on complete graphs",
   arXiv:2110.11851, https://arxiv.org/abs/2110.11851. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/


public import Papers.arxiv_2110_11851.MinLinEqGeneral
public import Papers.arxiv_2110_11851.DoubleCloud
public import CslibFrontier.Computability.Complexity.Classes.BPP.RandomizedReduction
public import CslibFrontier.Computability.Complexity.Classes.P
public import CslibFrontier.Computability.Complexity.Classes.NP
import CslibFrontier.Computability.Complexity.Classes.BPP.Reduction
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.GetD
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Randomized Reduction & Hardness of Complete-Graph `\minLinEqQcomp` (`arXiv:2110.11851`, Thm 5.2)

Implements Stage 2 of the proof of Theorem 5.2 (`\label{thm:random-hardness}`,
`main.tex:955–957, 1447–1521`): a randomized polynomial-time many-one reduction
`MinLinEq q ≤_r MinLinEqFull q` via the cloud blow-up `G^k` (`k = 512 * (n^4 + 1) * q`), placing
`0` inside clouds, original constraints on `A^k`, and independent `b`-bit (`b = n + 10`) random
constraints modulo `q` on non-edge clouds `B^k`.

Combining `bpReducible_MinLinEq_MinLinEqFull` with the unconditional `NP`-hardness of general-graph
`MinLinEq q` (`minLinEq_npHard` in `MinLinEqGeneral.lean`) yields Theorem 5.2: for every `q ≥ 2`,
unless `NP ⊆ BPP`, `MinLinEqFull q ∉ P`.

## Main definitions

* `blowupCloudSize`: cloud size `k = 512 * (n^4 + 1) * q`.
* `nonEdgeCount`: executable count of non-edges of a `MinLinEqInstance`.
* `blowupCoinPoly`: polynomial bound on the number of random coin flips consumed.
* `blowupReduce`: seeded deterministic polynomial-time map `MinLinEqInstance × List Bool →
  MinLinEqFullInstance`.

## Main results

* `computableInPolyTime_blowupReduce`: `blowupReduce q` is computable in polynomial time.
* `decidesWithBoundedError_blowupReduce`: `blowupReduce q` decides `MinLinEq q` with bounded
  two-sided error (in fact failure probability at most `1 / 3`).
* `bpReducible_MinLinEq_MinLinEqFull`: `MinLinEq q ≤_r MinLinEqFull q` for every `q ≥ 2`.
* `minLinEqFull_not_mem_P_unless_NP_subset_BPP`: **Theorem 5.2** — for every `q ≥ 2`, if
  `MinLinEqFull q ∈ P`, then `NP ⊆ BPP`.
-/

public section

namespace Papers.arxiv_2110_11851

open SimpleGraph Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

section BlowupReductionDefs

/-- Cloud multiplier `m(n) = 512 * (n^4 + 1)` so that `k = m(n) * q` is divisible by `4` and `q`
and satisfies `k > 512 * q * n^4`. -/
def blowupCloudMult (n : ℕ) : ℕ :=
  512 * (n * n * n * n + 1)

/-- Cloud size `k = 512 * (n^4 + 1) * q` (`main.tex:1451–1452, 1473–1475`). -/
def blowupCloudSize (q n : ℕ) : ℕ :=
  blowupCloudMult n * q

/-- Executable count of unordered non-edges `{u, v}` (`u < v`) of `x.toGraph`. -/
def nonEdgeCount (x : MinLinEqInstance) : ℕ :=
  (((List.range x.n).flatMap fun u => (List.range x.n).map fun v => (u, v)).filter
    fun p => decide (p.1 < p.2) && !x.hasEdge p.1 p.2).length

/-- Upper-triangular entry `(u, i) → (v, j)` of the blown-up complete-graph constraint table. -/
def blowupEntry (x : MinLinEqInstance) (r : List Bool) (k b u i v j : ℕ) : ℕ :=
  if u == v then 0
  else if x.hasEdge u v then (x.cTable.getD u []).getD v 0
  else if decide (u < v) then
    ofBits ((r.drop ((((u * x.n + v) * k + i) * k + j) * b)).take b)
  else 0

/-- Polynomial upper bound on the number of random coin flips used by `blowupReduce q`. -/
noncomputable def blowupCoinPoly (q : ℕ) : Polynomial ℕ :=
  Polynomial.X ^ 2 * (Polynomial.C (512 * q) * (Polynomial.X ^ 4 + 1)) ^ 2 *
    (Polynomial.X + Polynomial.C 10)

/-- Seeded randomized reduction `MinLinEq q → MinLinEqFull q` (`main.tex:1447–1521`).
When `n < 2` or `n * n ≤ 2 * x.bound + n` (equivalent to `n(n-1)/2 ≤ x.bound`), `x` is trivially
a YES-instance and maps to the 1-vertex YES-instance `⟨1, [[0]], 0⟩`. Otherwise it constructs the
complete-graph blow-up `G^k` with `k = 512 * (n^4 + 1) * q` and threshold
`k^2 * x.bound + m * k * (q - 1) * |B| + k^2 / 4`. -/
def blowupReduce (q : ℕ) (xr : MinLinEqInstance × List Bool) : MinLinEqFullInstance :=
  let x := xr.1
  let r := xr.2
  let n := x.n
  if decide (n < 2) || decide (n * n ≤ 2 * x.bound + n) then
    ⟨1, [[0]], 0⟩
  else
    let m := 512 * (n * n * n * n + 1)
    let k := m * q
    let b := n + 10
    let numB := nonEdgeCount x
    let cTab := (List.range n).flatMap fun u =>
      (List.range k).map fun i =>
        (List.range n).flatMap fun v =>
          (List.range k).map fun j => blowupEntry x r k b u i v j
    let shiftB := m * k * (q - 1) * numB
    let quarterK2 := (128 * (n * n * n * n + 1) * q) * k
    ⟨n * k, cTab, k * k * x.bound + shiftB + quarterK2⟩

theorem blowupReduce_eq (q : ℕ) (x : MinLinEqInstance) (r : List Bool) :
    blowupReduce q (x, r) =
      (let n := x.n
       if decide (n < 2) || decide (n * n ≤ 2 * x.bound + n) then
         ⟨1, [[0]], 0⟩
       else
         let m := 512 * (n * n * n * n + 1)
         let k := m * q
         let b := n + 10
         let numB := nonEdgeCount x
         let cTab := (List.range n).flatMap fun u =>
           (List.range k).map fun i =>
             (List.range n).flatMap fun v =>
               (List.range k).map fun j => blowupEntry x r k b u i v j
         let shiftB := m * k * (q - 1) * numB
         let quarterK2 := (128 * (n * n * n * n + 1) * q) * k
         ⟨n * k, cTab, k * k * x.bound + shiftB + quarterK2⟩) := by
  unfold blowupReduce; rfl

end BlowupReductionDefs

section PolyTimeProof

private theorem computableInPolyTime_hasEdge :
    ComputableInPolyTime
      (fun p : (MinLinEqInstance × ℕ) × ℕ => p.1.1.hasEdge p.1.2 p.2)
      (encPair (encPair encMinLinEq encUnary) encUnary) encBool := by
  let encP := encPair (encPair encMinLinEq encUnary) encUnary
  have hadj0 : ComputableInPolyTime (fun x : MinLinEqInstance => x.adjTable)
      encMinLinEq (encList (encList encBool)) := by fun_prop
  have hx : ComputableInPolyTime (fun p : (MinLinEqInstance × ℕ) × ℕ => p.1.1)
      encP encMinLinEq := (fst _ _).comp' (fst _ _)
  have hadj : ComputableInPolyTime (fun p : (MinLinEqInstance × ℕ) × ℕ => p.1.1.adjTable)
      encP (encList (encList encBool)) := hadj0.comp' hx
  have hu : ComputableInPolyTime (fun p : (MinLinEqInstance × ℕ) × ℕ => p.1.2)
      encP encUnary := (snd _ _).comp' (fst _ _)
  have hv : ComputableInPolyTime (fun p : (MinLinEqInstance × ℕ) × ℕ => p.2)
      encP encUnary := snd _ _
  have hne : ComputableInPolyTime (fun p : (MinLinEqInstance × ℕ) × ℕ => p.1.2 != p.2)
      encP encBool := ComputableInPolyTime.bne hu hv
  have hrow_u : ComputableInPolyTime
      (fun p : (MinLinEqInstance × ℕ) × ℕ => p.1.1.adjTable.getD p.1.2 [])
      encP (encList encBool) := listGetDWithInput hadj hu []
  have hrow_v : ComputableInPolyTime
      (fun p : (MinLinEqInstance × ℕ) × ℕ => p.1.1.adjTable.getD p.2 [])
      encP (encList encBool) := listGetDWithInput hadj hv []
  have huv : ComputableInPolyTime
      (fun p : (MinLinEqInstance × ℕ) × ℕ => (p.1.1.adjTable.getD p.1.2 []).getD p.2 false)
      encP encBool := listGetDWithInput hrow_u hv false
  have hvu : ComputableInPolyTime
      (fun p : (MinLinEqInstance × ℕ) × ℕ => (p.1.1.adjTable.getD p.2 []).getD p.1.2 false)
      encP encBool := listGetDWithInput hrow_v hu false
  have heq_fn :
      (fun p : (MinLinEqInstance × ℕ) × ℕ => p.1.1.hasEdge p.1.2 p.2) =
        fun p => (p.1.2 != p.2) &&
          ((p.1.1.adjTable.getD p.1.2 []).getD p.2 false ||
            (p.1.1.adjTable.getD p.2 []).getD p.1.2 false) := by
    ext p; exact p.1.1.hasEdge_eq p.1.2 p.2
  rw [heq_fn]
  exact bool_and.comp' (hne.prod (bool_or.comp' (huv.prod hvu)))

private theorem computableInPolyTime_nonEdgeCount_unary :
    ComputableInPolyTime nonEdgeCount encMinLinEq encUnary := by
  have hnU : ComputableInPolyTime (fun x : MinLinEqInstance => x.n)
      encMinLinEq encUnary := by fun_prop
  unfold nonEdgeCount
  have hpairs : ComputableInPolyTime
      (fun x : MinLinEqInstance =>
        ((List.range x.n).flatMap fun u => (List.range x.n).map fun v => (u, v)).filter
          fun p => decide (p.1 < p.2) && !x.hasEdge p.1 p.2)
      encMinLinEq (encList (encPair encUnary encUnary)) := by
    refine filterWithInput ?_ ?_
    · refine flatMapWithInput (unary_range' hnU) ?_
      refine mapWithInput (unary_range' (hnU.comp' (fst _ _))) ?_
      exact ((snd _ _).comp' (fst _ _)).prod (snd _ _)
    · let encP := encPair encMinLinEq (encPair encUnary encUnary)
      have hx : ComputableInPolyTime (fun p : MinLinEqInstance × (ℕ × ℕ) => p.1)
          encP encMinLinEq := fst _ _
      have hu : ComputableInPolyTime (fun p : MinLinEqInstance × (ℕ × ℕ) => p.2.1)
          encP encUnary := (fst _ _).comp' (snd _ _)
      have hv : ComputableInPolyTime (fun p : MinLinEqInstance × (ℕ × ℕ) => p.2.2)
          encP encUnary := (snd _ _).comp' (snd _ _)
      have hlt : ComputableInPolyTime
          (fun p : MinLinEqInstance × (ℕ × ℕ) => decide (p.2.1 < p.2.2)) encP encBool :=
        unary_lt.comp' (hu.prod hv)
      have hedge : ComputableInPolyTime
          (fun p : MinLinEqInstance × (ℕ × ℕ) => p.1.hasEdge p.2.1 p.2.2) encP encBool :=
        computableInPolyTime_hasEdge.comp' ((hx.prod hu).prod hv)
      exact bool_and.comp' (hlt.prod (bool_not.comp' hedge))
  exact (ComputableInPolyTime.length (encPair encUnary encUnary)).comp hpairs

/-- `blowupReduce q` is computable in polynomial time for every fixed `q : ℕ`. -/
theorem computableInPolyTime_blowupReduce (q : ℕ) :
    ComputableInPolyTime (blowupReduce q) (encPair encMinLinEq encBits) encMinLinEqFull := by
  let encIn := encPair encMinLinEq encBits
  have hx : ComputableInPolyTime (fun xr : MinLinEqInstance × List Bool => xr.1)
      encIn encMinLinEq := fst _ _
  have hr : ComputableInPolyTime (fun xr : MinLinEqInstance × List Bool => xr.2)
      encIn encBits := snd _ _
  have hn0 : ComputableInPolyTime (fun x : MinLinEqInstance => x.n)
      encMinLinEq encUnary := by fun_prop
  have hcTab0 : ComputableInPolyTime (fun x : MinLinEqInstance => x.cTable)
      encMinLinEq (encList (encList encNat)) := by fun_prop
  have hbound0 : ComputableInPolyTime (fun x : MinLinEqInstance => x.bound)
      encMinLinEq encNat := by fun_prop
  have hnU : ComputableInPolyTime (fun xr : MinLinEqInstance × List Bool => xr.1.n)
      encIn encUnary := hn0.comp' hx
  have hnB : ComputableInPolyTime (fun xr : MinLinEqInstance × List Bool => xr.1.n)
      encIn encNat := unary_to_binary.comp hnU
  have hboundB : ComputableInPolyTime (fun xr : MinLinEqInstance × List Bool => xr.1.bound)
      encIn encNat := hbound0.comp' hx
  have hn2U : ComputableInPolyTime (fun xr : MinLinEqInstance × List Bool => xr.1.n * xr.1.n)
      encIn encUnary := unary_mul.comp' (hnU.prod hnU)
  have hn2B : ComputableInPolyTime (fun xr : MinLinEqInstance × List Bool => xr.1.n * xr.1.n)
      encIn encNat := unary_to_binary.comp hn2U
  have hn4p1U : ComputableInPolyTime
      (fun xr : MinLinEqInstance × List Bool =>
        xr.1.n * xr.1.n * xr.1.n * xr.1.n + 1) encIn encUnary :=
    unary_add.comp' ((unary_mul.comp' ((unary_mul.comp' (hn2U.prod hnU)).prod hnU)).prod (const 1))
  have hmU : ComputableInPolyTime
      (fun xr : MinLinEqInstance × List Bool =>
        512 * (xr.1.n * xr.1.n * xr.1.n * xr.1.n + 1)) encIn encUnary :=
    unary_mul.comp' ((const 512).prod hn4p1U)
  have hkU : ComputableInPolyTime
      (fun xr : MinLinEqInstance × List Bool =>
        512 * (xr.1.n * xr.1.n * xr.1.n * xr.1.n + 1) * q) encIn encUnary :=
    unary_mul.comp' (hmU.prod (const q))
  have hmB : ComputableInPolyTime
      (fun xr : MinLinEqInstance × List Bool =>
        512 * (xr.1.n * xr.1.n * xr.1.n * xr.1.n + 1)) encIn encNat :=
    unary_to_binary.comp hmU
  have hkB : ComputableInPolyTime
      (fun xr : MinLinEqInstance × List Bool =>
        512 * (xr.1.n * xr.1.n * xr.1.n * xr.1.n + 1) * q) encIn encNat :=
    unary_to_binary.comp hkU
  have hnkU : ComputableInPolyTime
      (fun xr : MinLinEqInstance × List Bool =>
        xr.1.n * (512 * (xr.1.n * xr.1.n * xr.1.n * xr.1.n + 1) * q)) encIn encUnary :=
    unary_mul.comp' (hnU.prod hkU)
  have hnumBU : ComputableInPolyTime
      (fun xr : MinLinEqInstance × List Bool => nonEdgeCount xr.1) encIn encUnary :=
    computableInPolyTime_nonEdgeCount_unary.comp' hx
  have hnumBB : ComputableInPolyTime
      (fun xr : MinLinEqInstance × List Bool => nonEdgeCount xr.1) encIn encNat :=
    unary_to_binary.comp hnumBU
  -- Main-branch table computability.
  have hcTab : ComputableInPolyTime
      (fun xr : MinLinEqInstance × List Bool =>
        let x := xr.1
        let r := xr.2
        let n := x.n
        let k := 512 * (n * n * n * n + 1) * q
        let b := n + 10
        (List.range n).flatMap fun u =>
          (List.range k).map fun i =>
            (List.range n).flatMap fun v =>
              (List.range k).map fun j => blowupEntry x r k b u i v j)
      encIn (encList (encList encNat)) := by
    refine flatMapWithInput (unary_range' hnU) ?_
    refine mapWithInput (unary_range' (hkU.comp' (fst _ _))) ?_
    refine flatMapWithInput (unary_range' ((hnU.comp' (fst _ _)).comp' (fst _ _))) ?_
    refine mapWithInput
      (unary_range' (((hkU.comp' (fst _ _)).comp' (fst _ _)).comp' (fst _ _))) ?_
    -- Context type `((((MinLinEqInstance × List Bool) × ℕ) × ℕ) × ℕ) × ℕ`:
    -- `p.1.1.1.1 = (x, r)`, `p.1.1.1.2 = u`, `p.1.1.2 = i`, `p.1.2 = v`, `p.2 = j`.
    let T := ((((MinLinEqInstance × List Bool) × ℕ) × ℕ) × ℕ) × ℕ
    let encT := encPair (encPair (encPair (encPair encIn encUnary) encUnary) encUnary) encUnary
    have hxrT : ComputableInPolyTime (fun p : T => p.1.1.1.1) encT encIn :=
      (((fst _ _).comp' (fst _ _)).comp' (fst _ _)).comp' (fst _ _)
    have hxT : ComputableInPolyTime (fun p : T => p.1.1.1.1.1) encT encMinLinEq :=
      hx.comp' hxrT
    have hrT : ComputableInPolyTime (fun p : T => p.1.1.1.1.2) encT encBits :=
      hr.comp' hxrT
    have huT : ComputableInPolyTime (fun p : T => p.1.1.1.2) encT encUnary :=
      (((snd _ _).comp' (fst _ _)).comp' (fst _ _)).comp' (fst _ _)
    have hiT : ComputableInPolyTime (fun p : T => p.1.1.2) encT encUnary :=
      ((snd _ _).comp' (fst _ _)).comp' (fst _ _)
    have hvT : ComputableInPolyTime (fun p : T => p.1.2) encT encUnary :=
      (snd _ _).comp' (fst _ _)
    have hjT : ComputableInPolyTime (fun p : T => p.2) encT encUnary :=
      snd _ _
    have hnT : ComputableInPolyTime (fun p : T => p.1.1.1.1.1.n) encT encUnary :=
      hnU.comp' hxrT
    have hkT : ComputableInPolyTime
        (fun p : T =>
          let n := p.1.1.1.1.1.n
          512 * (n * n * n * n + 1) * q) encT encUnary :=
      hkU.comp' hxrT
    have hbT : ComputableInPolyTime (fun p : T => p.1.1.1.1.1.n + 10) encT encUnary :=
      unary_add.comp' (hnT.prod (const 10))
    have hstartT : ComputableInPolyTime
        (fun p : T =>
          let n := p.1.1.1.1.1.n
          let k := 512 * (n * n * n * n + 1) * q
          ((((p.1.1.1.2 * n + p.1.2) * k + p.1.1.2) * k + p.2) * (n + 10)))
        encT encUnary :=
      unary_mul.comp'
        ((unary_add.comp'
          ((unary_mul.comp'
            ((unary_add.comp'
              ((unary_mul.comp'
                ((unary_add.comp'
                  ((unary_mul.comp' (huT.prod hnT)).prod hvT)).prod hkT)).prod hiT)).prod hkT)).prod
            hjT)).prod hbT)
    have hsliceT : ComputableInPolyTime
        (fun p : T =>
          let n := p.1.1.1.1.1.n
          let k := 512 * (n * n * n * n + 1) * q
          ofBits
            ((p.1.1.1.1.2.drop
                ((((p.1.1.1.2 * n + p.1.2) * k + p.1.1.2) * k + p.2) * (n + 10))).take
              (n + 10)))
        encT encNat :=
      ComputableInPolyTime.bitsToNat.comp (bitsTakeWithInput (bitsDropWithInput hrT hstartT) hbT)
    have hcgetT : ComputableInPolyTime
        (fun p : T => (p.1.1.1.1.1.cTable.getD p.1.1.1.2 []).getD p.1.2 0)
        encT encNat :=
      listGetDWithInput (listGetDWithInput (hcTab0.comp' hxT) huT []) hvT 0
    have heq_uv : ComputableInPolyTime (fun p : T => p.1.1.1.2 == p.1.2) encT encBool :=
      ComputableInPolyTime.beq huT hvT
    have hedge_uv : ComputableInPolyTime
        (fun p : T => p.1.1.1.1.1.hasEdge p.1.1.1.2 p.1.2) encT encBool :=
      computableInPolyTime_hasEdge.comp' ((hxT.prod huT).prod hvT)
    have hlt_uv : ComputableInPolyTime
        (fun p : T => decide (p.1.1.1.2 < p.1.2)) encT encBool :=
      unary_lt.comp' (huT.prod hvT)
    unfold blowupEntry
    exact heq_uv.ite' (const 0)
      (hedge_uv.ite' hcgetT (hlt_uv.ite' hsliceT (const 0)))
  -- Main-branch bound computability.
  have hboundOut : ComputableInPolyTime
      (fun xr : MinLinEqInstance × List Bool =>
        let n := xr.1.n
        let m := 512 * (n * n * n * n + 1)
        let k := m * q
        let numB := nonEdgeCount xr.1
        let shiftB := m * k * (q - 1) * numB
        let quarterK2 := (128 * (n * n * n * n + 1) * q) * k
        k * k * xr.1.bound + shiftB + quarterK2)
      encIn encNat := by
    have hn4p1B : ComputableInPolyTime
        (fun xr : MinLinEqInstance × List Bool =>
          xr.1.n * xr.1.n * xr.1.n * xr.1.n + 1) encIn encNat :=
      unary_to_binary.comp hn4p1U
    have hshiftB : ComputableInPolyTime
        (fun xr : MinLinEqInstance × List Bool =>
          let n := xr.1.n
          let m := 512 * (n * n * n * n + 1)
          let k := m * q
          m * k * (q - 1) * nonEdgeCount xr.1) encIn encNat :=
      binary_mul' (binary_mul' (binary_mul' hmB hkB) (const (q - 1))) hnumBB
    have hqK2 : ComputableInPolyTime
        (fun xr : MinLinEqInstance × List Bool =>
          let n := xr.1.n
          let k := 512 * (n * n * n * n + 1) * q
          (128 * (n * n * n * n + 1) * q) * k) encIn encNat :=
      binary_mul' (binary_mul' (binary_mul' (const 128) hn4p1B) (const q)) hkB
    exact binary_add' (binary_add' (binary_mul' (binary_mul' hkB hkB) hboundB) hshiftB) hqK2
  have hmain : ComputableInPolyTime
      (fun xr : MinLinEqInstance × List Bool =>
        let x := xr.1
        let r := xr.2
        let n := x.n
        let m := 512 * (n * n * n * n + 1)
        let k := m * q
        let b := n + 10
        let numB := nonEdgeCount x
        let cTab := (List.range n).flatMap fun u =>
          (List.range k).map fun i =>
            (List.range n).flatMap fun v =>
              (List.range k).map fun j => blowupEntry x r k b u i v j
        let shiftB := m * k * (q - 1) * numB
        let quarterK2 := (128 * (n * n * n * n + 1) * q) * k
        ({ n := n * k, cTable := cTab, bound := k * k * x.bound + shiftB + quarterK2 } :
          MinLinEqFullInstance))
      encIn encMinLinEqFull :=
    encMinLinEqFull_mk_polyTime hnkU hcTab hboundOut
  -- Trivial-YES guard computability.
  have hguard : ComputableInPolyTime
      (fun xr : MinLinEqInstance × List Bool =>
        decide (xr.1.n < 2) || decide (xr.1.n * xr.1.n ≤ 2 * xr.1.bound + xr.1.n))
      encIn encBool :=
    bool_or.comp'
      ((binary_lt' hnB (const 2)).prod
        (binary_le' hn2B (binary_add' (binary_mul' (const 2) hboundB) hnB)))
  unfold blowupReduce
  exact hguard.ite' (const (⟨1, [[0]], 0⟩ : MinLinEqFullInstance)) hmain

end PolyTimeProof

section CorrectnessHelpers

private theorem list_flatMap_range_map_range_getD {α : Type*} (f : ℕ → ℕ → α) (n k u i : ℕ)
    (d : α) (hu : u < n) (hi : i < k) :
    ((List.range n).flatMap fun a => (List.range k).map fun b => f a b).getD (u * k + i) d =
      f u i := by
  have hlen : ∀ m : ℕ,
      ((List.range m).flatMap fun a => (List.range k).map fun b => f a b).length = m * k := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ, List.flatMap_append, List.length_append, ih, List.flatMap_cons,
        List.flatMap_nil, List.append_nil, List.length_map, List.length_range, Nat.succ_mul]
  have hget : ∀ m : ℕ, u < m →
      ((List.range m).flatMap fun a => (List.range k).map fun b => f a b).getD (u * k + i) d =
        f u i := by
    intro m
    induction m with
    | zero => intro h; omega
    | succ m ih =>
      intro hum
      rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil]
      by_cases hlt : u < m
      · have hidx : u * k + i <
            ((List.range m).flatMap fun a => (List.range k).map fun b => f a b).length := by
          rw [hlen m]
          have : (u + 1) * k ≤ m * k := Nat.mul_le_mul_right k hlt
          rw [Nat.succ_mul] at this
          omega
        rw [List.getD_eq_getElem _ _ (Nat.lt_of_lt_of_le hidx (by simp)),
          List.getElem_append_left hidx, ← List.getD_eq_getElem _ _ hidx]
        exact ih hlt
      · have hum_eq : u = m := by omega
        subst hum_eq
        have hlen_l :
            ((List.range u).flatMap fun a => (List.range k).map fun b => f a b).length =
              u * k := hlen u
        have hidx_tot : u * k + i <
            (((List.range u).flatMap fun a => (List.range k).map fun b => f a b) ++
              (List.range k).map fun b => f u b).length := by
          rw [List.length_append, hlen_l, List.length_map, List.length_range]
          omega
        rw [List.getD_eq_getElem _ _ hidx_tot,
          List.getElem_append_right (by omega)]
        simp [hlen_l]
  exact hget n hu

/-- `nonEdgeCount x` equals `(nonEdges x.toGraph).card`. -/
theorem nonEdgeCount_eq_card_nonEdges (x : MinLinEqInstance) :
    nonEdgeCount x = (nonEdges x.toGraph).card := by
  classical
  have hnodup :
      ((List.range x.n).flatMap fun u => (List.range x.n).map fun v => (u, v)).Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun _ _ => List.nodup_range.map (fun _ _ h => (Prod.mk.inj h).2), ?_⟩
    exact List.nodup_range.pairwise_of_forall_ne fun u _ v _ hne => by
      intro p hp1 hp2
      simp only [List.mem_map] at hp1 hp2
      obtain ⟨_, _, rfl⟩ := hp1
      obtain ⟨_, _, heq⟩ := hp2
      exact hne (Prod.mk.inj heq).1.symm
  rw [← nonEdgePairs_card x.toGraph]
  unfold nonEdgeCount
  rw [← List.toFinset_card_of_nodup (hnodup.filter _)]
  refine Finset.card_bij
    (fun p hp =>
      have hmem : p ∈ ((List.range x.n).flatMap fun u =>
          (List.range x.n).map fun v => (u, v)).filter
          (fun p => decide (p.1 < p.2) && !x.hasEdge p.1 p.2) := List.mem_toFinset.mp hp
      have hlt : p.1 < x.n ∧ p.2 < x.n := by
        simp only [List.mem_filter, List.mem_flatMap, List.mem_range, List.mem_map] at hmem
        obtain ⟨⟨a, ha, b, hb, hpe⟩, _⟩ := hmem
        rcases Prod.mk.inj hpe with ⟨rfl, rfl⟩
        exact ⟨ha, hb⟩
      ((⟨p.1, hlt.1⟩ : Fin x.n), (⟨p.2, hlt.2⟩ : Fin x.n))) ?_ ?_ ?_
  · intro ⟨u, v⟩ hp
    have hmem := List.mem_toFinset.mp hp
    simp only [List.mem_filter, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hmem
    rw [mem_nonEdgePairs]
    simp only [x.toGraph_adj]
    exact ⟨hmem.2.1, by simp [hmem.2.2]⟩
  · intro ⟨u₁, v₁⟩ _ ⟨u₂, v₂⟩ _ heq
    exact Prod.ext (congrArg (fun p : Fin x.n × Fin x.n => p.1.val) heq)
      (congrArg (fun p : Fin x.n × Fin x.n => p.2.val) heq)
  · intro ⟨u, v⟩ hp
    rw [mem_nonEdgePairs] at hp
    simp only [x.toGraph_adj] at hp
    refine ⟨(u.val, v.val), ?_, Prod.ext (Fin.ext rfl) (Fin.ext rfl)⟩
    rw [List.mem_toFinset, List.mem_filter, List.mem_flatMap]
    refine ⟨⟨u.val, List.mem_range.mpr u.isLt, List.mem_map.mpr ⟨v.val, List.mem_range.mpr v.isLt,
      rfl⟩⟩, ?_⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true']
    exact ⟨hp.1, Bool.eq_false_iff.mpr hp.2⟩

private theorem optVal_eq_of_top_equiv {V₁ V₂ Q : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂] [Nonempty Q] [DecidableEq Q]
    (I₁ : UniqueGamesInstance V₁ (⊤ : SimpleGraph V₁) Q)
    (I₂ : UniqueGamesInstance V₂ (⊤ : SimpleGraph V₂) Q)
    (e : V₁ ≃ V₂)
    (hπ : ∀ u v : V₁, I₁.π u v = I₂.π (e u) (e v)) :
    I₁.optVal = I₂.optVal := by
  classical
  have hunsat : ∀ f : V₂ → Q, I₁.unsatCount (f ∘ e) = I₂.unsatCount f := by
    intro f
    rw [UniqueGamesInstance.unsatCount_eq_card_unsatEdges,
      UniqueGamesInstance.unsatCount_eq_card_unsatEdges]
    refine Finset.card_bij (fun s _ => Sym2.map e s) ?_ ?_ ?_
    · intro s hs
      induction s using Sym2.ind with
      | _ u v =>
        rw [UniqueGamesInstance.mem_unsatEdges, SimpleGraph.mem_edgeFinset,
          SimpleGraph.mem_edgeSet, SimpleGraph.top_adj, UniqueGamesInstance.satisfiesSym2_mk] at hs
        rw [Sym2.map_mk, UniqueGamesInstance.mem_unsatEdges, SimpleGraph.mem_edgeFinset,
          SimpleGraph.mem_edgeSet, SimpleGraph.top_adj, UniqueGamesInstance.satisfiesSym2_mk]
        exact ⟨e.injective.ne hs.1, by simpa [hπ u v] using hs.2⟩
    · intro s₁ _ s₂ _ h
      exact Sym2.map.injective e.injective h
    · intro s hs
      induction s using Sym2.ind with
      | _ u v =>
        rw [UniqueGamesInstance.mem_unsatEdges, SimpleGraph.mem_edgeFinset,
          SimpleGraph.mem_edgeSet, SimpleGraph.top_adj, UniqueGamesInstance.satisfiesSym2_mk] at hs
        refine ⟨s(e.symm u, e.symm v), ?_, by simp⟩
        rw [UniqueGamesInstance.mem_unsatEdges, SimpleGraph.mem_edgeFinset,
          SimpleGraph.mem_edgeSet, SimpleGraph.top_adj, UniqueGamesInstance.satisfiesSym2_mk]
        exact ⟨e.symm.injective.ne hs.1, by simpa [hπ (e.symm u) (e.symm v)] using hs.2⟩
  apply le_antisymm
  · obtain ⟨f, hf⟩ := I₂.exists_optimal
    rw [← hf, ← hunsat f]
    exact I₁.optVal_le (f ∘ e)
  · obtain ⟨g, hg⟩ := I₁.exists_optimal
    have hcomp : (g ∘ e.symm) ∘ e = g := by ext u; simp
    have hcnt : I₁.unsatCount g = I₂.unsatCount (g ∘ e.symm) := by
      simpa [hcomp] using hunsat (g ∘ e.symm)
    rw [← hg, hcnt]
    exact I₂.optVal_le (g ∘ e.symm)

/-- Gadgets extracted from coin string `r` for the non-edges of `x`. -/
def gadgetsOfBits (q n k b : ℕ) (r : List Bool) :
    Fin n → Fin n → Fin k → Fin k → ZMod q :=
  fun u v i j =>
    ((ofBits ((r.drop ((((u.val * n + v.val) * k + i.val) * k + j.val) * b)).take b) : ℕ) :
      ZMod q)

private def rowMajorEquiv (n k : ℕ) (hk : 0 < k) : Fin n × Fin k ≃ Fin (n * k) where
  toFun p := ⟨p.1.val * k + p.2.val, by
    have h1 : (p.1.val + 1) * k ≤ n * k := Nat.mul_le_mul_right k p.1.isLt
    rw [Nat.succ_mul] at h1; have := p.2.isLt; omega⟩
  invFun m :=
    (⟨m.val / k, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq m.isLt (Nat.mul_comm n k))⟩,
      ⟨m.val % k, Nat.mod_lt _ hk⟩)
  left_inv p := by
    ext
    · dsimp only
      rw [Nat.mul_comm p.1.val k, Nat.mul_add_div hk, Nat.div_eq_of_lt p.2.isLt, add_zero]
    · dsimp only
      rw [Nat.mul_comm p.1.val k, Nat.mul_add_mod, Nat.mod_eq_of_lt p.2.isLt]
  right_inv m := by
    ext; dsimp only
    have := Nat.div_add_mod m.val k
    rw [Nat.mul_comm] at this; exact this

private theorem blowupReduce_optVal_eq {q : ℕ} (hq : 2 ≤ q) (x : MinLinEqInstance)
    (r : List Bool) (hn2 : 2 ≤ x.n) (hnt : ¬ x.n * x.n ≤ 2 * x.bound + x.n) :
    have : NeZero q := ⟨by omega⟩
    let k := blowupCloudSize q x.n
    ((blowupReduce q (x, r)).toLinearEq q).toUG.optVal =
      (blowupFull (x.toLinearEq q) k (gadgetsOfBits q x.n k (x.n + 10) r)).toUG.optVal := by
  have : NeZero q := ⟨by omega⟩
  let m := 512 * (x.n * x.n * x.n * x.n + 1)
  let k := m * q
  let b := x.n + 10
  have hk_eq : blowupCloudSize q x.n = k := rfl
  have hk_pos : 0 < k := by
    dsimp only [k, m]
    have h1 : 0 < x.n * x.n * x.n * x.n + 1 := Nat.succ_pos _
    have h2 : 0 < q := by omega
    positivity
  have hguard : (decide (x.n < 2) || decide (x.n * x.n ≤ 2 * x.bound + x.n)) = false := by
    simp [not_lt.mpr hn2, hnt]
  let cTab := (List.range x.n).flatMap fun u =>
    (List.range k).map fun i =>
      (List.range x.n).flatMap fun v =>
        (List.range k).map fun j => blowupEntry x r k b u i v j
  have hred : blowupReduce q (x, r) =
      ⟨x.n * k, cTab,
        k * k * x.bound + m * k * (q - 1) * nonEdgeCount x +
          (128 * (x.n * x.n * x.n * x.n + 1) * q) * k⟩ := by
    rw [blowupReduce_eq]
    simp only [hguard, Bool.false_eq_true, ↓reduceIte]
    rfl
  rw [hk_eq, hred]
  let y : MinLinEqFullInstance :=
    ⟨x.n * k, cTab,
      k * k * x.bound + m * k * (q - 1) * nonEdgeCount x +
        (128 * (x.n * x.n * x.n * x.n + 1) * q) * k⟩
  change (y.toLinearEq q).toUG.optVal =
    (blowupFull (x.toLinearEq q) k (gadgetsOfBits q x.n k b r)).toUG.optVal
  symm
  let e := rowMajorEquiv x.n k hk_pos
  refine optVal_eq_of_top_equiv
    (blowupFull (x.toLinearEq q) k (gadgetsOfBits q x.n k b r)).toUG
    (y.toLinearEq q).toUG e ?_
  intro ⟨u, i⟩ ⟨v, j⟩
  ext z
  rw [LinearEqInstance.toUG_π_apply, LinearEqInstance.toUG_π_apply]
  congr 1
  have hval_u : (e (u, i)).val = u.val * k + i.val := rfl
  have hval_v : (e (v, j)).val = v.val * k + j.val := rfl
  have hget : ∀ (u' v' : Fin x.n) (i' j' : Fin k),
      (y.cTable.getD (u'.val * k + i'.val) []).getD (v'.val * k + j'.val) 0 =
        blowupEntry x r k b u'.val i'.val v'.val j'.val := by
    intro u' v' i' j'
    change (cTab.getD (u'.val * k + i'.val) []).getD (v'.val * k + j'.val) 0 = _
    dsimp only [cTab]
    rw [list_flatMap_range_map_range_getD _ x.n k u'.val i'.val [] u'.isLt i'.isLt,
      list_flatMap_range_map_range_getD _ x.n k v'.val j'.val 0 v'.isLt j'.isLt]
  -- Compare `c` values in all three cases: `u = v`, `u < v`, `v < u`.
  rw [blowupFull_c, MinLinEqFullInstance.toLinearEq_c]
  by_cases huv : u = v
  · subst huv
    by_cases hij : i = j
    · subst hij; simp
    · have hne : e (u, i) ≠ e (u, j) :=
        e.injective.ne (fun h => hij (congrArg Prod.snd h))
      simp only [hne, ↓reduceIte, hval_u, hval_v]
      split_ifs
      · rw [hget u u i j]; simp [blowupEntry]
      · rw [hget u u j i]; simp [blowupEntry]
  · have hne_val : u.val ≠ v.val := fun h => huv (Fin.ext h)
    have hne : e (u, i) ≠ e (v, j) :=
      e.injective.ne (fun h => huv (congrArg Prod.fst h))
    rcases lt_or_gt_of_ne hne_val with hlt | hgt
    · have hlt_fin : u.val * k + i.val < v.val * k + j.val := by
        have : (u.val + 1) * k ≤ v.val * k := Nat.mul_le_mul_right k hlt
        rw [Nat.succ_mul] at this
        have := i.isLt
        omega
      simp only [huv, hne, hlt, hval_u, hval_v, hlt_fin, ↓reduceIte]
      rw [hget u v i j]
      unfold blowupEntry
      have hbeq : (u.val == v.val) = false := beq_false_of_ne hne_val
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte, x.toGraph_adj]
      by_cases hadj : x.hasEdge u.val v.val = true
      · simp only [hadj, ↓reduceIte, x.toLinearEq_c, huv, hlt]
      · simp only [hadj, ↓reduceIte, hlt, decide_true]
        rfl
    · have hnlt : ¬ u.val < v.val := by omega
      have hnlt_fin : ¬ u.val * k + i.val < v.val * k + j.val := by
        have : (v.val + 1) * k ≤ u.val * k := Nat.mul_le_mul_right k hgt
        rw [Nat.succ_mul] at this
        have := j.isLt
        omega
      simp only [huv, hne, hnlt, hval_u, hval_v, hnlt_fin, ↓reduceIte]
      rw [hget v u j i]
      unfold blowupEntry
      have hbeq : (v.val == u.val) = false := beq_false_of_ne (Ne.symm hne_val)
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte, x.toGraph_adj, x.hasEdge_symm v.val u.val]
      by_cases hadj : x.hasEdge u.val v.val = true
      · simp only [hadj, ↓reduceIte, x.toLinearEq_c, huv, hnlt]
      · simp only [hadj, ↓reduceIte, hgt, decide_true]
        rfl

private theorem trivial_yes_mem_MinLinEq {q : ℕ} (hq : 2 ≤ q) (x : MinLinEqInstance)
    (htriv : x.n < 2 ∨ x.n * x.n ≤ 2 * x.bound + x.n) :
    x ∈ MinLinEq q := by
  classical
  have : NeZero q := ⟨by omega⟩
  rw [mem_MinLinEq_iff]
  have hle_edges : (x.toLinearEq q).toUG.unsatCount (fun _ => 0) ≤ x.toGraph.edgeFinset.card := by
    rw [UniqueGamesInstance.unsatCount_eq_card_unsatEdges]
    refine Finset.card_le_card fun e he => ((UniqueGamesInstance.mem_unsatEdges ..).mp he).1
  have hle_top : x.toGraph.edgeFinset.card ≤ (⊤ : SimpleGraph (Fin x.n)).edgeFinset.card := by
    refine Finset.card_le_card fun e he => ?_
    induction e using Sym2.ind with
    | _ u v =>
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he ⊢
      exact x.toGraph.ne_of_adj he
  have htop_card : 2 * (⊤ : SimpleGraph (Fin x.n)).edgeFinset.card = x.n * (x.n - 1) := by
    have hcard : (⊤ : SimpleGraph (Fin x.n)).edgeFinset.card = x.n.choose 2 := by
      rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
    rw [hcard, Nat.choose_two_right, Nat.mul_div_cancel']
    rcases Nat.even_or_odd x.n with ⟨t, ht⟩ | ⟨t, ht⟩
    · refine ⟨t * (x.n - 1), ?_⟩; rw [ht]; ring
    · refine ⟨x.n * t, ?_⟩
      have : x.n - 1 = 2 * t := by omega
      rw [this]; ring
  have hbound : x.toGraph.edgeFinset.card ≤ x.bound := by
    rcases htriv with hn2 | hle
    · have h0 : (⊤ : SimpleGraph (Fin x.n)).edgeFinset.card = 0 := by
        have hcases : x.n = 0 ∨ x.n = 1 := by omega
        have : x.n * (x.n - 1) = 0 := by rcases hcases with h | h <;> simp [h]
        omega
      omega
    · have hmul : x.n * (x.n - 1) + x.n = x.n * x.n := by
        cases h : x.n with
        | zero => simp
        | succ m => simp [Nat.mul_succ]
      omega
  exact ((x.toLinearEq q).toUG.optVal_le (fun _ => 0)).trans (hle_edges.trans hbound)

private theorem trivial_yes_mem_MinLinEqFull {q : ℕ} (hq : 2 ≤ q) :
    (⟨1, [[0]], 0⟩ : MinLinEqFullInstance) ∈ MinLinEqFull q := by
  classical
  have : NeZero q := ⟨by omega⟩
  rw [mem_MinLinEqFull_iff]
  have h0 : ((⟨1, [[0]], 0⟩ : MinLinEqFullInstance).toLinearEq q).toUG.unsatCount
      (fun _ => 0) = 0 := by
    rw [UniqueGamesInstance.unsatCount_eq_card_unsatEdges, Finset.card_eq_zero,
      Finset.eq_empty_iff_forall_notMem]
    intro e he
    induction e using Sym2.ind with
    | _ u v =>
      have hadj := SimpleGraph.mem_edgeFinset.mp ((UniqueGamesInstance.mem_unsatEdges ..).mp he).1
      exact (⊤ : SimpleGraph (Fin 1)).ne_of_adj hadj (Subsingleton.elim u v)
  exact (((⟨1, [[0]], 0⟩ : MinLinEqFullInstance).toLinearEq q).toUG.optVal_le _).trans_eq h0

end CorrectnessHelpers

section ProbabilityHelpers

private theorem nat_pair_inj {a₁ a₂ b₁ b₂ B : ℕ} (hb₁ : b₁ < B) (hb₂ : b₂ < B)
    (h : a₁ * B + b₁ = a₂ * B + b₂) : a₁ = a₂ ∧ b₁ = b₂ := by
  have ha : a₁ = a₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := Nat.mul_le_mul_right B (Nat.succ_le_of_lt hlt)
      rw [Nat.succ_mul] at this; omega
    · have := Nat.mul_le_mul_right B (Nat.succ_le_of_lt hgt)
      rw [Nat.succ_mul] at this; omega
  exact ⟨ha, by subst ha; omega⟩

private theorem coin_len_ge {q : ℕ} (x : MinLinEqInstance) :
    let n := x.n
    let k := blowupCloudSize q n
    let b := n + 10
    n * n * k * k * b ≤ (blowupCoinPoly q).eval (encMinLinEq x).length := by
  dsimp only [blowupCloudSize, blowupCloudMult, blowupCoinPoly]
  have hlen : x.n ≤ (encMinLinEq x).length := by
    have h := encMinLinEq_n_length_le x
    simpa [encUnary_apply] using h
  set M := (encMinLinEq x).length
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_C, Polynomial.eval_one]
  have h1 : x.n * x.n ≤ M ^ 2 := by
    rw [sq]; exact Nat.mul_le_mul hlen hlen
  have h4 : x.n * x.n * x.n * x.n + 1 ≤ M ^ 4 + 1 := by
    have : x.n * x.n * x.n * x.n = x.n ^ 4 := by ring
    rw [this]
    exact Nat.add_le_add_right (Nat.pow_le_pow_left hlen 4) 1
  have hk : 512 * (x.n * x.n * x.n * x.n + 1) * q ≤ 512 * q * (M ^ 4 + 1) := by
    have : 512 * (x.n * x.n * x.n * x.n + 1) * q = 512 * q * (x.n * x.n * x.n * x.n + 1) := by ring
    rw [this]
    exact Nat.mul_le_mul_left _ h4
  have hk2 : (512 * (x.n * x.n * x.n * x.n + 1) * q) *
      (512 * (x.n * x.n * x.n * x.n + 1) * q) ≤ (512 * q * (M ^ 4 + 1)) ^ 2 := by
    rw [sq]; exact Nat.mul_le_mul hk hk
  have hb : x.n + 10 ≤ M + 10 := Nat.add_le_add_right hlen 10
  have hrew : x.n * x.n * (512 * (x.n * x.n * x.n * x.n + 1) * q) *
      (512 * (x.n * x.n * x.n * x.n + 1) * q) * (x.n + 10) =
      (x.n * x.n) * ((512 * (x.n * x.n * x.n * x.n + 1) * q) *
        (512 * (x.n * x.n * x.n * x.n + 1) * q)) * (x.n + 10) := by ring
  rw [hrew]
  exact Nat.mul_le_mul (Nat.mul_le_mul h1 hk2) hb

private theorem uniformOfFintype_map_fst {A B : Type*} [Fintype A] [Fintype B]
    [Nonempty A] [Nonempty B] :
    (Cslib.Probability.PMF.uniformOfFintype (A × B)).map Prod.fst =
      Cslib.Probability.PMF.uniformOfFintype A := by
  classical
  ext a
  rw [PMF.map_apply, tsum_fintype, Cslib.Probability.PMF.uniformOfFintype_apply]
  simp only [Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_prod, Nat.cast_mul]
  rw [Fintype.sum_prod_type, Finset.sum_eq_single a]
  · simp only [↓reduceIte, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
      (Or.inl (ENNReal.natCast_ne_top _))]
    rw [← mul_assoc, mul_comm (Fintype.card B : ENNReal), mul_assoc,
      ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) (ENNReal.natCast_ne_top _),
      mul_one]
  · intro a' _ hne
    simp [Ne.symm hne]
  · intro h; exact absurd (Finset.mem_univ a) h

private theorem uniformOfFintype_map_fun {I B C : Type*} [Fintype I] [Fintype B] [Nonempty B]
    [Finite C] [DecidableEq I] (f : B → C) :
    (Cslib.Probability.PMF.uniformOfFintype (I → B)).map (fun g i => f (g i)) =
      Cslib.Probability.PMF.pi (fun _ : I => (Cslib.Probability.PMF.uniformOfFintype B).map f) := by
  classical
  ext c
  rw [PMF.map_apply, tsum_fintype, Cslib.Probability.PMF.pi_apply]
  simp_rw [PMF.map_apply, tsum_fintype, Cslib.Probability.PMF.uniformOfFintype_apply]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  by_cases hc : c = fun i => f (g i)
  · simp only [hc, ↓reduceIte, Finset.prod_const, Finset.card_univ, Fintype.card_fun,
      Nat.cast_pow, ENNReal.inv_pow]
  · have hex : ∃ i : I, c i ≠ f (g i) := by
      by_contra h; push Not at h; exact hc (funext h)
    obtain ⟨i₀, hi₀⟩ := hex
    simp only [hc, ↓reduceIte]
    symm
    exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])

/-- Pushing forward a uniform `L`-bit vector along an injective block embedding
`e : (Fin k × Fin k) × Fin b ↪ Fin L` and decoding each `b`-bit block modulo `q` produces the
product distribution `PMF.pi (fun _ => bitsModPMF q b hq)`. -/
private theorem uniformOfFintype_map_emb_bitsModPMF
    {q k b L : ℕ} (hq : 0 < q) (e : (Fin k × Fin k) × Fin b ↪ Fin L) :
    have : NeZero q := ⟨by omega⟩
    (Cslib.Probability.PMF.uniformOfFintype (Fin L → Bool)).map
      (fun (r : Fin L → Bool) (ij : Fin k × Fin k) =>
        ((ofBits (List.ofFn fun t : Fin b => r (e (ij, t))) : ℕ) : ZMod q)) =
      Cslib.Probability.PMF.pi (fun _ : Fin k × Fin k => bitsModPMF q b hq) := by
  classical
  have : NeZero q := ⟨by omega⟩
  let I := Fin k × Fin k
  let Rest := { idx : Fin L // idx ∉ Set.range e }
  let φ : (Fin L → Bool) ≃ (I → (Fin b → Bool)) × (Rest → Bool) :=
    { toFun := fun r => (fun ij t => r (e (ij, t)), fun w => r w.val)
      invFun := fun gh idx =>
        if hx : ∃ p, e p = idx then gh.1 (Classical.choose hx).1 (Classical.choose hx).2
        else gh.2 ⟨idx, fun ⟨p, hp⟩ => hx ⟨p, hp⟩⟩
      left_inv := fun r => by
        ext idx; dsimp only
        split_ifs with hx
        · exact congrArg r (Classical.choose_spec hx)
        · rfl
      right_inv := fun ⟨g, h⟩ => by
        ext
        · rename_i ij t
          dsimp only
          have hx : ∃ p, e p = e (ij, t) := ⟨(ij, t), rfl⟩
          simp only [hx, ↓reduceDIte]
          have hch : Classical.choose hx = (ij, t) := e.injective (Classical.choose_spec hx)
          rw [hch]
        · rename_i w
          dsimp only
          have hx : ¬ ∃ p, e p = w.val := fun ⟨p, hp⟩ => w.prop ⟨p, hp⟩
          simp only [hx, ↓reduceDIte]
          rfl }
  let dec : (Fin b → Bool) → ZMod q := fun bs => ((ofBits (List.ofFn bs) : ℕ) : ZMod q)
  have hcomp :
      (fun (r : Fin L → Bool) (ij : I) =>
        ((ofBits (List.ofFn fun t : Fin b => r (e (ij, t))) : ℕ) : ZMod q)) =
        (fun g ij => dec (g ij)) ∘ (Prod.fst ∘ φ) := rfl
  rw [hcomp, ← PMF.map_comp, ← PMF.map_comp]
  have h1 : (Cslib.Probability.PMF.uniformOfFintype (Fin L → Bool)).map φ =
      Cslib.Probability.PMF.uniformOfFintype ((I → (Fin b → Bool)) × (Rest → Bool)) :=
    Cslib.Probability.PMF.uniformOfFintype_map_equiv φ
  rw [h1, uniformOfFintype_map_fst, uniformOfFintype_map_fun dec]
  change Cslib.Probability.PMF.pi _ = Cslib.Probability.PMF.pi _
  congr 1; funext ij; exact (bitsModPMF_eq q b hq).symm

private theorem sq_le_64_mul_two_pow (n : ℕ) : n * n ≤ 64 * 2 ^ n := by
  induction n with
  | zero => norm_num
  | succ m ih =>
    rcases lt_or_ge m 3 with hlt | hge
    · interval_cases m <;> norm_num
    · have hstep : (m + 1) * (m + 1) ≤ 2 * (m * m) := by nlinarith
      calc (m + 1) * (m + 1) ≤ 2 * (m * m) := hstep
        _ ≤ 2 * (64 * 2 ^ m) := Nat.mul_le_mul_left 2 ih
        _ = 64 * 2 ^ (m + 1) := by ring

end ProbabilityHelpers

section BoundedErrorAndTheorem

/-- `blowupReduce q` decides `MinLinEq q` with bounded error (failure probability at most `1 / 3`)
using at most `(blowupCoinPoly q).eval (encMinLinEq x).length` coin flips (`q ≥ 2`). -/
theorem decidesWithBoundedError_blowupReduce {q : ℕ} (hq : 2 ≤ q) :
    DecidesWithBoundedError encMinLinEq (blowupCoinPoly q)
      (fun xr => @decide (blowupReduce q xr ∈ MinLinEqFull q) (Classical.propDecidable _))
      (MinLinEq q) := by
  classical
  have hq0 : 0 < q := by omega
  have : NeZero q := ⟨by omega⟩
  intro x
  set L := (blowupCoinPoly q).eval (encMinLinEq x).length
  -- Case 1: Trivial-YES guard triggers (`n < 2` or `n^2 ≤ 2 * bound + n`).
  by_cases htriv : x.n < 2 ∨ x.n * x.n ≤ 2 * x.bound + x.n
  · have hguard : (decide (x.n < 2) || decide (x.n * x.n ≤ 2 * x.bound + x.n)) = true := by
      rcases htriv with h | h <;> simp [h]
    have hx_mem : x ∈ MinLinEq q := trivial_yes_mem_MinLinEq hq x htriv
    refine ⟨fun _ => ?_, fun hnot => (hnot hx_mem).elim⟩
    rw [BoundedErrorAt]
    have hall : (Finset.univ.filter fun r : Fin L → Bool =>
        decide (blowupReduce q (x, List.ofFn r) ∈ MinLinEqFull q) = true) = Finset.univ := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq, iff_true]
      rw [blowupReduce_eq]
      simp only [hguard, ↓reduceIte]
      exact trivial_yes_mem_MinLinEqFull hq
    rw [hall, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    omega
  -- Case 2: Main blow-up case (`2 ≤ n` and `2 * x.bound + n < n * n`).
  push Not at htriv
  obtain ⟨hn2, hnt⟩ := htriv
  set n := x.n
  set m := 512 * (n * n * n * n + 1)
  set k := m * q
  set b := n + 10
  set numB := (nonEdges x.toGraph).card
  have hk_pos : 0 < k := by
    have : 0 < n * n * n * n + 1 := Nat.succ_pos _
    positivity
  have hquarter_pos : 0 < (128 * (n * n * n * n + 1) * q) * k := by
    have : 0 < n * n * n * n + 1 := Nat.succ_pos _
    positivity
  have hguard : (decide (x.n < 2) || decide (x.n * x.n ≤ 2 * x.bound + x.n)) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, not_lt, not_le]
    exact ⟨hn2, hnt⟩
  have hbound_for : ∀ r : List Bool, (blowupReduce q (x, r)).bound =
      k * k * x.bound + m * k * (q - 1) * numB + (128 * (n * n * n * n + 1) * q) * k := by
    intro r
    rw [blowupReduce_eq]
    simp only [hguard, Bool.false_eq_true, ↓reduceIte, nonEdgeCount_eq_card_nonEdges]
    rfl
  -- Core deterministic implication: if every non-edge gadget has error ≤ E and numB * E < k^2 / 4,
  -- then membership in `MinLinEqFull q` matches membership in `MinLinEq q`.
  have hgood_iff : ∀ (r : List Bool) (E : ℝ),
      (∀ u v : Fin n, u.val < v.val → ¬ x.toGraph.Adj u v →
        ∀ xl yl : Fin k → ZMod q,
          |(bipartiteSatCount (gadgetsOfBits q n k b r u v) xl yl : ℝ) - (k : ℝ) ^ 2 / (q : ℝ)| ≤
            E) →
      (numB : ℝ) * E < (k : ℝ) ^ 2 / 4 →
      (blowupReduce q (x, r) ∈ MinLinEqFull q ↔ x ∈ MinLinEq q) := by
    intro r E hgad hE_small
    rw [mem_MinLinEqFull_iff, mem_MinLinEq_iff]
    rw [blowupReduce_optVal_eq hq x r hn2 (not_le.mpr hnt), hbound_for r]
    have happrox := blowup_optVal_approx hq0 (x.toLinearEq q)
      (gadgetsOfBits q n k b r) hgad
    have hstar := blowupStar_optVal_eq hq0 hk_pos (x.toLinearEq q)
    rw [hstar] at happrox
    have hshift_eq : (k : ℝ) ^ 2 * (numB : ℝ) * (((q : ℝ) - 1) / (q : ℝ)) =
        ((m * k * (q - 1) * numB : ℕ) : ℝ) := by
      have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hq1 : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by
        rw [Nat.cast_sub (show 1 ≤ q by omega)]; simp
      have hkR : (k : ℝ) = (m : ℝ) * (q : ℝ) := by exact_mod_cast (rfl : k = m * q)
      push_cast [hq1]
      rw [hkR]
      field_simp
    have hqK2_eq : (((128 * (n * n * n * n + 1) * q) * k : ℕ) : ℝ) = (k : ℝ) ^ 2 / 4 := by
      have hkR : (k : ℝ) = 512 * ((n : ℝ) ^ 4 + 1) * (q : ℝ) := by
        have : k = 512 * (n * n * n * n + 1) * q := rfl
        rw [this]; push_cast; ring
      push_cast
      have h4 : (n : ℝ) * (n : ℝ) * (n : ℝ) * (n : ℝ) = (n : ℝ) ^ 4 := by ring
      rw [h4, hkR]; ring
    have hlo := (abs_le.mp happrox).1
    have hhi := (abs_le.mp happrox).2
    rw [hshift_eq] at hlo hhi
    set valFull := (blowupFull (x.toLinearEq q) k (gadgetsOfBits q n k b r)).toUG.optVal
    set valOrig := (x.toLinearEq q).toUG.optVal
    set sh := m * k * (q - 1) * numB
    set qk := (128 * (n * n * n * n + 1) * q) * k
    have hk2R : (0 : ℝ) < (k : ℝ) ^ 2 := by positivity
    constructor
    · intro hle
      by_contra hgt
      push Not at hgt
      have hge1 : (x.bound : ℝ) + 1 ≤ (valOrig : ℝ) := by exact_mod_cast hgt
      have hleR : (valFull : ℝ) ≤
          (k : ℝ) ^ 2 * (x.bound : ℝ) + (sh : ℝ) + (qk : ℝ) := by
        have h' : (valFull : ℝ) ≤ ((k * k * x.bound + sh + qk : ℕ) : ℝ) := Nat.cast_le.mpr hle
        push_cast at h'
        linarith [show (k : ℝ) * (k : ℝ) = (k : ℝ) ^ 2 from (sq (k : ℝ)).symm]
      have hlower : (k : ℝ) ^ 2 * ((x.bound : ℝ) + 1) ≤ ((k ^ 2 * valOrig : ℕ) : ℝ) := by
        push_cast; nlinarith
      linarith
    · intro hle
      have hle_orig : ((k ^ 2 * valOrig : ℕ) : ℝ) ≤ (k : ℝ) ^ 2 * (x.bound : ℝ) := by
        push_cast; exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hle) (by positivity)
      have hltR : (valFull : ℝ) < ((k * k * x.bound + sh + qk : ℕ) : ℝ) := by
        push_cast
        have : (k : ℝ) * (k : ℝ) = (k : ℝ) ^ 2 := (sq (k : ℝ)).symm
        linarith
      exact le_of_lt (Nat.cast_lt.mp hltR)
  -- Subcase 2a: `numB = 0` (already a complete graph; deterministic exactness).
  by_cases hB0 : numB = 0
  · have hdet : ∀ r : Fin L → Bool,
        blowupReduce q (x, List.ofFn r) ∈ MinLinEqFull q ↔ x ∈ MinLinEq q := by
      intro r
      refine hgood_iff (List.ofFn r) 0 (fun u v hlt hnad => ?_) ?_
      · exfalso
        have hmem : (u, v) ∈ nonEdgePairs x.toGraph :=
          (mem_nonEdgePairs x.toGraph (u, v)).mpr ⟨hlt, hnad⟩
        have hpos : 0 < (nonEdgePairs x.toGraph).card := Finset.card_pos.mpr ⟨(u, v), hmem⟩
        rw [nonEdgePairs_card] at hpos
        omega
      · rw [hB0, Nat.cast_zero, zero_mul]; positivity
    refine ⟨fun hx => ?_, fun hx => ?_⟩
    · change x ∈ MinLinEq q at hx
      rw [BoundedErrorAt]
      have hall : (Finset.univ.filter fun r : Fin L → Bool =>
          decide (blowupReduce q (x, List.ofFn r) ∈ MinLinEqFull q) = true) = Finset.univ := by
        ext r; simp [hdet r, hx]
      rw [hall, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      omega
    · change x ∉ MinLinEq q at hx
      rw [BoundedErrorAt]
      have hall : (Finset.univ.filter fun r : Fin L → Bool =>
          decide (blowupReduce q (x, List.ofFn r) ∈ MinLinEqFull q) = false) = Finset.univ := by
        ext r; simp [hdet r, hx]
      rw [hall, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      omega
  -- Subcase 2b: `1 ≤ numB`. Use Hoeffding + union bound over all `numB` non-edges.
  have hBpos : 0 < numB := Nat.pos_of_ne_zero hB0
  have hB_le_n2 : numB ≤ n * n := by
    calc numB = (nonEdgePairs x.toGraph).card := (nonEdgePairs_card x.toGraph).symm
      _ ≤ (Finset.univ : Finset (Fin n × Fin n)).card := Finset.card_le_univ _
      _ = n * n := by simp [Fintype.card_prod]
  let t : ℝ := Real.sqrt
    ((2 * (k : ℝ) * Real.log (q : ℝ) + Real.log (6 * (numB : ℝ))) / (2 * (k : ℝ) ^ 2))
  have hqR_ge1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : 1 ≤ q)
  have hlogq_nn : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg hqR_ge1
  have h6B_ge1 : (1 : ℝ) ≤ 6 * (numB : ℝ) := by
    have : (1 : ℝ) ≤ (numB : ℝ) := by exact_mod_cast hBpos
    linarith
  have hlog6B_nn : 0 ≤ Real.log (6 * (numB : ℝ)) := Real.log_nonneg h6B_ge1
  have ht_nn : 0 ≤ t := Real.sqrt_nonneg _
  have harg_nn : 0 ≤ (2 * (k : ℝ) * Real.log (q : ℝ) + Real.log (6 * (numB : ℝ))) /
      (2 * (k : ℝ) ^ 2) := by positivity
  have ht_sq : t ^ 2 =
      (2 * (k : ℝ) * Real.log (q : ℝ) + Real.log (6 * (numB : ℝ))) / (2 * (k : ℝ) ^ 2) :=
    Real.sq_sqrt harg_nn
  let η : ℝ := 1 / (2 : ℝ) ^ b
  let E : ℝ := (k : ℝ) ^ 2 * (t + η)
  -- Show `(numB : ℝ) * E < (k : ℝ) ^ 2 / 4`.
  have hE_small : (numB : ℝ) * E < (k : ℝ) ^ 2 / 4 := by
    have hη_bound : (numB : ℝ) * η ≤ 1 / 16 := by
      dsimp only [η]
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      have h16 : 16 * numB ≤ 2 ^ b := by
        calc 16 * numB ≤ 16 * (n * n) := Nat.mul_le_mul_left 16 hB_le_n2
          _ ≤ 16 * (64 * 2 ^ n) := Nat.mul_le_mul_left 16 (sq_le_64_mul_two_pow n)
          _ = 2 ^ (n + 10) := by rw [pow_add]; ring
      exact_mod_cast (by simpa [mul_comm] using h16 : numB * 16 ≤ 1 * 2 ^ b)
    have ht_bound : (numB : ℝ) * t < 3 / 16 := by
      have hsq_lt : ((numB : ℝ) * t) ^ 2 < (3 / 16 : ℝ) ^ 2 := by
        rw [mul_pow, ht_sq]
        have hkR_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
        rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
        have hlogq_le : Real.log (q : ℝ) ≤ (q : ℝ) := by
          linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < (q : ℝ) by positivity)]
        have hlog6B_le : Real.log (6 * (numB : ℝ)) ≤ 6 * (numB : ℝ) := by
          linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 6 * (numB : ℝ) by positivity)]
        have hBR : (numB : ℝ) ≤ (n : ℝ) ^ 2 := by
          have : (numB : ℝ) ≤ ((n * n : ℕ) : ℝ) := Nat.cast_le.mpr hB_le_n2
          push_cast at this; linarith [show (n : ℝ) * (n : ℝ) = (n : ℝ) ^ 2 from (sq (n : ℝ)).symm]
        have hB2R : (numB : ℝ) ^ 2 ≤ (n : ℝ) ^ 4 := by
          have := pow_le_pow_left₀ (Nat.cast_nonneg numB) hBR 2
          linarith [show ((n : ℝ) ^ 2) ^ 2 = (n : ℝ) ^ 4 by ring]
        have hnR_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
        have hqR_ge2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
        have hkR_eq : (k : ℝ) = 512 * ((n : ℝ) ^ 4 + 1) * (q : ℝ) := by
          have : k = 512 * (n * n * n * n + 1) * q := rfl
          rw [this]; push_cast; ring
        have hterm1 : 256 * (numB : ℝ) ^ 2 * (2 * (k : ℝ) * Real.log (q : ℝ)) < (k : ℝ) ^ 2 := by
          have h1 : 512 * (n : ℝ) ^ 4 * (q : ℝ) < (k : ℝ) := by
            rw [hkR_eq]; linarith [show (0 : ℝ) < 512 * (q : ℝ) by positivity]
          have hqlog : (numB : ℝ) ^ 2 * Real.log (q : ℝ) ≤ (n : ℝ) ^ 4 * (q : ℝ) :=
            mul_le_mul hB2R hlogq_le hlogq_nn (by positivity)
          have h2 : 256 * (numB : ℝ) ^ 2 * (2 * (k : ℝ) * Real.log (q : ℝ)) ≤
              (512 * (n : ℝ) ^ 4 * (q : ℝ)) * (k : ℝ) := by
            have := mul_le_mul_of_nonneg_left hqlog (show (0 : ℝ) ≤ 512 * (k : ℝ) by positivity)
            linarith
          have h3 : (512 * (n : ℝ) ^ 4 * (q : ℝ)) * (k : ℝ) < (k : ℝ) * (k : ℝ) :=
            mul_lt_mul_of_pos_right h1 hkR_pos
          linarith [show (k : ℝ) * (k : ℝ) = (k : ℝ) ^ 2 from (sq (k : ℝ)).symm]
        have hterm2 : 256 * (numB : ℝ) ^ 2 * Real.log (6 * (numB : ℝ)) < (k : ℝ) ^ 2 := by
          have hB3 : (numB : ℝ) ^ 2 * Real.log (6 * (numB : ℝ)) ≤
              (n : ℝ) ^ 4 * (6 * (n : ℝ) ^ 2) :=
            mul_le_mul hB2R (hlog6B_le.trans (by linarith)) hlog6B_nn (by positivity)
          have h1 : 256 * (numB : ℝ) ^ 2 * Real.log (6 * (numB : ℝ)) ≤ 1536 * (n : ℝ) ^ 6 := by
            have h1a : 256 * ((numB : ℝ) ^ 2 * Real.log (6 * (numB : ℝ))) ≤
                256 * ((n : ℝ) ^ 4 * (6 * (n : ℝ) ^ 2)) :=
              mul_le_mul_of_nonneg_left hB3 (by norm_num)
            have h1b : 256 * ((n : ℝ) ^ 4 * (6 * (n : ℝ) ^ 2)) = 1536 * (n : ℝ) ^ 6 := by ring
            linarith
          have hk_lb : 1024 * (n : ℝ) ^ 4 ≤ (k : ℝ) := by
            rw [hkR_eq]
            have hq2 : (2 : ℝ) ≤ (q : ℝ) := hqR_ge2
            have hn4 : (n : ℝ) ^ 4 ≤ (n : ℝ) ^ 4 + 1 := by linarith
            have := mul_le_mul hn4 hq2 (by norm_num) (by positivity)
            linarith
          have hk2_lb : 1048576 * (n : ℝ) ^ 8 ≤ (k : ℝ) ^ 2 := by
            have hsq := pow_le_pow_left₀ (by positivity) hk_lb 2
            have hrew : (1024 * (n : ℝ) ^ 4) ^ 2 = 1048576 * (n : ℝ) ^ 8 := by ring
            linarith
          have hn2_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by
            have := pow_le_pow_left₀ (by norm_num) hnR_ge2 2
            linarith
          have hn6_le : (n : ℝ) ^ 6 ≤ (n : ℝ) ^ 8 := by
            have h := mul_le_mul_of_nonneg_left hn2_ge1 (show (0 : ℝ) ≤ (n : ℝ) ^ 6 by positivity)
            have hrew : (n : ℝ) ^ 6 * (n : ℝ) ^ 2 = (n : ℝ) ^ 8 := by ring
            linarith
          have hn6_pos : (0 : ℝ) < (n : ℝ) ^ 6 := by positivity
          linarith
        have hsum : 256 * (numB : ℝ) ^ 2 *
            (2 * (k : ℝ) * Real.log (q : ℝ) + Real.log (6 * (numB : ℝ))) < 2 * (k : ℝ) ^ 2 := by
          linarith
        have hk2_pos : (0 : ℝ) < (k : ℝ) ^ 2 := by positivity
        linarith
      have hnonneg : 0 ≤ (numB : ℝ) * t := mul_nonneg (Nat.cast_nonneg numB) ht_nn
      by_contra hge
      push Not at hge
      have hsq_ge : (3 / 16 : ℝ) ^ 2 ≤ ((numB : ℝ) * t) ^ 2 :=
        pow_le_pow_left₀ (by norm_num) hge 2
      linarith
    dsimp only [E]
    have hk2_pos : (0 : ℝ) < (k : ℝ) ^ 2 := by positivity
    have hlt_quarter : (numB : ℝ) * t + (numB : ℝ) * η < 1 / 4 := by linarith
    have := mul_lt_mul_of_pos_left hlt_quarter hk2_pos
    linarith
  -- Per-non-edge failure probability bound via `uniformOfFintype_map_emb_bitsModPMF` + Hoeffding.
  have hL_ge : n * n * k * k * b ≤ L := coin_len_ge x
  let badR : Fin n × Fin n → Finset (Fin L → Bool) := fun p =>
    Finset.univ.filter fun r =>
      ∃ xl yl : Fin k → ZMod q,
        E ≤ |(bipartiteSatCount (gadgetsOfBits q n k b (List.ofFn r) p.1 p.2) xl yl : ℝ) -
          (k : ℝ) ^ 2 / (q : ℝ)|
  have hper_bad : ∀ p ∈ nonEdgePairs x.toGraph,
      ((badR p).card : ℝ) / (2 : ℝ) ^ L ≤ 1 / (3 * (numB : ℝ)) := by
    intro ⟨u, v⟩ _
    let emb : (Fin k × Fin k) × Fin b ↪ Fin L :=
      ⟨fun qij =>
          ⟨((((u.val * n + v.val) * k + qij.1.1.val) * k + qij.1.2.val) * b + qij.2.val), by
            have huv_lt : u.val * n + v.val < n * n := by
              have : (u.val + 1) * n ≤ n * n := Nat.mul_le_mul_right n u.isLt
              rw [Nat.succ_mul] at this; have := v.isLt; omega
            have hi_lt : (u.val * n + v.val) * k + qij.1.1.val < n * n * k := by
              have : (u.val * n + v.val + 1) * k ≤ n * n * k := Nat.mul_le_mul_right k huv_lt
              rw [Nat.succ_mul] at this; have := qij.1.1.isLt; omega
            have hj_lt : ((u.val * n + v.val) * k + qij.1.1.val) * k + qij.1.2.val <
                n * n * k * k := by
              have : ((u.val * n + v.val) * k + qij.1.1.val + 1) * k ≤ n * n * k * k :=
                Nat.mul_le_mul_right k hi_lt
              rw [Nat.succ_mul] at this; have := qij.1.2.isLt; omega
            have ht_lt : ((((u.val * n + v.val) * k + qij.1.1.val) * k + qij.1.2.val) * b) +
                qij.2.val < n * n * k * k * b := by
              have : (((u.val * n + v.val) * k + qij.1.1.val) * k + qij.1.2.val + 1) * b ≤
                  n * n * k * k * b := Nat.mul_le_mul_right b hj_lt
              rw [Nat.succ_mul] at this; have := qij.2.isLt; omega
            exact lt_of_lt_of_le ht_lt hL_ge⟩,
        fun ⟨⟨i₁, j₁⟩, t₁⟩ ⟨⟨i₂, j₂⟩, t₂⟩ heq => by
          have hv := congrArg Fin.val heq
          dsimp only at hv
          obtain ⟨h1, ht⟩ := nat_pair_inj t₁.isLt t₂.isLt hv
          obtain ⟨h2, hj⟩ := nat_pair_inj j₁.isLt j₂.isLt h1
          obtain ⟨_, hi⟩ := nat_pair_inj i₁.isLt i₂.isLt h2
          exact Prod.ext (Prod.ext (Fin.ext hi) (Fin.ext hj)) (Fin.ext ht)⟩
    let Φ : (Fin L → Bool) → (Fin k × Fin k → ZMod q) := fun r ij =>
      ((ofBits (List.ofFn fun t : Fin b => r (emb (ij, t))) : ℕ) : ZMod q)
    have hslice : ∀ (r : Fin L → Bool) (i j : Fin k),
        gadgetsOfBits q n k b (List.ofFn r) u v i j = Φ r (i, j) := by
      intro r i j
      dsimp only [gadgetsOfBits, Φ]
      congr 2
      set start := (((u.val * n + v.val) * k + i.val) * k + j.val) * b
      have hstart_le : start + b ≤ L := by
        have huv_lt : u.val * n + v.val < n * n := by
          have : (u.val + 1) * n ≤ n * n := Nat.mul_le_mul_right n u.isLt
          rw [Nat.succ_mul] at this; have := v.isLt; omega
        have hi_lt : (u.val * n + v.val) * k + i.val < n * n * k := by
          have : (u.val * n + v.val + 1) * k ≤ n * n * k := Nat.mul_le_mul_right k huv_lt
          rw [Nat.succ_mul] at this; have := i.isLt; omega
        have hj_lt : ((u.val * n + v.val) * k + i.val) * k + j.val < n * n * k * k := by
          have : ((u.val * n + v.val) * k + i.val + 1) * k ≤ n * n * k * k :=
            Nat.mul_le_mul_right k hi_lt
          rw [Nat.succ_mul] at this; have := j.isLt; omega
        have : (((u.val * n + v.val) * k + i.val) * k + j.val + 1) * b ≤ n * n * k * k * b :=
          Nat.mul_le_mul_right b hj_lt
        rw [Nat.succ_mul] at this
        exact this.trans hL_ge
      refine List.ext_getElem ?_ ?_
      · simp only [List.length_take, List.length_drop, List.length_ofFn]
        omega
      · intro idx h1 h2
        simp only [List.getElem_take, List.getElem_drop, List.getElem_ofFn]
        rfl
    let badC : Set (Fin k × Fin k → ZMod q) :=
      { C | ∃ xl yl : Fin k → ZMod q,
          E ≤ |(bipartiteSatCount (fun i j => C (i, j)) xl yl : ℝ) - (k : ℝ) ^ 2 / (q : ℝ)| }
    have hprob_eq : ((badR (u, v)).card : ℝ) / (2 : ℝ) ^ L =
        (((Cslib.Probability.PMF.uniformOfFintype (Fin L → Bool)).map Φ).toOuterMeasure
          badC).toReal := by
      have hpre : Φ ⁻¹' badC = (badR (u, v) : Set (Fin L → Bool)) := by
        ext r
        simp only [Set.mem_preimage, badC, Finset.mem_coe, badR, Finset.mem_filter, Finset.mem_univ,
          true_and, Set.mem_ofPred_eq]
        have heq_fn : (fun i j => Φ r (i, j)) = gadgetsOfBits q n k b (List.ofFn r) u v := by
          ext i j; exact (hslice r i j).symm
        rw [heq_fn]
      rw [PMF.toOuterMeasure_map_apply, hpre, PMF.toOuterMeasure_apply_finset]
      simp only [Cslib.Probability.PMF.uniformOfFintype_apply, Finset.sum_const, nsmul_eq_mul,
        Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
      rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_inv, ENNReal.toReal_pow,
        ENNReal.toReal_ofNat, div_eq_mul_inv]
    rw [hprob_eq, uniformOfFintype_map_emb_bitsModPMF hq0 emb]
    have hhoeff := bipartiteSatCount_hoeffding_union
      (fun _ : Fin k × Fin k => bitsModPMF q b hq0) ht_nn
      (fun _ z => bitsModPMF_bias hq0 z)
    refine hhoeff.trans ?_
    have hexp_arg : -2 * (k : ℝ) ^ 2 * t ^ 2 =
        -((2 * k : ℕ) : ℝ) * Real.log (q : ℝ) - Real.log (6 * (numB : ℝ)) := by
      rw [ht_sq]; push_cast; field_simp; ring
    have hqpow : (q : ℝ) ^ (2 * k) = Real.exp (((2 * k : ℕ) : ℝ) * Real.log (q : ℝ)) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by positivity), mul_comm]
    rw [hqpow, hexp_arg, mul_left_comm, ← Real.exp_add]
    have hsimp : ((2 * k : ℕ) : ℝ) * Real.log (q : ℝ) +
        (-((2 * k : ℕ) : ℝ) * Real.log (q : ℝ) - Real.log (6 * (numB : ℝ))) =
        -Real.log (6 * (numB : ℝ)) := by ring
    rw [hsimp, Real.exp_neg, Real.exp_log (by positivity)]
    have hBR_ne : (numB : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hB0
    field_simp; norm_num
  -- Union bound over all `numB` non-edges: `badUnion.card / 2^L ≤ 1/3`.
  let badUnion : Finset (Fin L → Bool) := (nonEdgePairs x.toGraph).biUnion badR
  have hbad_le : 3 * badUnion.card ≤ 2 ^ L := by
    have hcardR : (badUnion.card : ℝ) / (2 : ℝ) ^ L ≤ 1 / 3 := by
      calc (badUnion.card : ℝ) / (2 : ℝ) ^ L
          ≤ ((∑ p ∈ nonEdgePairs x.toGraph, (badR p).card : ℕ) : ℝ) / (2 : ℝ) ^ L := by
            gcongr
            exact_mod_cast Finset.card_biUnion_le
        _ = ∑ p ∈ nonEdgePairs x.toGraph, ((badR p).card : ℝ) / (2 : ℝ) ^ L := by
            rw [Nat.cast_sum, Finset.sum_div]
        _ ≤ ∑ _p ∈ nonEdgePairs x.toGraph, (1 / (3 * (numB : ℝ))) :=
            Finset.sum_le_sum hper_bad
        _ = (numB : ℝ) * (1 / (3 * (numB : ℝ))) := by
            rw [Finset.sum_const, nsmul_eq_mul, nonEdgePairs_card]
        _ = 1 / 3 := by
            have hBR_ne : (numB : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hB0
            field_simp
    have hR : 3 * (badUnion.card : ℝ) ≤ (2 : ℝ) ^ L := by
      rw [div_le_iff₀ (by positivity)] at hcardR
      linarith
    exact_mod_cast hR
  -- Every `r ∉ badUnion` satisfies `hgad`, so gives the exact right answer!
  have hnot_bad_iff : ∀ r : Fin L → Bool, r ∉ badUnion →
      (blowupReduce q (x, List.ofFn r) ∈ MinLinEqFull q ↔ x ∈ MinLinEq q) := by
    intro r hr
    refine hgood_iff (List.ofFn r) E (fun u v hlt hnad xl yl => ?_) hE_small
    have hmem_pair : (u, v) ∈ nonEdgePairs x.toGraph :=
      (mem_nonEdgePairs x.toGraph (u, v)).mpr ⟨hlt, hnad⟩
    have hr_not_p : r ∉ badR (u, v) := fun h => hr (Finset.mem_biUnion.mpr ⟨(u, v), hmem_pair, h⟩)
    simp only [badR, Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_le] at hr_not_p
    exact (hr_not_p xl yl).le
  have hcomp_card : 2 * 2 ^ L ≤ 3 * (Finset.univ \ badUnion).card := by
    have huniv : (Finset.univ : Finset (Fin L → Bool)).card = 2 ^ L := by simp
    have hle_u : badUnion.card ≤ 2 ^ L := by omega
    rw [Finset.card_sdiff, Finset.inter_univ, huniv]
    omega
  refine ⟨fun hx => ?_, fun hx => ?_⟩
  · change x ∈ MinLinEq q at hx
    rw [BoundedErrorAt]
    refine hcomp_card.trans (Nat.mul_le_mul_left 3 (Finset.card_le_card fun r hr => ?_))
    have hr' : r ∉ badUnion := (Finset.mem_sdiff.mp hr).2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
    exact (hnot_bad_iff r hr').mpr hx
  · change x ∉ MinLinEq q at hx
    rw [BoundedErrorAt]
    refine hcomp_card.trans (Nat.mul_le_mul_left 3 (Finset.card_le_card fun r hr => ?_))
    have hr' : r ∉ badUnion := (Finset.mem_sdiff.mp hr).2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_false_iff_not]
    exact fun h => hx ((hnot_bad_iff r hr').mp h)

/-- Randomized polynomial-time many-one reduction `MinLinEq q ≤_r MinLinEqFull q` (`q ≥ 2`). -/
theorem bpReducible_MinLinEq_MinLinEqFull {q : ℕ} (hq : 2 ≤ q) :
    BPReducible encMinLinEq encMinLinEqFull (MinLinEq q) (MinLinEqFull q) :=
  bpReducible_iff.mpr
    ⟨blowupCoinPoly q, blowupReduce q, computableInPolyTime_blowupReduce q,
      decidesWithBoundedError_blowupReduce hq⟩

/-- **Theorem 5.2 (`\label{thm:random-hardness}`, `main.tex:955–957`)**:
For every `q ≥ 2`, if complete-graph `\minLinEqQcomp` (`MinLinEqFull q`) admits a polynomial-time
algorithm, then `NP ⊆ BPP` (for every problem encoding). -/
theorem minLinEqFull_not_mem_P_unless_NP_subset_BPP {q : ℕ} (hq : 2 ≤ q) :
    MinLinEqFull q ∈ P encMinLinEqFull →
      ∀ {α : Type} (enc : α ↪ List Bool), NP enc ⊆ BPP enc := by
  classical
  rintro ⟨dec, hdec_pt, hdec_iff⟩ α enc A hA
  have hMin_BPP : MinLinEq q ∈ BPP encMinLinEq := by
    refine ⟨blowupCoinPoly q, fun xr => dec (blowupReduce q xr),
      hdec_pt.comp (computableInPolyTime_blowupReduce q), ?_⟩
    have hbase := decidesWithBoundedError_blowupReduce hq
    intro x
    have hcongr : ∀ r : Fin ((blowupCoinPoly q).eval (encMinLinEq x).length) → Bool,
        decide (blowupReduce q (x, List.ofFn r) ∈ MinLinEqFull q) =
          dec (blowupReduce q (x, List.ofFn r)) := by
      intro r
      cases h : dec (blowupReduce q (x, List.ofFn r))
      · exact decide_eq_false fun hm => by
          have ht := (hdec_iff _).mp hm
          rw [h] at ht
          exact Bool.false_ne_true ht
      · exact decide_eq_true ((hdec_iff _).mpr h)
    exact ⟨fun hx => ((hbase x).1 hx).congr hcongr,
      fun hx => ((hbase x).2 hx).congr hcongr⟩
  exact (minLinEq_npHard hq enc A hA).mem_BPP hMin_BPP

/-- Contrapositive form of **Theorem 5.2**: unless `NP ⊆ BPP`, `MinLinEqFull q ∉ P` for every
`q ≥ 2`. -/
theorem minLinEqFull_not_mem_P_of_not_NP_subset_BPP {q : ℕ} (hq : 2 ≤ q)
    (h : ¬ ∀ {α : Type} (enc : α ↪ List Bool), NP enc ⊆ BPP enc) :
    MinLinEqFull q ∉ P encMinLinEqFull :=
  fun hP => h (minLinEqFull_not_mem_P_unless_NP_subset_BPP hq hP)

end BoundedErrorAndTheorem

end Papers.arxiv_2110_11851
