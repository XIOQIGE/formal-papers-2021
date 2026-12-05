module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Svein Høgemo, Benjamin Bergougnoux, Ulrik
   Brandes, Christophe Paul, Jan Arne Telle, "On Dasgupta's hierarchical clustering objective
   and its relation to other graph parameters", arXiv:2105.12093,
   https://arxiv.org/abs/2105.12093. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_12093.BoundedSpineTreeDP
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Size
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Polynomial-Time Certificates for Bounded-Spine-Tree DP Subroutines

This module establishes `Turing.MultiTapeTM.ComputableInPolyTime` certificates for spine
extraction (`extractSpineData`), base-`m` index decoding, leaf-pruning tree hulls, bucket
sorting, BFS reachability, connected-component masking, DP table lookup, and single-step updates
`dpStepDC` and `dpStepVPT`. These subroutines are composed into the `n^{O(d_G)}` multi-tape TM
algorithms in `Papers.arxiv_2105_12093.BoundedSpineTree`.

## Main definitions

* `SpineData`, `encSpineData`, `DPPar`, `encDPPar`, `encTable`: canonical framed encodings for
  the spine-extraction output, DP parameters, and DP association tables.

## Main results

* `polytime_extractSpineData`, `polytime_powNat`, `polytime_enumSubtreesBody`,
  `polytime_bucketSortMasks`, `polytime_tableLookup`, `polytime_dpStepDC`, `polytime_dpStepVPT`:
  multi-tape Turing machine polynomial-time certificates for every subroutine of the bounded-spine
  dynamic programming algorithms.
-/

public section

namespace Papers.arxiv_2105_12093

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-- Bundled spine-preprocessing output type `(((n, m), d), (leafWts, spineAdj))`. -/
abbrev SpineData := ((ℕ × ℕ) × ℕ) × (List ℕ × List (List Bool))

/-- Canonical encoding for `SpineData`. -/
abbrev encSpineData : SpineData ↪ List Bool :=
  encPair (encPair (encPair encUnary encUnary) encUnary)
    (encPair (encList encUnary) (encList encBits))

/-- Bundled DP parameter type `((n, m), (leafWts, spineAdj))`. -/
abbrev DPPar := (ℕ × ℕ) × (List ℕ × List (List Bool))

/-- Canonical encoding for `DPPar`. -/
abbrev encDPPar : DPPar ↪ List Bool :=
  encPair (encPair encUnary encUnary) (encPair (encList encUnary) (encList encBits))

/-- Canonical encoding for DP association tables mapping bitmasks to binary naturals. -/
abbrev encTable : List (List Bool × ℕ) ↪ List Bool :=
  encList (encPair encBits encNat)

/-! ### Polynomial-Time Certificates for Spine Extraction and DP Subroutines -/

/-- Polynomial-time decidable equality check. -/
theorem polytime_decide_eq {α γ : Type} [DecidableEq α] {encA : α ↪ List Bool}
    {encIn : γ ↪ List Bool} {f g : γ → α}
    (hf : ComputableInPolyTime f encIn encA) (hg : ComputableInPolyTime g encIn encA) :
    ComputableInPolyTime (fun x => decide (f x = g x)) encIn encBool :=
  hf.decide_eq' hg

/-- Polynomial-time unary `≤` check. -/
theorem polytime_decide_le_unary {γ : Type} {encIn : γ ↪ List Bool} {f g : γ → ℕ}
    (hf : ComputableInPolyTime f encIn encUnary) (hg : ComputableInPolyTime g encIn encUnary) :
    ComputableInPolyTime (fun x => decide (f x ≤ g x)) encIn encBool := by
  have h := ComputableInPolyTime.unary_le' hf hg
  convert h using 1

/-- Polynomial-time popcount on bitstrings. -/
theorem polytime_countP_bits_id :
    ComputableInPolyTime (fun row : List Bool => row.countP id) encBits encUnary :=
  countPWith (encA := encBool) (encL := encBits) (encP := encBool) (test := Prod.snd)
    (snd encBool encBool) (const true) id'

private lemma polytime_execDeg :
    ComputableInPolyTime
      (fun p : (Cslib.Complexity.Graph × List ℕ) × ℕ => execDeg p.1.1 p.1.2 p.2)
      (encPair (encPair encGraph (encList encNat)) encNat) encUnary := by
  change ComputableInPolyTime
    (fun p : (Cslib.Complexity.Graph × List ℕ) × ℕ => p.1.2.countP fun w => p.1.1.adjBool p.2 w)
    _ _
  apply countPWithInput
  · fun_prop
  · apply Graph.computableInPolyTime_adjBool_comp <;> fun_prop

private lemma polytime_execSpineVerts :
    ComputableInPolyTime execSpineVerts encGraph (encList encNat) := by
  change ComputableInPolyTime (fun G : Cslib.Complexity.Graph =>
    G.distinctVertices.filter fun v => decide (2 ≤ execDeg G G.distinctVertices v)) _ _
  apply filterWithInput Graph.computableInPolyTime_distinctVertices
  refine polytime_decide_le_unary (const 2) ?_
  have h := polytime_execDeg.comp
    (((fst encGraph encNat).prod
      (Graph.computableInPolyTime_distinctVertices.comp (fst encGraph encNat))).prod
      (snd encGraph encNat))
  exact h

private lemma polytime_execLeafWts :
    ComputableInPolyTime execLeafWts encGraph (encList encUnary) := by
  change ComputableInPolyTime (fun G : Cslib.Complexity.Graph =>
    (execSpineVerts G).map fun u =>
      G.distinctVertices.countP fun v => decide (execDeg G G.distinctVertices v = 1) &&
        G.adjBool v u) _ _
  apply mapWithInput polytime_execSpineVerts
  apply countPWithInput
  · exact Graph.computableInPolyTime_distinctVertices.comp (fst encGraph encNat)
  · have hdeg : ComputableInPolyTime
        (fun p : (Cslib.Complexity.Graph × ℕ) × ℕ => execDeg p.1.1 p.1.1.distinctVertices p.2)
        (encPair (encPair encGraph encNat) encNat) encUnary :=
      polytime_execDeg.comp
        (((fst encGraph encNat |>.comp (fst (encPair encGraph encNat) encNat)).prod
          (Graph.computableInPolyTime_distinctVertices.comp
            (fst encGraph encNat |>.comp (fst (encPair encGraph encNat) encNat)))).prod
          (snd (encPair encGraph encNat) encNat))
    have h1 := polytime_decide_eq hdeg (const 1)
    have h2 : ComputableInPolyTime
        (fun p : (Cslib.Complexity.Graph × ℕ) × ℕ => p.1.1.adjBool p.2 p.1.2)
        (encPair (encPair encGraph encNat) encNat) encBool := by
      apply Graph.computableInPolyTime_adjBool_comp <;> fun_prop
    exact bool_and.comp (h1.prod h2)

private lemma polytime_execSpineAdj :
    ComputableInPolyTime execSpineAdj encGraph (encList encBits) := by
  change ComputableInPolyTime (fun G : Cslib.Complexity.Graph =>
    (execSpineVerts G).map fun u => (execSpineVerts G).map fun v => G.adjBool u v) _ _
  apply mapWithInput polytime_execSpineVerts
  have hrow : ComputableInPolyTime
      (fun p : Cslib.Complexity.Graph × ℕ => (execSpineVerts p.1).map fun v => p.1.adjBool p.2 v)
      (encPair encGraph encNat) (encList encBool) := by
    apply mapWithInput (polytime_execSpineVerts.comp (fst encGraph encNat))
    apply Graph.computableInPolyTime_adjBool_comp <;> fun_prop
  exact (bits_encList_polyTime encBool).2.comp hrow

/-- `extractSpineData` is computable in polynomial time. -/
theorem polytime_extractSpineData :
    ComputableInPolyTime extractSpineData encGraph encSpineData := by
  have hn : ComputableInPolyTime (fun G : Cslib.Complexity.Graph => G.distinctVertices.length)
      encGraph encUnary := (length_list encNat).comp Graph.computableInPolyTime_distinctVertices
  have hm : ComputableInPolyTime (fun G : Cslib.Complexity.Graph => (execSpineVerts G).length)
      encGraph encUnary := (length_list encNat).comp polytime_execSpineVerts
  have hcnt : ComputableInPolyTime
      (fun G : Cslib.Complexity.Graph =>
        (execSpineAdj G).countP fun row => decide (row.countP id = 1))
      encGraph encUnary := by
    apply countPWithInput polytime_execSpineAdj
    exact polytime_decide_eq (polytime_countP_bits_id.comp (snd encGraph encBits)) (const 1)
  have hd : ComputableInPolyTime
      (fun G : Cslib.Complexity.Graph =>
        max 1 ((execSpineAdj G).countP fun row => decide (row.countP id = 1)))
      encGraph encUnary := unary_max.comp ((const 1).prod hcnt)
  exact ((hn.prod hm).prod hd).prod (polytime_execLeafWts.prod polytime_execSpineAdj)

/-- `powNat` (unary inputs, binary output) is computable in polynomial time. -/
theorem polytime_powNat :
    ComputableInPolyTime (fun p : ℕ × ℕ => powNat p.1 p.2) (encPair encUnary encUnary) encNat := by
  have h := binary_pow.comp ((unary_to_binary.comp (fst encUnary encUnary)).prod
    (snd encUnary encUnary))
  convert h using 1
  funext p
  exact powNat_eq p.1 p.2

private lemma polytime_setMaskBit :
    ComputableInPolyTime
      (fun p : (ℕ × List Bool) × ℕ => setMaskBit p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encBits) encNat) encBits := by
  have hlist : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × ℕ =>
        (List.range p.1.1).map fun i => p.1.2.getD i false || decide (i = p.2))
      (encPair (encPair encUnary encBits) encNat) (encList encBool) := by
    apply mapWithInput (range.comp ((fst encUnary encBits).comp
      (fst (encPair encUnary encBits) encNat)))
    have hget : ComputableInPolyTime
        (fun q : ((ℕ × List Bool) × ℕ) × ℕ => q.1.1.2.getD q.2 false)
        (encPair (encPair (encPair encUnary encBits) encNat) encUnary) encBool := by
      apply bitsGetDWithInput <;> fun_prop
    have heq : ComputableInPolyTime
        (fun q : ((ℕ × List Bool) × ℕ) × ℕ => decide (q.2 = q.1.2))
        (encPair (encPair (encPair encUnary encBits) encNat) encUnary) encBool :=
      polytime_decide_eq
        (unary_to_binary.comp (snd (encPair (encPair encUnary encBits) encNat) encUnary))
        (by fun_prop)
    exact bool_or.comp (hget.prod heq)
  exact (bits_encList_polyTime encBool).2.comp hlist

private lemma polytime_decodeBaseMask :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ) × ℕ => decodeBaseMask p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) encNat) encBits := by
  have hstep : ComputableInPolyTime
      (fun q : (ℕ × (ℕ × List Bool)) × ℕ =>
        (q.1.2.1 / q.1.1, setMaskBit q.1.1 q.1.2.2 (q.1.2.1 % q.1.1)))
      (encPair (encPair encUnary (encPair encNat encBits)) encUnary) (encPair encNat encBits) := by
    have hm_bin : ComputableInPolyTime
        (fun q : (ℕ × (ℕ × List Bool)) × ℕ => q.1.1)
        (encPair (encPair encUnary (encPair encNat encBits)) encUnary) encNat :=
      unary_to_binary.comp ((fst encUnary (encPair encNat encBits)).comp
        (fst (encPair encUnary (encPair encNat encBits)) encUnary))
    have hq_bin : ComputableInPolyTime
        (fun q : (ℕ × (ℕ × List Bool)) × ℕ => q.1.2.1)
        (encPair (encPair encUnary (encPair encNat encBits)) encUnary) encNat := by fun_prop
    have hdiv := binary_div' hq_bin hm_bin
    have hmod := binary_mod' hq_bin hm_bin
    have hset := polytime_setMaskBit.comp
      ((((fst encUnary (encPair encNat encBits)).comp
          (fst (encPair encUnary (encPair encNat encBits)) encUnary)).prod
        ((snd encNat encBits).comp ((snd encUnary (encPair encNat encBits)).comp
          (fst (encPair encUnary (encPair encNat encBits)) encUnary)))).prod hmod)
    exact hdiv.prod hset
  have hinit : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × ℕ => (p.2, List.replicate p.1.1 false))
      (encPair (encPair encUnary encUnary) encNat) (encPair encNat encBits) := by
    have hrep : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => List.replicate p.1.1 false)
        (encPair (encPair encUnary encUnary) encNat) encBits :=
      (bits_encList_polyTime encBool).2.comp
        (ComputableInPolyTime.replicate (by fun_prop) (const false))
    exact (snd (encPair encUnary encUnary) encNat).prod hrep
  have hfold := foldlWith (encA := encUnary) (encL := encList encUnary)
    (encB := encPair encNat encBits) (encP := encUnary)
    (par := fun p : (ℕ × ℕ) × ℕ => p.1.1)
    (list := fun p => List.range p.1.2)
    (init := fun p => (p.2, List.replicate p.1.1 false))
    (step := fun m st _ => (st.1 / m, setMaskBit m st.2 (st.1 % m)))
    (by fun_prop) (range.comp (by fun_prop)) hinit hstep
    (B := fun p => 2 * (encNat p.2).length + 1 + p.1.1)
    (by
      have h1 : PolyBounded
          (fun p : (ℕ × ℕ) × ℕ => (encPair (encPair encUnary encUnary) encNat p).length)
          (fun p => (encNat p.2).length) :=
        PolyBounded.self.mono fun p => length_le_encPair_right _ _ p
      have h2 : PolyBounded
          (fun p : (ℕ × ℕ) × ℕ => (encPair (encPair encUnary encUnary) encNat p).length)
          (fun p => p.1.1) := by
        refine PolyBounded.self.mono fun p => ?_
        have hL := length_le_encPair_left (encPair encUnary encUnary) encNat p
        have hLL := length_le_encPair_left encUnary encUnary p.1
        simp only [encUnary_apply, List.length_replicate] at hLL
        omega
      exact (((PolyBounded.const 2).mul h1).add (.const 1)).add h2)
    (by
      intro p i _
      have hinv : ∀ (l : List ℕ) (st : ℕ × List Bool),
          st.1 ≤ p.2 → st.2.length = p.1.1 →
          let res := l.foldl (fun s _ => (s.1 / p.1.1, setMaskBit p.1.1 s.2 (s.1 % p.1.1))) st
          res.1 ≤ p.2 ∧ res.2.length = p.1.1 := by
        intro l
        induction l with
        | nil => intro st h1 h2; exact ⟨h1, h2⟩
        | cons _ tl ih =>
          intro st h1 h2
          exact ih _ ((Nat.div_le_self st.1 p.1.1).trans h1) (setMaskBit_length p.1.1 _ _)
      obtain ⟨hq, hml⟩ := hinv ((List.range p.1.2).take i) (p.2, List.replicate p.1.1 false)
        le_rfl List.length_replicate
      rw [length_encPair]
      have hsz : (encNat ((List.take i (List.range p.1.2)).foldl
          (fun s _ => (s.1 / p.1.1, setMaskBit p.1.1 s.2 (s.1 % p.1.1)))
          (p.2, List.replicate p.1.1 false)).1).length ≤ (encNat p.2).length := by
        simpa [Nat.size_eq_bits_len] using Nat.size_le_size hq
      have hbl : (encBits ((List.take i (List.range p.1.2)).foldl
          (fun s _ => (s.1 / p.1.1, setMaskBit p.1.1 s.2 (s.1 % p.1.1)))
          (p.2, List.replicate p.1.1 false)).2).length = p.1.1 := by
        simpa [encBits_apply] using hml
      omega)
  exact (snd encNat encBits).comp hfold

private lemma polytime_pruneStep :
    ComputableInPolyTime
      (fun p : ((ℕ × List (List Bool)) × List Bool) × List Bool =>
        pruneStep p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encUnary (encList encBits)) encBits) encBits) encBits := by
  let encA := encPair encUnary (encList encBits)
  let encB := encPair encA encBits
  let encIn := encPair encB encBits
  let encQ := encPair encIn encUnary
  let encR := encPair encQ encUnary
  have hm_in : ComputableInPolyTime
      (fun p : ((ℕ × List (List Bool)) × List Bool) × List Bool => p.1.1.1) encIn encUnary :=
    (fst encUnary (encList encBits)).comp ((fst encA encBits).comp (fst encB encBits))
  have hlist : ComputableInPolyTime
      (fun p : ((ℕ × List (List Bool)) × List Bool) × List Bool =>
        (List.range p.1.1.1).map fun u =>
          p.2.getD u false &&
            (p.1.2.getD u false ||
              decide (2 ≤ (List.range p.1.1.1).countP fun v =>
                p.2.getD v false && (p.1.1.2.getD u []).getD v false)))
      encIn (encList encBool) := by
    apply mapWithInput (range.comp hm_in)
    have hmu : ComputableInPolyTime
        (fun q : (((ℕ × List (List Bool)) × List Bool) × List Bool) × ℕ => q.1.2.getD q.2 false)
        encQ encBool :=
      bitsGetDWithInput ((snd encB encBits).comp (fst encIn encUnary)) (snd encIn encUnary) false
    have hAu : ComputableInPolyTime
        (fun q : (((ℕ × List (List Bool)) × List Bool) × List Bool) × ℕ => q.1.1.2.getD q.2 false)
        encQ encBool :=
      bitsGetDWithInput
        ((snd encA encBits).comp ((fst encB encBits).comp (fst encIn encUnary)))
        (snd encIn encUnary) false
    have hcnt : ComputableInPolyTime
        (fun q : (((ℕ × List (List Bool)) × List Bool) × List Bool) × ℕ =>
          (List.range q.1.1.1.1).countP fun v =>
            q.1.2.getD v false && (q.1.1.1.2.getD q.2 []).getD v false)
        encQ encUnary := by
      apply countPWithInput (range.comp (hm_in.comp (fst encIn encUnary)))
      have hmv : ComputableInPolyTime
          (fun r : ((((ℕ × List (List Bool)) × List Bool) × List Bool) × ℕ) × ℕ =>
            r.1.1.2.getD r.2 false) encR encBool :=
        bitsGetDWithInput
          ((snd encB encBits).comp ((fst encIn encUnary).comp (fst encQ encUnary)))
          (snd encQ encUnary) false
      have hrow : ComputableInPolyTime
          (fun r : ((((ℕ × List (List Bool)) × List Bool) × List Bool) × ℕ) × ℕ =>
            r.1.1.1.1.2.getD r.1.2 []) encR encBits :=
        listGetDWithInput
          ((snd encUnary (encList encBits)).comp
            ((fst encA encBits).comp ((fst encB encBits).comp
              ((fst encIn encUnary).comp (fst encQ encUnary)))))
          ((snd encIn encUnary).comp (fst encQ encUnary)) []
      have hadj : ComputableInPolyTime
          (fun r : ((((ℕ × List (List Bool)) × List Bool) × List Bool) × ℕ) × ℕ =>
            (r.1.1.1.1.2.getD r.1.2 []).getD r.2 false) encR encBool :=
        bitsGetDWithInput hrow (snd encQ encUnary) false
      exact bool_and.comp (hmv.prod hadj)
    exact bool_and.comp
      (hmu.prod (bool_or.comp (hAu.prod (polytime_decide_le_unary (const 2) hcnt))))
  exact (bits_encList_polyTime encBool).2.comp hlist

private lemma polytime_pruneHull :
    ComputableInPolyTime
      (fun p : (ℕ × List (List Bool)) × List Bool => pruneHull p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary (encList encBits)) encBits) encBits := by
  have hinit : ComputableInPolyTime
      (fun p : (ℕ × List (List Bool)) × List Bool => List.replicate p.1.1 true)
      (encPair (encPair encUnary (encList encBits)) encBits) encBits :=
    (bits_encList_polyTime encBool).2.comp
      (ComputableInPolyTime.replicate (by fun_prop) (const true))
  have hstep : ComputableInPolyTime
      (fun q : (((ℕ × List (List Bool)) × List Bool) × List Bool) × ℕ =>
        pruneStep q.1.1.1.1 q.1.1.1.2 q.1.1.2 q.1.2)
      (encPair (encPair (encPair (encPair encUnary (encList encBits)) encBits) encBits) encUnary)
      encBits :=
    polytime_pruneStep.comp (fst _ encUnary)
  exact foldlWith (encA := encUnary) (encL := encList encUnary) (encB := encBits)
    (encP := encPair (encPair encUnary (encList encBits)) encBits)
    (par := id) (list := fun p => List.range p.1.1)
    (init := fun p => List.replicate p.1.1 true)
    (step := fun p mask _ => pruneStep p.1.1 p.1.2 p.2 mask)
    id' (range.comp (by fun_prop)) hinit hstep
    (B := fun p => p.1.1)
    (by
      refine PolyBounded.self.mono fun p => ?_
      have h1 := length_le_encPair_left (encPair encUnary (encList encBits)) encBits p
      have h2 := length_le_encPair_left encUnary (encList encBits) p.1
      simp only [encUnary_apply, List.length_replicate] at h2
      omega)
    (by
      intro p i _
      have hlen : ∀ (l : List ℕ) (mask : List Bool), mask.length = p.1.1 →
          (l.foldl (fun acc _ => pruneStep p.1.1 p.1.2 p.2 acc) mask).length = p.1.1 := by
        intro l
        induction l with
        | nil => intro mask hm; exact hm
        | cons _ tl ih =>
          intro mask _
          exact ih _ (pruneStep_length _ _ _ _)
      simpa [encBits_apply] using (hlen _ _ List.length_replicate).le)

/-- One step of `enumSubtrees` with retained parameters is computable in polynomial time. -/
theorem polytime_enumSubtreesBody :
    ComputableInPolyTime
      (fun p : ℕ × (((ℕ × ℕ) × List (List Bool)) × List (List Bool)) =>
        (p.2.1, enumSubtreesBody p.2.1.1.1 p.2.1.1.2 p.2.1.2 p.1 p.2.2))
      (encPair encNat (encPair (encPair (encPair encUnary encUnary) (encList encBits))
        (encList encBits)))
      (encPair (encPair (encPair encUnary encUnary) (encList encBits)) (encList encBits)) := by
  let encMD := encPair encUnary encUnary
  let encPar := encPair encMD (encList encBits)
  let encSt := encPair encPar (encList encBits)
  let encIn := encPair encNat encSt
  have hpar : ComputableInPolyTime
      (fun p : ℕ × (((ℕ × ℕ) × List (List Bool)) × List (List Bool)) => p.2.1)
      encIn encPar :=
    (fst encPar (encList encBits)).comp (snd encNat encSt)
  have hmd : ComputableInPolyTime
      (fun p : ℕ × (((ℕ × ℕ) × List (List Bool)) × List (List Bool)) => p.2.1.1)
      encIn encMD :=
    (fst encMD (encList encBits)).comp hpar
  have hm : ComputableInPolyTime
      (fun p : ℕ × (((ℕ × ℕ) × List (List Bool)) × List (List Bool)) => p.2.1.1.1)
      encIn encUnary :=
    (fst encUnary encUnary).comp hmd
  have hadj : ComputableInPolyTime
      (fun p : ℕ × (((ℕ × ℕ) × List (List Bool)) × List (List Bool)) => p.2.1.2)
      encIn (encList encBits) :=
    (snd encMD (encList encBits)).comp hpar
  have hS : ComputableInPolyTime
      (fun p : ℕ × (((ℕ × ℕ) × List (List Bool)) × List (List Bool)) =>
        pruneHull p.2.1.1.1 p.2.1.2 (decodeBaseMask p.2.1.1.1 p.2.1.1.2 p.1))
      encIn encBits := by
    have hdec : ComputableInPolyTime
        (fun p : ℕ × (((ℕ × ℕ) × List (List Bool)) × List (List Bool)) =>
          decodeBaseMask p.2.1.1.1 p.2.1.1.2 p.1) encIn encBits := by
      simpa only [Function.comp_def] using
        polytime_decodeBaseMask.comp (hmd.prod (fst encNat encSt))
    simpa only [Function.comp_def] using polytime_pruneHull.comp ((hm.prod hadj).prod hdec)
  have hacc : ComputableInPolyTime
      (fun p : ℕ × (((ℕ × ℕ) × List (List Bool)) × List (List Bool)) => p.2.2)
      encIn (encList encBits) :=
    (snd encPar (encList encBits)).comp (snd encNat encSt)
  have hany : ComputableInPolyTime
      (fun p : ℕ × (((ℕ × ℕ) × List (List Bool)) × List (List Bool)) =>
        p.2.2.any fun T => decide (T = pruneHull p.2.1.1.1 p.2.1.2
          (decodeBaseMask p.2.1.1.1 p.2.1.1.2 p.1)))
      encIn encBool := by
    apply anyWithInput hacc
    exact polytime_decide_eq (snd encIn encBits) (hS.comp (fst encIn encBits))
  have hbody : ComputableInPolyTime
      (fun p : ℕ × (((ℕ × ℕ) × List (List Bool)) × List (List Bool)) =>
        enumSubtreesBody p.2.1.1.1 p.2.1.1.2 p.2.1.2 p.1 p.2.2)
      encIn (encList encBits) :=
    hany.ite hacc (hS.cons' hacc)
  exact hpar.prod hbody

/-- `bucketSortMasks` is computable in polynomial time. -/
theorem polytime_bucketSortMasks :
    ComputableInPolyTime
      (fun p : ℕ × List (List Bool) => bucketSortMasks p.1 p.2)
      (encPair encUnary (encList encBits)) (encList encBits) := by
  change ComputableInPolyTime (fun p : ℕ × List (List Bool) =>
    (List.range p.1).flatMap fun k => p.2.filter fun S => decide (S.countP id = k + 1)) _ _
  apply flatMapWithInput (range.comp (fst encUnary (encList encBits)))
  apply filterWithInput ((snd encUnary (encList encBits)).comp
    (fst (encPair encUnary (encList encBits)) encUnary))
  have hcnt : ComputableInPolyTime
      (fun q : ((ℕ × List (List Bool)) × ℕ) × List Bool => q.2.countP id)
      (encPair (encPair (encPair encUnary (encList encBits)) encUnary) encBits) encUnary :=
    polytime_countP_bits_id.comp (snd _ encBits)
  have hrhs' : ComputableInPolyTime
      (fun q : ((ℕ × List (List Bool)) × ℕ) × List Bool => q.1.2 + 1)
      (encPair (encPair (encPair encUnary (encList encBits)) encUnary) encBits) encUnary :=
    unary_add.comp (((snd (encPair encUnary (encList encBits)) encUnary).comp
      (fst _ encBits)).prod (const 1))
  exact polytime_decide_eq hcnt hrhs'

private lemma polytime_reachStep :
    ComputableInPolyTime
      (fun p : (((ℕ × List (List Bool)) × List Bool) × (ℕ × ℕ)) × List Bool =>
        reachStep p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2.1 p.1.2.2 p.2)
      (encPair (encPair (encPair (encPair encUnary (encList encBits)) encBits)
        (encPair encUnary encUnary)) encBits) encBits := by
  let encPar := encPair (encPair (encPair encUnary (encList encBits)) encBits)
    (encPair encUnary encUnary)
  let encIn := encPair encPar encBits
  have hlist : ComputableInPolyTime
      (fun p : (((ℕ × List (List Bool)) × List Bool) × (ℕ × ℕ)) × List Bool =>
        (List.range p.1.1.1.1).map fun w =>
          p.2.getD w false ||
            (p.1.1.2.getD w false &&
              (List.range p.1.1.1.1).any fun u =>
                p.2.getD u false && (p.1.1.1.2.getD u []).getD w false &&
                  !(decide (u = p.1.2.1) && decide (w = p.1.2.2)) &&
                  !(decide (u = p.1.2.2) && decide (w = p.1.2.1))))
      encIn (encList encBool) := by
    apply mapWithInput (range.comp (by fun_prop))
    have Hvisw : ComputableInPolyTime (fun q : (_ × List Bool) × ℕ => q.1.2.getD q.2 false)
        (encPair encIn encUnary) encBool := by apply bitsGetDWithInput <;> fun_prop
    have HSw : ComputableInPolyTime (fun q : (_ × List Bool) × ℕ => q.1.1.1.2.getD q.2 false)
        (encPair encIn encUnary) encBool := by apply bitsGetDWithInput <;> fun_prop
    have Hany : ComputableInPolyTime
        (fun q : ((((ℕ × List (List Bool)) × List Bool) × (ℕ × ℕ)) × List Bool) × ℕ =>
          (List.range q.1.1.1.1.1).any fun u =>
            q.1.2.getD u false && (q.1.1.1.1.2.getD u []).getD q.2 false &&
              !(decide (u = q.1.1.2.1) && decide (q.2 = q.1.1.2.2)) &&
              !(decide (u = q.1.1.2.2) && decide (q.2 = q.1.1.2.1)))
        (encPair encIn encUnary) encBool := by
      apply anyWithInput (range.comp (by fun_prop))
      let encR := encPair (encPair encIn encUnary) encUnary
      have Hvisu : ComputableInPolyTime (fun r => r.1.1.2.getD r.2 false) encR encBool := by
        apply bitsGetDWithInput <;> fun_prop
      have Hrow : ComputableInPolyTime (fun r => r.1.1.1.1.1.2.getD r.2 []) encR encBits := by
        apply listGetDWithInput <;> fun_prop
      have Hadj : ComputableInPolyTime (fun r => (r.1.1.1.1.1.2.getD r.2 []).getD r.1.2 false)
          encR encBool := bitsGetDWithInput Hrow (by fun_prop) false
      have heq1 := polytime_decide_eq (snd _ encUnary) (by fun_prop : ComputableInPolyTime
        (fun r : (((((ℕ × List (List Bool)) × List Bool) × (ℕ × ℕ)) × List Bool) × ℕ) × ℕ =>
          r.1.1.1.2.1) encR encUnary)
      have heq2 := polytime_decide_eq (by fun_prop : ComputableInPolyTime
        (fun r : (((((ℕ × List (List Bool)) × List Bool) × (ℕ × ℕ)) × List Bool) × ℕ) × ℕ =>
          r.1.2) encR encUnary)
        (by fun_prop : ComputableInPolyTime
          (fun r : (((((ℕ × List (List Bool)) × List Bool) × (ℕ × ℕ)) × List Bool) × ℕ) × ℕ =>
            r.1.1.1.2.2) encR encUnary)
      have heq3 := polytime_decide_eq (snd _ encUnary) (by fun_prop : ComputableInPolyTime
        (fun r : (((((ℕ × List (List Bool)) × List Bool) × (ℕ × ℕ)) × List Bool) × ℕ) × ℕ =>
          r.1.1.1.2.2) encR encUnary)
      have heq4 := polytime_decide_eq (by fun_prop : ComputableInPolyTime
        (fun r : (((((ℕ × List (List Bool)) × List Bool) × (ℕ × ℕ)) × List Bool) × ℕ) × ℕ =>
          r.1.2) encR encUnary)
        (by fun_prop : ComputableInPolyTime
          (fun r : (((((ℕ × List (List Bool)) × List Bool) × (ℕ × ℕ)) × List Bool) × ℕ) × ℕ =>
            r.1.1.1.2.1) encR encUnary)
      exact bool_and.comp
        ((bool_and.comp ((bool_and.comp (Hvisu.prod Hadj)).prod
          (bool_not.comp (bool_and.comp (heq1.prod heq2))))).prod
          (bool_not.comp (bool_and.comp (heq3.prod heq4))))
    exact bool_or.comp (Hvisw.prod (bool_and.comp (HSw.prod Hany)))
  exact (bits_encList_polyTime encBool).2.comp hlist

private lemma polytime_reachMask :
    ComputableInPolyTime
      (fun p : (((ℕ × List (List Bool)) × List Bool) × (ℕ × ℕ)) × ℕ =>
        reachMask p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2.1 p.1.2.2 p.2)
      (encPair (encPair (encPair (encPair encUnary (encList encBits)) encBits)
        (encPair encUnary encUnary)) encUnary) encBits := by
  let encPar := encPair (encPair (encPair encUnary (encList encBits)) encBits)
    (encPair encUnary encUnary)
  let encIn := encPair encPar encUnary
  have hinit : ComputableInPolyTime
      (fun p : (((ℕ × List (List Bool)) × List Bool) × (ℕ × ℕ)) × ℕ =>
        setMaskBit p.1.1.1.1 (List.replicate p.1.1.1.1 false) p.2) encIn encBits := by
    have hrep : ComputableInPolyTime
        (fun p : (((ℕ × List (List Bool)) × List Bool) × (ℕ × ℕ)) × ℕ =>
          List.replicate p.1.1.1.1 false) encIn encBits :=
      (bits_encList_polyTime encBool).2.comp
        (ComputableInPolyTime.replicate (by fun_prop) (const false))
    exact polytime_setMaskBit.comp
      (((show ComputableInPolyTime (fun p : (((ℕ × List (List Bool)) × List Bool) × (ℕ × ℕ)) × ℕ =>
          p.1.1.1.1) encIn encUnary by fun_prop).prod hrep).prod
        (unary_to_binary.comp (snd encPar encUnary)))
  have hstep : ComputableInPolyTime
      (fun q : ((((ℕ × List (List Bool)) × List Bool) × (ℕ × ℕ)) × List Bool) × ℕ =>
        reachStep q.1.1.1.1.1 q.1.1.1.1.2 q.1.1.1.2 q.1.1.2.1 q.1.1.2.2 q.1.2)
      (encPair (encPair encPar encBits) encUnary) encBits :=
    polytime_reachStep.comp (fst _ encUnary)
  exact foldlWith (encA := encUnary) (encL := encList encUnary) (encB := encBits)
    (encP := encPar) (par := Prod.fst) (list := fun p => List.range p.1.1.1.1)
    (init := fun p => setMaskBit p.1.1.1.1 (List.replicate p.1.1.1.1 false) p.2)
    (step := fun par vis _ => reachStep par.1.1.1 par.1.1.2 par.1.2 par.2.1 par.2.2 vis)
    (fst encPar encUnary) (range.comp (by fun_prop)) hinit hstep
    (B := fun p => p.1.1.1.1)
    (by
      refine PolyBounded.self.mono fun p => ?_
      have h1 := length_le_encPair_left encPar encUnary p
      have h2 := length_le_encPair_left (encPair (encPair encUnary (encList encBits)) encBits)
        (encPair encUnary encUnary) p.1
      have h3 := length_le_encPair_left (encPair encUnary (encList encBits)) encBits p.1.1
      have h4 := length_le_encPair_left encUnary (encList encBits) p.1.1.1
      simp only [encUnary_apply, List.length_replicate] at h4
      dsimp only [encPar] at h1
      omega)
    (by
      intro p i _
      have hlen : ∀ (l : List ℕ) (vis : List Bool), vis.length = p.1.1.1.1 →
          (l.foldl (fun v _ =>
            reachStep p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2.1 p.1.2.2 v) vis).length = p.1.1.1.1 := by
        intro l
        induction l with
        | nil => intro vis hv; exact hv
        | cons _ tl ih => intro vis _; exact ih _ (reachStep_length _ _ _ _ _ _)
      simpa [encBits_apply] using (hlen _ _ (setMaskBit_length _ _ _)).le)

private lemma polytime_eraseMaskBit :
    ComputableInPolyTime
      (fun p : (ℕ × List Bool) × ℕ => eraseMaskBit p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encBits) encUnary) encBits := by
  let encIn := encPair (encPair encUnary encBits) encUnary
  let encQ := encPair encIn encUnary
  have hlist : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × ℕ =>
        (List.range p.1.1).map fun i => p.1.2.getD i false && !decide (i = p.2))
      encIn (encList encBool) := by
    apply mapWithInput (range.comp
      ((fst encUnary encBits).comp (fst (encPair encUnary encBits) encUnary)))
    have hget : ComputableInPolyTime
        (fun q : ((ℕ × List Bool) × ℕ) × ℕ => q.1.1.2.getD q.2 false) encQ encBool :=
      bitsGetDWithInput
        ((snd encUnary encBits).comp ((fst (encPair encUnary encBits) encUnary).comp
          (fst encIn encUnary)))
        (snd encIn encUnary) false
    have heq := polytime_decide_eq (snd encIn encUnary)
      ((snd (encPair encUnary encBits) encUnary).comp (fst encIn encUnary))
    exact bool_and.comp (hget.prod (bool_not.comp heq))
  exact (bits_encList_polyTime encBool).2.comp hlist

private lemma polytime_compMasks :
    ComputableInPolyTime
      (fun p : (ℕ × List (List Bool)) × List Bool => compMasks p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary (encList encBits)) encBits) (encList encBits) := by
  let encPar := encPair (encPair encUnary (encList encBits)) encBits
  have hstep : ComputableInPolyTime
      (fun q : (((ℕ × List (List Bool)) × List Bool) × List (List Bool)) × ℕ =>
        if q.1.1.2.getD q.2 false then
          let C := reachMask q.1.1.1.1 q.1.1.1.2 q.1.1.2 q.1.1.1.1 q.1.1.1.1 q.2
          if q.1.2.any (fun T => decide (T = C)) then q.1.2 else C :: q.1.2
        else q.1.2)
      (encPair (encPair encPar (encList encBits)) encUnary) (encList encBits) := by
    let encQ := encPair (encPair encPar (encList encBits)) encUnary
    have htest : ComputableInPolyTime
        (fun q : (((ℕ × List (List Bool)) × List Bool) × List (List Bool)) × ℕ =>
          q.1.1.2.getD q.2 false) encQ encBool := by apply bitsGetDWithInput <;> fun_prop
    have hC : ComputableInPolyTime
        (fun q : (((ℕ × List (List Bool)) × List Bool) × List (List Bool)) × ℕ =>
          reachMask q.1.1.1.1 q.1.1.1.2 q.1.1.2 q.1.1.1.1 q.1.1.1.1 q.2) encQ encBits :=
      polytime_reachMask.comp (show ComputableInPolyTime
        (fun q : (((ℕ × List (List Bool)) × List Bool) × List (List Bool)) × ℕ =>
          ((((q.1.1.1.1, q.1.1.1.2), q.1.1.2), (q.1.1.1.1, q.1.1.1.1)), q.2))
        encQ (encPair (encPair (encPair (encPair encUnary (encList encBits)) encBits)
          (encPair encUnary encUnary)) encUnary) by fun_prop)
    have hacc : ComputableInPolyTime
        (fun q : (((ℕ × List (List Bool)) × List Bool) × List (List Bool)) × ℕ => q.1.2)
        encQ (encList encBits) := by fun_prop
    have hany : ComputableInPolyTime
        (fun q : (((ℕ × List (List Bool)) × List Bool) × List (List Bool)) × ℕ =>
          q.1.2.any fun T => decide (T = reachMask q.1.1.1.1 q.1.1.1.2 q.1.1.2
            q.1.1.1.1 q.1.1.1.1 q.2)) encQ encBool := by
      apply anyWithInput hacc
      exact polytime_decide_eq (snd encQ encBits) (hC.comp (fst encQ encBits))
    exact htest.ite (hany.ite hacc (hC.cons' hacc)) hacc
  exact foldlWith (encA := encUnary) (encL := encList encUnary) (encB := encList encBits)
    (encP := encPar) (par := id) (list := fun p => List.range p.1.1)
    (init := fun _ => [])
    (step := fun p acc y =>
      if p.2.getD y false then
        let C := reachMask p.1.1 p.1.2 p.2 p.1.1 p.1.1 y
        if acc.any (fun T => decide (T = C)) then acc else C :: acc
      else acc)
    id' (range.comp (by fun_prop)) (const []) hstep
    (B := fun p => p.1.1 * (2 * p.1.1 + 1))
    (by
      have hm : PolyBounded (fun p : (ℕ × List (List Bool)) × List Bool => (encPar p).length)
          (fun p => p.1.1) := by
        refine PolyBounded.self.mono fun p => ?_
        dsimp only [encPar]
        have h1 := length_le_encPair_left (encPair encUnary (encList encBits)) encBits p
        have h2 := length_le_encPair_left encUnary (encList encBits) p.1
        simp only [encUnary_apply, List.length_replicate] at h2
        omega
      exact hm.mul (((PolyBounded.const 2).mul hm).add (.const 1)))
    (by
      intro p i _
      dsimp only [id]
      have hinv : ∀ (l : List ℕ) (acc : List (List Bool)),
          (∀ C ∈ acc, C.length = p.1.1) →
          (l.foldl (fun a y =>
            if p.2.getD y false = true then
              if (a.any fun T => decide (T = reachMask p.1.1 p.1.2 p.2 p.1.1 p.1.1 y)) = true
              then a else reachMask p.1.1 p.1.2 p.2 p.1.1 p.1.1 y :: a
            else a) acc).length ≤ acc.length + l.length ∧
          ∀ C ∈ l.foldl (fun a y =>
            if p.2.getD y false = true then
              if (a.any fun T => decide (T = reachMask p.1.1 p.1.2 p.2 p.1.1 p.1.1 y)) = true
              then a else reachMask p.1.1 p.1.2 p.2 p.1.1 p.1.1 y :: a
            else a) acc, C.length = p.1.1 := by
        intro l
        induction l with
        | nil => intro acc ha; exact ⟨by simp, ha⟩
        | cons y tl ih =>
          intro acc ha
          simp only [List.foldl_cons, List.length_cons]
          split_ifs
          · obtain ⟨h1, h2⟩ := ih acc ha; exact ⟨by omega, h2⟩
          · have ha' : ∀ C ∈ reachMask p.1.1 p.1.2 p.2 p.1.1 p.1.1 y :: acc, C.length = p.1.1 := by
              intro C hC
              rcases List.mem_cons.mp hC with rfl | hCa
              · exact reachMask_length _ _ _ _ _ _
              · exact ha C hCa
            obtain ⟨h1, h2⟩ := ih _ ha'
            simp only [List.length_cons] at h1
            exact ⟨by omega, h2⟩
          · obtain ⟨h1, h2⟩ := ih acc ha; exact ⟨by omega, h2⟩
      obtain ⟨hl, hm⟩ := hinv ((List.range p.1.1).take i) [] (by simp)
      simp only [List.length_nil, zero_add, List.length_take, List.length_range] at hl
      exact (length_encList_le encBits _ fun C hC => by
        simpa [encBits_apply] using (hm C hC).le).trans
          (Nat.mul_le_mul_right _ (hl.trans (Nat.min_le_right _ _))))

/-- `tableLookup` is computable in polynomial time. -/
theorem polytime_tableLookup :
    ComputableInPolyTime
      (fun p : List (List Bool × ℕ) × List Bool => tableLookup p.1 p.2)
      (encPair encTable encBits) encNat := by
  have hfind : ComputableInPolyTime
      (fun p : List (List Bool × ℕ) × List Bool =>
        p.1.find? fun kv => decide (kv.1 = p.2))
      (encPair encTable encBits) (encOption (encPair encBits encNat)) := by
    apply findWithInput (fst encTable encBits)
    exact polytime_decide_eq ((fst encBits encNat).comp (snd _ _))
      ((snd encTable encBits).comp (fst _ _))
  have hbody : ComputableInPolyTime
      (fun p : (List (List Bool × ℕ) × List Bool) × (List Bool × ℕ) => p.2.2)
      (encPair (encPair encTable encBits) (encPair encBits encNat)) encNat :=
    (snd encBits encNat).comp (snd (encPair encTable encBits) (encPair encBits encNat))
  have helim := optionElimWithInput (body := fun _ kv => kv.2) hfind (const 0) hbody
  convert helim using 1
  funext p
  cases h : p.1.find? (fun kv => decide (kv.1 = p.2)) with
  | none =>
    rw [tableLookup_eq_zero_of_find?_none h]
    rfl
  | some kv =>
    rw [tableLookup_eq_of_find?_some h]
    rfl

private lemma polytime_augWeight_unary :
    ComputableInPolyTime
      (fun p : (ℕ × List ℕ) × List Bool => augWeight p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary (encList encUnary)) encBits) encUnary := by
  let encPar := encPair (encPair encUnary (encList encUnary)) encBits
  have hstep : ComputableInPolyTime
      (fun q : (((ℕ × List ℕ) × List Bool) × ℕ) × ℕ =>
        if q.1.1.2.getD q.2 false then q.1.2 + (1 + q.1.1.1.2.getD q.2 0) else q.1.2)
      (encPair (encPair encPar encUnary) encUnary) encUnary := by
    let encQ := encPair (encPair encPar encUnary) encUnary
    have htest : ComputableInPolyTime (fun q : (((ℕ × List ℕ) × List Bool) × ℕ) × ℕ =>
        q.1.1.2.getD q.2 false) encQ encBool := by apply bitsGetDWithInput <;> fun_prop
    have hwt : ComputableInPolyTime (fun q : (((ℕ × List ℕ) × List Bool) × ℕ) × ℕ =>
        q.1.1.1.2.getD q.2 0) encQ encUnary := by apply listGetDWithInput <;> fun_prop
    have hadd : ComputableInPolyTime (fun q : (((ℕ × List ℕ) × List Bool) × ℕ) × ℕ =>
        q.1.2 + (1 + q.1.1.1.2.getD q.2 0)) encQ encUnary :=
      unary_add' (by fun_prop) (unary_add' (const 1) hwt)
    exact htest.ite hadd (by fun_prop)
  exact foldlWith (encA := encUnary) (encL := encList encUnary) (encB := encUnary)
    (encP := encPar) (par := id) (list := fun p => List.range p.1.1)
    (init := fun _ => 0)
    (step := fun p acc i => if p.2.getD i false then acc + (1 + p.1.2.getD i 0) else acc)
    id' (range.comp (by fun_prop)) (const 0) hstep
    (B := fun p => p.1.1 * (1 + (encList encUnary p.1.2).length))
    (by
      have hm : PolyBounded (fun p => (encPar p).length) (fun p => p.1.1) := by
        refine PolyBounded.self.mono fun p => ?_
        dsimp only [encPar]
        have h1 := length_le_encPair_left (encPair encUnary (encList encUnary)) encBits p
        have h2 := length_le_encPair_left encUnary (encList encUnary) p.1
        simp only [encUnary_apply, List.length_replicate] at h2; omega
      have hlw : PolyBounded (fun p => (encPar p).length)
          (fun p => (encList encUnary p.1.2).length) := by
        refine PolyBounded.self.mono fun p => ?_
        dsimp only [encPar]
        have h1 := length_le_encPair_left (encPair encUnary (encList encUnary)) encBits p
        have h2 := length_le_encPair_right encUnary (encList encUnary) p.1
        omega
      exact hm.mul ((PolyBounded.const 1).add hlw))
    (by
      intro p i _
      have hget_le : ∀ j, p.1.2.getD j 0 ≤ (encList encUnary p.1.2).length := fun j => by
        by_cases hj : j < p.1.2.length
        · rw [List.getD_eq_getElem _ _ hj]
          have h := (inferInstance : SizedListEncoding encUnary (encList encUnary)).length_elem_le
            p.1.2 _ (List.getElem_mem hj)
          simpa [encUnary_apply] using h
        · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hj)]
          exact Nat.zero_le _
      have hinv : ∀ (l : List ℕ) (acc : ℕ),
          l.foldl (fun a j => if p.2.getD j false then a + (1 + p.1.2.getD j 0) else a) acc ≤
            acc + l.length * (1 + (encList encUnary p.1.2).length) := by
        intro l
        induction l with
        | nil => intro acc; simp
        | cons j tl ih =>
          intro acc
          simp only [List.foldl_cons, List.length_cons]
          have hj := hget_le j
          split_ifs
          · exact (ih _).trans (by nlinarith)
          · exact (ih _).trans (by nlinarith)
      have hle := (hinv ((List.range p.1.1).take i) 0)
      simp only [zero_add, List.length_take, List.length_range, encUnary_apply,
        List.length_replicate] at hle ⊢
      exact hle.trans (Nat.mul_le_mul_right _ (Nat.min_le_right _ _)))

private lemma polytime_binary_min :
    ComputableInPolyTime (fun p : ℕ × ℕ => min p.1 p.2) (encPair encNat encNat) encNat := by
  have h := (binary_le' (fst encNat encNat) (snd encNat encNat)).ite
    (fst encNat encNat) (snd encNat encNat)
  convert h using 1
  funext p
  by_cases hle : p.1 ≤ p.2 <;> simp [hle]; omega

private lemma polytime_listMin :
    ComputableInPolyTime (fun p : ℕ × List ℕ => listMin p.1 p.2)
      (encPair encNat (encList encNat)) encNat := by
  exact foldl' (encA := encNat) (encL := encList encNat) (encB := encNat)
    (list := Prod.snd) (init := Prod.fst) (step := min)
    (snd encNat (encList encNat)) (fst encNat (encList encNat)) polytime_binary_min
    (B := fun p => (encNat p.1).length)
    (PolyBounded.self.mono fun p => length_le_encPair_left encNat (encList encNat) p)
    (by
      intro p i _
      have hle : ∀ (l : List ℕ) (acc : ℕ), l.foldl min acc ≤ acc := by
        intro l
        induction l with
        | nil => intro acc; exact le_rfl
        | cons a tl ih => intro acc; exact (ih (min acc a)).trans (min_le_left _ _)
      simpa [Nat.size_eq_bits_len] using Nat.size_le_size (hle _ p.1))

/-- One bottom-up DP step `dpStepDC` is computable in polynomial time. -/
theorem polytime_dpStepDC :
    ComputableInPolyTime
      (fun q : (DPPar × List (List Bool × ℕ)) × List Bool =>
        dpStepDC q.1.1.1.1 q.1.1.1.2 q.1.1.2.1 q.1.1.2.2 q.1.2 q.2)
      (encPair (encPair encDPPar encTable) encBits) encTable := by
  let encQ := encPair (encPair encDPPar encTable) encBits
  have hn_bin : ComputableInPolyTime (fun q : (DPPar × List (List Bool × ℕ)) × List Bool =>
      q.1.1.1.1) encQ encNat := unary_to_binary.comp (by fun_prop)
  have hcap : ComputableInPolyTime (fun q : (DPPar × List (List Bool × ℕ)) × List Bool =>
      q.1.1.1.1 * q.1.1.1.1 * q.1.1.1.1 + 1) encQ encNat :=
    binary_add' (binary_mul' (binary_mul' hn_bin hn_bin) hn_bin) (const 1)
  have hwt : ComputableInPolyTime (fun q : (DPPar × List (List Bool × ℕ)) × List Bool =>
      augWeight q.1.1.1.2 q.1.1.2.1 q.2) encQ encNat :=
    unary_to_binary.comp (polytime_augWeight_unary.comp (show ComputableInPolyTime
      (fun q : (DPPar × List (List Bool × ℕ)) × List Bool => ((q.1.1.1.2, q.1.1.2.1), q.2))
      encQ (encPair (encPair encUnary (encList encUnary)) encBits) by fun_prop))
  have hcnt : ComputableInPolyTime (fun q : (DPPar × List (List Bool × ℕ)) × List Bool =>
      decide (q.2.countP id ≤ 1)) encQ encBool :=
    polytime_decide_le_unary (polytime_countP_bits_id.comp (snd _ encBits)) (const 1)
  have hbase : ComputableInPolyTime (fun q : (DPPar × List (List Bool × ℕ)) × List Bool =>
      augWeight q.1.1.1.2 q.1.1.2.1 q.2 * (augWeight q.1.1.1.2 q.1.1.2.1 q.2 + 1) / 2 - 1)
      encQ encNat :=
    binary_sub' (binary_div' (binary_mul' hwt (binary_add' hwt (const 1))) (const 2)) (const 1)
  have hedgeVals : ComputableInPolyTime
      (fun q : (DPPar × List (List Bool × ℕ)) × List Bool =>
        (List.range q.1.1.1.2).flatMap fun u =>
          if q.2.getD u false then
            (List.range q.1.1.1.2).flatMap fun v =>
              if q.2.getD v false && (q.1.1.2.2.getD u []).getD v false then
                [tableLookup q.1.2 (reachMask q.1.1.1.2 q.1.1.2.2 q.2 u v u) +
                  tableLookup q.1.2 (reachMask q.1.1.1.2 q.1.1.2.2 q.2 u v v)]
              else []
          else [])
      encQ (encList encNat) := by
    apply flatMapWithInput (range.comp (by fun_prop))
    have hSu : ComputableInPolyTime (fun r : ((DPPar × List (List Bool × ℕ)) × List Bool) × ℕ =>
        r.1.2.getD r.2 false) (encPair encQ encUnary) encBool := by
      apply bitsGetDWithInput <;> fun_prop
    refine hSu.ite ?_ (const [])
    apply flatMapWithInput (range.comp (by fun_prop))
    let encR2 := encPair (encPair encQ encUnary) encUnary
    have hSv : ComputableInPolyTime
        (fun s : (((DPPar × List (List Bool × ℕ)) × List Bool) × ℕ) × ℕ =>
          s.1.1.2.getD s.2 false) encR2 encBool := by apply bitsGetDWithInput <;> fun_prop
    have hrow : ComputableInPolyTime
        (fun s : (((DPPar × List (List Bool × ℕ)) × List Bool) × ℕ) × ℕ =>
          s.1.1.1.1.2.2.getD s.1.2 []) encR2 encBits := by apply listGetDWithInput <;> fun_prop
    have hadj : ComputableInPolyTime
        (fun s : (((DPPar × List (List Bool × ℕ)) × List Bool) × ℕ) × ℕ =>
          (s.1.1.1.1.2.2.getD s.1.2 []).getD s.2 false) encR2 encBool :=
      bitsGetDWithInput hrow (by fun_prop) false
    refine (bool_and.comp (hSv.prod hadj)).ite ?_ (const [])
    have hSu_m : ComputableInPolyTime
        (fun s : (((DPPar × List (List Bool × ℕ)) × List Bool) × ℕ) × ℕ =>
          reachMask s.1.1.1.1.1.2 s.1.1.1.1.2.2 s.1.1.2 s.1.2 s.2 s.1.2) encR2 encBits :=
      polytime_reachMask.comp (show ComputableInPolyTime
        (fun s : (((DPPar × List (List Bool × ℕ)) × List Bool) × ℕ) × ℕ =>
          ((((s.1.1.1.1.1.2, s.1.1.1.1.2.2), s.1.1.2), (s.1.2, s.2)), s.1.2))
        encR2 _ by fun_prop)
    have hSv_m : ComputableInPolyTime
        (fun s : (((DPPar × List (List Bool × ℕ)) × List Bool) × ℕ) × ℕ =>
          reachMask s.1.1.1.1.1.2 s.1.1.1.1.2.2 s.1.1.2 s.1.2 s.2 s.2) encR2 encBits :=
      polytime_reachMask.comp (show ComputableInPolyTime
        (fun s : (((DPPar × List (List Bool × ℕ)) × List Bool) × ℕ) × ℕ =>
          ((((s.1.1.1.1.1.2, s.1.1.1.1.2.2), s.1.1.2), (s.1.2, s.2)), s.2))
        encR2 _ by fun_prop)
    have htab : ComputableInPolyTime
        (fun s : (((DPPar × List (List Bool × ℕ)) × List Bool) × ℕ) × ℕ => s.1.1.1.2)
        encR2 encTable := by fun_prop
    have hlu := polytime_tableLookup.comp (htab.prod hSu_m)
    have hlv := polytime_tableLookup.comp (htab.prod hSv_m)
    exact (binary_add' hlu hlv).cons' (const [])
  have hrec := binary_add' hwt (polytime_listMin.comp (hcap.prod hedgeVals))
  have hval := hcnt.ite hbase hrec
  have hmin := polytime_binary_min.comp (hval.prod hcap)
  have hres := ((snd (encPair encDPPar encTable) encBits).prod hmin).cons'
    ((snd encDPPar encTable).comp (fst (encPair encDPPar encTable) encBits))
  convert hres using 1
  funext q
  change (q.2, min (if q.2.countP id ≤ 1 then _ else _) _) :: q.1.2 = _
  simp only [Function.comp_def, decide_eq_true_eq]

private lemma tableLookup_size_le (table : List (List Bool × ℕ)) (key : List Bool) :
    (encNat (tableLookup table key)).length ≤ (encTable table).length := by
  cases h : table.find? (fun kv => decide (kv.1 = key)) with
  | none =>
    rw [tableLookup_eq_zero_of_find?_none h]
    exact Nat.zero_le _
  | some kv =>
    rw [tableLookup_eq_of_find?_some h]
    have hmem : kv ∈ table := List.mem_of_find?_eq_some h
    have h1 := (inferInstance : SizedListEncoding (encPair encBits encNat) encTable).length_elem_le
      table kv hmem
    have h2 := length_le_encPair_right encBits encNat kv
    exact h2.trans h1

private lemma polytime_sumTableLookups :
    ComputableInPolyTime
      (fun p : List (List Bool × ℕ) × List (List Bool) =>
        p.2.foldl (fun acc C => acc + tableLookup p.1 C) 0)
      (encPair encTable (encList encBits)) encNat := by
  have hst : ComputableInPolyTime
      (fun s : (List (List Bool × ℕ) × ℕ) × List Bool => s.1.2 + tableLookup s.1.1 s.2)
      (encPair (encPair encTable encNat) encBits) encNat := by
    have hlu : ComputableInPolyTime
        (fun s : (List (List Bool × ℕ) × ℕ) × List Bool => tableLookup s.1.1 s.2)
        (encPair (encPair encTable encNat) encBits) encNat := by
      simpa only [Function.comp_def] using polytime_tableLookup.comp
        (((fst encTable encNat).comp (fst (encPair encTable encNat) encBits)).prod
          (snd (encPair encTable encNat) encBits))
    exact binary_add' ((snd encTable encNat).comp (fst (encPair encTable encNat) encBits)) hlu
  exact foldlWith (encA := encBits) (encL := encList encBits) (encB := encNat)
    (encP := encTable) (par := Prod.fst) (list := Prod.snd) (init := fun _ => 0)
    (step := fun tab acc C => acc + tableLookup tab C)
    (fst encTable (encList encBits)) (snd encTable (encList encBits)) (const 0) hst
    (B := fun p => (encTable p.1).length + p.2.length)
    ((PolyBounded.self.mono fun p => length_le_encPair_left encTable (encList encBits) p).add
      (PolyBounded.self.mono fun p =>
        ((inferInstance : SizedListEncoding encBits (encList encBits)).length_le p.2).trans
          (length_le_encPair_right encTable (encList encBits) p)))
    (by
      intro p i _
      have hinv : ∀ (l : List (List Bool)) (acc : ℕ),
          (encNat (l.foldl (fun a C => a + tableLookup p.1 C) acc)).length ≤
            max (encNat acc).length (encTable p.1).length + l.length := by
        intro l
        induction l with
        | nil => intro acc; simp
        | cons C tl ih =>
          intro acc
          simp only [List.foldl_cons, List.length_cons]
          have h1 : (encNat (acc + tableLookup p.1 C)).length ≤
              max (encNat acc).length (encTable p.1).length + 1 := by
            have hlu := tableLookup_size_le p.1 C
            change (acc + tableLookup p.1 C).bits.length ≤
              max acc.bits.length (encTable p.1).length + 1
            change (tableLookup p.1 C).bits.length ≤ (encTable p.1).length at hlu
            rw [Nat.size_eq_bits_len, Nat.size_eq_bits_len]
            rw [Nat.size_eq_bits_len] at hlu
            have hlt1 : acc < 2 ^ max acc.size (encTable p.1).length :=
              (Nat.size_le.mp le_rfl).trans_le (Nat.pow_le_pow_right (by omega) (le_max_left _ _))
            have hlt2 : tableLookup p.1 C < 2 ^ max acc.size (encTable p.1).length :=
              (Nat.size_le.mp hlu).trans_le (Nat.pow_le_pow_right (by omega) (le_max_right _ _))
            exact Nat.size_le.mpr (by rw [pow_succ]; omega)
          have h2 := ih (acc + tableLookup p.1 C)
          omega
      have hle := hinv (p.2.take i) 0
      rw [show (encNat 0).length = 0 from rfl, Nat.zero_max, List.length_take] at hle
      exact hle.trans (Nat.add_le_add_left (Nat.min_le_right _ _) _))

/-- One bottom-up DP step `dpStepVPT` is computable in polynomial time. -/
theorem polytime_dpStepVPT :
    ComputableInPolyTime
      (fun q : (DPPar × List (List Bool × ℕ)) × List Bool =>
        dpStepVPT q.1.1.1.1 q.1.1.1.2 q.1.1.2.1 q.1.1.2.2 q.1.2 q.2)
      (encPair (encPair encDPPar encTable) encBits) encTable := by
  let encNM := encPair encUnary encUnary
  let encLW := encPair (encList encUnary) (encList encBits)
  let encPT := encPair encDPPar encTable
  let encQ := encPair encPT encBits
  let encR := encPair encQ encUnary
  have hpt : ComputableInPolyTime (fun q : (DPPar × List (List Bool × ℕ)) × List Bool => q.1)
      encQ encPT := fst encPT encBits
  have hpar : ComputableInPolyTime (fun q : (DPPar × List (List Bool × ℕ)) × List Bool => q.1.1)
      encQ encDPPar := (fst encDPPar encTable).comp hpt
  have htabQ : ComputableInPolyTime (fun q : (DPPar × List (List Bool × ℕ)) × List Bool => q.1.2)
      encQ encTable := (snd encDPPar encTable).comp hpt
  have hSQ : ComputableInPolyTime (fun q : (DPPar × List (List Bool × ℕ)) × List Bool => q.2)
      encQ encBits := snd encPT encBits
  have hnm : ComputableInPolyTime (fun q : (DPPar × List (List Bool × ℕ)) × List Bool => q.1.1.1)
      encQ encNM := (fst encNM encLW).comp hpar
  have hlwAdj : ComputableInPolyTime (fun q : (DPPar × List (List Bool × ℕ)) × List Bool => q.1.1.2)
      encQ encLW := (snd encNM encLW).comp hpar
  have hnQ : ComputableInPolyTime (fun q : (DPPar × List (List Bool × ℕ)) × List Bool => q.1.1.1.1)
      encQ encUnary := (fst encUnary encUnary).comp hnm
  have hmQ : ComputableInPolyTime (fun q : (DPPar × List (List Bool × ℕ)) × List Bool => q.1.1.1.2)
      encQ encUnary := (snd encUnary encUnary).comp hnm
  have hlwQ : ComputableInPolyTime (fun q : (DPPar × List (List Bool × ℕ)) × List Bool => q.1.1.2.1)
      encQ (encList encUnary) := (fst (encList encUnary) (encList encBits)).comp hlwAdj
  have hadjQ : ComputableInPolyTime
      (fun q : (DPPar × List (List Bool × ℕ)) × List Bool => q.1.1.2.2)
      encQ (encList encBits) := (snd (encList encUnary) (encList encBits)).comp hlwAdj
  have hn_bin : ComputableInPolyTime (fun q : (DPPar × List (List Bool × ℕ)) × List Bool =>
      q.1.1.1.1) encQ encNat := unary_to_binary.comp hnQ
  have hcap : ComputableInPolyTime (fun q : (DPPar × List (List Bool × ℕ)) × List Bool =>
      q.1.1.1.1 * q.1.1.1.1 + 1) encQ encNat :=
    binary_add' (binary_mul' hn_bin hn_bin) (const 1)
  have hwt : ComputableInPolyTime (fun q : (DPPar × List (List Bool × ℕ)) × List Bool =>
      augWeight q.1.1.1.2 q.1.1.2.1 q.2) encQ encNat :=
    unary_to_binary.comp (polytime_augWeight_unary.comp ((hmQ.prod hlwQ).prod hSQ))
  have hvertVals : ComputableInPolyTime
      (fun q : (DPPar × List (List Bool × ℕ)) × List Bool =>
        (List.range q.1.1.1.2).flatMap fun x =>
          if q.2.getD x false then
            [q.1.1.2.1.getD x 0 +
              (compMasks q.1.1.1.2 q.1.1.2.2 (eraseMaskBit q.1.1.1.2 q.2 x)).foldl
                (fun acc C => acc + tableLookup q.1.2 C) 0]
          else [])
      encQ (encList encNat) := by
    apply flatMapWithInput (range.comp hmQ)
    have hqR : ComputableInPolyTime (fun r : ((DPPar × List (List Bool × ℕ)) × List Bool) × ℕ =>
        r.1) encR encQ := fst encQ encUnary
    have hxR : ComputableInPolyTime (fun r : ((DPPar × List (List Bool × ℕ)) × List Bool) × ℕ =>
        r.2) encR encUnary := snd encQ encUnary
    have hSx : ComputableInPolyTime (fun r : ((DPPar × List (List Bool × ℕ)) × List Bool) × ℕ =>
        r.1.2.getD r.2 false) encR encBool :=
      bitsGetDWithInput (hSQ.comp hqR) hxR false
    refine hSx.ite ?_ (const [])
    have hlw : ComputableInPolyTime (fun r : ((DPPar × List (List Bool × ℕ)) × List Bool) × ℕ =>
        r.1.1.1.2.1.getD r.2 0) encR encNat :=
      unary_to_binary.comp (listGetDWithInput (hlwQ.comp hqR) hxR 0)
    have hmR : ComputableInPolyTime (fun r : ((DPPar × List (List Bool × ℕ)) × List Bool) × ℕ =>
        r.1.1.1.1.2) encR encUnary := hmQ.comp hqR
    have hadjR : ComputableInPolyTime (fun r : ((DPPar × List (List Bool × ℕ)) × List Bool) × ℕ =>
        r.1.1.1.2.2) encR (encList encBits) := hadjQ.comp hqR
    have htabR : ComputableInPolyTime (fun r : ((DPPar × List (List Bool × ℕ)) × List Bool) × ℕ =>
        r.1.1.2) encR encTable := htabQ.comp hqR
    have hSR : ComputableInPolyTime (fun r : ((DPPar × List (List Bool × ℕ)) × List Bool) × ℕ =>
        r.1.2) encR encBits := hSQ.comp hqR
    have hcomps : ComputableInPolyTime (fun r : ((DPPar × List (List Bool × ℕ)) × List Bool) × ℕ =>
        compMasks r.1.1.1.1.2 r.1.1.1.2.2 (eraseMaskBit r.1.1.1.1.2 r.1.2 r.2))
        encR (encList encBits) := by
      have her : ComputableInPolyTime (fun r : ((DPPar × List (List Bool × ℕ)) × List Bool) × ℕ =>
          eraseMaskBit r.1.1.1.1.2 r.1.2 r.2) encR encBits := by
        simpa only [Function.comp_def] using polytime_eraseMaskBit.comp ((hmR.prod hSR).prod hxR)
      simpa only [Function.comp_def] using polytime_compMasks.comp ((hmR.prod hadjR).prod her)
    have hsum : ComputableInPolyTime (fun r : ((DPPar × List (List Bool × ℕ)) × List Bool) × ℕ =>
        (compMasks r.1.1.1.1.2 r.1.1.1.2.2 (eraseMaskBit r.1.1.1.1.2 r.1.2 r.2)).foldl
          (fun acc C => acc + tableLookup r.1.1.2 C) 0) encR encNat := by
      simpa only [Function.comp_def] using polytime_sumTableLookups.comp (htabR.prod hcomps)
    exact (binary_add' hlw hsum).cons' (const [])
  have hval := binary_add' hwt (polytime_listMin.comp (hcap.prod hvertVals))
  have hmin := polytime_binary_min.comp (hval.prod hcap)
  have hres := (hSQ.prod hmin).cons' htabQ
  convert hres using 1
  funext q
  rfl


end Papers.arxiv_2105_12093
