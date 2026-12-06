module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yosuke Mizutani, Annie Staker, Blair D.
   Sullivan, "Minimizing Congestion for Balanced Dominators", arXiv:2112.10973,
   https://arxiv.org/abs/2112.10973, DOI: https://doi.org/10.1145/3534678.3539371. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Parameterized
public import Papers.arxiv_2112_10973.BNPBFSHelpers
import CslibFrontier.Computability.Complexity.FineGrained.ExhaustiveSearch
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.BinarySizeFacts
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeBinaryPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeNatFrontends
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimePrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Fixed-Parameter Tractability of Bounded-Degree `BNP` (Theorem `thm:bnp-fpt`)

Proves Theorem `thm:bnp-fpt` (`main.tex:926-944`): in graphs of maximum degree at most `Δ`,
Balanced Neighborhood Partitioning (`BNPBoundedDeg Δ`) is fixed-parameter tractable (`FPT`)
parameterized by `k = bnpEquidistantCount x`, the number of vertices equidistant from multiple
landmarks.

## Main results

* `BNPBoundedDeg_mem_FPT`: `BNPBoundedDeg Δ ∈ Cslib.Complexity.FPT encBNPInstance
  bnpEquidistantCount`.
-/

public section

namespace Papers.arxiv_2112_10973

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-! ### Base-`2 ^ max 1 Δ` Choice Decoding and Parent Propagation -/

private def fptBase (Δ : ℕ) : ℕ := 2 ^ max 1 Δ

private theorem fptBase_pos (Δ : ℕ) : 0 < fptBase Δ := Nat.two_pow_pos _

private theorem lt_fptBase (Δ : ℕ) : Δ < fptBase Δ :=
  lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by omega) (le_max_right 1 Δ))

private def natToUnaryBounded : ℕ → ℕ → ℕ
  | 0, _ => 0
  | m + 1, x =>
    if decide (x ≤ m + 1) && decide (m + 1 ≤ x) then m + 1 else natToUnaryBounded m x

private theorem natToUnaryBounded_eq (m x : ℕ) (hx : x ≤ m) :
    natToUnaryBounded m x = x := by
  induction m with
  | zero => simp [natToUnaryBounded]; omega
  | succ m ih =>
    simp only [natToUnaryBounded, Bool.and_eq_true, decide_eq_true_eq]
    split_ifs with h
    · omega
    · exact ih (by omega)

private theorem natToUnaryBounded_le (m x : ℕ) : natToUnaryBounded m x ≤ m := by
  induction m with
  | zero => simp [natToUnaryBounded]
  | succ m ih =>
    simp only [natToUnaryBounded]
    split_ifs
    · exact le_rfl
    · exact ih.trans (Nat.le_succ m)

private theorem computableInPolyTime_natToUnaryBounded (m : ℕ) :
    ComputableInPolyTime (natToUnaryBounded m) encNat encUnary := by
  induction m with
  | zero => exact const 0
  | succ m ih =>
    change ComputableInPolyTime
      (fun x : ℕ ↦ if (decide (x ≤ m + 1) && decide (m + 1 ≤ x)) = true then m + 1
        else natToUnaryBounded m x) encNat encUnary
    have hcond : ComputableInPolyTime
        (fun x : ℕ ↦ decide (x ≤ m + 1) && decide (m + 1 ≤ x)) encNat encBool :=
      bool_and.comp ((binary_le' (id' (encIn := encNat)) (const (m + 1))).prod
        (binary_le' (const (m + 1)) (id' (encIn := encNat))))
    exact ComputableInPolyTime.ite hcond (const (m + 1)) ih

private def decodeStep (Δ : ℕ) (st : ℕ × List ℕ) : ℕ × List ℕ :=
  (st.1 / fptBase Δ, st.2 ++ [natToUnaryBounded (fptBase Δ) (st.1 % fptBase Δ)])

private def decodeChoices (Δ : ℕ) (k r : ℕ) : List ℕ :=
  ((decodeStep Δ)^[k] (r, [])).2

private theorem decodeStep_spec (Δ r : ℕ) :
    ∀ k, let st := (decodeStep Δ)^[k] (r, [])
      st.1 = r / fptBase Δ ^ k ∧ st.2.length = k ∧
      (∀ t < k, st.2.getD t 0 = (r / fptBase Δ ^ t) % fptBase Δ) ∧
      ∀ a ∈ st.2, a ≤ fptBase Δ := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨hrem, hlen, hget, hle⟩ := ih
    rw [Function.iterate_succ_apply']
    set st := (decodeStep Δ)^[k] (r, [])
    have hmod_lt : st.1 % fptBase Δ ≤ fptBase Δ := (Nat.mod_lt _ (fptBase_pos Δ)).le
    have hdig : natToUnaryBounded (fptBase Δ) (st.1 % fptBase Δ) =
        (r / fptBase Δ ^ k) % fptBase Δ := by
      rw [natToUnaryBounded_eq _ _ hmod_lt, hrem]
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [decodeStep, hrem, Nat.div_div_eq_div_mul, pow_succ]
    · simp [decodeStep, hlen]
    · intro t ht
      simp only [decodeStep]
      by_cases htk : t < k
      · rw [List.getD_eq_getElem _ _ (by simp [hlen]; omega),
          List.getElem_append_left (by omega), ← List.getD_eq_getElem _ 0 (by omega)]
        exact hget t htk
      · have hteq : t = k := by omega
        subst hteq
        rw [List.getD_eq_getElem _ _ (by simp [hlen]),
          List.getElem_append_right (by omega)]
        simp [hlen, hdig]
    · intro a ha
      simp only [decodeStep, List.mem_append, List.mem_singleton] at ha
      rcases ha with ha | rfl
      · exact hle a ha
      · exact natToUnaryBounded_le _ _

private theorem baseDigits_lt (B : ℕ) (hB : 0 < B) (cFn : ℕ → ℕ) :
    ∀ k, (∀ t < k, cFn t < B) →
      ∑ t ∈ Finset.range k, cFn t * B ^ t < B ^ k := by
  intro k hk
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, pow_succ]
    have h1 := ih fun t ht ↦ hk t (by omega)
    have h2 : cFn k + 1 ≤ B := hk k (Nat.lt_succ_self k)
    nlinarith [Nat.pow_pos hB (n := k)]

private theorem baseDigits_extract (B : ℕ) (hB : 0 < B) (cFn : ℕ → ℕ) :
    ∀ k, (∀ s < k, cFn s < B) → ∀ t < k,
      ((∑ s ∈ Finset.range k, cFn s * B ^ s) / B ^ t) % B = cFn t := by
  intro k hk
  induction k with
  | zero => intro t ht; omega
  | succ k ih =>
    intro t ht
    rw [Finset.sum_range_succ]
    by_cases htk : t < k
    · have hpow : B ^ k = B ^ t * B ^ (k - t) := by
        rw [← pow_add, Nat.add_sub_of_le (by omega)]
      have hdiv : ((∑ s ∈ Finset.range k, cFn s * B ^ s) + cFn k * B ^ k) / B ^ t =
          (∑ s ∈ Finset.range k, cFn s * B ^ s) / B ^ t + cFn k * B ^ (k - t) := by
        rw [hpow, ← mul_assoc, mul_comm (cFn k), mul_assoc,
          Nat.add_mul_div_left _ _ (Nat.pow_pos hB)]
      rw [hdiv]
      have hpow1 : B ^ (k - t) = B * B ^ (k - t - 1) := by
        conv_lhs => rw [show k - t = (k - t - 1) + 1 by omega]
        rw [pow_succ']
      rw [hpow1, ← mul_assoc, mul_comm (cFn k), mul_assoc, Nat.add_mul_mod_self_left]
      exact ih (fun s hs ↦ hk s (by omega)) t htk
    · have hteq : t = k := by omega
      subst hteq
      have hlt_lo : ∑ s ∈ Finset.range t, cFn s * B ^ s < B ^ t :=
        baseDigits_lt B hB cFn t fun s hs ↦ hk s (by omega)
      rw [Nat.add_mul_div_right _ _ (Nat.pow_pos hB),
        Nat.div_eq_of_lt hlt_lo, zero_add, Nat.mod_eq_of_lt (hk t (Nat.lt_succ_self t))]

private theorem computableInPolyTime_decodeStep (Δ : ℕ) :
    ComputableInPolyTime (decodeStep Δ)
      (encPair encNat (encList encUnary)) (encPair encNat (encList encUnary)) := by
  let encS := encPair encNat (encList encUnary)
  have h1 : ComputableInPolyTime (fun st : ℕ × List ℕ ↦ st.1) encS encNat :=
    fst encNat (encList encUnary)
  have h2 : ComputableInPolyTime (fun st : ℕ × List ℕ ↦ st.2) encS (encList encUnary) :=
    snd encNat (encList encUnary)
  have hdiv : ComputableInPolyTime (fun st : ℕ × List ℕ ↦ st.1 / fptBase Δ) encS encNat :=
    binary_div' h1 (const (fptBase Δ))
  have hmod : ComputableInPolyTime (fun st : ℕ × List ℕ ↦ st.1 % fptBase Δ) encS encNat :=
    binary_mod' h1 (const (fptBase Δ))
  have hdig := (computableInPolyTime_natToUnaryBounded (fptBase Δ)).comp hmod
  exact hdiv.prod (listAppend' h2 (cons' hdig (const [])))

private def inNbrsIdx (G : Graph) (V dL : List ℕ) (i : ℕ) : List ℕ :=
  (List.range V.length).filter fun j ↦
    G.adjBool (V.getD j 0) (V.getD i 0) && (dL.getD j 0 + 1 == dL.getD i 0)

private def propagateStep (parent a : List ℕ) : List ℕ :=
  (List.range parent.length).map fun i ↦ a.getD (parent.getD i 0) 0

private def propagateAssign (parent : List ℕ) : List ℕ :=
  (propagateStep parent)^[parent.length] (List.range parent.length)

private theorem propagateStep_shape (parent : List ℕ) (hpar : ∀ y ∈ parent, y < parent.length) :
    ∀ k, let a := (propagateStep parent)^[k] (List.range parent.length)
      a.length = parent.length ∧ ∀ x ∈ a, x < parent.length := by
  intro k
  induction k with
  | zero => exact ⟨by simp, fun x hx ↦ by simpa using hx⟩
  | succ k ih =>
    obtain ⟨hlen, hlt⟩ := ih
    rw [Function.iterate_succ_apply']
    refine ⟨by simp [propagateStep], fun x hx ↦ ?_⟩
    simp only [propagateStep, List.mem_map, List.mem_range] at hx
    obtain ⟨i, hi, rfl⟩ := hx
    have hpi : parent.getD i 0 < parent.length := by
      rw [List.getD_eq_getElem _ _ hi]; exact hpar _ (List.getElem_mem hi)
    rw [List.getD_eq_getElem _ _ (by omega)]
    exact hlt _ (List.getElem_mem _)

private theorem computableInPolyTime_propagateStep :
    ComputableInPolyTime (fun p : List ℕ × List ℕ ↦ propagateStep p.1 p.2)
      (encPair (encList encUnary) (encList encUnary)) (encList encUnary) := by
  let encP := encPair (encList encUnary) (encList encUnary)
  let encQ := encPair encP encUnary
  have hp1 : ComputableInPolyTime (fun p : List ℕ × List ℕ ↦ p.1) encP (encList encUnary) :=
    fst (encList encUnary) (encList encUnary)
  have hlen : ComputableInPolyTime (fun p : List ℕ × List ℕ ↦ p.1.length) encP encUnary :=
    (length_list encUnary).comp hp1
  have hq1 : ComputableInPolyTime (fun q : (List ℕ × List ℕ) × ℕ ↦ q.1) encQ encP :=
    fst encP encUnary
  have hi : ComputableInPolyTime (fun q : (List ℕ × List ℕ) × ℕ ↦ q.2) encQ encUnary :=
    snd encP encUnary
  have hpar := listGetDWithInput (hp1.comp hq1) hi 0
  have ha := (snd (encList encUnary) (encList encUnary)).comp hq1
  exact mapWithInput (range.comp hlen) (listGetDWithInput ha hpar 0)

/-! ### FPT Verifier and Branch-Bit Count -/

private def bnpFPTBits (Δ : ℕ) (x : BNPInstance) : ℕ :=
  if isValidCore Δ x then max 1 Δ * (equidistantIdxList x).length else 0

private def bnpBuildParent (Δ : ℕ) (x : BNPInstance) (r : ℕ) : List ℕ :=
  let V := x.graph.distinctVertices
  let dL := bfsDist x.graph (bnpDistinctLandmarks x)
  let E := equidistantIdxList x
  let choices := decodeChoices Δ E.length r
  (List.range V.length).map fun i ↦
    if dL.getD i 0 == 0 then i
    else
      let nbrs := inNbrsIdx x.graph V dL i
      if decide (i ∈ E) then
        let pos := ((List.range E.length).filter fun t ↦ E.getD t 0 == i).getD 0 0
        nbrs.getD (choices.getD pos 0) 0
      else nbrs.getD 0 0

private def bnpFPTVerify (Δ : ℕ) (p : BNPInstance × ℕ) : Bool :=
  let x := p.1
  let r := p.2
  if !isValidCore Δ x then false
  else
    let V := x.graph.distinctVertices
    let dL := bfsDist x.graph (bnpDistinctLandmarks x)
    let E := equidistantIdxList x
    let choices := decodeChoices Δ E.length r
    let choicesOk := (List.range E.length).all fun t ↦
      decide (choices.getD t 0 < (inNbrsIdx x.graph V dL (E.getD t 0)).length)
    if !choicesOk then false
    else
      let assignIdx := propagateAssign (bnpBuildParent Δ x r)
      let sqSum := (((List.range V.length).filter fun i ↦ dL.getD i 0 == 0).map fun i ↦
        let c := (assignIdx.filter fun a ↦ a == i).length
        c * c).sum
      decide (sqSum ≤ x.bound)

private theorem bnpBuildParent_lt (Δ : ℕ) (x : BNPInstance) (r : ℕ) :
    ∀ y ∈ bnpBuildParent Δ x r, y < (bnpBuildParent Δ x r).length := by
  intro y hy
  simp only [bnpBuildParent, List.length_map, List.length_range, List.mem_map,
    List.mem_range] at hy ⊢
  obtain ⟨i, hi, rfl⟩ := hy
  split_ifs with h0 hE
  · exact hi
  · set nbrs := inNbrsIdx x.graph x.graph.distinctVertices
      (bfsDist x.graph (bnpDistinctLandmarks x)) i
    set pos := ((List.range (equidistantIdxList x).length).filter fun t ↦
      (equidistantIdxList x).getD t 0 == i).getD 0 0
    set c := (decodeChoices Δ (equidistantIdxList x).length r).getD pos 0
    by_cases hc : c < nbrs.length
    · rw [List.getD_eq_getElem _ _ hc]
      have hmem := List.getElem_mem hc
      simp only [nbrs, inNbrsIdx, List.mem_filter, List.mem_range] at hmem
      exact hmem.1
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (not_lt.mp hc)]
      simp only [Option.getD_none]; omega
  · set nbrs := inNbrsIdx x.graph x.graph.distinctVertices
      (bfsDist x.graph (bnpDistinctLandmarks x)) i
    by_cases h0' : 0 < nbrs.length
    · rw [List.getD_eq_getElem _ _ h0']
      have hmem := List.getElem_mem h0'
      simp only [nbrs, inNbrsIdx, List.mem_filter, List.mem_range] at hmem
      exact hmem.1
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (not_lt.mp h0')]
      simp only [Option.getD_none]; omega

private theorem computableInPolyTime_not {α : Type} {enc : α ↪ List Bool}
    {f : α → Bool} (hf : ComputableInPolyTime f enc encBool) :
    ComputableInPolyTime (fun a ↦ !f a) enc encBool := by
  have hite : ComputableInPolyTime (fun a ↦ if f a = true then false else true) enc encBool :=
    ComputableInPolyTime.ite hf (const false) (const true)
  have heq : (fun a ↦ if f a = true then false else true) = fun a ↦ !f a :=
    funext fun a ↦ by cases f a <;> rfl
  rwa [heq] at hite

private theorem computableInPolyTime_bnpFPTBits (Δ : ℕ) :
    ComputableInPolyTime (bnpFPTBits Δ) encBNPInstance encUnary := by
  unfold bnpFPTBits
  have hElen : ComputableInPolyTime (fun x : BNPInstance ↦ (equidistantIdxList x).length)
      encBNPInstance encUnary := (length_list encUnary).comp computableInPolyTime_equidistantIdxList
  exact ComputableInPolyTime.ite (computableInPolyTime_isValidCore Δ)
    (unary_mul' (const (max 1 Δ)) hElen) (const 0)

private theorem computableInPolyTime_decodeChoices_pair (Δ : ℕ) :
    ComputableInPolyTime (fun p : BNPInstance × ℕ ↦
        decodeChoices Δ (equidistantIdxList p.1).length p.2)
      (encPair encBNPInstance encNat) (encList encUnary) := by
  let encP := encPair encBNPInstance encNat
  have hp1 : ComputableInPolyTime (fun p : BNPInstance × ℕ ↦ p.1) encP encBNPInstance :=
    fst encBNPInstance encNat
  have hp2 : ComputableInPolyTime (fun p : BNPInstance × ℕ ↦ p.2) encP encNat :=
    snd encBNPInstance encNat
  have hcnt : ComputableInPolyTime (fun p : BNPInstance × ℕ ↦ (equidistantIdxList p.1).length)
      encP encUnary :=
    ((length_list encUnary).comp computableInPolyTime_equidistantIdxList).comp hp1
  have hinit : ComputableInPolyTime (fun p : BNPInstance × ℕ ↦ (p.2, ([] : List ℕ)))
      encP (encPair encNat (encList encUnary)) := hp2.prod (const [])
  have hbound : PolyBounded (fun p : BNPInstance × ℕ ↦ (encP p).length)
      (fun p : BNPInstance × ℕ ↦ (2 * fptBase Δ + 4) * ((encP p).length + 1)) :=
    PolyBounded.of_forall_le (2 * fptBase Δ + 4) 1 fun _ ↦ by simp
  have hstates : ∀ p : BNPInstance × ℕ, ∀ i ≤ (equidistantIdxList p.1).length,
      (encPair encNat (encList encUnary) ((decodeStep Δ)^[i] (p.2, []))).length ≤
      (2 * fptBase Δ + 4) * ((encP p).length + 1) := by
    intro p i hi
    obtain ⟨hrem, hlen, _, hle⟩ := decodeStep_spec Δ p.2 i
    set st := (decodeStep Δ)^[i] (p.2, [])
    have hi_le_n : i ≤ p.1.graph.distinctVertices.length :=
      hi.trans (length_equidistantIdxList_le p.1)
    have hn_le_L : p.1.graph.distinctVertices.length ≤ (encP p).length := by
      have h1 : p.1.graph.distinctVertices.length ≤ (encGraph p.1.graph).length :=
        Graph.length_distinctVertices_le _
      have h2 := length_encGraph_le_encBNPInstance p.1
      have h3 : (encBNPInstance p.1).length ≤ (encP p).length := by
        change (encBNPInstance p.1).length ≤ (encPair encBNPInstance encNat p).length
        rw [length_encPair]; omega
      exact h1.trans (h2.trans h3)
    have hr_le_L : (encNat p.2).length ≤ (encP p).length := by
      change (encNat p.2).length ≤ (encPair encBNPInstance encNat p).length
      rw [length_encPair]; omega
    have hrem_le : (encNat st.1).length ≤ (encNat p.2).length :=
      length_encNat_mono (by rw [hrem]; exact Nat.div_le_self _ _)
    have hlist_le : (encList encUnary st.2).length ≤ i * (2 * fptBase Δ + 1) := by
      have h1 := length_encList_le encUnary st.2 (b := fptBase Δ) fun a ha ↦ by
        simp only [encUnary_apply, List.length_replicate]; exact hle a ha
      rwa [hlen] at h1
    rw [length_encPair]
    nlinarith
  have hiter := iterate hcnt hinit (computableInPolyTime_decodeStep Δ) hbound hstates
  exact (snd encNat (encList encUnary)).comp hiter

private theorem computableInPolyTime_inNbrsIdx :
    ComputableInPolyTime
      (fun q : ((Graph × List ℕ) × List ℕ) × ℕ ↦ inNbrsIdx q.1.1.1 q.1.1.2 q.1.2 q.2)
      (encPair (encPair (encPair encGraph (encList encNat)) (encList encUnary)) encUnary)
      (encList encUnary) := by
  let encA := encPair (encPair encGraph (encList encNat)) (encList encUnary)
  let encQ := encPair encA encUnary
  let encR := encPair encQ encUnary
  have hG : ComputableInPolyTime (fun q : ((Graph × List ℕ) × List ℕ) × ℕ ↦ q.1.1.1)
      encQ encGraph := ((fst encGraph (encList encNat)).comp (fst _ _)).comp (fst encA encUnary)
  have hV : ComputableInPolyTime (fun q : ((Graph × List ℕ) × List ℕ) × ℕ ↦ q.1.1.2)
      encQ (encList encNat) :=
    ((snd encGraph (encList encNat)).comp (fst _ _)).comp (fst encA encUnary)
  have hdL : ComputableInPolyTime (fun q : ((Graph × List ℕ) × List ℕ) × ℕ ↦ q.1.2)
      encQ (encList encUnary) := (snd _ (encList encUnary)).comp (fst encA encUnary)
  have hi : ComputableInPolyTime (fun q : ((Graph × List ℕ) × List ℕ) × ℕ ↦ q.2)
      encQ encUnary := snd encA encUnary
  have hn : ComputableInPolyTime (fun q : ((Graph × List ℕ) × List ℕ) × ℕ ↦ q.1.1.2.length)
      encQ encUnary := (length_list encNat).comp hV
  have hpred : ComputableInPolyTime
      (fun w : (((Graph × List ℕ) × List ℕ) × ℕ) × ℕ ↦
        w.1.1.1.1.adjBool (w.1.1.1.2.getD w.2 0) (w.1.1.1.2.getD w.1.2 0) &&
          (w.1.1.2.getD w.2 0 + 1 == w.1.1.2.getD w.1.2 0))
      encR encBool := by
    have hw1 : ComputableInPolyTime
        (fun w : (((Graph × List ℕ) × List ℕ) × ℕ) × ℕ ↦ w.1) encR encQ := fst encQ encUnary
    have hj : ComputableInPolyTime
        (fun w : (((Graph × List ℕ) × List ℕ) × ℕ) × ℕ ↦ w.2) encR encUnary := snd encQ encUnary
    have hVr := hV.comp hw1
    have hdLr := hdL.comp hw1
    have hir := hi.comp hw1
    have hadj := Graph.computableInPolyTime_adjBool_comp (hG.comp hw1)
      (listGetDWithInput hVr hj 0) (listGetDWithInput hVr hir 0)
    have hdj1 := unary_add' (listGetDWithInput hdLr hj 0) (const 1)
    exact bool_and.comp (hadj.prod (unary_beq hdj1 (listGetDWithInput hdLr hir 0)))
  exact filterWithInput (range.comp hn) hpred

private theorem computableInPolyTime_bnpBuildParent_pos :
    ComputableInPolyTime
      (fun q : (BNPInstance × ℕ) × ℕ ↦
        ((List.range (equidistantIdxList q.1.1).length).filter fun t ↦
          (equidistantIdxList q.1.1).getD t 0 == q.2).getD 0 0)
      (encPair (encPair encBNPInstance encNat) encUnary) encUnary := by
  let encP := encPair encBNPInstance encNat
  let encQ := encPair encP encUnary
  let encR := encPair encQ encUnary
  have hEq : ComputableInPolyTime (fun q : (BNPInstance × ℕ) × ℕ ↦ equidistantIdxList q.1.1)
      encQ (encList encUnary) :=
    (computableInPolyTime_equidistantIdxList.comp (fst encBNPInstance encNat)).comp
      (fst encP encUnary)
  have hi : ComputableInPolyTime (fun q : (BNPInstance × ℕ) × ℕ ↦ q.2) encQ encUnary :=
    snd encP encUnary
  have hElen : ComputableInPolyTime
      (fun q : (BNPInstance × ℕ) × ℕ ↦ (equidistantIdxList q.1.1).length) encQ encUnary :=
    (length_list encUnary).comp hEq
  have htest : ComputableInPolyTime
      (fun w : ((BNPInstance × ℕ) × ℕ) × ℕ ↦
        (equidistantIdxList w.1.1.1).getD w.2 0 == w.1.2) encR encBool :=
    unary_beq (listGetDWithInput (hEq.comp (fst encQ encUnary)) (snd encQ encUnary) 0)
      (hi.comp (fst encQ encUnary))
  exact listGetDWithInput (filterWithInput (range.comp hElen) htest) (const 0) 0

private theorem computableInPolyTime_bnpBuildParent_body (Δ : ℕ) :
    ComputableInPolyTime
      (fun q : (BNPInstance × ℕ) × ℕ ↦
        let V := q.1.1.graph.distinctVertices
        let dL := bfsDist q.1.1.graph (bnpDistinctLandmarks q.1.1)
        let E := equidistantIdxList q.1.1
        let choices := decodeChoices Δ E.length q.1.2
        if dL.getD q.2 0 == 0 then q.2
        else
          let nbrs := inNbrsIdx q.1.1.graph V dL q.2
          if decide (q.2 ∈ E) then
            let pos := ((List.range E.length).filter fun t ↦ E.getD t 0 == q.2).getD 0 0
            nbrs.getD (choices.getD pos 0) 0
          else nbrs.getD 0 0)
      (encPair (encPair encBNPInstance encNat) encUnary) encUnary := by
  let encP := encPair encBNPInstance encNat
  let encQ := encPair encP encUnary
  have hq1 : ComputableInPolyTime (fun q : (BNPInstance × ℕ) × ℕ ↦ q.1) encQ encP :=
    fst encP encUnary
  have hx : ComputableInPolyTime (fun q : (BNPInstance × ℕ) × ℕ ↦ q.1.1) encQ encBNPInstance :=
    (fst encBNPInstance encNat).comp hq1
  have hi : ComputableInPolyTime (fun q : (BNPInstance × ℕ) × ℕ ↦ q.2) encQ encUnary :=
    snd encP encUnary
  have hGq : ComputableInPolyTime (fun q : (BNPInstance × ℕ) × ℕ ↦ q.1.1.graph) encQ encGraph :=
    computableInPolyTime_bnpGraph.comp hx
  have hVq : ComputableInPolyTime
      (fun q : (BNPInstance × ℕ) × ℕ ↦ q.1.1.graph.distinctVertices) encQ (encList encNat) :=
    Graph.computableInPolyTime_distinctVertices.comp hGq
  have hdLq : ComputableInPolyTime
      (fun q : (BNPInstance × ℕ) × ℕ ↦ bfsDist q.1.1.graph (bnpDistinctLandmarks q.1.1))
      encQ (encList encUnary) := by
    simpa only [Function.comp_def] using
      computableInPolyTime_bfsDist.comp
        (hGq.prod (computableInPolyTime_bnpDistinctLandmarks.comp hx))
  have hEq : ComputableInPolyTime (fun q : (BNPInstance × ℕ) × ℕ ↦ equidistantIdxList q.1.1)
      encQ (encList encUnary) := by
    simpa only [Function.comp_def] using computableInPolyTime_equidistantIdxList.comp hx
  have hchq : ComputableInPolyTime
      (fun q : (BNPInstance × ℕ) × ℕ ↦ decodeChoices Δ (equidistantIdxList q.1.1).length q.1.2)
      encQ (encList encUnary) := by
    simpa only [Function.comp_def] using (computableInPolyTime_decodeChoices_pair Δ).comp hq1
  have hd0 := unary_beq (listGetDWithInput hdLq hi 0) (const 0)
  have hnbrs : ComputableInPolyTime
      (fun q : (BNPInstance × ℕ) × ℕ ↦
        inNbrsIdx q.1.1.graph q.1.1.graph.distinctVertices
          (bfsDist q.1.1.graph (bnpDistinctLandmarks q.1.1)) q.2)
      encQ (encList encUnary) := by
    simpa only [Function.comp_def] using
      computableInPolyTime_inNbrsIdx.comp (((hGq.prod hVq).prod hdLq).prod hi)
  have hmemE := decide_mem hEq hi
  have hpickE := listGetDWithInput hnbrs
    (listGetDWithInput hchq computableInPolyTime_bnpBuildParent_pos 0) 0
  have hpick0 := listGetDWithInput hnbrs (const 0) 0
  exact ComputableInPolyTime.ite hd0 hi (ComputableInPolyTime.ite hmemE hpickE hpick0)

private theorem computableInPolyTime_bnpBuildParent (Δ : ℕ) :
    ComputableInPolyTime (fun p : BNPInstance × ℕ ↦ bnpBuildParent Δ p.1 p.2)
      (encPair encBNPInstance encNat) (encList encUnary) := by
  have hn : ComputableInPolyTime
      (fun p : BNPInstance × ℕ ↦ p.1.graph.distinctVertices.length)
      (encPair encBNPInstance encNat) encUnary :=
    (length_list encNat).comp
      (Graph.computableInPolyTime_distinctVertices.comp
        (computableInPolyTime_bnpGraph.comp (fst encBNPInstance encNat)))
  exact mapWithInput (range.comp hn) (computableInPolyTime_bnpBuildParent_body Δ)

private theorem computableInPolyTime_bnpFPTVerify_choicesNotOk (Δ : ℕ) :
    ComputableInPolyTime
      (fun p : BNPInstance × ℕ ↦
        !((List.range (equidistantIdxList p.1).length).all fun t ↦
          decide ((decodeChoices Δ (equidistantIdxList p.1).length p.2).getD t 0 <
            (inNbrsIdx p.1.graph p.1.graph.distinctVertices
              (bfsDist p.1.graph (bnpDistinctLandmarks p.1))
              ((equidistantIdxList p.1).getD t 0)).length)))
      (encPair encBNPInstance encNat) encBool := by
  let encP := encPair encBNPInstance encNat
  let encQ := encPair encP encUnary
  have hp1 : ComputableInPolyTime (fun p : BNPInstance × ℕ ↦ p.1) encP encBNPInstance :=
    fst encBNPInstance encNat
  have hElen : ComputableInPolyTime (fun p : BNPInstance × ℕ ↦ (equidistantIdxList p.1).length)
      encP encUnary :=
    ((length_list encUnary).comp computableInPolyTime_equidistantIdxList).comp hp1
  have hq1 : ComputableInPolyTime (fun q : (BNPInstance × ℕ) × ℕ ↦ q.1) encQ encP :=
    fst encP encUnary
  have hx : ComputableInPolyTime (fun q : (BNPInstance × ℕ) × ℕ ↦ q.1.1) encQ encBNPInstance :=
    hp1.comp hq1
  have ht : ComputableInPolyTime (fun q : (BNPInstance × ℕ) × ℕ ↦ q.2) encQ encUnary :=
    snd encP encUnary
  have hGq := computableInPolyTime_bnpGraph.comp hx
  have hVq := Graph.computableInPolyTime_distinctVertices.comp hGq
  have hdLq : ComputableInPolyTime
      (fun q : (BNPInstance × ℕ) × ℕ ↦ bfsDist q.1.1.graph (bnpDistinctLandmarks q.1.1))
      encQ (encList encUnary) := by
    simpa only [Function.comp_def] using
      computableInPolyTime_bfsDist.comp
        (hGq.prod (computableInPolyTime_bnpDistinctLandmarks.comp hx))
  have hchq : ComputableInPolyTime
      (fun q : (BNPInstance × ℕ) × ℕ ↦ decodeChoices Δ (equidistantIdxList q.1.1).length q.1.2)
      encQ (encList encUnary) := by
    simpa only [Function.comp_def] using (computableInPolyTime_decodeChoices_pair Δ).comp hq1
  have hEq : ComputableInPolyTime (fun q : (BNPInstance × ℕ) × ℕ ↦ equidistantIdxList q.1.1)
      encQ (encList encUnary) := by
    simpa only [Function.comp_def] using computableInPolyTime_equidistantIdxList.comp hx
  have hct := listGetDWithInput hchq ht 0
  have hEt := listGetDWithInput hEq ht 0
  have hnbrs : ComputableInPolyTime
      (fun q : (BNPInstance × ℕ) × ℕ ↦
        inNbrsIdx q.1.1.graph q.1.1.graph.distinctVertices
          (bfsDist q.1.1.graph (bnpDistinctLandmarks q.1.1))
          ((equidistantIdxList q.1.1).getD q.2 0))
      encQ (encList encUnary) := by
    simpa only [Function.comp_def] using
      computableInPolyTime_inNbrsIdx.comp (((hGq.prod hVq).prod hdLq).prod hEt)
  simpa only [Function.comp_def] using
    computableInPolyTime_not
      (allWithInput (range.comp hElen) (unary_lt' hct ((length_list encUnary).comp hnbrs)))

private theorem computableInPolyTime_bnpFPTVerify_assign (Δ : ℕ) :
    ComputableInPolyTime
      (fun p : BNPInstance × ℕ ↦ propagateAssign (bnpBuildParent Δ p.1 p.2))
      (encPair encBNPInstance encNat) (encList encUnary) := by
  let encP := encPair encBNPInstance encNat
  have hpar := computableInPolyTime_bnpBuildParent Δ
  have hpar_len : ComputableInPolyTime
      (fun p : BNPInstance × ℕ ↦ (bnpBuildParent Δ p.1 p.2).length) encP encUnary :=
    (length_list encUnary).comp hpar
  have hbound : PolyBounded (fun p : BNPInstance × ℕ ↦ (encP p).length)
      (fun p : BNPInstance × ℕ ↦ 3 * ((encP p).length + 1) ^ 2) :=
    PolyBounded.of_forall_le 3 2 fun _ ↦ le_rfl
  have hstates : ∀ p : BNPInstance × ℕ, ∀ i ≤ (bnpBuildParent Δ p.1 p.2).length,
      (encList encUnary ((propagateStep (bnpBuildParent Δ p.1 p.2))^[i]
        (List.range (bnpBuildParent Δ p.1 p.2).length))).length ≤
      3 * ((encP p).length + 1) ^ 2 := by
    intro p i _
    obtain ⟨hlen, hlt⟩ := propagateStep_shape (bnpBuildParent Δ p.1 p.2)
      (bnpBuildParent_lt Δ p.1 p.2) i
    set n := (bnpBuildParent Δ p.1 p.2).length
    have hn_eq : n = p.1.graph.distinctVertices.length := by simp [n, bnpBuildParent]
    have hn_le_L : n ≤ (encP p).length := by
      rw [hn_eq]
      have h1 := Graph.length_distinctVertices_le p.1.graph
      have h2 := length_encGraph_le_encBNPInstance p.1
      have h3 : (encBNPInstance p.1).length ≤ (encP p).length := by
        change (encBNPInstance p.1).length ≤ (encPair encBNPInstance encNat p).length
        rw [length_encPair]; omega
      exact h1.trans (h2.trans h3)
    have hlist := length_encList_le encUnary
      ((propagateStep (bnpBuildParent Δ p.1 p.2))^[i] (List.range n)) (b := n) fun a ha ↦ by
        simp only [encUnary_apply, List.length_replicate]; exact (hlt a ha).le
    rw [hlen] at hlist
    nlinarith
  exact iterateWith hpar hpar_len (range.comp hpar_len) computableInPolyTime_propagateStep
    hbound hstates

private theorem computableInPolyTime_bnpFPTVerify_Lidx :
    ComputableInPolyTime
      (fun p : BNPInstance × ℕ ↦
        (List.range p.1.graph.distinctVertices.length).filter fun i ↦
          (bfsDist p.1.graph (bnpDistinctLandmarks p.1)).getD i 0 == 0)
      (encPair encBNPInstance encNat) (encList encUnary) := by
  let encP := encPair encBNPInstance encNat
  have hp1 : ComputableInPolyTime (fun p : BNPInstance × ℕ ↦ p.1) encP encBNPInstance :=
    fst encBNPInstance encNat
  have hG : ComputableInPolyTime (fun p : BNPInstance × ℕ ↦ p.1.graph) encP encGraph :=
    computableInPolyTime_bnpGraph.comp hp1
  have hn : ComputableInPolyTime (fun p : BNPInstance × ℕ ↦ p.1.graph.distinctVertices.length)
      encP encUnary :=
    (length_list encNat).comp (Graph.computableInPolyTime_distinctVertices.comp hG)
  have hdL : ComputableInPolyTime
      (fun p : BNPInstance × ℕ ↦ bfsDist p.1.graph (bnpDistinctLandmarks p.1))
      encP (encList encUnary) := by
    simpa only [Function.comp_def] using
      computableInPolyTime_bfsDist.comp
        (hG.prod (computableInPolyTime_bnpDistinctLandmarks.comp hp1))
  have hdLq : ComputableInPolyTime
      (fun q : (BNPInstance × ℕ) × ℕ ↦ bfsDist q.1.1.graph (bnpDistinctLandmarks q.1.1))
      (encPair encP encUnary) (encList encUnary) := by
    simpa only [Function.comp_def] using hdL.comp (fst encP encUnary)
  have hbeq0 : ComputableInPolyTime
      (fun q : (BNPInstance × ℕ) × ℕ ↦
        (bfsDist q.1.1.graph (bnpDistinctLandmarks q.1.1)).getD q.2 0 == 0)
      (encPair encP encUnary) encBool :=
    unary_beq (listGetDWithInput hdLq (snd encP encUnary) 0) (const 0)
  simpa only [Function.comp_def] using filterWithInput
    (test := fun (p : BNPInstance × ℕ) (i : ℕ) ↦
      (bfsDist p.1.graph (bnpDistinctLandmarks p.1)).getD i 0 == 0)
    (range.comp hn) hbeq0

private theorem computableInPolyTime_bnpFPTVerify_pieceSq (Δ : ℕ) :
    ComputableInPolyTime
      (fun q : (BNPInstance × ℕ) × ℕ ↦
        let c := ((propagateAssign (bnpBuildParent Δ q.1.1 q.1.2)).filter fun a ↦ a == q.2).length
        c * c)
      (encPair (encPair encBNPInstance encNat) encUnary) encNat := by
  let encP := encPair encBNPInstance encNat
  let encQ := encPair encP encUnary
  have hq1 : ComputableInPolyTime (fun q : (BNPInstance × ℕ) × ℕ ↦ q.1) encQ encP :=
    fst encP encUnary
  have hi : ComputableInPolyTime (fun q : (BNPInstance × ℕ) × ℕ ↦ q.2) encQ encUnary :=
    snd encP encUnary
  have hassq : ComputableInPolyTime
      (fun q : (BNPInstance × ℕ) × ℕ ↦ propagateAssign (bnpBuildParent Δ q.1.1 q.1.2))
      encQ (encList encUnary) := by
    simpa only [Function.comp_def] using (computableInPolyTime_bnpFPTVerify_assign Δ).comp hq1
  have hfilt : ComputableInPolyTime
      (fun q : (BNPInstance × ℕ) × ℕ ↦
        (propagateAssign (bnpBuildParent Δ q.1.1 q.1.2)).filter fun a ↦ a == q.2)
      encQ (encList encUnary) := by
    have htest : ComputableInPolyTime
        (fun w : ((BNPInstance × ℕ) × ℕ) × ℕ ↦ w.2 == w.1.2)
        (encPair encQ encUnary) encBool := by
      simpa only [Function.comp_def] using
        unary_beq (snd encQ encUnary) (hi.comp (fst encQ encUnary))
    exact filterWithInput
      (test := fun (q : (BNPInstance × ℕ) × ℕ) (a : ℕ) ↦ a == q.2) hassq htest
  have hcnt_b : ComputableInPolyTime
      (fun q : (BNPInstance × ℕ) × ℕ ↦
        ((propagateAssign (bnpBuildParent Δ q.1.1 q.1.2)).filter fun a ↦ a == q.2).length)
      encQ encNat := by
    simpa only [Function.comp_def] using unary_to_binary.comp ((length_list encUnary).comp hfilt)
  exact binary_mul' hcnt_b hcnt_b

private theorem computableInPolyTime_bnpFPTVerify_sqCheck (Δ : ℕ) :
    ComputableInPolyTime
      (fun p : BNPInstance × ℕ ↦
        decide ((((List.range p.1.graph.distinctVertices.length).filter fun i ↦
          (bfsDist p.1.graph (bnpDistinctLandmarks p.1)).getD i 0 == 0).map fun i ↦
            let c := ((propagateAssign (bnpBuildParent Δ p.1 p.2)).filter fun a ↦ a == i).length
            c * c).sum ≤ p.1.bound))
      (encPair encBNPInstance encNat) encBool := by
  have hsqList := mapWithInput
    (f := fun (p : BNPInstance × ℕ) (i : ℕ) ↦
      let c := ((propagateAssign (bnpBuildParent Δ p.1 p.2)).filter fun a ↦ a == i).length
      c * c)
    computableInPolyTime_bnpFPTVerify_Lidx (computableInPolyTime_bnpFPTVerify_pieceSq Δ)
  have hbound : ComputableInPolyTime (fun p : BNPInstance × ℕ ↦ p.1.bound)
      (encPair encBNPInstance encNat) encNat := by
    simpa only [Function.comp_def] using
      computableInPolyTime_bnpBound.comp (fst encBNPInstance encNat)
  simpa only [Function.comp_def] using binary_le' (binary_sum.comp hsqList) hbound

private theorem computableInPolyTime_bnpFPTVerify (Δ : ℕ) :
    ComputableInPolyTime (bnpFPTVerify Δ) (encPair encBNPInstance encNat) encBool := by
  have hvalid := computableInPolyTime_not
    ((computableInPolyTime_isValidCore Δ).comp (fst encBNPInstance encNat))
  unfold bnpFPTVerify
  exact ComputableInPolyTime.ite hvalid (const false)
    (ComputableInPolyTime.ite (computableInPolyTime_bnpFPTVerify_choicesNotOk Δ) (const false)
      (computableInPolyTime_bnpFPTVerify_sqCheck Δ))

/-! ### Correctness of the FPT Exhaustive-Search Verifier -/

private theorem filter_range_unique_pos {E : List ℕ} (hnd : E.Nodup) {t0 : ℕ}
    (ht0 : t0 < E.length) :
    ((List.range E.length).filter fun t ↦ E.getD t 0 == E[t0]).getD 0 0 = t0 := by
  have hfilt : ((List.range E.length).filter fun t ↦ E.getD t 0 == E[t0]) = [t0] := by
    have hnodup_f : ((List.range E.length).filter fun t ↦ E.getD t 0 == E[t0]).Nodup :=
      List.nodup_range.filter _
    have hmem_f : ∀ t, t ∈ ((List.range E.length).filter fun t ↦ E.getD t 0 == E[t0]) ↔
        t = t0 := by
      intro t
      simp only [List.mem_filter, List.mem_range, beq_iff_eq]
      constructor
      · rintro ⟨ht, hEt⟩
        rw [List.getD_eq_getElem _ _ ht] at hEt
        exact (List.Nodup.getElem_inj_iff hnd).mp hEt
      · rintro rfl
        exact ⟨ht0, List.getD_eq_getElem _ _ ht0⟩
    cases hl : ((List.range E.length).filter fun t ↦ E.getD t 0 == E[t0]) with
    | nil => exact absurd ((hmem_f t0).mpr rfl) (by rw [hl]; simp)
    | cons a rest =>
      have ha : a = t0 := (hmem_f a).mp (by rw [hl]; simp)
      subst ha
      cases rest with
      | nil => rfl
      | cons b _ =>
        have hb : b = a := (hmem_f b).mp (by rw [hl]; simp)
        rw [hl] at hnodup_f
        simp [hb] at hnodup_f
  rw [hfilt]; rfl

private theorem sqSum_eq_pieceSquareSum (x : BNPInstance)
    (hLset : IsLandmarkSet x.graph.induced (bnpLandmarkFinset x))
    (assignIdx : List ℕ) (hlen : assignIdx.length = x.graph.distinctVertices.length)
    (assign : {u // u ∈ x.graph.vertices} → {u // u ∈ x.graph.vertices})
    (hmatch : ∀ i (hi : i < x.graph.distinctVertices.length),
      assignIdx.getD i 0 = (x.graph.vertexEquiv.symm (assign (x.graph.vertexEquiv ⟨i, hi⟩))).1) :
    (((List.range x.graph.distinctVertices.length).filter fun i ↦
      (bfsDist x.graph (bnpDistinctLandmarks x)).getD i 0 == 0).map fun i ↦
        let c := (assignIdx.filter fun a ↦ a == i).length
        c * c).sum = pieceSquareSum (bnpLandmarkFinset x) assign := by
  classical
  set n := x.graph.distinctVertices.length
  set dL := bfsDist x.graph (bnpDistinctLandmarks x)
  have hLsub : (Finset.univ.filter fun v : {u // u ∈ x.graph.vertices} ↦
      v.1 ∈ bnpDistinctLandmarks x) = bnpLandmarkFinset x := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_bnpDistinctLandmarks,
      mem_bnpLandmarkFinset]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, v.2⟩⟩
  have hdL_eq_nat : ∀ i (hi : i < n),
      dL.getD i 0 = natDistToLandmarks x.graph.induced (bnpLandmarkFinset x)
        (x.graph.vertexEquiv ⟨i, hi⟩) := by
    intro i hi
    have hsp := bfsDist_spec x.graph (bnpDistinctLandmarks x) i hi
    rw [hLsub] at hsp
    have heq := hsp.2 (hsp.1.mpr (distToLandmarks_ne_top hLset _))
    rw [← coe_natDistToLandmarks hLset] at heq
    exact_mod_cast heq
  rw [pieceSquareSum_eq_sum]
  have hnd_L : ((List.range n).filter fun i ↦ dL.getD i 0 == 0).Nodup :=
    List.nodup_range.filter _
  rw [← List.sum_toFinset _ hnd_L]
  refine Finset.sum_bij (fun i hi ↦ x.graph.vertexEquiv ⟨i, by
      simp only [List.mem_toFinset, List.mem_filter, List.mem_range] at hi; exact hi.1⟩)
    (fun i hi ↦ ?_) (fun _ _ _ _ h ↦ congrArg Fin.val (x.graph.vertexEquiv.injective h))
    (fun u hu ↦ ?_) (fun i hi ↦ ?_)
  · simp only [List.mem_toFinset, List.mem_filter, List.mem_range, beq_iff_eq] at hi
    rw [← natDistToLandmarks_eq_zero_iff hLset, ← hdL_eq_nat i hi.1, hi.2]
  · let iFin := x.graph.vertexEquiv.symm u
    refine ⟨iFin.1, ?_, x.graph.vertexEquiv.apply_symm_apply u⟩
    simp only [List.mem_toFinset, List.mem_filter, List.mem_range, beq_iff_eq]
    refine ⟨iFin.2, ?_⟩
    rw [hdL_eq_nat iFin.1 iFin.2, x.graph.vertexEquiv.apply_symm_apply u,
      (natDistToLandmarks_eq_zero_iff hLset).mpr hu]
  · simp only [List.mem_toFinset, List.mem_filter, List.mem_range, beq_iff_eq] at hi
    have hcnt_eq : (assignIdx.filter fun a ↦ a == i).length =
        (piece assign (x.graph.vertexEquiv ⟨i, hi.1⟩)).card := by
      have hidx_cnt : (assignIdx.filter fun a ↦ a == i).length =
          ((List.range n).filter fun k ↦ assignIdx.getD k 0 == i).length := by
        have hmap : assignIdx = (List.range n).map fun k ↦ assignIdx.getD k 0 := by
          apply List.ext_getElem (by simp [hlen, n])
          intro k hk1 _
          rw [List.getElem_map, List.getElem_range, List.getD_eq_getElem _ _ hk1]
        conv_lhs => rw [hmap, List.filter_map, List.length_map]
        rfl
      rw [hidx_cnt]
      have hnd_f : ((List.range n).filter fun k ↦ assignIdx.getD k 0 == i).Nodup :=
        List.nodup_range.filter _
      rw [← List.toFinset_card_of_nodup hnd_f]
      refine Finset.card_bij (fun k hk ↦ x.graph.vertexEquiv ⟨k, by
          simp only [List.mem_toFinset, List.mem_filter, List.mem_range] at hk; exact hk.1⟩)
        (fun k hk ↦ ?_) (fun _ _ _ _ h ↦ congrArg Fin.val (x.graph.vertexEquiv.injective h))
        (fun v hv ↦ ?_)
      · simp only [List.mem_toFinset, List.mem_filter, List.mem_range, beq_iff_eq] at hk
        rw [mem_piece, hmatch k hk.1] at *
        exact (Equiv.symm_apply_eq _).mp (Fin.ext hk.2)
      · let kFin := x.graph.vertexEquiv.symm v
        refine ⟨kFin.1, ?_, x.graph.vertexEquiv.apply_symm_apply v⟩
        simp only [List.mem_toFinset, List.mem_filter, List.mem_range, beq_iff_eq]
        refine ⟨kFin.2, ?_⟩
        rw [hmatch kFin.1 kFin.2, x.graph.vertexEquiv.apply_symm_apply v,
          mem_piece.mp hv, Equiv.symm_apply_apply]
    rw [sq, hcnt_eq]

private theorem mem_BNPBoundedDeg_iff_exists_verify (Δ : ℕ) (x : BNPInstance) :
    x ∈ BNPBoundedDeg Δ ↔
      ∃ r < 2 ^ bnpFPTBits Δ x, bnpFPTVerify Δ (x, r) = true := by
  classical
  set V := x.graph.distinctVertices
  set n := V.length
  set L := bnpDistinctLandmarks x
  set dL := bfsDist x.graph L
  set E := equidistantIdxList x
  have hLsub : (Finset.univ.filter fun v : {u // u ∈ x.graph.vertices} ↦ v.1 ∈ L) =
      bnpLandmarkFinset x := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, L, mem_bnpDistinctLandmarks,
      mem_bnpLandmarkFinset]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, v.2⟩⟩
  have hdL_eq_nat : ∀ (hLset : IsLandmarkSet x.graph.induced (bnpLandmarkFinset x))
      (i : ℕ) (hi : i < n),
      dL.getD i 0 = natDistToLandmarks x.graph.induced (bnpLandmarkFinset x)
        (x.graph.vertexEquiv ⟨i, hi⟩) := by
    intro hLset i hi
    have hsp := bfsDist_spec x.graph L i hi
    rw [hLsub] at hsp
    have heq := hsp.2 (hsp.1.mpr (distToLandmarks_ne_top hLset _))
    rw [← coe_natDistToLandmarks hLset] at heq
    exact_mod_cast heq
  have hinNbrs_iff : ∀ (hLset : IsLandmarkSet x.graph.induced (bnpLandmarkFinset x))
      (i : ℕ) (hi : i < n) (j : ℕ),
      j ∈ inNbrsIdx x.graph V dL i ↔
        ∃ hj : j < n, neighborhoodKernelAdj x.graph.induced (bnpLandmarkFinset x)
          (x.graph.vertexEquiv ⟨j, hj⟩) (x.graph.vertexEquiv ⟨i, hi⟩) := by
    intro hLset i hi j
    simp only [inNbrsIdx, List.mem_filter, List.mem_range, Bool.and_eq_true, beq_iff_eq]
    constructor
    · rintro ⟨hj, hadjB, hdeq⟩
      refine ⟨hj, neighborhoodKernelAdj_iff.mpr ⟨?_, ?_⟩⟩
      · rw [Graph.induced_adj, ← Graph.adjBool_eq_true_iff, x.graph.vertexEquiv_apply,
          x.graph.vertexEquiv_apply]
        exact hadjB
      · rw [← coe_natDistToLandmarks hLset, ← coe_natDistToLandmarks hLset,
          ← hdL_eq_nat hLset j hj, ← hdL_eq_nat hLset i hi]
        exact_mod_cast hdeq
    · rintro ⟨hj, hk⟩
      rw [neighborhoodKernelAdj_iff] at hk
      refine ⟨hj, ?_, ?_⟩
      · rw [Graph.adjBool_eq_true_iff, ← x.graph.vertexEquiv_apply ⟨j, hj⟩,
          ← x.graph.vertexEquiv_apply ⟨i, hi⟩, ← Graph.induced_adj]
        exact hk.1
      · have h1 := hk.2
        rw [← coe_natDistToLandmarks hLset, ← coe_natDistToLandmarks hLset,
          ← hdL_eq_nat hLset j hj, ← hdL_eq_nat hLset i hi] at h1
        exact_mod_cast h1
  constructor
  · -- Forward: `x ∈ BNPBoundedDeg Δ → ∃ r < 2 ^ bnpFPTBits Δ x, bnpFPTVerify Δ (x, r) = true`.
    intro hx
    rw [mem_BNPBoundedDeg_iff, mem_BNP_iff] at hx
    obtain ⟨⟨hneV, hLmem, hLne, hLset, assign, hpart, hsq⟩, hmax⟩ := hx
    have hcore : isValidCore Δ x = true :=
      (isValidCore_iff Δ x).mpr ⟨hneV, hLmem, hLne, hLset, hmax⟩
    have hkern := (isNeighborhoodPartition_iff_kernelInNeighbor hLset).mp hpart
    obtain ⟨hE_mem, _⟩ := equidistantIdxList_spec x hLset
    have hE_nodup : E.Nodup := nodup_equidistantIdxList x
    have hex_c : ∀ t (ht : t < E.length),
        ∃ c < (inNbrsIdx x.graph V dL (E.getD t 0)).length,
          ∀ hi : E.getD t 0 < n, ∀ hj : (inNbrsIdx x.graph V dL (E.getD t 0)).getD c 0 < n,
            assign (x.graph.vertexEquiv ⟨(inNbrsIdx x.graph V dL (E.getD t 0)).getD c 0, hj⟩) =
              assign (x.graph.vertexEquiv ⟨E.getD t 0, hi⟩) := by
      intro t ht
      have hEt_mem : E.getD t 0 ∈ E := by
        rw [List.getD_eq_getElem _ _ ht]; exact List.getElem_mem ht
      obtain ⟨hi, heqV⟩ := (hE_mem _).mp hEt_mem
      set vi := x.graph.vertexEquiv ⟨E.getD t 0, hi⟩
      have hvi_notL : vi ∉ bnpLandmarkFinset x := by
        intro hviL
        have hsub : ((bnpLandmarkFinset x).filter fun l ↦
            x.graph.induced.edist vi l =
              distToLandmarks x.graph.induced (bnpLandmarkFinset x) vi) ⊆ {vi} := by
          intro l hl
          rw [Finset.mem_filter] at hl
          rw [distToLandmarks_eq_zero_iff.mpr hviL, SimpleGraph.edist_eq_zero_iff] at hl
          exact Finset.mem_singleton.mpr hl.2.symm
        have hle1 : ((bnpLandmarkFinset x).filter fun l ↦
            x.graph.induced.edist vi l =
              distToLandmarks x.graph.induced (bnpLandmarkFinset x) vi).card ≤ 1 :=
          (Finset.card_le_card hsub).trans (by simp)
        have hge2 := mem_equidistantVerts.mp heqV
        omega
      obtain ⟨w, hkw, hw_eq⟩ := hkern.2.2 vi hvi_notL
      let jFin := x.graph.vertexEquiv.symm w
      have hw_eq' : x.graph.vertexEquiv jFin = w := x.graph.vertexEquiv.apply_symm_apply w
      have hj_in : jFin.1 ∈ inNbrsIdx x.graph V dL (E.getD t 0) :=
        (hinNbrs_iff hLset (E.getD t 0) hi jFin.1).mpr ⟨jFin.2, by rw [hw_eq']; exact hkw⟩
      obtain ⟨c, hc, hce⟩ := List.getElem_of_mem hj_in
      refine ⟨c, hc, fun hi' hj' ↦ ?_⟩
      have hget : (inNbrsIdx x.graph V dL (E.getD t 0)).getD c 0 = jFin.1 := by
        rw [List.getD_eq_getElem _ _ hc, hce]
      have hsub_eq : (⟨(inNbrsIdx x.graph V dL (E.getD t 0)).getD c 0, hj'⟩ :
          Fin x.graph.distinctVertices.length) = jFin := Fin.ext hget
      rw [hsub_eq, hw_eq', hw_eq]
    let cFn (t : ℕ) : ℕ := if ht : t < E.length then Classical.choose (hex_c t ht) else 0
    have hcFn_lt_nbrs : ∀ t (ht : t < E.length),
        cFn t < (inNbrsIdx x.graph V dL (E.getD t 0)).length := fun t ht ↦ by
      simp only [cFn, ht, ↓reduceDIte]
      exact (Classical.choose_spec (hex_c t ht)).1
    have hnbrs_le_Δ : ∀ i (hi : i < n), (inNbrsIdx x.graph V dL i).length ≤ Δ := by
      intro i hi
      have hnd : (inNbrsIdx x.graph V dL i).Nodup := List.nodup_range.filter _
      rw [← List.toFinset_card_of_nodup hnd]
      have hsub : (inNbrsIdx x.graph V dL i).toFinset.card ≤
          (x.graph.induced.neighborFinset (x.graph.vertexEquiv ⟨i, hi⟩)).card := by
        refine Finset.card_le_card_of_injOn
          (fun j ↦ if hj : j < n then x.graph.vertexEquiv ⟨j, hj⟩
            else x.graph.vertexEquiv ⟨i, hi⟩)
          (fun j hj ↦ ?_) (fun j1 hj1 j2 hj2 heq ↦ ?_)
        · obtain ⟨hjlt, hkj⟩ := (hinNbrs_iff hLset i hi j).mp (List.mem_toFinset.mp hj)
          simp only [hjlt, ↓reduceDIte, Finset.mem_coe, SimpleGraph.mem_neighborFinset]
          exact (neighborhoodKernelAdj_iff.mp hkj).1.symm
        · have h1 := ((hinNbrs_iff hLset i hi j1).mp (List.mem_toFinset.mp hj1)).1
          have h2 := ((hinNbrs_iff hLset i hi j2).mp (List.mem_toFinset.mp hj2)).1
          simp only [h1, h2, ↓reduceDIte] at heq
          exact congrArg Fin.val (x.graph.vertexEquiv.injective heq)
      rw [SimpleGraph.card_neighborFinset_eq_degree] at hsub
      exact hsub.trans ((degree_le_maxDegree x.graph.induced _).trans hmax)
    have hcFn_lt_B : ∀ t < E.length, cFn t < fptBase Δ := fun t ht ↦ by
      have hi := ((hE_mem (E.getD t 0)).mp
        (by rw [List.getD_eq_getElem _ _ ht]; exact List.getElem_mem ht)).1
      exact (hcFn_lt_nbrs t ht).trans_le ((hnbrs_le_Δ _ hi).trans (lt_fptBase Δ).le)
    let r : ℕ := ∑ t ∈ Finset.range E.length, cFn t * fptBase Δ ^ t
    have hr_lt : r < fptBase Δ ^ E.length :=
      baseDigits_lt (fptBase Δ) (fptBase_pos Δ) cFn _ hcFn_lt_B
    have hr_bits : r < 2 ^ bnpFPTBits Δ x := by
      simp only [bnpFPTBits, hcore, ↓reduceIte]; rwa [pow_mul]
    have hr_digit : ∀ t < E.length, (r / fptBase Δ ^ t) % fptBase Δ = cFn t :=
      baseDigits_extract (fptBase Δ) (fptBase_pos Δ) cFn E.length hcFn_lt_B
    refine ⟨r, hr_bits, ?_⟩
    have hch_eq : ∀ t < E.length, (decodeChoices Δ E.length r).getD t 0 = cFn t := fun t ht ↦ by
      unfold decodeChoices
      rw [(decodeStep_spec Δ r E.length).2.2.1 t ht, hr_digit t ht]
    have hchOk : ((List.range E.length).all fun t ↦
        decide ((decodeChoices Δ E.length r).getD t 0 <
          (inNbrsIdx x.graph V dL (E.getD t 0)).length)) = true := by
      rw [List.all_eq_true]
      intro t ht
      have ht' := List.mem_range.mp ht
      simp only [decide_eq_true_eq, hch_eq t ht']
      exact hcFn_lt_nbrs t ht'
    dsimp only [bnpFPTVerify]
    rw [hcore]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    change (if !((List.range E.length).all fun t ↦
      decide ((decodeChoices Δ E.length r).getD t 0 <
        (inNbrsIdx x.graph V dL (E.getD t 0)).length)) then false else _) = true
    rw [hchOk]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]
    set par := bnpBuildParent Δ x r
    have hpar_len : par.length = n := by simp [par, bnpBuildParent, n, V]
    have hpar_lt : ∀ i < n, par.getD i 0 < n := fun i hi ↦ by
      have hi' : i < par.length := hpar_len.symm ▸ hi
      rw [List.getD_eq_getElem _ _ hi']
      have := bnpBuildParent_lt Δ x r _ (List.getElem_mem hi')
      rwa [hpar_len] at this
    have hpart_edist : ∀ v : {u // u ∈ x.graph.vertices},
        x.graph.induced.edist v (assign v) =
          distToLandmarks x.graph.induced (bnpLandmarkFinset x) v := by
      intro v
      suffices h : ∀ d : ℕ, ∀ w : {u // u ∈ x.graph.vertices},
          natDistToLandmarks x.graph.induced (bnpLandmarkFinset x) w = d →
          x.graph.induced.edist w (assign w) =
            distToLandmarks x.graph.induced (bnpLandmarkFinset x) w from h _ v rfl
      intro d
      induction d with
      | zero =>
        intro w hdw
        have hwL := (natDistToLandmarks_eq_zero_iff hLset).mp hdw
        rw [hpart.assign_self hwL, SimpleGraph.edist_self, distToLandmarks_eq_zero_iff.mpr hwL]
      | succ d ih =>
        intro w hdw
        have hw_notL : w ∉ bnpLandmarkFinset x := fun hL' ↦ by
          have := (natDistToLandmarks_eq_zero_iff hLset).mpr hL'; omega
        obtain ⟨u, hku, hu_eq⟩ := hkern.2.2 w hw_notL
        have hdu : natDistToLandmarks x.graph.induced (bnpLandmarkFinset x) u = d := by
          have := neighborhoodKernelAdj_natDist hLset hku; omega
        have hle : x.graph.induced.edist w (assign w) ≤
            distToLandmarks x.graph.induced (bnpLandmarkFinset x) w := by
          calc x.graph.induced.edist w (assign w)
              ≤ x.graph.induced.edist w u + x.graph.induced.edist u (assign u) := by
                rw [hu_eq]; exact SimpleGraph.edist_triangle
            _ ≤ 1 + distToLandmarks x.graph.induced (bnpLandmarkFinset x) u := by
                rw [ih u hdu]
                exact add_le_add (SimpleGraph.edist_eq_one_iff_adj.mpr
                  (neighborhoodKernelAdj_iff.mp hku).1.symm).le le_rfl
            _ = distToLandmarks x.graph.induced (bnpLandmarkFinset x) w := by
                rw [add_comm]; exact (neighborhoodKernelAdj_iff.mp hku).2
        exact le_antisymm hle (distToLandmarks_le_edist (hpart.assign_mem w))
    have hpar_preserve : ∀ i (hi : i < n),
        assign (x.graph.vertexEquiv ⟨par.getD i 0, hpar_lt i hi⟩) =
          assign (x.graph.vertexEquiv ⟨i, hi⟩) ∧
        (dL.getD i 0 = 0 → par.getD i 0 = i) ∧
        (dL.getD i 0 ≠ 0 → dL.getD (par.getD i 0) 0 + 1 = dL.getD i 0) := by
      intro i hi
      have hpar_get : par.getD i 0 =
          if dL.getD i 0 == 0 then i
          else
            let nbrs := inNbrsIdx x.graph V dL i
            if decide (i ∈ E) then
              let pos := ((List.range E.length).filter fun t ↦ E.getD t 0 == i).getD 0 0
              nbrs.getD ((decodeChoices Δ E.length r).getD pos 0) 0
            else nbrs.getD 0 0 := by
        rw [show par = bnpBuildParent Δ x r from rfl, bnpBuildParent,
          List.getD_eq_getElem _ _ (by rw [List.length_map, List.length_range]; exact hi),
          List.getElem_map, List.getElem_range]
      by_cases hd0 : dL.getD i 0 = 0
      · have hpi : par.getD i 0 = i := by
          rw [hpar_get]; simp only [hd0, beq_self_eq_true, ↓reduceIte]
        refine ⟨congrArg (fun k ↦ assign (x.graph.vertexEquiv k)) (Fin.ext hpi),
          fun _ ↦ hpi, fun h ↦ absurd hd0 h⟩
      · have hbeq0 : (dL.getD i 0 == 0) = false := beq_false_of_ne hd0
        by_cases hiE : i ∈ E
        · obtain ⟨t0, ht0, hEt0⟩ := List.getElem_of_mem hiE
          have hpos_eq : ((List.range E.length).filter fun t ↦ E.getD t 0 == i).getD 0 0 = t0 := by
            rw [← hEt0]; exact filter_range_unique_pos hE_nodup ht0
          have hEt0_get : E.getD t0 0 = i := by rw [List.getD_eq_getElem _ _ ht0, hEt0]
          have hpi : par.getD i 0 = (inNbrsIdx x.graph V dL i).getD (cFn t0) 0 := by
            simp only [hpar_get, hbeq0, Bool.false_eq_true, ↓reduceIte, hiE, decide_true,
              hpos_eq, hch_eq t0 ht0]
          have hclt : cFn t0 < (inNbrsIdx x.graph V dL i).length := by
            rw [← hEt0_get]; exact hcFn_lt_nbrs t0 ht0
          have hmem_nb : par.getD i 0 ∈ inNbrsIdx x.graph V dL i := by
            rw [hpi, List.getD_eq_getElem _ _ hclt]; exact List.getElem_mem hclt
          have hspec := Classical.choose_spec (hex_c t0 ht0)
          have ha_eq : assign (x.graph.vertexEquiv ⟨par.getD i 0, hpar_lt i hi⟩) =
              assign (x.graph.vertexEquiv ⟨i, hi⟩) := by
            have hch_eq_par : (inNbrsIdx x.graph V dL (E.getD t0 0)).getD
                (Classical.choose (hex_c t0 ht0)) 0 = par.getD i 0 := by
              have hcf : cFn t0 = Classical.choose (hex_c t0 ht0) := dite_eq_left ht0
              rw [hpi, hcf]
              exact congrArg
                (fun u ↦ (inNbrsIdx x.graph V dL u).getD (Classical.choose (hex_c t0 ht0)) 0)
                hEt0_get
            have h1 := hspec.2 (hEt0_get.symm ▸ hi) (hch_eq_par.symm ▸ hpar_lt i hi)
            have h2 : (⟨(inNbrsIdx x.graph V dL (E.getD t0 0)).getD
                (Classical.choose (hex_c t0 ht0)) 0, hch_eq_par.symm ▸ hpar_lt i hi⟩ :
                Fin x.graph.distinctVertices.length) = ⟨par.getD i 0, hpar_lt i hi⟩ :=
              Fin.ext hch_eq_par
            have h3 : (⟨E.getD t0 0, hEt0_get.symm ▸ hi⟩ : Fin x.graph.distinctVertices.length) =
                ⟨i, hi⟩ := Fin.ext hEt0_get
            rw [← h2, ← h3]; exact h1
          have hdist : dL.getD (par.getD i 0) 0 + 1 = dL.getD i 0 := by
            simp only [inNbrsIdx, List.mem_filter, Bool.and_eq_true, beq_iff_eq] at hmem_nb
            exact hmem_nb.2.2
          exact ⟨ha_eq, fun h ↦ absurd h hd0, fun _ ↦ hdist⟩
        · have hvi_notL : x.graph.vertexEquiv ⟨i, hi⟩ ∉ bnpLandmarkFinset x := fun hL' ↦
            hd0 (by rw [hdL_eq_nat hLset i hi, (natDistToLandmarks_eq_zero_iff hLset).mpr hL'])
          obtain ⟨w0, hkw0⟩ := exists_neighborhoodKernelAdj_of_notMem hLset hvi_notL
          let j0 := x.graph.vertexEquiv.symm w0
          have hj0_in : j0.1 ∈ inNbrsIdx x.graph V dL i :=
            (hinNbrs_iff hLset i hi j0.1).mpr ⟨j0.2, by simpa [j0] using hkw0⟩
          have hpos_nb : 0 < (inNbrsIdx x.graph V dL i).length := List.length_pos_of_mem hj0_in
          have hpi : par.getD i 0 = (inNbrsIdx x.graph V dL i).getD 0 0 := by
            simp only [hpar_get, hbeq0, Bool.false_eq_true, ↓reduceIte, hiE, decide_false]
          have hmem_nb : par.getD i 0 ∈ inNbrsIdx x.graph V dL i := by
            rw [hpi, List.getD_eq_getElem _ _ hpos_nb]; exact List.getElem_mem hpos_nb
          obtain ⟨hjlt, hkw⟩ := (hinNbrs_iff hLset i hi _).mp hmem_nb
          have hdist : dL.getD (par.getD i 0) 0 + 1 = dL.getD i 0 := by
            simp only [inNbrsIdx, List.mem_filter, Bool.and_eq_true, beq_iff_eq] at hmem_nb
            exact hmem_nb.2.2
          have huniq : ∀ l1 l2 : {u // u ∈ x.graph.vertices},
              l1 ∈ bnpLandmarkFinset x → l2 ∈ bnpLandmarkFinset x →
              x.graph.induced.edist (x.graph.vertexEquiv ⟨i, hi⟩) l1 =
                distToLandmarks x.graph.induced (bnpLandmarkFinset x)
                  (x.graph.vertexEquiv ⟨i, hi⟩) →
              x.graph.induced.edist (x.graph.vertexEquiv ⟨i, hi⟩) l2 =
                distToLandmarks x.graph.induced (bnpLandmarkFinset x)
                  (x.graph.vertexEquiv ⟨i, hi⟩) →
              l1 = l2 := by
            intro l1 l2 hl1 hl2 he1 he2
            by_contra hne
            have hge2 : 2 ≤ ((bnpLandmarkFinset x).filter fun l ↦
                x.graph.induced.edist (x.graph.vertexEquiv ⟨i, hi⟩) l =
                  distToLandmarks x.graph.induced (bnpLandmarkFinset x)
                    (x.graph.vertexEquiv ⟨i, hi⟩)).card := by
              calc 2 = ({l1, l2} : Finset _).card := (Finset.card_pair hne).symm
                _ ≤ _ := Finset.card_le_card (Finset.insert_subset
                    (Finset.mem_filter.mpr ⟨hl1, he1⟩)
                    (Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr ⟨hl2, he2⟩)))
            exact hiE ((hE_mem i).mpr ⟨hi, mem_equidistantVerts.mpr hge2⟩)
          have hreach_i := hpart_edist (x.graph.vertexEquiv ⟨i, hi⟩)
          have hreach_w : x.graph.induced.edist (x.graph.vertexEquiv ⟨i, hi⟩)
              (assign (x.graph.vertexEquiv ⟨par.getD i 0, hpar_lt i hi⟩)) =
              distToLandmarks x.graph.induced (bnpLandmarkFinset x)
                (x.graph.vertexEquiv ⟨i, hi⟩) := by
            have hw_ed := hpart_edist (x.graph.vertexEquiv ⟨par.getD i 0, hpar_lt i hi⟩)
            have hle1 : x.graph.induced.edist (x.graph.vertexEquiv ⟨i, hi⟩)
                (assign (x.graph.vertexEquiv ⟨par.getD i 0, hpar_lt i hi⟩)) ≤
                distToLandmarks x.graph.induced (bnpLandmarkFinset x)
                  (x.graph.vertexEquiv ⟨i, hi⟩) := by
              calc x.graph.induced.edist (x.graph.vertexEquiv ⟨i, hi⟩)
                      (assign (x.graph.vertexEquiv ⟨par.getD i 0, hpar_lt i hi⟩))
                  ≤ x.graph.induced.edist (x.graph.vertexEquiv ⟨i, hi⟩)
                      (x.graph.vertexEquiv ⟨par.getD i 0, hpar_lt i hi⟩) +
                    x.graph.induced.edist (x.graph.vertexEquiv ⟨par.getD i 0, hpar_lt i hi⟩)
                      (assign (x.graph.vertexEquiv ⟨par.getD i 0, hpar_lt i hi⟩)) :=
                    SimpleGraph.edist_triangle
                _ ≤ 1 + distToLandmarks x.graph.induced (bnpLandmarkFinset x)
                      (x.graph.vertexEquiv ⟨par.getD i 0, hpar_lt i hi⟩) := by
                    rw [hw_ed]
                    exact add_le_add (SimpleGraph.edist_eq_one_iff_adj.mpr
                      (neighborhoodKernelAdj_iff.mp hkw).1.symm).le le_rfl
                _ = distToLandmarks x.graph.induced (bnpLandmarkFinset x)
                      (x.graph.vertexEquiv ⟨i, hi⟩) := by
                    rw [add_comm]; exact (neighborhoodKernelAdj_iff.mp hkw).2
            exact le_antisymm hle1 (distToLandmarks_le_edist (hpart.assign_mem _))
          exact ⟨huniq _ _ (hpart.assign_mem _) (hpart.assign_mem _) hreach_w hreach_i,
            fun h ↦ absurd h hd0, fun _ ↦ hdist⟩
    have hprop_eq : ∀ k, ∀ i (hi : i < n), dL.getD i 0 ≤ k →
        ((propagateStep par)^[k] (List.range par.length)).getD i 0 =
          (x.graph.vertexEquiv.symm (assign (x.graph.vertexEquiv ⟨i, hi⟩))).1 := by
      intro k
      induction k with
      | zero =>
        intro i hi hd0
        have hd0' : dL.getD i 0 = 0 := by omega
        have hiL : x.graph.vertexEquiv ⟨i, hi⟩ ∈ bnpLandmarkFinset x := by
          rw [← natDistToLandmarks_eq_zero_iff hLset, ← hdL_eq_nat hLset i hi, hd0']
        simp only [Function.iterate_zero, id_eq, List.getD_eq_getElem?_getD,
          List.getElem?_range (by omega : i < par.length), Option.getD_some,
          hpart.assign_self hiL, Equiv.symm_apply_apply]
      | succ k ih =>
        intro i hi hdk
        rw [Function.iterate_succ_apply']
        have hget_step :
            ((propagateStep par) ((propagateStep par)^[k] (List.range par.length))).getD i 0 =
              ((propagateStep par)^[k] (List.range par.length)).getD (par.getD i 0) 0 := by
          simp only [propagateStep, List.getD_eq_getElem?_getD, List.getElem?_map,
            List.getElem?_range (by omega : i < par.length), Option.map_some, Option.getD_some]
        rw [hget_step]
        obtain ⟨ha_eq, h0_fix, hdist_step⟩ := hpar_preserve i hi
        by_cases hd0 : dL.getD i 0 = 0
        · rw [h0_fix hd0]; exact ih i hi (by omega)
        · rw [ih (par.getD i 0) (hpar_lt i hi) (by have := hdist_step hd0; omega), ha_eq]
    have hassignIdx_eq : ∀ i (hi : i < n),
        (propagateAssign par).getD i 0 =
          (x.graph.vertexEquiv.symm (assign (x.graph.vertexEquiv ⟨i, hi⟩))).1 := by
      intro i hi
      have hsp := bfsDist_spec x.graph L i hi
      rw [hLsub] at hsp
      exact hprop_eq par.length i hi
        (by rw [hpar_len]; exact (hsp.1.mpr (distToLandmarks_ne_top hLset _)).le)
    have hassignIdx_len : (propagateAssign par).length = n := by
      rw [← hpar_len]
      exact (propagateStep_shape par (bnpBuildParent_lt Δ x r) par.length).1
    rw [sqSum_eq_pieceSquareSum x hLset (propagateAssign par) hassignIdx_len assign hassignIdx_eq]
    exact hsq
  · -- Backward: `(∃ r < 2 ^ bnpFPTBits Δ x, bnpFPTVerify Δ (x, r) = true) → x ∈ BNPBoundedDeg Δ`.
    rintro ⟨r, _, hok⟩
    by_cases hcore : isValidCore Δ x = true
    · obtain ⟨hneV, hLmem, hLne, hLset, hmax⟩ := (isValidCore_iff Δ x).mp hcore
      dsimp only [bnpFPTVerify] at hok
      rw [hcore] at hok
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
      by_cases hchOk : ((List.range E.length).all fun t ↦
          decide ((decodeChoices Δ E.length r).getD t 0 <
            (inNbrsIdx x.graph V dL (E.getD t 0)).length)) = true
      · change (if !((List.range E.length).all fun t ↦
          decide ((decodeChoices Δ E.length r).getD t 0 <
            (inNbrsIdx x.graph V dL (E.getD t 0)).length)) then false else _) = true at hok
        rw [hchOk] at hok
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hok
        set par := bnpBuildParent Δ x r
        have hpar_len : par.length = n := by simp [par, bnpBuildParent, n, V]
        have hpar_lt : ∀ i < n, par.getD i 0 < n := fun i hi ↦ by
          have hi' : i < par.length := hpar_len.symm ▸ hi
          rw [List.getD_eq_getElem _ _ hi']
          have := bnpBuildParent_lt Δ x r _ (List.getElem_mem hi')
          rwa [hpar_len] at this
        have hE_nodup : E.Nodup := nodup_equidistantIdxList x
        have hpar_valid : ∀ i (hi : i < n),
            (dL.getD i 0 = 0 → par.getD i 0 = i) ∧
            (dL.getD i 0 ≠ 0 → par.getD i 0 ∈ inNbrsIdx x.graph V dL i) := by
          intro i hi
          have hpar_get : par.getD i 0 =
              if dL.getD i 0 == 0 then i
              else
                let nbrs := inNbrsIdx x.graph V dL i
                if decide (i ∈ E) then
                  let pos := ((List.range E.length).filter fun t ↦ E.getD t 0 == i).getD 0 0
                  nbrs.getD ((decodeChoices Δ E.length r).getD pos 0) 0
                else nbrs.getD 0 0 := by
            rw [show par = bnpBuildParent Δ x r from rfl, bnpBuildParent,
              List.getD_eq_getElem _ _ (by rw [List.length_map, List.length_range]; exact hi),
              List.getElem_map, List.getElem_range]
          constructor
          · intro hd0; rw [hpar_get]; simp only [hd0, beq_self_eq_true, ↓reduceIte]
          · intro hd0
            have hbeq0 : (dL.getD i 0 == 0) = false := beq_false_of_ne hd0
            by_cases hiE : i ∈ E
            · obtain ⟨t0, ht0, hEt0⟩ := List.getElem_of_mem hiE
              have hpos_eq :
                  ((List.range E.length).filter fun t ↦ E.getD t 0 == i).getD 0 0 = t0 := by
                rw [← hEt0]; exact filter_range_unique_pos hE_nodup ht0
              have hEt0_get : E.getD t0 0 = i := by rw [List.getD_eq_getElem _ _ ht0, hEt0]
              have hclt : (decodeChoices Δ E.length r).getD t0 0 <
                  (inNbrsIdx x.graph V dL i).length := by
                have h1 := List.all_eq_true.mp hchOk t0 (List.mem_range.mpr ht0)
                simp only [decide_eq_true_eq, hEt0_get] at h1
                exact h1
              rw [hpar_get]
              simp only [hbeq0, Bool.false_eq_true, ↓reduceIte, hiE, decide_true, hpos_eq]
              rw [List.getD_eq_getElem _ _ hclt]
              exact List.getElem_mem hclt
            · have hvi_notL : x.graph.vertexEquiv ⟨i, hi⟩ ∉ bnpLandmarkFinset x := fun hL' ↦
                hd0 (by rw [hdL_eq_nat hLset i hi, (natDistToLandmarks_eq_zero_iff hLset).mpr hL'])
              obtain ⟨w0, hkw0⟩ := exists_neighborhoodKernelAdj_of_notMem hLset hvi_notL
              let j0 := x.graph.vertexEquiv.symm w0
              have hj0_in : j0.1 ∈ inNbrsIdx x.graph V dL i :=
                (hinNbrs_iff hLset i hi j0.1).mpr ⟨j0.2, by simpa [j0] using hkw0⟩
              have hpos_nb : 0 < (inNbrsIdx x.graph V dL i).length := List.length_pos_of_mem hj0_in
              rw [hpar_get]
              simp only [hbeq0, Bool.false_eq_true, ↓reduceIte, hiE, decide_false]
              rw [List.getD_eq_getElem _ _ hpos_nb]
              exact List.getElem_mem hpos_nb
        have hstab : ∀ d : ℕ, ∀ i (hi : i < n), dL.getD i 0 = d →
            ∃ l < n, dL.getD l 0 = 0 ∧
              ∀ k ≥ d, ((propagateStep par)^[k] (List.range par.length)).getD i 0 = l := by
          intro d
          induction d with
          | zero =>
            intro i hi hd0
            refine ⟨i, hi, hd0, fun k _ ↦ ?_⟩
            induction k with
            | zero =>
              simp only [Function.iterate_zero, id_eq, List.getD_eq_getElem?_getD,
                List.getElem?_range (by omega : i < par.length), Option.getD_some]
            | succ k ihk =>
              rw [Function.iterate_succ_apply']
              have hstep : ((propagateStep par)
                  ((propagateStep par)^[k] (List.range par.length))).getD i 0 =
                  ((propagateStep par)^[k] (List.range par.length)).getD (par.getD i 0) 0 := by
                simp only [propagateStep, List.getD_eq_getElem?_getD, List.getElem?_map,
                  List.getElem?_range (by omega : i < par.length), Option.map_some,
                  Option.getD_some]
              rw [hstep, (hpar_valid i hi).1 hd0, ihk (Nat.zero_le _)]
          | succ d ihd =>
            intro i hi hds
            have hmem_nb := (hpar_valid i hi).2 (by omega)
            have hdp : dL.getD (par.getD i 0) 0 = d := by
              simp only [inNbrsIdx, List.mem_filter, Bool.and_eq_true, beq_iff_eq] at hmem_nb
              omega
            obtain ⟨l, hln, hl0, hlp⟩ := ihd (par.getD i 0) (hpar_lt i hi) hdp
            refine ⟨l, hln, hl0, fun k hk ↦ ?_⟩
            obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ k by omega)
            rw [Function.iterate_succ_apply']
            have hstep : ((propagateStep par)
                ((propagateStep par)^[k'] (List.range par.length))).getD i 0 =
                ((propagateStep par)^[k'] (List.range par.length)).getD (par.getD i 0) 0 := by
              simp only [propagateStep, List.getD_eq_getElem?_getD, List.getElem?_map,
                List.getElem?_range (by omega : i < par.length), Option.map_some, Option.getD_some]
            rw [hstep, hlp k' (by omega)]
        have hassignIdx_len : (propagateAssign par).length = n := by
          rw [← hpar_len]
          exact (propagateStep_shape par (bnpBuildParent_lt Δ x r) par.length).1
        have hassignIdx_lt : ∀ i < n, (propagateAssign par).getD i 0 < n := fun i hi ↦ by
          have hi' : i < (propagateAssign par).length := hassignIdx_len.symm ▸ hi
          rw [List.getD_eq_getElem _ _ hi']
          have := (propagateStep_shape par (bnpBuildParent_lt Δ x r) par.length).2 _
            (List.getElem_mem hi')
          rwa [hpar_len] at this
        let assign : {v // v ∈ x.graph.vertices} → {v // v ∈ x.graph.vertices} := fun v ↦
          let i := (x.graph.vertexEquiv.symm v).1
          x.graph.vertexEquiv ⟨(propagateAssign par).getD i 0,
            hassignIdx_lt i (x.graph.vertexEquiv.symm v).2⟩
        have hpart : IsNeighborhoodPartition x.graph.induced (bnpLandmarkFinset x) assign := by
          rw [isNeighborhoodPartition_iff_kernelInNeighbor hLset]
          refine ⟨fun v ↦ ?_, fun u hu ↦ ?_, fun v hv ↦ ?_⟩
          · let iFin := x.graph.vertexEquiv.symm v
            have hsp := bfsDist_spec x.graph L iFin.1 iFin.2
            rw [hLsub] at hsp
            have hlt : dL.getD iFin.1 0 < n := hsp.1.mpr (distToLandmarks_ne_top hLset _)
            obtain ⟨l, hln, hl0, hlp⟩ := hstab (dL.getD iFin.1 0) iFin.1 iFin.2 rfl
            have heq : (propagateAssign par).getD iFin.1 0 = l :=
              hlp par.length (by rw [hpar_len]; exact hlt.le)
            have hv_eq : assign v = x.graph.vertexEquiv ⟨l, hln⟩ := by
              dsimp only [assign]; congr 1; exact Fin.ext heq
            rw [hv_eq, ← natDistToLandmarks_eq_zero_iff hLset, ← hdL_eq_nat hLset l hln, hl0]
          · let iFin := x.graph.vertexEquiv.symm u
            have hd0 : dL.getD iFin.1 0 = 0 := by
              rw [hdL_eq_nat hLset iFin.1 iFin.2, x.graph.vertexEquiv.apply_symm_apply u,
                (natDistToLandmarks_eq_zero_iff hLset).mpr hu]
            obtain ⟨l, _, _, hlp⟩ := hstab 0 iFin.1 iFin.2 hd0
            have h0 := hlp 0 le_rfl
            have hiFin_par : iFin.1 < par.length := hpar_len.symm ▸ iFin.2
            have h0' : l = iFin.1 := by
              rw [Function.iterate_zero, id_eq,
                List.getD_eq_getElem _ _ (by rw [List.length_range]; exact hiFin_par),
                List.getElem_range] at h0
              exact h0.symm
            have hn' : (propagateAssign par).getD iFin.1 0 = iFin.1 :=
              (hlp par.length (Nat.zero_le _)).trans h0'
            dsimp only [assign]
            have hfin : (⟨(propagateAssign par).getD iFin.1 0, hassignIdx_lt iFin.1 iFin.2⟩ :
                Fin x.graph.distinctVertices.length) = iFin := Fin.ext hn'
            rw [hfin, x.graph.vertexEquiv.apply_symm_apply u]
          · let iFin := x.graph.vertexEquiv.symm v
            have hdne0 : dL.getD iFin.1 0 ≠ 0 := fun hd0 ↦ by
              apply hv
              rw [← natDistToLandmarks_eq_zero_iff hLset,
                ← x.graph.vertexEquiv.apply_symm_apply v, ← hdL_eq_nat hLset iFin.1 iFin.2, hd0]
            have hmem_nb := (hpar_valid iFin.1 iFin.2).2 hdne0
            obtain ⟨hjlt, hkw⟩ := (hinNbrs_iff hLset iFin.1 iFin.2 _).mp hmem_nb
            rw [x.graph.vertexEquiv.apply_symm_apply v] at hkw
            refine ⟨x.graph.vertexEquiv ⟨par.getD iFin.1 0, hjlt⟩, hkw, ?_⟩
            have hsp := bfsDist_spec x.graph L iFin.1 iFin.2
            rw [hLsub] at hsp
            have hlt : dL.getD iFin.1 0 < n := hsp.1.mpr (distToLandmarks_ne_top hLset _)
            have hdp : dL.getD (par.getD iFin.1 0) 0 + 1 = dL.getD iFin.1 0 := by
              simp only [inNbrsIdx, List.mem_filter, Bool.and_eq_true, beq_iff_eq] at hmem_nb
              exact hmem_nb.2.2
            obtain ⟨l, _, _, hlp⟩ := hstab (dL.getD (par.getD iFin.1 0) 0) _ hjlt rfl
            have hpa : (propagateAssign par).getD (par.getD iFin.1 0) 0 = l :=
              hlp par.length (by rw [hpar_len]; omega)
            have hiFin_par : iFin.1 < par.length := hpar_len.symm ▸ iFin.2
            have hpi : (propagateAssign par).getD iFin.1 0 = l := by
              obtain ⟨m', hm'⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ par.length by omega)
              have hstep :
                  ((propagateStep par) ((propagateStep par)^[m'] (List.range par.length))).getD
                    iFin.1 0 =
                    ((propagateStep par)^[m'] (List.range par.length)).getD
                      (par.getD iFin.1 0) 0 := by
                rw [propagateStep,
                  List.getD_eq_getElem _ _
                    (by rw [List.length_map, List.length_range]; exact hiFin_par),
                  List.getElem_map, List.getElem_range]
              calc (propagateAssign par).getD iFin.1 0
                  = ((propagateStep par)^[m' + 1] (List.range par.length)).getD iFin.1 0 := by
                    dsimp only [propagateAssign]
                    exact congrArg (fun k ↦ ((propagateStep par)^[k]
                      (List.range par.length)).getD iFin.1 0) hm'
                _ = ((propagateStep par)^[m'] (List.range par.length)).getD
                      (par.getD iFin.1 0) 0 := by
                    rw [Function.iterate_succ_apply', hstep]
                _ = l := hlp m' (by rw [hpar_len] at hm'; omega)
            dsimp only [assign]
            simp only [Equiv.symm_apply_apply]
            congr 1; exact Fin.ext (hpa.trans hpi.symm)
        have hmatch : ∀ i (hi : i < n), (propagateAssign par).getD i 0 =
            (x.graph.vertexEquiv.symm (assign (x.graph.vertexEquiv ⟨i, hi⟩))).1 := fun i hi ↦ by
          dsimp only [assign]; simp only [Equiv.symm_apply_apply]
        have hsum_eq := sqSum_eq_pieceSquareSum x hLset (propagateAssign par) hassignIdx_len assign
          hmatch
        rw [mem_BNPBoundedDeg_iff, mem_BNP_iff]
        exact ⟨⟨hneV, hLmem, hLne, hLset, assign, hpart, hsum_eq ▸ hok⟩, hmax⟩
      · change (if !((List.range E.length).all fun t ↦
          decide ((decodeChoices Δ E.length r).getD t 0 <
            (inNbrsIdx x.graph V dL (E.getD t 0)).length)) then false else _) = true at hok
        rw [Bool.eq_false_iff.mpr hchOk] at hok; simp at hok
    · dsimp only [bnpFPTVerify] at hok
      rw [Bool.eq_false_iff.mpr hcore] at hok; simp at hok

/-! ### Theorem `thm:bnp-fpt` (`main.tex:926-944`) -/

/-- **Theorem `thm:bnp-fpt`** (`main.tex:926-944`):
Balanced Neighborhood Partitioning (`BNP`) is fixed-parameter tractable (`FPT`) in graphs of
bounded maximum degree `≤ Δ`, parameterized by `k = bnpEquidistantCount x`, the number of vertices
equidistant from multiple landmarks. -/
theorem BNPBoundedDeg_mem_FPT (Δ : ℕ) :
    BNPBoundedDeg Δ ∈ Cslib.Complexity.FPT encBNPInstance bnpEquidistantCount := by
  have hBool : DecidableInExpTime {b : Bool | b = true} encBool (fun _ ↦ 0) 0 :=
    DecidableInExpTime.of_computableInPolyTime (id' (encIn := encBool)) fun _ ↦ Iff.rfl
  have hexp : DecidableInExpTime (BNPBoundedDeg Δ) encBNPInstance (bnpFPTBits Δ)
      (1 / (1 : ℕ) + (0 : ℕ) * (0 : ℝ)) :=
    hBool.of_exhaustiveSearch (computableInPolyTime_bnpFPTVerify Δ)
      (computableInPolyTime_bnpFPTBits Δ)
      (mem_BNPBoundedDeg_iff_exists_verify Δ) (c := 0) (fun _ _ ↦ by simp)
      (M := 1) (K := 0) (fun _ ↦ by simp) le_rfl
  have hfpt_bits : BNPBoundedDeg Δ ∈ Cslib.Complexity.FPT encBNPInstance (bnpFPTBits Δ) :=
    hexp.mem_FPT
  have hle : ∀ x, bnpFPTBits Δ x ≤ max 1 Δ * bnpEquidistantCount x := by
    intro x
    unfold bnpFPTBits
    split_ifs with hcore
    · obtain ⟨_, _, _, hLset, _⟩ := (isValidCore_iff Δ x).mp hcore
      rw [(equidistantIdxList_spec x hLset).2]
    · exact Nat.zero_le _
  exact FPT_subset_FPT_of_le_comp (h := fun k ↦ max 1 Δ * k) hle hfpt_bits

end Papers.arxiv_2112_10973
