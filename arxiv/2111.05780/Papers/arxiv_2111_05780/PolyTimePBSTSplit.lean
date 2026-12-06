module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmad Biniaz, Anil Maheshwari, Michiel
   Smid, "Approximating bottleneck spanning trees on partitioned tuples of points",
   arXiv:2111.05780, https://arxiv.org/abs/2111.05780. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_05780.DyerFrieze
public import Papers.arxiv_2111_05780.PolyTimeTreeOps

import Papers.arxiv_2111_05780.PolyTime2GBSTPhase1

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary

/-!
# Polynomial-Time MST Longest-Edge Splitting Phase for Metric $k$-PBST (Theorem 8)

This module implements Phase 1 of the polynomial-time $\alpha(k)$-approximation algorithm for metric
$k$-PBST (**Theorem 8**, `main.tex:427-441`): recursively cutting the longest
induced MST edge whenever both sides have sizes divisible by `n = |D| / k`:

* `pbstCutLeft`, `pbstCanSplit`, `pbstSplitStep`, `pbstFinalSubs`: MST longest-edge recursive
  splitting.
* `computableInPolyTime_pbstFinalSubs`: machine-checked uniform `ComputableInPolyTime` certificate.
* `pbstFinalSubs_spec`: certifies that every final unsplittable block `S` has `|S| = kS * n`
  (`1 ≤ kS ≤ k`), forms an MST subtree with the bottleneck cut property, and satisfies
  `matGet D e.1 e.2 ≤ pbstOutputBottleneckNat D opt` for every feasible $k$-PBST solution `opt`.
-/

public section

namespace Papers.arxiv_2111_05780

open Cslib.Complexity Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-! ### Phase 1: MST longest-edge recursive splitting -/

/-- Left side obtained by cutting the longest induced MST edge of `S`. -/
@[expose] def pbstCutLeft (D : List (List ℕ)) (mst : List (ℕ × ℕ)) (S : List ℕ) : List ℕ :=
  let E := inducedEdges S mst
  treeCutLeft S E (longestEdgeOf D E)

/-- Test whether cutting the longest induced MST edge of `S` splits `S` into two proper nonempty
sides whose sizes are multiples of `n`. -/
@[expose] def pbstCanSplit (n : ℕ) (D : List (List ℕ)) (mst : List (ℕ × ℕ))
    (S : List ℕ) : Bool :=
  let E := inducedEdges S mst
  if E.isEmpty then false
  else
    let S₁ := pbstCutLeft D mst S
    decide (0 < S₁.length) && decide (S₁.length < S.length) && decide (S₁.length % n = 0)

/-- Split the first splittable vertex block `S ∈ subs` into `(S₁, S₂)` filtered from `range |D|`. -/
@[expose] def pbstSplitStep (n : ℕ) (D : List (List ℕ)) (mst : List (ℕ × ℕ))
    (subs : List (List ℕ)) : List (List ℕ) :=
  (subs.find? fun S => pbstCanSplit n D mst S).elim subs fun S =>
    let V := List.range D.length
    let L := pbstCutLeft D mst S
    let S₁ := V.filter fun v => decide (v ∈ S) && decide (v ∈ L)
    let S₂ := V.filter fun v => decide (v ∈ S) && !decide (v ∈ S₁)
    S₁ :: S₂ :: subs.filter fun T => !decide (T = S)

/-- Final unsplittable vertex-block partition produced by running `pbstSplitStep` for `k` rounds
with block-unit size `n = D.length / k`. -/
@[expose] def pbstFinalSubs (k : ℕ) (D : List (List ℕ)) (mst : List (ℕ × ℕ)) : List (List ℕ) :=
  (pbstSplitStep (D.length / k) D mst)^[k] [List.range D.length]

/-! ### Polynomial-time computability (`ComputableInPolyTime`) -/

private abbrev encPbstPar : (ℕ × (List (List ℕ) × List (ℕ × ℕ))) ↪ List Bool :=
  encPair encNat (encPair KCenter.encDistMatrix (encList (encPair encNat encNat)))

private theorem computableInPolyTime_pbstCutLeft :
    ComputableInPolyTime
      (fun p : (List (List ℕ) × List (ℕ × ℕ)) × List ℕ => pbstCutLeft p.1.1 p.1.2 p.2)
      (encPair (encPair KCenter.encDistMatrix (encList (encPair encNat encNat))) (encList encNat))
      (encList encNat) := by
  let encEdge := encPair encNat encNat
  let encL := encList encNat
  let encDM := encPair KCenter.encDistMatrix (encList encEdge)
  let encP := encPair encDM encL
  have hD : ComputableInPolyTime (fun p : (List (List ℕ) × List (ℕ × ℕ)) × List ℕ => p.1.1)
      encP KCenter.encDistMatrix :=
    (fst KCenter.encDistMatrix (encList encEdge)).comp (fst encDM encL)
  have hM : ComputableInPolyTime (fun p : (List (List ℕ) × List (ℕ × ℕ)) × List ℕ => p.1.2)
      encP (encList encEdge) := (snd KCenter.encDistMatrix (encList encEdge)).comp (fst encDM encL)
  have hS : ComputableInPolyTime (fun p : (List (List ℕ) × List (ℕ × ℕ)) × List ℕ => p.2)
      encP encL := snd encDM encL
  have hE : ComputableInPolyTime
      (fun p : (List (List ℕ) × List (ℕ × ℕ)) × List ℕ => inducedEdges p.2 p.1.2)
      encP (encList encEdge) := by
    simpa only [Function.comp_def] using computableInPolyTime_inducedEdges.comp (hS.prod hM)
  have he : ComputableInPolyTime
      (fun p : (List (List ℕ) × List (ℕ × ℕ)) × List ℕ =>
        longestEdgeOf p.1.1 (inducedEdges p.2 p.1.2)) encP encEdge := by
    simpa only [Function.comp_def] using computableInPolyTime_longestEdgeOf.comp (hD.prod hE)
  simpa only [pbstCutLeft, Function.comp_def] using
    computableInPolyTime_treeCutLeft.comp ((hS.prod hE).prod he)

private theorem computableInPolyTime_pbstCanSplit :
    ComputableInPolyTime
      (fun p : (ℕ × (List (List ℕ) × List (ℕ × ℕ))) × List ℕ =>
        pbstCanSplit p.1.1 p.1.2.1 p.1.2.2 p.2)
      (encPair encPbstPar (encList encNat)) encBool := by
  let encEdge := encPair encNat encNat
  let encL := encList encNat
  let encDM := encPair KCenter.encDistMatrix (encList encEdge)
  let encP := encPair encPbstPar encL
  have hn : ComputableInPolyTime (fun p : _ × _ => p.1.1) encP encNat :=
    (fst encNat encDM).comp (fst encPbstPar encL)
  have hDM : ComputableInPolyTime (fun p : _ × _ => p.1.2) encP encDM :=
    (snd encNat encDM).comp (fst encPbstPar encL)
  have hM : ComputableInPolyTime (fun p : _ × _ => p.1.2.2) encP (encList encEdge) :=
    (snd KCenter.encDistMatrix (encList encEdge)).comp hDM
  have hS : ComputableInPolyTime (fun p : _ × _ => p.2) encP encL := snd encPbstPar encL
  have hE : ComputableInPolyTime (fun p : _ × _ => inducedEdges p.2 p.1.2.2)
      encP (encList encEdge) := by
    simpa only [Function.comp_def] using computableInPolyTime_inducedEdges.comp (hS.prod hM)
  have hEemp := (listIsEmpty' encEdge).comp hE
  have hL : ComputableInPolyTime (fun p : _ × _ => pbstCutLeft p.1.2.1 p.1.2.2 p.2) encP encL := by
    simpa only [Function.comp_def] using computableInPolyTime_pbstCutLeft.comp (hDM.prod hS)
  have hLlen : ComputableInPolyTime
      (fun p : _ × _ => (pbstCutLeft p.1.2.1 p.1.2.2 p.2).length) encP encNat :=
    unary_to_binary.comp ((length encNat).comp hL)
  have hSlen : ComputableInPolyTime (fun p : _ × _ => p.2.length) encP encNat :=
    unary_to_binary.comp ((length encNat).comp hS)
  have hpos := binary_lt' (const 0) hLlen
  have hlt := binary_lt' hLlen hSlen
  have hmod : ComputableInPolyTime
      (fun p : _ × _ => (pbstCutLeft p.1.2.1 p.1.2.2 p.2).length % p.1.1) encP encNat := by
    simpa only [Function.comp_def] using binary_mod.comp (hLlen.prod hn)
  have hdiv := decide_eq' hmod (const 0)
  exact ite' hEemp (const false) (bool_and' (bool_and' hpos hlt) hdiv)

private theorem computableInPolyTime_pbstFilterInter :
    ComputableInPolyTime
      (fun p : (List ℕ × List ℕ) × List ℕ =>
        p.1.1.filter fun v => decide (v ∈ p.1.2) && decide (v ∈ p.2))
      (encPair (encPair (encList encNat) (encList encNat)) (encList encNat)) (encList encNat) := by
  let encL := encList encNat
  let encP := encPair (encPair encL encL) encL
  have hV : ComputableInPolyTime (fun p : (List ℕ × List ℕ) × List ℕ => p.1.1) encP encL :=
    (fst encL encL).comp (fst (encPair encL encL) encL)
  have h1 : ComputableInPolyTime
      (fun q : ((List ℕ × List ℕ) × List ℕ) × ℕ => decide (q.2 ∈ q.1.1.2))
      (encPair encP encNat) encBool :=
    decide_mem ((snd encL encL).comp ((fst (encPair encL encL) encL).comp (fst encP encNat)))
      (snd encP encNat)
  have h2 : ComputableInPolyTime
      (fun q : ((List ℕ × List ℕ) × List ℕ) × ℕ => decide (q.2 ∈ q.1.2))
      (encPair encP encNat) encBool :=
    decide_mem ((snd (encPair encL encL) encL).comp (fst encP encNat)) (snd encP encNat)
  exact filterWithInput (test := fun p v => decide (v ∈ p.1.2) && decide (v ∈ p.2))
    hV (bool_and' h1 h2)

private theorem computableInPolyTime_pbstFilterDiff :
    ComputableInPolyTime
      (fun p : (List ℕ × List ℕ) × List ℕ =>
        p.1.1.filter fun v => decide (v ∈ p.1.2) && !decide (v ∈ p.2))
      (encPair (encPair (encList encNat) (encList encNat)) (encList encNat)) (encList encNat) := by
  let encL := encList encNat
  let encP := encPair (encPair encL encL) encL
  have hV : ComputableInPolyTime (fun p : (List ℕ × List ℕ) × List ℕ => p.1.1) encP encL :=
    (fst encL encL).comp (fst (encPair encL encL) encL)
  have h1 : ComputableInPolyTime
      (fun q : ((List ℕ × List ℕ) × List ℕ) × ℕ => decide (q.2 ∈ q.1.1.2))
      (encPair encP encNat) encBool :=
    decide_mem ((snd encL encL).comp ((fst (encPair encL encL) encL).comp (fst encP encNat)))
      (snd encP encNat)
  have h2 : ComputableInPolyTime
      (fun q : ((List ℕ × List ℕ) × List ℕ) × ℕ => !decide (q.2 ∈ q.1.2))
      (encPair encP encNat) encBool :=
    bool_not.comp (decide_mem ((snd (encPair encL encL) encL).comp (fst encP encNat))
      (snd encP encNat))
  exact filterWithInput (test := fun p v => decide (v ∈ p.1.2) && !decide (v ∈ p.2))
    hV (bool_and' h1 h2)

private theorem computableInPolyTime_pbstEraseBlock :
    ComputableInPolyTime
      (fun p : List (List ℕ) × List ℕ => p.1.filter fun T => !decide (T = p.2))
      (encPair (encList (encList encNat)) (encList encNat)) (encList (encList encNat)) := by
  let encL := encList encNat
  let encC := encList encL
  let encP := encPair encC encL
  exact filterWithInput (test := fun p T => !decide (T = p.2)) (fst encC encL)
    (bool_not.comp (decide_eq' (snd encP encL) ((snd encC encL).comp (fst encP encL))))

private theorem computableInPolyTime_pbstSplitStep :
    ComputableInPolyTime
      (fun q : (ℕ × (List (List ℕ) × List (ℕ × ℕ))) × List (List ℕ) =>
        pbstSplitStep q.1.1 q.1.2.1 q.1.2.2 q.2)
      (encPair encPbstPar (encList (encList encNat))) (encList (encList encNat)) := by
  let encEdge := encPair encNat encNat
  let encL := encList encNat
  let encC := encList encL
  let encDM := encPair KCenter.encDistMatrix (encList encEdge)
  let encQ := encPair encPbstPar encC
  have hpar : ComputableInPolyTime (fun q : _ × _ => q.1) encQ encPbstPar := fst encPbstPar encC
  have hsubs : ComputableInPolyTime (fun q : _ × _ => q.2) encQ encC := snd encPbstPar encC
  have hfind_test : ComputableInPolyTime
      (fun r : ((ℕ × (List (List ℕ) × List (ℕ × ℕ))) × List (List ℕ)) × List ℕ =>
        pbstCanSplit r.1.1.1 r.1.1.2.1 r.1.1.2.2 r.2) (encPair encQ encL) encBool := by
    simpa only [Function.comp_def] using
      computableInPolyTime_pbstCanSplit.comp ((hpar.comp (fst encQ encL)).prod (snd encQ encL))
  have hfind := findWithInput
    (test := fun q S => pbstCanSplit q.1.1 q.1.2.1 q.1.2.2 S) hsubs hfind_test
  have hbody : ComputableInPolyTime
      (fun r : ((ℕ × (List (List ℕ) × List (ℕ × ℕ))) × List (List ℕ)) × List ℕ =>
        let V := List.range r.1.1.2.1.length
        let L := pbstCutLeft r.1.1.2.1 r.1.1.2.2 r.2
        let S₁ := V.filter fun v => decide (v ∈ r.2) && decide (v ∈ L)
        let S₂ := V.filter fun v => decide (v ∈ r.2) && !decide (v ∈ S₁)
        S₁ :: S₂ :: r.1.2.filter fun T => !decide (T = r.2))
      (encPair encQ encL) encC := by
    let encR := encPair encQ encL
    have rDM : ComputableInPolyTime (fun r : _ × List ℕ => r.1.1.2) encR encDM :=
      (snd encNat encDM).comp (hpar.comp (fst encQ encL))
    have rD : ComputableInPolyTime (fun r : _ × List ℕ => r.1.1.2.1)
        encR KCenter.encDistMatrix := (fst KCenter.encDistMatrix (encList encEdge)).comp rDM
    have rSubs : ComputableInPolyTime (fun r : _ × List ℕ => r.1.2) encR encC :=
      hsubs.comp (fst encQ encL)
    have rS : ComputableInPolyTime (fun r : _ × List ℕ => r.2) encR encL := snd encQ encL
    have rV : ComputableInPolyTime
        (fun r : _ × List ℕ => List.range r.1.1.2.1.length) encR encL := by
      simpa only [Function.comp_def] using computableInPolyTime_rangeNat ((length encL).comp rD)
    have rL : ComputableInPolyTime
        (fun r : _ × List ℕ => pbstCutLeft r.1.1.2.1 r.1.1.2.2 r.2) encR encL := by
      simpa only [Function.comp_def] using computableInPolyTime_pbstCutLeft.comp (rDM.prod rS)
    have rS1 : ComputableInPolyTime
        (fun r : _ × List ℕ =>
          (List.range r.1.1.2.1.length).filter fun v =>
            decide (v ∈ r.2) && decide (v ∈ pbstCutLeft r.1.1.2.1 r.1.1.2.2 r.2)) encR encL := by
      simpa only [Function.comp_def] using
        computableInPolyTime_pbstFilterInter.comp ((rV.prod rS).prod rL)
    have rS2 : ComputableInPolyTime
        (fun r : _ × List ℕ =>
          (List.range r.1.1.2.1.length).filter fun v =>
            decide (v ∈ r.2) &&
              !decide (v ∈ (List.range r.1.1.2.1.length).filter fun v =>
                decide (v ∈ r.2) && decide (v ∈ pbstCutLeft r.1.1.2.1 r.1.1.2.2 r.2)))
        encR encL := by
      simpa only [Function.comp_def] using
        computableInPolyTime_pbstFilterDiff.comp ((rV.prod rS).prod rS1)
    have rRest : ComputableInPolyTime
        (fun r : _ × List ℕ => r.1.2.filter fun T => !decide (T = r.2)) encR encC := by
      simpa only [Function.comp_def] using computableInPolyTime_pbstEraseBlock.comp (rSubs.prod rS)
    exact cons' rS1 (cons' rS2 rRest)
  have hstep := optionElimWithInput
    (body := fun (q : (ℕ × (List (List ℕ) × List (ℕ × ℕ))) × List (List ℕ)) (S : List ℕ) =>
      let V := List.range q.1.2.1.length
      let L := pbstCutLeft q.1.2.1 q.1.2.2 S
      let S₁ := V.filter fun v => decide (v ∈ S) && decide (v ∈ L)
      let S₂ := V.filter fun v => decide (v ∈ S) && !decide (v ∈ S₁)
      S₁ :: S₂ :: q.2.filter fun T => !decide (T = S))
    hfind hsubs hbody
  simpa only [pbstSplitStep] using hstep

private theorem pbstSplitStep_enc_growth (k : ℕ)
    (p : List (List ℕ) × List (ℕ × ℕ)) (subs : List (List ℕ)) :
    (encList (encList encNat) (pbstSplitStep (p.1.length / k) p.1 p.2 subs)).length ≤
      (encList (encList encNat) subs).length +
        (4 * (encList encNat (List.range p.1.length)).length + 4) := by
  dsimp only [pbstSplitStep]
  cases hf : subs.find? fun S => pbstCanSplit (p.1.length / k) p.1 p.2 S with
  | none => simp only [Option.elim_none]; omega
  | some S =>
    simp only [Option.elim_some]
    have hsub1 : ((List.range p.1.length).filter fun v =>
        decide (v ∈ S) && decide (v ∈ pbstCutLeft p.1 p.2 S)).Sublist
        (List.range p.1.length) := List.filter_sublist
    have hsub2 : ((List.range p.1.length).filter fun v =>
        decide (v ∈ S) &&
          !decide (v ∈ (List.range p.1.length).filter fun v =>
            decide (v ∈ S) && decide (v ∈ pbstCutLeft p.1 p.2 S))).Sublist
        (List.range p.1.length) := List.filter_sublist
    have hsub3 : (subs.filter fun T => !decide (T = S)).Sublist subs := List.filter_sublist
    have hl1 := length_encList_sublist encNat hsub1
    have hl2 := length_encList_sublist encNat hsub2
    have hl3 := length_encList_sublist (encList encNat) hsub3
    simp only [encList_cons, List.length_append, length_frame]
    omega

/-- `pbstFinalSubs k` is computable in polynomial time for any fixed `k : ℕ`. -/
theorem computableInPolyTime_pbstFinalSubs (k : ℕ) :
    ComputableInPolyTime
      (fun p : List (List ℕ) × List (ℕ × ℕ) => pbstFinalSubs k p.1 p.2)
      (encPair KCenter.encDistMatrix (encList (encPair encNat encNat)))
      (encList (encList encNat)) := by
  let encEdge := encPair encNat encNat
  let encL := encList encNat
  let encC := encList encL
  let encDM := encPair KCenter.encDistMatrix (encList encEdge)
  have hD : ComputableInPolyTime (fun p : List (List ℕ) × List (ℕ × ℕ) => p.1)
      encDM KCenter.encDistMatrix := fst KCenter.encDistMatrix (encList encEdge)
  have hDlen : ComputableInPolyTime (fun p : List (List ℕ) × List (ℕ × ℕ) => p.1.length)
      encDM encNat := unary_to_binary.comp ((length encL).comp hD)
  have hn : ComputableInPolyTime (fun p : List (List ℕ) × List (ℕ × ℕ) => p.1.length / k)
      encDM encNat := by
    simpa only [Function.comp_def] using binary_div.comp (hDlen.prod (const k))
  have hpar : ComputableInPolyTime
      (fun p : List (List ℕ) × List (ℕ × ℕ) => (p.1.length / k, p)) encDM encPbstPar :=
    hn.prod id'
  have hV : ComputableInPolyTime (fun p : List (List ℕ) × List (ℕ × ℕ) => List.range p.1.length)
      encDM encL := by
    simpa only [Function.comp_def] using computableInPolyTime_rangeNat ((length encL).comp hD)
  have hinit : ComputableInPolyTime
      (fun p : List (List ℕ) × List (ℕ × ℕ) => [List.range p.1.length]) encDM encC :=
    cons' hV (const [])
  have hpoly : PolyBounded (fun p : List (List ℕ) × List (ℕ × ℕ) => (encDM p).length)
      (fun p => 4 * (encList encNat (List.range p.1.length)).length + 4) :=
    ((PolyBounded.const 4).mul hV.polyBounded_length).add (.const 4)
  simpa only [pbstFinalSubs] using
    iterateWith_of_bounded_growth
      (encIn := encDM) (encPar := encPbstPar) (encState := encC)
      (par := fun p => (p.1.length / k, p))
      (count := fun _ => k)
      (init := fun p => [List.range p.1.length])
      (step := fun par subs => pbstSplitStep par.1 par.2.1 par.2.2 subs)
      (growth := fun p => 4 * (encList encNat (List.range p.1.length)).length + 4)
      hpar (const k) hinit computableInPolyTime_pbstSplitStep hpoly (pbstSplitStep_enc_growth k)

/-! ### Correctness and global cut lower bound of `pbstFinalSubs` -/

private theorem perm_filter_append_not_pbst {α : Type*} (xs : List α) (p : α → Bool) :
    xs.Perm (xs.filter p ++ xs.filter fun x => !p x) := by
  induction xs with
  | nil => simp
  | cons a t ih =>
    simp only [List.filter_cons]
    cases p a
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false]
      exact (ih.cons a).trans List.perm_middle.symm
    · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, List.cons_append]
      exact ih.cons a

private theorem pbstFinalSubs_inv {k n : ℕ} {D : List (List ℕ)}
    (hK : KCenter.IsInstance D) (hk : 1 ≤ k) (hn : 1 ≤ n) (hDlen : D.length = k * n) :
    let mst := kruskalMST D (List.range D.length)
    let subs := pbstFinalSubs k D mst
    (∀ S ∈ subs,
      S.Nodup ∧ S ≠ [] ∧ (∀ v ∈ S, v < D.length) ∧
      (edgeListGraph D S (inducedEdges S mst)).IsTree ∧
      HasBottleneckCutProp D S (inducedEdges S mst) ∧
      (∃ kS, 1 ≤ kS ∧ kS ≤ k ∧ S.length = kS * n) ∧
      (∀ e ∈ inducedEdges S mst, ∀ a ∈ S, ∀ b < D.length, b ∉ S →
        matGet D e.1 e.2 ≤ matGet D a b) ∧
      pbstCanSplit n D mst S = false) ∧
    (∀ v < D.length, ∃! i : Fin subs.length, v ∈ subs[i]) ∧
    (subs.map List.length).sum = D.length := by
  intro mst subs
  have hdiv : D.length / k = n := by rw [hDlen, Nat.mul_div_right n (by omega)]
  have hDpos : 0 < D.length := by nlinarith
  have hVne : List.range D.length ≠ [] := by intro h; rw [List.range_eq_nil] at h; omega
  have hVb : ∀ v ∈ List.range D.length, v < D.length := fun v hv => List.mem_range.mp hv
  have hmst_tree := kruskalMST_isTree (D := D) hVne hVb
  have hmst_cut := hasBottleneckCutProp_kruskalMST (IsSymmetricDistMatrix.of_kCenter hK) hVne hVb
  have hmst_in : ∀ e ∈ mst, e.1 ∈ List.range D.length ∧ e.2 ∈ List.range D.length ∧ e.1 < e.2 :=
    fun _ he => kruskalMST_mem_verts hVb he
  let Inv (r : ℕ) (cur : List (List ℕ)) : Prop :=
    (∀ S ∈ cur,
      S.Nodup ∧ S ≠ [] ∧ (∀ v ∈ S, v < D.length) ∧
      (edgeListGraph D S (inducedEdges S mst)).IsTree ∧
      HasBottleneckCutProp D S (inducedEdges S mst) ∧
      (∃ kS, 1 ≤ kS ∧ kS ≤ k ∧ S.length = kS * n) ∧
      (∀ e ∈ inducedEdges S mst, ∀ a ∈ S, ∀ b < D.length, b ∉ S →
        matGet D e.1 e.2 ≤ matGet D a b)) ∧
    (∀ v < D.length, ∃! i : Fin cur.length, v ∈ cur[i]) ∧
    (cur.map List.length).sum = D.length ∧
    ((∀ S ∈ cur, pbstCanSplit n D mst S = false) ∨ r + 1 ≤ cur.length)
  have hInv : ∀ r, Inv r ((pbstSplitStep n D mst)^[r] [List.range D.length]) := by
    intro r
    induction r with
    | zero =>
      dsimp only [Function.iterate_zero, id_eq, Inv]
      refine ⟨?_, ?_, by simp, Or.inr (by simp)⟩
      · intro S hS
        rw [List.mem_singleton] at hS; subst hS
        have hind : inducedEdges (List.range D.length) mst = mst :=
          List.filter_eq_self.mpr fun e he => by
            have := hmst_in e he; simp [this.1, this.2.1]
        rw [hind]
        exact ⟨List.nodup_range, hVne, hVb, hmst_tree, hmst_cut, ⟨k, hk, le_rfl, by simp [hDlen]⟩,
          fun _ _ _ _ b hb hnot => absurd (List.mem_range.mpr hb) hnot⟩
      · intro v hv
        refine ⟨⟨0, by simp⟩, by simp [hv], fun j _ =>
          Fin.ext (by have hj := j.2; simp only [List.length_singleton] at hj; dsimp only; omega)⟩
    | succ r ih =>
      rw [Function.iterate_succ_apply']
      set cur := (pbstSplitStep n D mst)^[r] [List.range D.length]
      obtain ⟨hblocks, hpart, hsum, hprog⟩ := ih
      dsimp only [Inv, pbstSplitStep]
      cases hf : cur.find? fun S => pbstCanSplit n D mst S with
      | none =>
        simp only [Option.elim_none]
        refine ⟨hblocks, hpart, hsum, Or.inl fun S hS => ?_⟩
        exact Bool.eq_false_iff.mpr (by simpa using List.find?_eq_none.mp hf S hS)
      | some S =>
        simp only [Option.elim_some]
        have hS_mem : S ∈ cur := List.mem_of_find?_eq_some hf
        have hS_can : pbstCanSplit n D mst S = true :=
          List.find?_some (p := fun T => pbstCanSplit n D mst T) hf
        obtain ⟨hSnd, hSne, hSb, hST, hScut, ⟨kS, hkS1, hkSk, hSlen⟩, hSglob⟩ := hblocks S hS_mem
        set E := inducedEdges S mst
        have hEne : E ≠ [] := by
          intro hE0
          have hE0' : inducedEdges S mst = [] := hE0
          simp only [pbstCanSplit, hE0', List.isEmpty_nil, ↓reduceIte,
            Bool.false_eq_true] at hS_can
        have hE_in : ∀ x ∈ E, x.1 ∈ S ∧ x.2 ∈ S ∧ x.1 ≠ x.2 := fun x hx => by
          obtain ⟨hxM, hx1, hx2⟩ := mem_inducedEdges.mp hx
          exact ⟨hx1, hx2, Nat.ne_of_lt (hmst_in x hxM).2.2⟩
        set e := longestEdgeOf D E
        obtain ⟨heE, he_max⟩ := longestEdgeOf_spec D hEne
        obtain ⟨hLnd, hRnd, hLsub, hRsub, hLRcov, hLRdisj, he1L, he2R, hELin, hERin,
          hLT, hRT, hLcut, hRcut, hLRcross⟩ := treeCut_spec hSnd hSb hE_in hST hScut heE
        set L := pbstCutLeft D mst S
        set S₁ := (List.range D.length).filter fun v => decide (v ∈ S) && decide (v ∈ L)
        set S₂ := (List.range D.length).filter fun v => decide (v ∈ S) && !decide (v ∈ S₁)
        have hS1_iff : ∀ v, v ∈ S₁ ↔ v ∈ L := fun v => by
          simp only [S₁, List.mem_filter, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨fun h => h.2.2, fun h => ⟨hSb v (hLsub v h), hLsub v h, h⟩⟩
        have hS2_iff : ∀ v, v ∈ S₂ ↔ v ∈ S.filter fun u => !decide (u ∈ L) := fun v => by
          simp only [S₂, List.mem_filter, List.mem_range, Bool.and_eq_true, Bool.not_eq_true',
            decide_eq_true_eq, decide_eq_false_iff_not, hS1_iff]
          exact ⟨fun h => ⟨h.2.1, h.2.2⟩, fun h => ⟨hSb v h.1, h.1, h.2⟩⟩
        have hS1_nd : S₁.Nodup := List.nodup_range.filter _
        have hS2_nd : S₂.Nodup := List.nodup_range.filter _
        have hS1_ne : S₁ ≠ [] := by
          intro h; have := (hS1_iff e.1).mpr he1L; rw [h] at this; simp at this
        have hS2_ne : S₂ ≠ [] := by
          intro h; have := (hS2_iff e.2).mpr he2R; rw [h] at this; simp at this
        have hS1_b : ∀ v ∈ S₁, v < D.length := fun v hv => hSb v (hLsub v ((hS1_iff v).mp hv))
        have hS2_b : ∀ v ∈ S₂, v < D.length := fun v hv => hSb v (hRsub v ((hS2_iff v).mp hv))
        have hind_sub : ∀ (A : List ℕ), (∀ v ∈ A, v ∈ S) →
            inducedEdges A mst = inducedEdges A E := fun A hA =>
          (inducedEdges_inducedEdges_of_subset hA).symm
        have hE1_eq : inducedEdges S₁ mst = inducedEdges L E := by
          rw [hind_sub S₁ (fun v hv => hLsub v ((hS1_iff v).mp hv))]
          exact inducedEdges_congr hS1_iff
        have hE2_eq :
            inducedEdges S₂ mst = inducedEdges (S.filter fun u => !decide (u ∈ L)) E := by
          rw [hind_sub S₂ (fun v hv => hRsub v ((hS2_iff v).mp hv))]
          exact inducedEdges_congr hS2_iff
        have hT1 := tree_and_cut_of_mem_iff (fun v => (hS1_iff v).symm) hLT hLcut
        have hT2 := tree_and_cut_of_mem_iff (fun v => (hS2_iff v).symm) hRT hRcut
        have hcan' : 0 < L.length ∧ L.length < S.length ∧ L.length % n = 0 := by
          have hne_b : (inducedEdges S mst).isEmpty = false := List.isEmpty_eq_false_iff.mpr hEne
          simp only [pbstCanSplit, hne_b, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
            decide_eq_true_eq] at hS_can
          exact ⟨hS_can.1.1, hS_can.1.2, hS_can.2⟩
        have hS1_len : S₁.length = L.length := by
          change L.Nodup at hLnd
          rw [← List.toFinset_card_of_nodup hS1_nd, ← List.toFinset_card_of_nodup hLnd]
          congr 1; ext v; simp only [List.mem_toFinset, hS1_iff]
        have hS12_sum : S₁.length + S₂.length = S.length := by
          rw [← List.toFinset_card_of_nodup hS1_nd, ← List.toFinset_card_of_nodup hS2_nd,
            ← List.toFinset_card_of_nodup hSnd, ← Finset.card_union_of_disjoint]
          · congr 1; ext v
            simp only [Finset.mem_union, List.mem_toFinset, hS1_iff, hS2_iff]
            exact ⟨fun h => h.elim (hLsub v) (hRsub v), hLRcov v⟩
          · rw [Finset.disjoint_left]
            intro v hv1 hv2
            exact hLRdisj v ⟨(hS1_iff v).mp (List.mem_toFinset.mp hv1),
              (hS2_iff v).mp (List.mem_toFinset.mp hv2)⟩
        set k₁ := L.length / n
        have hk1_mul : k₁ * n = L.length := by
          have h1 := Nat.div_add_mod L.length n
          rw [hcan'.2.2, Nat.add_zero, Nat.mul_comm] at h1
          exact h1
        have hk1_pos : 1 ≤ k₁ := by nlinarith
        have hk1_lt : k₁ < kS := by nlinarith
        have hS1_mul : S₁.length = k₁ * n := by omega
        have hS2_mul : S₂.length = (kS - k₁) * n := by
          have : (kS - k₁) * n + k₁ * n = kS * n := by
            rw [← Nat.add_mul, Nat.sub_add_cancel (le_of_lt hk1_lt)]
          omega
        have hS1_glob : ∀ x ∈ inducedEdges S₁ mst, ∀ a ∈ S₁, ∀ b < D.length, b ∉ S₁ →
            matGet D x.1 x.2 ≤ matGet D a b := by
          intro x hx a ha b hb hb_not
          rw [hE1_eq] at hx
          have hxE : x ∈ E := (hELin x hx).1
          have hxe : matGet D x.1 x.2 ≤ matGet D e.1 e.2 := he_max x hxE
          by_cases hbS : b ∈ S
          · have hbR : b ∈ S.filter fun u => !decide (u ∈ L) :=
              List.mem_filter.mpr
                ⟨hbS, by simp [show b ∉ L from fun h => hb_not ((hS1_iff b).mpr h)]⟩
            exact hxe.trans (hLRcross a ((hS1_iff a).mp ha) b hbR)
          · exact hxe.trans (hSglob e heE a (hLsub a ((hS1_iff a).mp ha)) b hb hbS)
        have hS2_glob : ∀ x ∈ inducedEdges S₂ mst, ∀ a ∈ S₂, ∀ b < D.length, b ∉ S₂ →
            matGet D x.1 x.2 ≤ matGet D a b := by
          intro x hx a ha b hb hb_not
          rw [hE2_eq] at hx
          have hxE : x ∈ E := (hERin x hx).1
          have hxe : matGet D x.1 x.2 ≤ matGet D e.1 e.2 := he_max x hxE
          by_cases hbS : b ∈ S
          · have hbL : b ∈ L := by
              rcases hLRcov b hbS with h | h
              · exact h
              · exact absurd ((hS2_iff b).mpr h) hb_not
            have hsym : matGet D b a = matGet D a b := hK.isMetric.symm b hb a (hS2_b a ha)
            exact hxe.trans (hsym ▸ hLRcross b hbL a ((hS2_iff a).mp ha))
          · exact hxe.trans (hSglob e heE a (hRsub a ((hS2_iff a).mp ha)) b hb hbS)
        have hcur_nd : cur.Nodup := by
          rw [List.nodup_iff_injective_getElem]
          intro i j hEq
          have hi_ne := (hblocks cur[i] (List.getElem_mem i.2)).2.1
          obtain ⟨v, _, hv⟩ := List.exists_cons_of_ne_nil hi_ne
          have hvi : v ∈ cur[i] := hv ▸ List.mem_cons_self
          have hvj : v ∈ cur[j] := by have hEq' : cur[i] = cur[j] := hEq; exact hEq' ▸ hvi
          have hvlt := (hblocks cur[i] (List.getElem_mem i.2)).2.2.1 v hvi
          obtain ⟨_, _, hu⟩ := hpart v hvlt
          exact (hu i hvi).trans (hu j hvj).symm
        set rest := cur.filter fun T => !decide (T = S)
        have hrest_perm : cur.Perm (S :: rest) := by
          have hfilt : cur.filter (fun T => decide (T = S)) = [S] := by
            have hnd_f : (cur.filter fun T => decide (T = S)).Nodup := hcur_nd.filter _
            have hmem_f : ∀ T, T ∈ cur.filter (fun T => decide (T = S)) ↔ T = S := fun T => by
              simp only [List.mem_filter, decide_eq_true_eq]
              exact ⟨fun h => h.2, fun h => ⟨h ▸ hS_mem, h⟩⟩
            cases hfl : cur.filter fun T => decide (T = S) with
            | nil => have := (hmem_f S).mpr rfl; rw [hfl] at this; simp at this
            | cons a t =>
              have ha : a = S := (hmem_f a).mp (hfl ▸ List.mem_cons_self)
              subst ha
              cases t with
              | nil => rfl
              | cons b _ =>
                have hb : b = a := (hmem_f b).mp (hfl ▸ List.mem_cons_of_mem _ List.mem_cons_self)
                rw [hfl, List.nodup_cons] at hnd_f
                exact absurd (hb ▸ List.mem_cons_self) hnd_f.1
          have h1 := perm_filter_append_not_pbst cur (fun T => decide (T = S))
          rw [hfilt, List.singleton_append] at h1
          exact h1
        have hlen_next : (S₁ :: S₂ :: rest).length = cur.length + 1 := by
          have := hrest_perm.length_eq; simp at this ⊢; omega
        change Inv (r + 1) (S₁ :: S₂ :: rest)
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro T hT
          simp only [List.mem_cons] at hT
          rcases hT with rfl | rfl | hTr
          · exact ⟨hS1_nd, hS1_ne, hS1_b, hE1_eq ▸ hT1.1, hE1_eq ▸ hT1.2,
              ⟨k₁, hk1_pos, by omega, hS1_mul⟩, hS1_glob⟩
          · exact ⟨hS2_nd, hS2_ne, hS2_b, hE2_eq ▸ hT2.1, hE2_eq ▸ hT2.2,
              ⟨kS - k₁, by omega, by omega, hS2_mul⟩, hS2_glob⟩
          · exact hblocks T (List.mem_filter.mp hTr).1
        · intro v hv
          obtain ⟨i0, hv_i0, hu_i0⟩ := hpart v hv
          by_cases hvS : v ∈ S
          · rcases hLRcov v hvS with hvL | hvR
            · refine ⟨⟨0, by simp⟩, (hS1_iff v).mpr hvL, fun j hj => ?_⟩
              cases j with | mk jn hjn =>
              cases jn with
              | zero => rfl
              | succ jn' =>
                cases jn' with
                | zero => exact absurd ⟨hvL, (hS2_iff v).mp (by simpa using hj)⟩ (hLRdisj v)
                | succ jn'' =>
                  have hT_mem : rest[jn'']'(by simp at hjn; omega) ∈ rest := List.getElem_mem _
                  have hT_cur : rest[jn'']'(by simp at hjn; omega) ∈ cur :=
                    (List.mem_filter.mp hT_mem).1
                  have hT_ne : rest[jn'']'(by simp at hjn; omega) ≠ S := by
                    have := (List.mem_filter.mp hT_mem).2; simpa using this
                  obtain ⟨j0, hj0, hEqj⟩ := List.getElem_of_mem hT_cur
                  obtain ⟨iS, hiS, hEqS⟩ := List.getElem_of_mem hS_mem
                  have hidx := (hu_i0 ⟨j0, hj0⟩ (by simpa [hEqj] using hj)).trans
                    (hu_i0 ⟨iS, hiS⟩ (by simpa [hEqS] using hvS)).symm
                  exact absurd
                    (hEqj.symm.trans ((congrArg (fun idx : Fin cur.length => cur[idx]) hidx).trans
                      hEqS))
                    hT_ne
            · refine ⟨⟨1, by simp⟩, (hS2_iff v).mpr hvR, fun j hj => ?_⟩
              cases j with | mk jn hjn =>
              cases jn with
              | zero => exact absurd ⟨(hS1_iff v).mp (by simpa using hj), hvR⟩ (hLRdisj v)
              | succ jn' =>
                cases jn' with
                | zero => rfl
                | succ jn'' =>
                  have hT_mem : rest[jn'']'(by simp at hjn; omega) ∈ rest := List.getElem_mem _
                  have hT_cur : rest[jn'']'(by simp at hjn; omega) ∈ cur :=
                    (List.mem_filter.mp hT_mem).1
                  have hT_ne : rest[jn'']'(by simp at hjn; omega) ≠ S := by
                    have := (List.mem_filter.mp hT_mem).2; simpa using this
                  obtain ⟨j0, hj0, hEqj⟩ := List.getElem_of_mem hT_cur
                  obtain ⟨iS, hiS, hEqS⟩ := List.getElem_of_mem hS_mem
                  have hidx := (hu_i0 ⟨j0, hj0⟩ (by simpa [hEqj] using hj)).trans
                    (hu_i0 ⟨iS, hiS⟩ (by simpa [hEqS] using hvS)).symm
                  exact absurd
                    (hEqj.symm.trans ((congrArg (fun idx : Fin cur.length => cur[idx]) hidx).trans
                      hEqS))
                    hT_ne
          · have hneS : cur[i0] ≠ S := fun h => hvS (h ▸ hv_i0)
            have hmem_r : cur[i0] ∈ rest :=
              List.mem_filter.mpr ⟨List.getElem_mem i0.2, by
                simp only [Bool.not_eq_true', decide_eq_false_iff_not]; exact hneS⟩
            obtain ⟨j0, hj0, hEqj⟩ := List.getElem_of_mem hmem_r
            refine ⟨⟨j0 + 2, by simp; omega⟩, by simpa [hEqj] using hv_i0, fun j hj => ?_⟩
            cases j with | mk jn hjn =>
            cases jn with
            | zero => exact absurd (hLsub v ((hS1_iff v).mp (by simpa using hj))) hvS
            | succ jn' =>
              cases jn' with
              | zero => exact absurd (hRsub v ((hS2_iff v).mp (by simpa using hj))) hvS
              | succ jn'' =>
                have hT_cur : rest[jn'']'(by simp at hjn; omega) ∈ cur :=
                  (List.mem_filter.mp (List.getElem_mem _)).1
                obtain ⟨i1, hi1, hEqi1⟩ := List.getElem_of_mem hT_cur
                have hi1_eq : (⟨i1, hi1⟩ : Fin cur.length) = i0 :=
                  hu_i0 ⟨i1, hi1⟩ (by simpa [hEqi1] using hj)
                have hrest_eq : rest[jn'']'(by simp at hjn; omega) = rest[j0]'hj0 := by
                  rw [← hEqi1, hEqj]; exact congrArg (fun idx : Fin cur.length => cur[idx]) hi1_eq
                have hidx_eq := (List.nodup_iff_injective_getElem.mp (hcur_nd.filter _))
                  (a₁ := ⟨jn'', by simp at hjn; omega⟩) (a₂ := ⟨j0, hj0⟩) hrest_eq
                have hval : jn'' = j0 := congrArg Fin.val hidx_eq
                exact Fin.ext (by dsimp only; omega)
        · have hsum_perm : (cur.map List.length).sum = ((S :: rest).map List.length).sum :=
            (hrest_perm.map List.length).sum_eq
          rw [hsum_perm, List.map_cons, List.sum_cons] at hsum
          simp only [List.map_cons, List.sum_cons]
          omega
        · rcases hprog with hall | hlen
          · exact absurd hS_can (by rw [hall S hS_mem]; decide)
          · right; omega
  have hfinal : Inv k subs := by
    dsimp only [subs, pbstFinalSubs]
    rw [hdiv]
    exact hInv k
  obtain ⟨hblocks, hpart, hsum, hprog⟩ := hfinal
  have hunsplittable : ∀ S ∈ subs, pbstCanSplit n D mst S = false := by
    rcases hprog with h | hlen
    · exact h
    · exfalso
      have hlen_le : subs.length * n ≤ D.length := by
        have hge : ∀ S ∈ subs, n ≤ S.length := by
          intro S hS
          obtain ⟨_, _, _, _, _, ⟨kS, hkS1, _, hSlen⟩, _⟩ := hblocks S hS
          nlinarith
        have hsum_ge : ∀ (L : List (List ℕ)), (∀ S ∈ L, n ≤ S.length) →
            L.length * n ≤ (L.map List.length).sum := by
          intro L; induction L with
          | nil => intro _; simp
          | cons a t ih =>
            intro h
            simp only [List.length_cons, List.map_cons, List.sum_cons, Nat.add_mul, Nat.one_mul]
            have h1 := h a List.mem_cons_self
            have h2 := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
            omega
        rw [← hsum]
        exact hsum_ge subs hge
      nlinarith
  refine ⟨fun S hS => ?_, hpart, hsum⟩
  obtain ⟨hSnd, hSne, hSb, hST, hScut, hkS, hSglob⟩ := hblocks S hS
  exact ⟨hSnd, hSne, hSb, hST, hScut, hkS, hSglob, hunsplittable S hS⟩

/-- Specification of `pbstFinalSubs` on any valid metric $k$-PBST instance: partitions `range |D|`
into unsplittable MST subtrees of sizes `kS * n` (`1 ≤ kS ≤ k`) whose induced MST edges all have
weight `≤ pbstOutputBottleneckNat D opt` for every feasible $k$-PBST solution `opt`. -/
theorem pbstFinalSubs_spec {k n : ℕ} {D : List (List ℕ)}
    (hK : KCenter.IsInstance D) (hk : 1 ≤ k) (hn : 1 ≤ n) (hDlen : D.length = k * n) :
    let mst := kruskalMST D (List.range D.length)
    let subs := pbstFinalSubs k D mst
    (∀ S ∈ subs,
      S.Nodup ∧ S ≠ [] ∧ (∀ v ∈ S, v < D.length) ∧
      (edgeListGraph D S (inducedEdges S mst)).IsTree ∧
      HasBottleneckCutProp D S (inducedEdges S mst) ∧
      (∃ kS, 1 ≤ kS ∧ kS ≤ k ∧ S.length = kS * n) ∧
      (∀ parts, IsFeasibleEncodedPBST k D parts →
        ∀ e ∈ inducedEdges S mst, matGet D e.1 e.2 ≤ pbstOutputBottleneckNat D parts)) ∧
    (∀ v < D.length, ∃! i : Fin subs.length, v ∈ subs[i]) ∧
    (subs.map List.length).sum = D.length := by
  intro mst subs
  have hVb : ∀ v ∈ List.range D.length, v < D.length := fun v hv => List.mem_range.mp hv
  have hmst_in : ∀ e ∈ mst, e.1 ∈ List.range D.length ∧ e.2 ∈ List.range D.length ∧ e.1 < e.2 :=
    fun _ he => kruskalMST_mem_verts hVb he
  obtain ⟨hblocks, hpart, hsum⟩ := pbstFinalSubs_inv hK hk hn hDlen
  refine ⟨fun S hS => ?_, hpart, hsum⟩
  obtain ⟨hSnd, hSne, hSb, hST, hScut, ⟨kS, hkS1, hkSk, hSlen⟩, hSglob, hSunspl⟩ := hblocks S hS
  refine ⟨hSnd, hSne, hSb, hST, hScut, ⟨kS, hkS1, hkSk, hSlen⟩, fun parts hfeas => ?_⟩
  set E := inducedEdges S mst
  by_cases hE0 : E = []
  · intro e he; rw [hE0] at he; simp at he
  · set e := longestEdgeOf D E
    obtain ⟨heE, he_max⟩ := longestEdgeOf_spec D hE0
    have hE_in : ∀ x ∈ E, x.1 ∈ S ∧ x.2 ∈ S ∧ x.1 ≠ x.2 := fun x hx => by
      obtain ⟨hxM, hx1, hx2⟩ := mem_inducedEdges.mp hx
      exact ⟨hx1, hx2, Nat.ne_of_lt (hmst_in x hxM).2.2⟩
    obtain ⟨hLnd, _, hLsub, hRsub, _, hLRdisj, he1L, he2R, _, _, _, _, _, _, hLRcross⟩ :=
      treeCut_spec hSnd hSb hE_in hST hScut heE
    set L := pbstCutLeft D mst S
    have hcross_opt : ∃ c : Fin parts.length, ∃ a b : selectedVerts D parts[c].1,
        (edgeListGraph D parts[c].1 parts[c].2).Adj a b ∧ a.1.1 ∈ L ∧ b.1.1 ∉ L := by
      obtain ⟨hplen, hptree, hpcard, hpdisj⟩ := isFeasibleEncodedPBST_iff.mp hfeas
      by_contra hno
      push Not at hno
      have htree_pure : ∀ c : Fin parts.length,
          (∀ x : selectedVerts D parts[c].1, x.1.1 ∈ L) ∨
          (∀ x : selectedVerts D parts[c].1, x.1.1 ∉ L) := by
        intro c
        obtain ⟨x0⟩ := (hptree c).1.nonempty
        by_cases hx0 : x0.1.1 ∈ L
        · left; intro y
          obtain ⟨w⟩ := (hptree c).1 x0 y
          have hstay : ∀ {u v : selectedVerts D parts[c].1}
              (q : (edgeListGraph D parts[c].1 parts[c].2).Walk u v), u.1.1 ∈ L → v.1.1 ∈ L := by
            intro u v q
            induction q with
            | nil => exact id
            | @cons u₁ v₁ _ huv _ ih => exact fun hu => ih (hno c u₁ v₁ huv hu)
          exact hstay w hx0
        · right; intro y hy
          obtain ⟨w⟩ := (hptree c).1 y x0
          have hstay : ∀ {u v : selectedVerts D parts[c].1}
              (q : (edgeListGraph D parts[c].1 parts[c].2).Walk u v), u.1.1 ∈ L → v.1.1 ∈ L := by
            intro u v q
            induction q with
            | nil => exact id
            | @cons u₁ v₁ _ huv _ ih => exact fun hu => ih (hno c u₁ v₁ huv hu)
          exact hx0 (hstay w hy)
      classical
      have hcard_each : ∀ c : Fin parts.length, (selectedVerts D parts[c].1).card = n := fun c => by
        have h1 := hpcard c
        have : (selectedVerts D parts[c].1).card * k = n * k := by
          rw [h1, hDlen, Nat.mul_comm]
        exact Nat.eq_of_mul_eq_mul_right (by omega) this
      have hcov_all : Finset.univ.biUnion (fun c : Fin parts.length => selectedVerts D parts[c].1) =
          (Finset.univ : Finset (Fin D.length)) := by
        apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
        rw [Finset.card_biUnion (fun c₁ _ c₂ _ hne => hpdisj hne),
          Finset.sum_const_nat (fun c _ => hcard_each c), Finset.card_univ, Fintype.card_fin,
          hplen, Finset.card_univ, Fintype.card_fin, hDlen]
      let inL : Finset (Fin parts.length) :=
        Finset.univ.filter fun c => ∀ x : selectedVerts D parts[c].1, x.1.1 ∈ L
      have hLset_eq : selectedVerts D L =
          inL.biUnion (fun c => selectedVerts D parts[c].1) := by
        ext x
        simp only [mem_selectedVerts, Finset.mem_biUnion, inL, Finset.mem_filter, Finset.mem_univ,
          true_and]
        constructor
        · intro hxL
          have hxu : x ∈ Finset.univ.biUnion
              (fun c : Fin parts.length => selectedVerts D parts[c].1) :=
            hcov_all ▸ Finset.mem_univ x
          obtain ⟨c, _, hxc⟩ := Finset.mem_biUnion.mp hxu
          refine ⟨c, ?_, mem_selectedVerts.mp hxc⟩
          rcases htree_pure c with h | h
          · exact h
          · exact absurd hxL (h ⟨x, hxc⟩)
        · rintro ⟨c, hcL, hxc⟩
          exact hcL ⟨x, mem_selectedVerts.mpr hxc⟩
      change L.Nodup at hLnd
      have hLcard : L.length = inL.card * n := by
        have h1 : (selectedVerts D L).card = L.length := by
          rw [← List.toFinset_card_of_nodup hLnd]
          refine Finset.card_bij (fun x _ => x.1) (fun x hx => List.mem_toFinset.mpr
            (mem_selectedVerts.mp hx)) (fun _ _ _ _ h => Fin.ext h) (fun v hv => ?_)
          have hvL : v ∈ L := List.mem_toFinset.mp hv
          exact ⟨⟨v, hSb v (hLsub v hvL)⟩, mem_selectedVerts.mpr hvL, rfl⟩
        rw [← h1, hLset_eq, Finset.card_biUnion (fun c₁ _ c₂ _ hne => hpdisj hne),
          Finset.sum_const_nat (fun c _ => hcard_each c)]
      have hLpos : 0 < L.length := List.length_pos_of_mem he1L
      have hLlt : L.length < S.length := by
        rw [← List.toFinset_card_of_nodup hLnd, ← List.toFinset_card_of_nodup hSnd]
        refine Finset.card_lt_card
          (Finset.ssubset_iff_subset_ne.mpr ⟨fun x hx => ?_, fun hEq => ?_⟩)
        · exact List.mem_toFinset.mpr (hLsub x (List.mem_toFinset.mp hx))
        · have he2_in : e.2 ∈ S.toFinset := List.mem_toFinset.mpr (hRsub e.2 he2R)
          rw [← hEq, List.mem_toFinset] at he2_in
          exact hLRdisj e.2 ⟨he2_in, he2R⟩
      have hcan_true : pbstCanSplit n D mst S = true := by
        have hne_b : (inducedEdges S mst).isEmpty = false := List.isEmpty_eq_false_iff.mpr hE0
        simp only [pbstCanSplit, hne_b, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
          decide_eq_true_eq]
        exact ⟨⟨hLpos, hLlt⟩, by rw [hLcard, Nat.mul_mod_left]⟩
      rw [hSunspl] at hcan_true
      simp at hcan_true
    obtain ⟨c, a, b, hab, haL, hb_not⟩ := hcross_opt
    have he_le_ab : matGet D e.1 e.2 ≤ matGet D a.1.1 b.1.1 := by
      by_cases hbS : b.1.1 ∈ S
      · have hbR : b.1.1 ∈ S.filter fun u => !decide (u ∈ L) :=
          List.mem_filter.mpr ⟨hbS, by simp [hb_not]⟩
        exact hLRcross a.1.1 haL b.1.1 hbR
      · exact hSglob e heE a.1.1 (hLsub a.1.1 haL) b.1.1 b.1.2 hbS
    have hab_le_opt : matGet D a.1.1 b.1.1 ≤ pbstOutputBottleneckNat D parts := by
      have h1 := pbstOutputBottleneckNat_le_iff.mp (le_refl (pbstOutputBottleneckNat D parts)) c
      exact graphBottleneckNat_le_iff.mp h1 a b hab
    intro x hx
    exact (he_max x hx).trans (he_le_ab.trans hab_le_opt)

end Papers.arxiv_2111_05780
