module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexey Barsukov, Mamadou Moustapha Kanté,
   "Generalisations of Matrix Partitions : Complexity and Obstructions", arXiv:2107.13809,
   https://arxiv.org/abs/2107.13809, DOI: https://doi.org/10.1016/j.tcs.2024.114652. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_13809.OneToBinaryWitnessDef
public import Papers.arxiv_2107_13809.OneToBinaryReduce

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Unconditional Non-Vacuity Witness for `BulinGadgetScheme` and `prop_twotoincomplete`

This module verifies that `witnessBulinData` satisfies all five Bulín gadget conditions of
Section 5.3 (`mpartition_arxiv.tex:758-773`), including polynomial-time membership of
`MP_⋆(T^v)` and port rigidity (`witnessBulinScheme : BulinGadgetScheme`), and instantiates
`prop_twotoincomplete` on a concrete nontrivial core ternary `⋆`-structure `witnessTernaryTarget`
(`prop_twotoincomplete_nonvacuous`).
-/

public section

namespace Papers.arxiv_2107_13809

open Function PaperLib Cslib.Complexity Turing.MultiTapeTM

private theorem ptCongr {α β : Type} {eA : α ↪ List Bool} {eB : β ↪ List Bool}
    {f g : α → β} (hf : ComputableInPolyTime f eA eB) (h : ∀ x, g x = f x) :
    ComputableInPolyTime g eA eB :=
  hf.of_enc_eq fun x ↦ congrArg eB (h x)

private theorem mpStarGraph_witnessGadget_mem_P (v : PosetStar) :
    MPStarGraph (witnessBulinData.gadgetGraph v) ∈ P (encStar FinSignature.dirGraphSig) := by
  refine ⟨fun A ↦ decideWitnessRaw v (toRaw A),
    computableInPolyTime_fromStruct_of_raw ?_ (fun _ ↦ rfl),
    fun A ↦ (decideWitnessRaw_iff v A).symm⟩
  let Raw := ℕ × List (List PosetStar)
  let encR : Raw ↪ List Bool := encRaw encPosetStar
  have hraw := ComputableInPolyTime.id' (encIn := encR)
  have hn : ComputableInPolyTime (fun x : Raw ↦ x.1) encR encUnary := hraw.fst'
  have hev : ∀ {γ : Type} {encG : γ ↪ List Bool} {fr : γ → Raw} {fa fb : γ → ℕ},
      ComputableInPolyTime fr encG encR → ComputableInPolyTime fa encG encUnary →
      ComputableInPolyTime fb encG encUnary →
      ComputableInPolyTime (fun z ↦ rawLookup .zero 0 2 (fr z) [fa z, fb z])
        encG encPosetStar := fun hfr hfa hfb ↦
    computableInPolyTime_rawLookup PosetStar.zero 0 2 hfr
      (ComputableInPolyTime.cons' hfa
        (ComputableInPolyTime.cons' hfb (ComputableInPolyTime.const [])))
  have heq1 : ComputableInPolyTime (fun p : PosetStar ↦ p == .one) encPosetStar encBool :=
    ComputableInPolyTime.of_finite _
  have heq0 : ComputableInPolyTime (fun p : PosetStar ↦ p == .zero) encPosetStar encBool :=
    ComputableInPolyTime.of_finite _
  have hne0 : ComputableInPolyTime (fun p : PosetStar ↦ p != .zero) encPosetStar encBool :=
    ComputableInPolyTime.of_finite _
  have harcB : ∀ {γ : Type} {encG : γ ↪ List Bool} {fr : γ → Raw} {fa fb : γ → ℕ},
      ComputableInPolyTime fr encG encR → ComputableInPolyTime fa encG encUnary →
      ComputableInPolyTime fb encG encUnary →
      ComputableInPolyTime (fun z ↦
        !((rawLookup .zero 0 2 (fr z) [fa z, fa z] == .one) &&
          (rawLookup .zero 0 2 (fr z) [fb z, fb z] == .one)) &&
        (rawLookup .zero 0 2 (fr z) [fa z, fb z] != .zero)) encG encBool :=
    fun hfr hfa hfb ↦ ptAnd
      (ptNot
        (ptAnd (heq1.comp (hev hfr hfa hfa)) (heq1.comp (hev hfr hfb hfb))))
      (hne0.comp (hev hfr hfa hfb))
  -- Helper: poly-time reachability via `foldlWithInput_polySize`.
  have hrchPT : ∀ {γ : Type} {encG : γ ↪ List Bool} {fn fsrc : γ → ℕ} {st : γ → ℕ → ℕ → Bool},
      ComputableInPolyTime fn encG encUnary →
      ComputableInPolyTime fsrc encG encUnary →
      ComputableInPolyTime (fun p : (γ × ℕ) × ℕ ↦ st p.1.1 p.1.2 p.2)
        (encPair (encPair encG encUnary) encUnary) encBool →
      ComputableInPolyTime (fun z ↦
        (List.range (fn z)).foldl (fun cur _ ↦
          (List.range (fn z)).filter fun w ↦ cur.any (· == w) || cur.any (fun u ↦ st z u w))
          ((List.range (fn z)).filter (· == fsrc z))) encG (encList encUnary) := by
    intro γ encG fn fsrc st hfn hfsrc hst
    have hinit : ComputableInPolyTime (fun z ↦ (List.range (fn z)).filter (· == fsrc z))
        encG (encList encUnary) := by
      refine ComputableInPolyTime.filterWithInput (ComputableInPolyTime.range.comp hfn) ?_
      have hp := ComputableInPolyTime.id' (encIn := encPair encG encUnary)
      exact ComputableInPolyTime.unary_beq hp.snd' (hfsrc.comp hp.fst')
    have hbody : ComputableInPolyTime (fun q : (γ × List ℕ) × ℕ ↦
        (List.range (fn q.1.1)).filter fun w ↦
          q.1.2.any (· == w) || q.1.2.any (fun u ↦ st q.1.1 u w))
        (encPair (encPair encG (encList encUnary)) encUnary) (encList encUnary) := by
      have hq := ComputableInPolyTime.id'
        (encIn := encPair (encPair encG (encList encUnary)) encUnary)
      refine ComputableInPolyTime.filterWithInput
        (test := fun q w ↦ q.1.2.any (· == w) || q.1.2.any (fun u ↦ st q.1.1 u w))
        (ComputableInPolyTime.range.comp (hfn.comp hq.fst'.fst')) ?_
      let W := ((γ × List ℕ) × ℕ) × ℕ
      let encW : W ↪ List Bool :=
        encPair (encPair (encPair encG (encList encUnary)) encUnary) encUnary
      have hw := ComputableInPolyTime.id' (encIn := encW)
      have hcur := hw.fst'.fst'.snd'
      have ha1 := ComputableInPolyTime.anyWithInput (test := fun (w : W) (u : ℕ) ↦ u == w.2)
        hcur (by
          have hs := ComputableInPolyTime.id' (encIn := encPair encW encUnary)
          exact ComputableInPolyTime.unary_beq hs.snd' hs.fst'.snd')
      have ha2 := ComputableInPolyTime.anyWithInput
        (test := fun (w : W) (u : ℕ) ↦ st w.1.1.1 u w.2) hcur (by
          have hs := ComputableInPolyTime.id' (encIn := encPair encW encUnary)
          exact hst.comp ((hs.fst'.fst'.fst'.fst'.prod hs.snd').prod hs.fst'.snd'))
      exact ptOr ha1 ha2
    exact ComputableInPolyTime.foldlWith ComputableInPolyTime.id'
      (ComputableInPolyTime.range.comp hfn) hinit hbody
      (B := fun z ↦ (encList encUnary (List.range (fn z))).length)
      (ComputableInPolyTime.range.comp hfn).polyBounded_length
      (fun z i hi ↦ by
        have hsub :
            (((List.range (fn z)).take i).foldl (fun cur _ ↦
              (List.range (fn z)).filter fun w ↦
                cur.any (· == w) || cur.any (fun u ↦ st z u w))
              ((List.range (fn z)).filter (· == fsrc z))).Sublist (List.range (fn z)) := by
          cases i with
          | zero => exact List.filter_sublist
          | succ j =>
            have hj : j < (List.range (fn z)).length := Nat.lt_of_succ_le hi
            rw [List.take_succ_eq_append_getElem hj, List.foldl_append, List.foldl_cons,
              List.foldl_nil]
            exact List.filter_sublist
        have hsub_len : ∀ {l₁ l₂ : List ℕ}, l₁.Sublist l₂ →
            (encList encUnary l₁).length ≤ (encList encUnary l₂).length := by
          intro l₁ l₂ hs
          induction hs with
          | slnil => exact le_rfl
          | cons _ _ ih => simp only [encList_cons, List.length_append]; omega
          | cons_cons _ _ ih => simp only [encList_cons, List.length_append]; omega
        exact hsub_len hsub)
  -- Since `lvlProp` adds at most `+1` per step over `n` steps, every entry is `≤ s0 + n`.
  have hlvlProp_le : ∀ (n r s0 k : ℕ) (arcF : ℕ → ℕ → Bool),
      let lv := (List.range k).foldl (fun cur _ ↦ lvlStep n arcF cur)
        ((List.range n).map fun w ↦ if w == r then s0 else 0)
      lv.length = n ∧ ∀ w ∈ lv, w ≤ s0 + k := by
    intro n r s0 k arcF
    induction k with
    | zero =>
      refine ⟨by simp, fun w hw ↦ ?_⟩
      rcases List.mem_map.mp hw with ⟨u, _, rfl⟩; split_ifs <;> omega
    | succ k ih =>
      let prev := (List.range k).foldl (fun cur _ ↦ lvlStep n arcF cur)
        ((List.range n).map fun z ↦ if z == r then s0 else 0)
      have hprev_le : ∀ w ∈ prev, w ≤ s0 + k := ih.2
      simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      refine ⟨length_lvlStep _ _ _, fun w hw ↦ ?_⟩
      have hgd : ∀ u, prev.getD u 0 ≤ s0 + k := by
        intro u
        by_cases hu : u < prev.length
        · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hu, Option.getD_some]
          exact hprev_le prev[u] (List.getElem_mem hu)
        · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.not_lt.mp hu),
            Option.getD_none]
          omega
      change w ∈ lvlStep n arcF prev at hw
      rw [lvlStep_eq] at hw
      rcases List.mem_map.mp hw with ⟨v, _, rfl⟩
      dsimp only
      split_ifs
      · have := hgd v; omega
      · cases List.filter (fun u ↦ (0 < prev.getD u 0) && arcF u v) (List.range n) with
        | cons u _ => dsimp only; have := hgd u; omega
        | nil =>
          dsimp only
          cases List.filter (fun u ↦ (1 < prev.getD u 0) && arcF v u) (List.range n) with
          | cons u _ => dsimp only; have := hgd u; omega
          | nil => dsimp only; omega
  have hlvlPT : ∀ (s0 : ℕ), ComputableInPolyTime
      (fun p : Raw × ℕ ↦ lvlProp p.1.1
        (fun a b ↦ !((rawLookup .zero 0 2 p.1 [a, a] == .one) &&
          (rawLookup .zero 0 2 p.1 [b, b] == .one)) &&
          (rawLookup .zero 0 2 p.1 [a, b] != .zero)) p.2 s0)
      (encPair encR encUnary) (encList encUnary) := by
    intro s0
    let P := Raw × ℕ
    let encP : P ↪ List Bool := encPair encR encUnary
    have hp := ComputableInPolyTime.id' (encIn := encP)
    have hnp := hn.comp hp.fst'
    have hinit : ComputableInPolyTime
        (fun p : P ↦ (List.range p.1.1).map fun w ↦ if w == p.2 then s0 else 0)
        encP (encList encUnary) := by
      refine ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp hnp) ?_
      have hw := ComputableInPolyTime.id' (encIn := encPair encP encUnary)
      exact ComputableInPolyTime.ite (ComputableInPolyTime.unary_beq hw.snd' hw.fst'.snd')
        (ComputableInPolyTime.const s0) (ComputableInPolyTime.const 0)
    have hbody : ComputableInPolyTime (fun q : (P × List ℕ) × ℕ ↦
        lvlStep q.1.1.1.1 (fun a b ↦
          !((rawLookup .zero 0 2 q.1.1.1 [a, a] == .one) &&
            (rawLookup .zero 0 2 q.1.1.1 [b, b] == .one)) &&
          (rawLookup .zero 0 2 q.1.1.1 [a, b] != .zero)) q.1.2)
        (encPair (encPair encP (encList encUnary)) encUnary) (encList encUnary) := by
      have hq := ComputableInPolyTime.id'
        (encIn := encPair (encPair encP (encList encUnary)) encUnary)
      refine ComputableInPolyTime.mapWithInput
        (ComputableInPolyTime.range.comp (hnp.comp hq.fst'.fst')) ?_
      let W := ((P × List ℕ) × ℕ) × ℕ
      let encW : W ↪ List Bool :=
        encPair (encPair (encPair encP (encList encUnary)) encUnary) encUnary
      let arcW (w : W) (a b : ℕ) : Bool :=
        !((rawLookup .zero 0 2 w.1.1.1.1 [a, a] == .one) &&
          (rawLookup .zero 0 2 w.1.1.1.1 [b, b] == .one)) &&
        (rawLookup .zero 0 2 w.1.1.1.1 [a, b] != .zero)
      let fiF (w : W) : List ℕ :=
        (List.range w.1.1.1.1.1).filter fun u ↦ (0 < w.1.1.2.getD u 0) && arcW w u w.2
      let foF (w : W) : List ℕ :=
        (List.range w.1.1.1.1.1).filter fun u ↦ (1 < w.1.1.2.getD u 0) && arcW w w.2 u
      have hw := ComputableInPolyTime.id' (encIn := encW)
      have hlv := hw.fst'.fst'.snd'
      have hcur := ComputableInPolyTime.listGetDWithInput hlv hw.snd' 0
      have hrng := ComputableInPolyTime.range.comp (hnp.comp hw.fst'.fst'.fst')
      have hfi : ComputableInPolyTime fiF encW (encList encUnary) := by
        refine ComputableInPolyTime.filterWithInput hrng ?_
        have hu := ComputableInPolyTime.id' (encIn := encPair encW encUnary)
        exact ptAnd
          (ComputableInPolyTime.unary_lt' (ComputableInPolyTime.const 0)
            (ComputableInPolyTime.listGetDWithInput (hlv.comp hu.fst') hu.snd' 0))
          (harcB hu.fst'.fst'.fst'.fst'.fst' hu.snd' hu.fst'.snd')
      have hfo : ComputableInPolyTime foF encW (encList encUnary) := by
        refine ComputableInPolyTime.filterWithInput hrng ?_
        have hu := ComputableInPolyTime.id' (encIn := encPair encW encUnary)
        exact ptAnd
          (ComputableInPolyTime.unary_lt' (ComputableInPolyTime.const 1)
            (ComputableInPolyTime.listGetDWithInput (hlv.comp hu.fst') hu.snd' 0))
          (harcB hu.fst'.fst'.fst'.fst'.fst' hu.fst'.snd' hu.snd')
      have hvi : ComputableInPolyTime
          (fun w : W ↦ w.1.1.2.getD ((fiF w).headD 0) 0 + 1) encW encUnary :=
        ComputableInPolyTime.unary_add.comp
          ((ComputableInPolyTime.listGetDWithInput hlv
            ((ComputableInPolyTime.headD 0).comp hfi) 0).prod (ComputableInPolyTime.const 1))
      have hvo : ComputableInPolyTime
          (fun w : W ↦ w.1.1.2.getD ((foF w).headD 0) 0 - 1) encW encUnary :=
        ComputableInPolyTime.unary_sub'
          (ComputableInPolyTime.listGetDWithInput hlv
            ((ComputableInPolyTime.headD 0).comp hfo) 0)
          (ComputableInPolyTime.const 1)
      refine ptCongr (ComputableInPolyTime.ite
        (ComputableInPolyTime.unary_lt' (ComputableInPolyTime.const 0) hcur) hcur
        (ComputableInPolyTime.ite
          (ComputableInPolyTime.unary_lt' (ComputableInPolyTime.const 0)
            ((ComputableInPolyTime.length_list encUnary).comp hfi)) hvi
          (ComputableInPolyTime.ite
            (ComputableInPolyTime.unary_lt' (ComputableInPolyTime.const 0)
              ((ComputableInPolyTime.length_list encUnary).comp hfo)) hvo
            (ComputableInPolyTime.const 0)))) fun w ↦ ?_
      change (if 0 < w.1.1.2.getD w.2 0 then w.1.1.2.getD w.2 0
        else match fiF w with
          | u :: _ => w.1.1.2.getD u 0 + 1
          | [] => match foF w with
            | u :: _ => w.1.1.2.getD u 0 - 1
            | [] => 0) = _
      dsimp only [Function.comp_apply]
      simp only [decide_eq_true_eq]
      by_cases hc : 0 < w.1.1.2.getD w.2 0
      · simp only [hc, ↓reduceIte]
      · simp only [hc, ↓reduceIte]
        cases fiF w with
        | cons _ _ =>
          simp only [List.length_cons, Nat.zero_lt_succ, ↓reduceIte, List.headD_cons]
        | nil =>
          simp only [List.length_nil, Nat.lt_irrefl, ↓reduceIte]
          cases foF w with
          | cons _ _ =>
            simp only [List.length_cons, Nat.zero_lt_succ, ↓reduceIte, List.headD_cons]
          | nil =>
            simp only [List.length_nil, Nat.lt_irrefl, ↓reduceIte]
    exact ComputableInPolyTime.foldlWith ComputableInPolyTime.id'
      (ComputableInPolyTime.range.comp hnp) hinit hbody
      (B := fun p ↦ (2 * s0 + 6) * ((encP p).length + 1) ^ 2)
      (PolyBounded.of_forall_le (2 * s0 + 6) 2 fun _ ↦ le_rfl)
      (fun p i hi ↦ by
        have hi_le : i ≤ p.1.1 := by simpa using hi
        have htake : (List.range p.1.1).take i = List.range i := by
          rw [List.take_range, Nat.min_eq_left hi_le]
        rw [htake]
        let arcP0 (a b : ℕ) : Bool :=
          !((rawLookup .zero 0 2 p.1 [a, a] == .one) &&
            (rawLookup .zero 0 2 p.1 [b, b] == .one)) &&
          (rawLookup .zero 0 2 p.1 [a, b] != .zero)
        obtain ⟨hlen, hmax⟩ := hlvlProp_le p.1.1 p.2 s0 i arcP0
        have hlen_bound : ∀ (l : List ℕ) (M : ℕ), (∀ w ∈ l, w ≤ M) →
            (encList encUnary l).length ≤ l.length * (2 * M + 4) := by
          intro l M hM
          induction l with
          | nil => simp
          | cons a as ih =>
            have ha := hM a List.mem_cons_self
            have hih := ih fun w hw ↦ hM w (List.mem_cons_of_mem a hw)
            have hc : (encList encUnary (a :: as)).length ≤
                2 * a + 4 + (encList encUnary as).length := by
              rw [encList_cons, List.length_append, length_frame, encUnary_apply,
                List.length_replicate]
              omega
            simp only [List.length_cons]; nlinarith
        have h1 := hlen_bound _ (s0 + p.1.1) fun w hw ↦ (hmax w hw).trans (by omega)
        rw [hlen] at h1
        have hpn : p.1.1 ≤ (encP p).length :=
          (numVerts_le_length_encRaw encPosetStar p.1).trans
            (length_le_encPair_left encR encUnary p)
        have hstep1 : p.1.1 ≤ (encP p).length + 1 := by omega
        have hstep2 : 2 * (s0 + p.1.1) + 4 ≤ (2 * s0 + 6) * ((encP p).length + 1) := by
          have hmul : (2 * s0 + 6) * ((encP p).length + 1) =
              2 * (s0 * (encP p).length) + 2 * s0 + 6 * (encP p).length + 6 := by ring
          omega
        calc (encList encUnary _).length
            ≤ p.1.1 * (2 * (s0 + p.1.1) + 4) := h1
          _ ≤ ((encP p).length + 1) * ((2 * s0 + 6) * ((encP p).length + 1)) :=
              Nat.mul_le_mul hstep1 hstep2
          _ = (2 * s0 + 6) * ((encP p).length + 1) ^ 2 := by ring)
  -- Assemble `decideWitnessRaw v` in polynomial time.
  have hloopsPT : ComputableInPolyTime (fun x : Raw ↦
      (List.range x.1).all fun a ↦
        (rawLookup .zero 0 2 x [a, a] == .one) || (rawLookup .zero 0 2 x [a, a] == .zero))
      encR encBool := by
    refine ComputableInPolyTime.allWithInput (ComputableInPolyTime.range.comp hn) ?_
    have hp := ComputableInPolyTime.id' (encIn := encPair encR encUnary)
    exact ptOr (heq1.comp (hev hp.fst' hp.snd' hp.snd'))
      (heq0.comp (hev hp.fst' hp.snd' hp.snd'))
  have hbbPT : ComputableInPolyTime (fun x : Raw ↦
      (List.range x.1).all fun a ↦
        if rawLookup .zero 0 2 x [a, a] == .one then
          (List.range x.1).all fun b ↦
            if rawLookup .zero 0 2 x [b, b] == .one then rawLookup .zero 0 2 x [a, b] == .one
            else true
        else true) encR encBool := by
    refine ComputableInPolyTime.allWithInput (ComputableInPolyTime.range.comp hn) ?_
    have ha := ComputableInPolyTime.id' (encIn := encPair encR encUnary)
    refine ComputableInPolyTime.ite (heq1.comp (hev ha.fst' ha.snd' ha.snd')) ?_
      (ComputableInPolyTime.const true)
    refine ComputableInPolyTime.allWithInput
      (ComputableInPolyTime.range.comp (hn.comp ha.fst')) ?_
    have hb := ComputableInPolyTime.id' (encIn := encPair (encPair encR encUnary) encUnary)
    exact ComputableInPolyTime.ite (heq1.comp (hev hb.fst'.fst' hb.snd' hb.snd'))
      (heq1.comp (hev hb.fst'.fst' hb.fst'.snd' hb.snd')) (ComputableInPolyTime.const true)
  have hcompsPT : ComputableInPolyTime (fun x : Raw ↦
      (List.range x.1).all fun r ↦
        (List.range 13).any fun d ↦
          let arcF (a b : ℕ) : Bool :=
            !((rawLookup .zero 0 2 x [a, a] == .one) && (rawLookup .zero 0 2 x [b, b] == .one)) &&
            (rawLookup .zero 0 2 x [a, b] != .zero)
          let rchF (st : ℕ → ℕ → Bool) (src : ℕ) : List ℕ :=
            (List.range x.1).foldl (fun cur _ ↦
              (List.range x.1).filter fun w ↦ cur.any (· == w) || cur.any (fun u ↦ st u w))
              ((List.range x.1).filter (· == src))
          let comp := rchF (fun a b ↦ arcF a b || arcF b a) r
          let lv := lvlProp x.1 arcF r (d + 1)
          let sOf (w : ℕ) : ℕ := lv.getD w 0
          let nzSt (a b : ℕ) : Bool := (sOf a != 6) && (sOf b != 6) && (arcF a b || arcF b a)
          (comp.all fun w ↦ decide (1 ≤ sOf w ∧ sOf w ≤ 13) &&
            (if rawLookup .zero 0 2 x [w, w] == .one then
              (sOf w == 8) || (sOf w == 10) || (sOf w == 13)
             else decide (sOf w ≤ 12))) &&
          (comp.all fun w ↦ comp.all fun y ↦ if arcF w y then sOf y == sOf w + 1 else true) &&
          (comp.all fun w ↦ if 6 < sOf w then
            ([0, 1, 2] : List (Fin 3)).any fun arm ↦
              (rchF nzSt w).all fun y ↦
                fitsArmNat arm (rawLookup .zero 0 2 x [y, y] == .one) (sOf y)
            else true) &&
          (comp.all fun w ↦ if sOf w < 6 then
            let sub := rchF nzSt w
            let hp3 (ss : ℕ) : Bool := sub.any fun a ↦ (sOf a == ss) &&
              (List.range x.1).any fun b ↦ arcF a b &&
                (List.range x.1).any fun c ↦ arcF b c &&
                  (List.range x.1).any fun d' ↦ arcF c d'
            (decide ((.zero : PosetStar) ≤ v) && !hp3 1) ||
            (decide ((.one : PosetStar) ≤ v) && !hp3 2)
            else true)) encR encBool := by
    refine ComputableInPolyTime.allWithInput (ComputableInPolyTime.range.comp hn) ?_
    let P := Raw × ℕ
    let encP : P ↪ List Bool := encPair encR encUnary
    have hp := ComputableInPolyTime.id' (encIn := encP)
    let arcP (r : Raw) (a b : ℕ) : Bool :=
      !((rawLookup .zero 0 2 r [a, a] == .one) && (rawLookup .zero 0 2 r [b, b] == .one)) &&
      (rawLookup .zero 0 2 r [a, b] != .zero)
    let rchN (n : ℕ) (st : ℕ → ℕ → Bool) (src : ℕ) : List ℕ :=
      (List.range n).foldl (fun cur _ ↦
        (List.range n).filter fun w ↦ cur.any (· == w) || cur.any (fun u ↦ st u w))
        ((List.range n).filter (· == src))
    let compF (p : P) : List ℕ := rchN p.1.1 (fun a b ↦ arcP p.1 a b || arcP p.1 b a) p.2
    have hcomp : ComputableInPolyTime compF encP (encList encUnary) :=
      hrchPT (hn.comp hp.fst') hp.snd' (by
        have hq := ComputableInPolyTime.id' (encIn := encPair (encPair encP encUnary) encUnary)
        exact ptOr
          (harcB hq.fst'.fst'.fst' hq.fst'.snd' hq.snd')
          (harcB hq.fst'.fst'.fst' hq.snd' hq.fst'.snd'))
    refine ComputableInPolyTime.anyConst (List.range 13) fun d _ ↦ ?_
    let lvF (p : P) : List ℕ := lvlProp p.1.1 (arcP p.1) p.2 (d + 1)
    have hlv : ComputableInPolyTime lvF encP (encList encUnary) := hlvlPT (d + 1)
    have hsOf : ∀ {γ : Type} {encG : γ ↪ List Bool} {fp : γ → P} {fw : γ → ℕ},
        ComputableInPolyTime fp encG encP → ComputableInPolyTime fw encG encUnary →
        ComputableInPolyTime (fun z ↦ (lvF (fp z)).getD (fw z) 0) encG encUnary :=
      fun hfp hfw ↦ ComputableInPolyTime.listGetDWithInput (hlv.comp hfp) hfw 0
    let subF (q : P × ℕ) : List ℕ :=
      rchN q.1.1.1 (fun a b ↦
        ((lvF q.1).getD a 0 != 6) && ((lvF q.1).getD b 0 != 6) &&
        (arcP q.1.1 a b || arcP q.1.1 b a)) q.2
    have hsubPT : ComputableInPolyTime subF (encPair encP encUnary) (encList encUnary) := by
      have hq := ComputableInPolyTime.id' (encIn := encPair encP encUnary)
      refine hrchPT (hn.comp hq.fst'.fst') hq.snd' ?_
      have hs := ComputableInPolyTime.id'
        (encIn := encPair (encPair (encPair encP encUnary) encUnary) encUnary)
      have hfp := hs.fst'.fst'.fst'
      exact ptAnd
        (ptAnd
          (ptNot (ComputableInPolyTime.unary_beq
            (hsOf hfp hs.fst'.snd') (ComputableInPolyTime.const 6)))
          (ptNot (ComputableInPolyTime.unary_beq
            (hsOf hfp hs.snd') (ComputableInPolyTime.const 6))))
        (ptOr
          (harcB hfp.fst' hs.fst'.snd' hs.snd')
          (harcB hfp.fst' hs.snd' hs.fst'.snd'))
    have hbnd : ComputableInPolyTime (fun p : P ↦
        (compF p).all fun w ↦
          decide (1 ≤ (lvF p).getD w 0 ∧ (lvF p).getD w 0 ≤ 13) &&
          (if rawLookup .zero 0 2 p.1 [w, w] == .one then
            ((lvF p).getD w 0 == 8) || ((lvF p).getD w 0 == 10) || ((lvF p).getD w 0 == 13)
           else decide ((lvF p).getD w 0 ≤ 12))) encP encBool := by
      refine ComputableInPolyTime.allWithInput hcomp ?_
      have hq := ComputableInPolyTime.id' (encIn := encPair encP encUnary)
      have hsw := hsOf hq.fst' hq.snd'
      refine ptCongr (ptAnd
        (ptAnd
          (ComputableInPolyTime.unary_le' (ComputableInPolyTime.const 1) hsw)
          (ComputableInPolyTime.unary_le' hsw (ComputableInPolyTime.const 13)))
        (ComputableInPolyTime.ite (heq1.comp (hev hq.fst'.fst' hq.snd' hq.snd'))
          (ptOr
            (ptOr
              (ComputableInPolyTime.unary_beq hsw (ComputableInPolyTime.const 8))
              (ComputableInPolyTime.unary_beq hsw (ComputableInPolyTime.const 10)))
            (ComputableInPolyTime.unary_beq hsw (ComputableInPolyTime.const 13)))
          (ComputableInPolyTime.unary_le' hsw (ComputableInPolyTime.const 12)))) fun q ↦ ?_
      dsimp only [Function.comp_apply]
      rw [Bool.decide_and]
    have hstep : ComputableInPolyTime (fun p : P ↦
        (compF p).all fun w ↦ (compF p).all fun y ↦
          if arcP p.1 w y then
            (lvF p).getD y 0 == (lvF p).getD w 0 + 1
          else true) encP encBool := by
      refine ComputableInPolyTime.allWithInput hcomp ?_
      have hw := ComputableInPolyTime.id' (encIn := encPair encP encUnary)
      refine ComputableInPolyTime.allWithInput (hcomp.comp hw.fst') ?_
      have hy := ComputableInPolyTime.id' (encIn := encPair (encPair encP encUnary) encUnary)
      exact ComputableInPolyTime.ite (harcB hy.fst'.fst'.fst' hy.fst'.snd' hy.snd')
        (ComputableInPolyTime.unary_beq (hsOf hy.fst'.fst' hy.snd')
          (ComputableInPolyTime.unary_add.comp
            ((hsOf hy.fst'.fst' hy.fst'.snd').prod (ComputableInPolyTime.const 1))))
        (ComputableInPolyTime.const true)
    have hpos_arm : ∀ (arm : Fin 3), ComputableInPolyTime (fun qw : P × ℕ ↦
        (subF qw).all fun y ↦
          fitsArmNat arm (rawLookup .zero 0 2 qw.1.1 [y, y] == .one) ((lvF qw.1).getD y 0))
        (encPair encP encUnary) encBool := by
      intro arm
      refine ComputableInPolyTime.allWithInput hsubPT ?_
      have hy := ComputableInPolyTime.id' (encIn := encPair (encPair encP encUnary) encUnary)
      have hsy := hsOf hy.fst'.fst' hy.snd'
      have hby := heq1.comp (hev hy.fst'.fst'.fst' hy.snd' hy.snd')
      fin_cases arm
      · exact ComputableInPolyTime.ite hby
          (ComputableInPolyTime.unary_beq hsy (ComputableInPolyTime.const 8))
          (ComputableInPolyTime.unary_beq hsy (ComputableInPolyTime.const 7))
      · exact ptCongr (ComputableInPolyTime.ite hby
          (ComputableInPolyTime.unary_beq hsy (ComputableInPolyTime.const 10))
          (ptAnd
            (ComputableInPolyTime.unary_le' (ComputableInPolyTime.const 7) hsy)
            (ComputableInPolyTime.unary_le' hsy (ComputableInPolyTime.const 9)))) fun z ↦ by
          dsimp only [Function.comp_apply]
          rw [← Bool.decide_and]; rfl
      · exact ptCongr (ComputableInPolyTime.ite hby
          (ComputableInPolyTime.unary_beq hsy (ComputableInPolyTime.const 13))
          (ptAnd
            (ComputableInPolyTime.unary_le' (ComputableInPolyTime.const 7) hsy)
            (ComputableInPolyTime.unary_le' hsy (ComputableInPolyTime.const 12)))) fun z ↦ by
          dsimp only [Function.comp_apply]
          rw [← Bool.decide_and]; rfl
    have hpos : ComputableInPolyTime (fun p : P ↦
        (compF p).all fun w ↦ if 6 < (lvF p).getD w 0 then
          ([0, 1, 2] : List (Fin 3)).any fun arm ↦ (subF (p, w)).all fun y ↦
            fitsArmNat arm (rawLookup .zero 0 2 p.1 [y, y] == .one) ((lvF p).getD y 0)
          else true) encP encBool := by
      refine ComputableInPolyTime.allWithInput hcomp ?_
      have hw := ComputableInPolyTime.id' (encIn := encPair encP encUnary)
      exact ptCongr (ComputableInPolyTime.ite
        (ComputableInPolyTime.unary_lt' (ComputableInPolyTime.const 6) (hsOf hw.fst' hw.snd'))
        (ComputableInPolyTime.anyConst ([0, 1, 2] : List (Fin 3)) fun arm _ ↦ hpos_arm arm)
        (ComputableInPolyTime.const true)) fun qw ↦ by simp only [decide_eq_true_eq]
    let hp3F (ss : ℕ) (q : P × ℕ) : Bool :=
      (subF q).any fun a ↦ ((lvF q.1).getD a 0 == ss) &&
        (List.range q.1.1.1).any fun b ↦
          arcP q.1.1 a b &&
          (List.range q.1.1.1).any fun c ↦
            arcP q.1.1 b c &&
            (List.range q.1.1.1).any fun d' ↦ arcP q.1.1 c d'
    have hhp3 : ∀ (ss : ℕ), ComputableInPolyTime (hp3F ss)
        (encPair encP encUnary) encBool := by
      intro ss
      let encA := encPair (encPair encP encUnary) encUnary
      let encB := encPair encA encUnary
      let encC := encPair encB encUnary
      let encD := encPair encC encUnary
      refine ComputableInPolyTime.anyWithInput hsubPT ?_
      have ha := ComputableInPolyTime.id' (encIn := encA)
      have hrng := ComputableInPolyTime.range.comp (hn.comp ha.fst'.fst'.fst')
      refine ptAnd
        (ComputableInPolyTime.unary_beq (hsOf ha.fst'.fst' ha.snd')
          (ComputableInPolyTime.const ss))
        (ComputableInPolyTime.anyWithInput hrng ?_)
      have hb := ComputableInPolyTime.id' (encIn := encB)
      refine ptAnd
        (harcB hb.fst'.fst'.fst'.fst' hb.fst'.snd' hb.snd')
        (ComputableInPolyTime.anyWithInput (hrng.comp hb.fst') ?_)
      have hc := ComputableInPolyTime.id' (encIn := encC)
      refine ptAnd
        (harcB hc.fst'.fst'.fst'.fst'.fst' hc.fst'.snd' hc.snd')
        (ComputableInPolyTime.anyWithInput (hrng.comp hc.fst'.fst') ?_)
      have hd' := ComputableInPolyTime.id' (encIn := encD)
      exact harcB hd'.fst'.fst'.fst'.fst'.fst'.fst' hd'.fst'.snd' hd'.snd'
    have hneg : ComputableInPolyTime (fun p : P ↦
        (compF p).all fun w ↦ if (lvF p).getD w 0 < 6 then
          (decide ((.zero : PosetStar) ≤ v) && !(hp3F 1 (p, w))) ||
          (decide ((.one : PosetStar) ≤ v) && !(hp3F 2 (p, w)))
          else true) encP encBool := by
      refine ComputableInPolyTime.allWithInput hcomp ?_
      have hw := ComputableInPolyTime.id' (encIn := encPair encP encUnary)
      exact ptCongr (ComputableInPolyTime.ite
        (ComputableInPolyTime.unary_lt' (hsOf hw.fst' hw.snd') (ComputableInPolyTime.const 6))
        (ptOr
          (ptAnd (ComputableInPolyTime.const (decide ((.zero : PosetStar) ≤ v)))
            (ptNot (hhp3 1)))
          (ptAnd (ComputableInPolyTime.const (decide ((.one : PosetStar) ≤ v)))
            (ptNot (hhp3 2))))
        (ComputableInPolyTime.const true)) fun qw ↦ by simp only [decide_eq_true_eq]
    exact ptAnd (ptAnd (ptAnd hbnd hstep)
      hpos) hneg
  exact ptAnd (ptAnd hloopsPT hbbPT) hcompsPT

/-! ### Assembling `witnessBulinScheme : BulinGadgetScheme` and Joint Non-Vacuity -/

private theorem witness_markBase_ptime :
    ComputableInPolyTime
      (fun A : FinRelStruct FinSignature.dirGraphSig PosetStar ↦
        (List.finRange A.numVerts).map fun a ↦ A.struct.interp 0 ![a, a] == .one)
      (encStar FinSignature.dirGraphSig) (encList encBool) := by
  let fRaw (raw : ℕ × List (List PosetStar)) : List Bool :=
    (List.range raw.1).map fun a ↦ rawLookup .zero 0 2 raw [a, a] == .one
  refine computableInPolyTime_fromStruct_of_raw (fRaw := fRaw) ?_ fun A ↦ ?_
  · have hr := ComputableInPolyTime.id' (encIn := encRaw encPosetStar)
    refine ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp hr.fst') ?_
    have hp := ComputableInPolyTime.id' (encIn := encPair (encRaw encPosetStar) encUnary)
    exact (ComputableInPolyTime.of_finite (fun v : PosetStar ↦ v == .one)).comp
      (computableInPolyTime_rawLookup PosetStar.zero 0 2 hp.fst'
        (ComputableInPolyTime.cons' hp.snd'
          (ComputableInPolyTime.cons' hp.snd' (ComputableInPolyTime.const []))))
  · refine List.ext_getElem (by simp [fRaw]) fun i h1 h2 ↦ ?_
    have hi : i < A.numVerts := by
      simpa only [List.length_map, List.length_finRange] using h1
    have hfin : (List.finRange A.numVerts)[i]'(by simp [hi]) = ⟨i, hi⟩ := by
      ext; simp
    have hlk : rawLookup .zero 0 2 (toRaw A) [i, i] = A.struct.interp 0 ![⟨i, hi⟩, ⟨i, hi⟩] :=
      rawLookup_toRaw .zero A (0 : Fin FinSignature.dirGraphSig.numRels) ![⟨i, hi⟩, ⟨i, hi⟩]
    dsimp only [fRaw]
    simp only [List.getElem_map, List.getElem_range, hfin, hlk]

private theorem wLevel_diff_along_chain {A : FinRelStruct FinSignature.dirGraphSig PosetStar}
    {v₁ v₂ : PosetStar} (h₁ : A.struct.Hom (witnessBulinData.gadgetGraph v₁).struct)
    (h₂ : A.struct.Hom (witnessBulinData.gadgetGraph v₂).struct)
    (hport_same : ∀ x, (h₁ x).1 < 3 ↔ (h₂ x).1 < 3)
    (u₀ : Fin A.numVerts) (l : List (Fin A.numVerts))
    (hnotBB : List.IsChain (fun x y ↦ ¬ ((h₁ x).1 < 3 ∧ (h₁ y).1 < 3)) (u₀ :: l))
    (hch : List.IsChain (fun x y ↦
      A.struct.interp 0 ![x, y] ≠ .zero ∨ A.struct.interp 0 ![y, x] ≠ .zero) (u₀ :: l)) :
    let z := (u₀ :: l).getLast (by simp)
    wLevel (h₂ z) - wLevel (h₂ u₀) = wLevel (h₁ z) - wLevel (h₁ u₀) := by
  have hstep_hom : ∀ {v : PosetStar} (h : A.struct.Hom (witnessBulinData.gadgetGraph v).struct)
      (x y : Fin A.numVerts), ¬ ((h x).1 < 3 ∧ (h y).1 < 3) →
      A.struct.interp 0 ![x, y] ≠ .zero → wLevel (h y) = wLevel (h x) + 1 := by
    intro v h x y hnbb hnz
    refine wLevel_step v (h x) (h y) hnbb fun hz ↦ hnz ?_
    have hle := h.map_rel 0 ![x, y]
    have hco : h ∘ ![x, y] = ![h x, h y] := by ext s; fin_cases s <;> rfl
    rw [hco, hz] at hle
    cases hxy : A.struct.interp 0 ![x, y] with
    | zero => rfl
    | one => rw [hxy] at hle; exact absurd hle (by decide)
    | star => rw [hxy] at hle; exact absurd hle (by decide)
  induction l generalizing u₀ with
  | nil => simp
  | cons u₁ ls ih =>
    have hnb1 : ¬ ((h₁ u₀).1 < 3 ∧ (h₁ u₁).1 < 3) := List.IsChain.rel hnotBB
    have hnb2 : ¬ ((h₂ u₀).1 < 3 ∧ (h₂ u₁).1 < 3) := fun ⟨p1, p2⟩ ↦
      hnb1 ⟨(hport_same u₀).mpr p1, (hport_same u₁).mpr p2⟩
    have hd : wLevel (h₂ u₁) - wLevel (h₂ u₀) = wLevel (h₁ u₁) - wLevel (h₁ u₀) := by
      rcases List.IsChain.rel hch with h1 | h2
      · have s1 := hstep_hom h₁ u₀ u₁ hnb1 h1
        have s2 := hstep_hom h₂ u₀ u₁ hnb2 h1
        omega
      · have s1 := hstep_hom h₁ u₁ u₀ (fun ⟨a, b⟩ ↦ hnb1 ⟨b, a⟩) h2
        have s2 := hstep_hom h₂ u₁ u₀ (fun ⟨a, b⟩ ↦ hnb2 ⟨b, a⟩) h2
        omega
    have hih := ih u₁ (List.IsChain.tail hnotBB) (List.IsChain.tail hch)
    dsimp only at hih ⊢
    have hlast : (u₀ :: u₁ :: ls).getLast (by simp) = (u₁ :: ls).getLast (by simp) := rfl
    rw [hlast]; omega

private theorem witness_port_same {A : FinRelStruct FinSignature.dirGraphSig PosetStar}
    {v₁ v₂ : PosetStar} (h₁ : A.struct.Hom (witnessBulinData.gadgetGraph v₁).struct)
    (h₂ : A.struct.Hom (witnessBulinData.gadgetGraph v₂).struct) (x : Fin A.numVerts) :
    (h₁ x).1 < 3 ↔ (h₂ x).1 < 3 := by
  have hiff : ∀ {v} (h : A.struct.Hom (witnessBulinData.gadgetGraph v).struct),
      (h x).1 < 3 ↔ A.struct.interp 0 ![x, x] = .one := by
    intro v h
    have hrel := h.map_rel 0 ![x, x]
    have hco : h ∘ ![x, x] = ![h x, h x] := by ext s; fin_cases s <;> rfl
    rw [hco] at hrel
    refine ⟨fun hl ↦ ?_, fun h1 ↦ ?_⟩
    · rw [witnessBulinData.gadgetGraph_interp_port_port v 0 hl hl, witnessBulinData_baseEdge]
        at hrel
      cases hx : A.struct.interp 0 ![x, x] with
      | zero => rw [hx] at hrel; exact absurd hrel (by decide)
      | one => rfl
      | star => rw [hx] at hrel; exact absurd hrel (by decide)
    · by_contra hge
      rw [h1, witnessBulinData.gadgetGraph_interp_int_int v 0 hge hge,
        witnessBulinData.intEdge_self] at hrel
      exact absurd hrel (by decide)
  exact (hiff h₁).trans (hiff h₂).symm

private theorem getLast_cons_append_singleton {α : Type*} (x : α) (w : List α) (a : α)
    (h : x :: (w ++ [a]) ≠ []) :
    (x :: (w ++ [a])).getLast h = a := by
  induction w generalizing x with
  | nil => rfl
  | cons y ys ih => exact ih y (List.cons_ne_nil _ _)

private theorem wLevel_lt14_nonneg (u : Fin 28) (h : u.1 < 14) : 0 ≤ wLevel u := by
  revert u h; decide

private theorem wLevel_ge14_neg (u : Fin 28) (h : ¬ u.1 < 14) : wLevel u ≤ -1 := by
  revert u h; decide

private theorem wLevel_lt14_eq_zero (u : Fin 28) (h : u.1 < 14) (hz : wLevel u = 0) :
    u = 3 := by
  revert u h hz; decide

private theorem wLevel_port_vals (u : Fin 28) (h : u.1 < 3) :
    wLevel u = 2 ∨ wLevel u = 4 ∨ wLevel u = 7 := by
  revert u h; decide

private theorem gadgetGraph_int_star (v : PosetStar)
    (x y : Fin (witnessBulinData.gadgetGraph v).numVerts)
    (hx : ¬ x.1 < 3) (hy : ¬ y.1 < 3) (hw : wIntArc v (x.1 - 3) (y.1 - 3) = true) :
    (witnessBulinData.gadgetGraph v).struct.interp 0 ![x, y] = .star := by
  rw [witnessBulinData.gadgetGraph_interp_int_int v 0 hx hy]
  change (if wIntArc v (x.1 - 3) (y.1 - 3) then PosetStar.star else .zero) = .star
  rw [ite_eq_left hw]

private theorem gadgetGraph_int_port_star (v : PosetStar)
    (x y : Fin (witnessBulinData.gadgetGraph v).numVerts)
    (hx : ¬ x.1 < 3) (hy : y.1 < 3)
    (hp : wPortOf ⟨x.1 - 3, by have : x.1 < 28 := x.2; omega⟩ = some ⟨y.1, hy⟩) :
    (witnessBulinData.gadgetGraph v).struct.interp 0 ![x, y] = .star := by
  rw [witnessBulinData.gadgetGraph_interp_int_port v 0 hx hy]
  change (if wPortOf ⟨x.1 - 3, _⟩ = some ⟨y.1, hy⟩ then
    if (wPortOf ⟨x.1 - 3, _⟩).isSome then PosetStar.star else .zero else .zero) = .star
  rw [hp]; simp

private theorem wIntArc_of_gadgetGraph_ne_zero (v : PosetStar)
    (x y : Fin (witnessBulinData.gadgetGraph v).numVerts)
    (hx : ¬ x.1 < 3) (hy : ¬ y.1 < 3)
    (hnz : (witnessBulinData.gadgetGraph v).struct.interp 0 ![x, y] ≠ .zero) :
    wIntArc v (x.1 - 3) (y.1 - 3) = true := by
  rw [witnessBulinData.gadgetGraph_interp_int_int v 0 hx hy] at hnz
  change (if wIntArc v (x.1 - 3) (y.1 - 3) then PosetStar.star else .zero) ≠ .zero at hnz
  cases hw : wIntArc v (x.1 - 3) (y.1 - 3)
  · rw [hw] at hnz; exact (hnz rfl).elim
  · rfl

private theorem wIntArc_one_no_m4_path3 :
    ∀ u₁ u₂ u₃ u₄ : Fin 28,
      ¬ u₁.1 < 3 → ¬ u₂.1 < 3 → ¬ u₃.1 < 3 → ¬ u₄.1 < 3 →
      wLevel u₁ = -4 →
      wIntArc .one (u₁.1 - 3) (u₂.1 - 3) = true →
      wIntArc .one (u₂.1 - 3) (u₃.1 - 3) = true →
      wIntArc .one (u₃.1 - 3) (u₄.1 - 3) = true → False := by
  have hm4 : ∀ u : Fin 28, wLevel u = -4 → u = 15 ∨ u = 17 ∨ u = 22 := by decide
  have h15 : ∀ b : Fin 28, wIntArc .one (15 - 3) (b.1 - 3) = false := by decide
  have h17 : ∀ b : Fin 28, wIntArc .one (17 - 3) (b.1 - 3) = false := by decide
  have h22 : ∀ b : Fin 28, ¬ b.1 < 3 → wIntArc .one (22 - 3) (b.1 - 3) = true → b = 23 := by decide
  have h23 : ∀ b : Fin 28, ¬ b.1 < 3 → wIntArc .one (23 - 3) (b.1 - 3) = true → b = 24 := by decide
  have h24 : ∀ b : Fin 28, wIntArc .one (24 - 3) (b.1 - 3) = false := by decide
  intro u₁ u₂ u₃ u₄ _ hu2 hu3 _ hl1 e12 e23 e34
  rcases hm4 u₁ hl1 with rfl | rfl | rfl
  · exact Bool.false_ne_true ((h15 u₂).symm.trans e12)
  · exact Bool.false_ne_true ((h17 u₂).symm.trans e12)
  · obtain rfl := h22 u₂ hu2 e12
    obtain rfl := h23 u₃ hu3 e23
    exact Bool.false_ne_true ((h24 u₄).symm.trans e34)

private theorem wIntArc_zero_no_m5_path3 :
    ∀ u₁ u₂ u₃ u₄ : Fin 28,
      ¬ u₁.1 < 3 → ¬ u₂.1 < 3 → ¬ u₃.1 < 3 → ¬ u₄.1 < 3 →
      wLevel u₁ = -5 →
      wIntArc .zero (u₁.1 - 3) (u₂.1 - 3) = true →
      wIntArc .zero (u₂.1 - 3) (u₃.1 - 3) = true →
      wIntArc .zero (u₃.1 - 3) (u₄.1 - 3) = true → False := by
  have hm5 : ∀ u : Fin 28, wLevel u = -5 → u = 14 ∨ u = 21 := by decide
  have h21 : ∀ b : Fin 28, wIntArc .zero (21 - 3) (b.1 - 3) = false := by decide
  have h14 : ∀ b : Fin 28, ¬ b.1 < 3 → wIntArc .zero (14 - 3) (b.1 - 3) = true → b = 15 := by
    decide
  have h15 : ∀ b : Fin 28, ¬ b.1 < 3 → wIntArc .zero (15 - 3) (b.1 - 3) = true → b = 16 := by
    decide
  have h16 : ∀ b : Fin 28, wIntArc .zero (16 - 3) (b.1 - 3) = false := by decide
  intro u₁ u₂ u₃ u₄ _ hu2 hu3 _ hl1 e12 e23 e34
  rcases hm5 u₁ hl1 with rfl | rfl
  · obtain rfl := h14 u₂ hu2 e12
    obtain rfl := h15 u₃ hu3 e23
    exact Bool.false_ne_true ((h16 u₄).symm.trans e34)
  · exact Bool.false_ne_true ((h21 u₂).symm.trans e12)

private theorem isChain_not_both {α : Type*} {P : α → Prop} (d : α) (ds : List α) (a : α)
    (hd : ¬ P d) (hds : ∀ y ∈ ds, ¬ P y) :
    List.IsChain (fun u₁ u₂ ↦ ¬ (P u₁ ∧ P u₂)) (d :: (ds ++ [a])) := by
  induction ds generalizing d with
  | nil => exact List.IsChain.cons_cons (fun ⟨p, _⟩ ↦ hd p) (List.isChain_singleton a)
  | cons e es ih =>
    exact List.IsChain.cons_cons (fun ⟨p, _⟩ ↦ hd p)
      (ih e (hds e List.mem_cons_self) fun y hy ↦ hds y (List.mem_cons_of_mem e hy))

private theorem hom_gadgetGraph_step_and_hub {v₁ v₂ : PosetStar}
    (f : (witnessBulinData.gadgetGraph v₁).struct.Hom
      (witnessBulinData.gadgetGraph v₂).struct) :
    (∀ x, x.1 < 3 ↔ (f x).1 < 3) ∧
    (∀ (a b : ℕ) (ha : a < 28) (hb : b < 28),
      ¬ (a < 3 ∧ b < 3) →
      (witnessBulinData.gadgetGraph v₁).struct.interp 0 ![⟨a, ha⟩, ⟨b, hb⟩] = .star →
      (witnessBulinData.gadgetGraph v₂).struct.interp 0 ![f ⟨a, ha⟩, f ⟨b, hb⟩] ≠ .zero ∧
        wLevel ⟨(f ⟨b, hb⟩).1, (f ⟨b, hb⟩).2⟩ =
          wLevel ⟨(f ⟨a, ha⟩).1, (f ⟨a, ha⟩).2⟩ + 1) ∧
    wLevel ⟨(f ⟨3, show 3 < 28 by omega⟩).1, (f ⟨3, show 3 < 28 by omega⟩).2⟩ = 0 := by
  have hps := witness_port_same (RelStruct.Hom.id (witnessBulinData.gadgetGraph v₁).struct) f
  have hstep : ∀ (a b : ℕ) (ha : a < 28) (hb : b < 28),
      ¬ (a < 3 ∧ b < 3) →
      (witnessBulinData.gadgetGraph v₁).struct.interp 0 ![⟨a, ha⟩, ⟨b, hb⟩] = .star →
      (witnessBulinData.gadgetGraph v₂).struct.interp 0 ![f ⟨a, ha⟩, f ⟨b, hb⟩] ≠ .zero ∧
        wLevel ⟨(f ⟨b, hb⟩).1, (f ⟨b, hb⟩).2⟩ =
          wLevel ⟨(f ⟨a, ha⟩).1, (f ⟨a, ha⟩).2⟩ + 1 := by
    intro a b ha hb hnb hs
    have hnb' : ¬ ((f ⟨a, ha⟩).1 < 3 ∧ (f ⟨b, hb⟩).1 < 3) :=
      fun ⟨p1, p2⟩ ↦ hnb ⟨(hps ⟨a, ha⟩).mpr p1, (hps ⟨b, hb⟩).mpr p2⟩
    have hle := f.map_rel 0 ![⟨a, ha⟩, ⟨b, hb⟩]
    have hco : f ∘ ![⟨a, ha⟩, ⟨b, hb⟩] = ![f ⟨a, ha⟩, f ⟨b, hb⟩] := by
      ext s; fin_cases s <;> rfl
    rw [hco, hs] at hle
    have hnz : (witnessBulinData.gadgetGraph v₂).struct.interp 0
        ![f ⟨a, ha⟩, f ⟨b, hb⟩] ≠ .zero := by
      intro hz; rw [hz] at hle; exact absurd hle (by decide)
    exact ⟨hnz, wLevel_step v₂ (f ⟨a, ha⟩) (f ⟨b, hb⟩) hnb' hnz⟩
  have hw_arm : ∀ (a b : ℕ), (a = 0 ∧ b = 1) ∨ (a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 3) ∨
      (a = 3 ∧ b = 4) → wIntArc v₁ a b = true := by
    rintro a b (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> cases v₁ <;> rfl
  have hp0 := wLevel_port_vals ⟨(f ⟨0, show 0 < 28 by omega⟩).1, (f ⟨0, show 0 < 28 by omega⟩).2⟩
    ((hps ⟨0, show 0 < 28 by omega⟩).mp (show 0 < 3 by omega))
  have hp1 := wLevel_port_vals ⟨(f ⟨1, show 1 < 28 by omega⟩).1, (f ⟨1, show 1 < 28 by omega⟩).2⟩
    ((hps ⟨1, show 1 < 28 by omega⟩).mp (show 1 < 3 by omega))
  have s34 := (hstep 3 4 (by omega) (by omega) (by omega)
    (gadgetGraph_int_star v₁ _ _ (show ¬ 3 < 3 by omega) (show ¬ 4 < 3 by omega)
      (hw_arm 0 1 (Or.inl ⟨rfl, rfl⟩)))).2
  have s40 := (hstep 4 0 (by omega) (by omega) (by omega)
    (gadgetGraph_int_port_star v₁ _ _ (show ¬ 4 < 3 by omega) (show 0 < 3 by omega) rfl)).2
  have s35 := (hstep 3 5 (by omega) (by omega) (by omega)
    (gadgetGraph_int_star v₁ _ _ (show ¬ 3 < 3 by omega) (show ¬ 5 < 3 by omega)
      (hw_arm 0 2 (Or.inr (Or.inl ⟨rfl, rfl⟩))))).2
  have s56 := (hstep 5 6 (by omega) (by omega) (by omega)
    (gadgetGraph_int_star v₁ _ _ (show ¬ 5 < 3 by omega) (show ¬ 6 < 3 by omega)
      (hw_arm 2 3 (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))).2
  have s67 := (hstep 6 7 (by omega) (by omega) (by omega)
    (gadgetGraph_int_star v₁ _ _ (show ¬ 6 < 3 by omega) (show ¬ 7 < 3 by omega)
      (hw_arm 3 4 (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))))).2
  have s71 := (hstep 7 1 (by omega) (by omega) (by omega)
    (gadgetGraph_int_port_star v₁ _ _ (show ¬ 7 < 3 by omega) (show 1 < 3 by omega) rfl)).2
  exact ⟨hps, hstep, by omega⟩

private theorem not_hom_gadgetGraph_zero_one :
    ¬ Nonempty ((witnessBulinData.gadgetGraph .zero).struct.Hom
      (witnessBulinData.gadgetGraph .one).struct) := by
  rintro ⟨f⟩
  obtain ⟨hps, hstep, hL3⟩ := hom_gadgetGraph_step_and_hub f
  have q20 := hstep 20 3 (by omega) (by omega) (by omega)
    (gadgetGraph_int_star .zero _ _ (show ¬ 20 < 3 by omega) (show ¬ 3 < 3 by omega) rfl)
  have q19 := hstep 19 20 (by omega) (by omega) (by omega)
    (gadgetGraph_int_star .zero _ _ (show ¬ 19 < 3 by omega) (show ¬ 20 < 3 by omega) rfl)
  have q18 := hstep 18 19 (by omega) (by omega) (by omega)
    (gadgetGraph_int_star .zero _ _ (show ¬ 18 < 3 by omega) (show ¬ 19 < 3 by omega) rfl)
  have q17 := hstep 17 18 (by omega) (by omega) (by omega)
    (gadgetGraph_int_star .zero _ _ (show ¬ 17 < 3 by omega) (show ¬ 18 < 3 by omega) rfl)
  have ni17 : ¬ (f ⟨17, show 17 < 28 by omega⟩).1 < 3 :=
    fun p ↦ absurd ((hps _).mpr p) (show ¬ 17 < 3 by omega)
  have ni18 : ¬ (f ⟨18, show 18 < 28 by omega⟩).1 < 3 :=
    fun p ↦ absurd ((hps _).mpr p) (show ¬ 18 < 3 by omega)
  have ni19 : ¬ (f ⟨19, show 19 < 28 by omega⟩).1 < 3 :=
    fun p ↦ absurd ((hps _).mpr p) (show ¬ 19 < 3 by omega)
  have ni20 : ¬ (f ⟨20, show 20 < 28 by omega⟩).1 < 3 :=
    fun p ↦ absurd ((hps _).mpr p) (show ¬ 20 < 3 by omega)
  exact wIntArc_one_no_m4_path3
    ⟨(f ⟨17, show 17 < 28 by omega⟩).1, (f ⟨17, show 17 < 28 by omega⟩).2⟩
    ⟨(f ⟨18, show 18 < 28 by omega⟩).1, (f ⟨18, show 18 < 28 by omega⟩).2⟩
    ⟨(f ⟨19, show 19 < 28 by omega⟩).1, (f ⟨19, show 19 < 28 by omega⟩).2⟩
    ⟨(f ⟨20, show 20 < 28 by omega⟩).1, (f ⟨20, show 20 < 28 by omega⟩).2⟩
    ni17 ni18 ni19 ni20
    (by have := q20.2; have := q19.2; have := q18.2; have := q17.2; omega)
    (wIntArc_of_gadgetGraph_ne_zero .one _ _ ni17 ni18 q17.1)
    (wIntArc_of_gadgetGraph_ne_zero .one _ _ ni18 ni19 q18.1)
    (wIntArc_of_gadgetGraph_ne_zero .one _ _ ni19 ni20 q19.1)

private theorem not_hom_gadgetGraph_one_zero :
    ¬ Nonempty ((witnessBulinData.gadgetGraph .one).struct.Hom
      (witnessBulinData.gadgetGraph .zero).struct) := by
  rintro ⟨f⟩
  obtain ⟨hps, hstep, hL3⟩ := hom_gadgetGraph_step_and_hub f
  have q27 := (hstep 27 3 (by omega) (by omega) (by omega)
    (gadgetGraph_int_star .one _ _ (show ¬ 27 < 3 by omega) (show ¬ 3 < 3 by omega) rfl)).2
  have q26 := (hstep 26 27 (by omega) (by omega) (by omega)
    (gadgetGraph_int_star .one _ _ (show ¬ 26 < 3 by omega) (show ¬ 27 < 3 by omega) rfl)).2
  have q25 := (hstep 25 26 (by omega) (by omega) (by omega)
    (gadgetGraph_int_star .one _ _ (show ¬ 25 < 3 by omega) (show ¬ 26 < 3 by omega) rfl)).2
  have q25_24 := (hstep 25 24 (by omega) (by omega) (by omega)
    (gadgetGraph_int_star .one _ _ (show ¬ 25 < 3 by omega) (show ¬ 24 < 3 by omega) rfl)).2
  have q23 := hstep 23 24 (by omega) (by omega) (by omega)
    (gadgetGraph_int_star .one _ _ (show ¬ 23 < 3 by omega) (show ¬ 24 < 3 by omega) rfl)
  have q22 := hstep 22 23 (by omega) (by omega) (by omega)
    (gadgetGraph_int_star .one _ _ (show ¬ 22 < 3 by omega) (show ¬ 23 < 3 by omega) rfl)
  have q21 := hstep 21 22 (by omega) (by omega) (by omega)
    (gadgetGraph_int_star .one _ _ (show ¬ 21 < 3 by omega) (show ¬ 22 < 3 by omega) rfl)
  have ni21 : ¬ (f ⟨21, show 21 < 28 by omega⟩).1 < 3 :=
    fun p ↦ absurd ((hps _).mpr p) (show ¬ 21 < 3 by omega)
  have ni22 : ¬ (f ⟨22, show 22 < 28 by omega⟩).1 < 3 :=
    fun p ↦ absurd ((hps _).mpr p) (show ¬ 22 < 3 by omega)
  have ni23 : ¬ (f ⟨23, show 23 < 28 by omega⟩).1 < 3 :=
    fun p ↦ absurd ((hps _).mpr p) (show ¬ 23 < 3 by omega)
  have ni24 : ¬ (f ⟨24, show 24 < 28 by omega⟩).1 < 3 :=
    fun p ↦ absurd ((hps _).mpr p) (show ¬ 24 < 3 by omega)
  exact wIntArc_zero_no_m5_path3
    ⟨(f ⟨21, show 21 < 28 by omega⟩).1, (f ⟨21, show 21 < 28 by omega⟩).2⟩
    ⟨(f ⟨22, show 22 < 28 by omega⟩).1, (f ⟨22, show 22 < 28 by omega⟩).2⟩
    ⟨(f ⟨23, show 23 < 28 by omega⟩).1, (f ⟨23, show 23 < 28 by omega⟩).2⟩
    ⟨(f ⟨24, show 24 < 28 by omega⟩).1, (f ⟨24, show 24 < 28 by omega⟩).2⟩
    ni21 ni22 ni23 ni24
    (by have := q23.2; have := q22.2; have := q21.2; omega)
    (wIntArc_of_gadgetGraph_ne_zero .zero _ _ ni21 ni22 q21.1)
    (wIntArc_of_gadgetGraph_ne_zero .zero _ _ ni22 ni23 q22.1)
    (wIntArc_of_gadgetGraph_ne_zero .zero _ _ ni23 ni24 q23.1)

private theorem wIntArc_mono {v₁ v₂ : PosetStar} (hv : v₁ ≤ v₂) (i j : ℕ)
    (h : wIntArc v₁ i j = true) : wIntArc v₂ i j = true := by
  have d00 : decide ((.zero : PosetStar) ≤ .zero) = true := rfl
  have d10 : decide ((.one : PosetStar) ≤ .zero) = false := rfl
  have d01 : decide ((.zero : PosetStar) ≤ .one) = false := rfl
  have d11 : decide ((.one : PosetStar) ≤ .one) = true := rfl
  have d0s : decide ((.zero : PosetStar) ≤ .star) = true := rfl
  have d1s : decide ((.one : PosetStar) ≤ .star) = true := rfl
  cases v₁ <;> cases v₂
  · exact h
  · exact absurd hv (by decide)
  · rw [wIntArc_eq, d00, d10, Bool.true_and, Bool.false_and, Bool.or_false] at h
    rw [wIntArc_eq, d0s, d1s, Bool.true_and, Bool.true_and]
    exact Bool.or_eq_true_iff.mpr (Or.inl h)
  · exact absurd hv (by decide)
  · exact h
  · rw [wIntArc_eq, d01, d11, Bool.false_and, Bool.true_and, Bool.or_false] at h
    rw [wIntArc_eq, d0s, d1s, Bool.true_and, Bool.true_and]
    rcases Bool.or_eq_true_iff.mp h with h1 | h2
    · exact Bool.or_eq_true_iff.mpr (Or.inl (Bool.or_eq_true_iff.mpr (Or.inl h1)))
    · exact Bool.or_eq_true_iff.mpr (Or.inr h2)
  · exact absurd hv (by decide)
  · exact absurd hv (by decide)
  · exact h

/-- Concrete `25`-internal-vertex Bulín-style tuple-substitution gadget scheme satisfying all five
conditions of Section 5.3 (`mpartition_arxiv.tex:758-773`) unconditionally under standard Lean
axioms. -/
def witnessBulinScheme : BulinGadgetScheme where
  toBulinData := witnessBulinData
  markBase A := (List.finRange A.numVerts).map fun a ↦ A.struct.interp 0 ![a, a] == .one
  gadget_hasPort v p := by
    change ∃ j : Fin 25, wPortOf j = some p ∧
      ((if (wPortOf j).isSome then PosetStar.star else .zero) ≠ .zero ∨
       (PosetStar.zero : PosetStar) ≠ .zero)
    fin_cases p
    · exact ⟨1, rfl, Or.inl (by decide)⟩
    · exact ⟨4, rfl, Or.inl (by decide)⟩
    · exact ⟨10, rfl, Or.inl (by decide)⟩
  gadget_intConnected v j₁ j₂ h1 h2 := by
    change Fin 25 at j₁ j₂
    let edgeP (a b : Fin 25) : Prop :=
      (if wIntArc v a.1 b.1 then PosetStar.star else .zero) ≠ .zero ∨
      (if wIntArc v b.1 a.1 then PosetStar.star else .zero) ≠ .zero
    have hto0 : ∀ j : Fin 25, wPortOf j ≠ none →
        ∃ l : List (Fin 25), List.IsChain edgeP (j :: (l ++ [0])) := by
      intro j hj
      have hmem : j = 1 ∨ j = 4 ∨ j = 10 := by fin_cases j <;> simp_all [wPortOf_eq]
      rcases hmem with rfl | rfl | rfl
      · exact ⟨[], by dsimp [edgeP]; cases v <;> decide⟩
      · exact ⟨[3, 2], by dsimp [edgeP]; cases v <;> decide⟩
      · exact ⟨[9, 8, 7, 6, 5], by dsimp [edgeP]; cases v <;> decide⟩
    have hfrom0 : ∀ j : Fin 25, wPortOf j ≠ none →
        ∃ l : List (Fin 25), List.IsChain edgeP (0 :: (l ++ [j])) := by
      intro j hj
      have hmem : j = 1 ∨ j = 4 ∨ j = 10 := by fin_cases j <;> simp_all [wPortOf_eq]
      rcases hmem with rfl | rfl | rfl
      · exact ⟨[], by dsimp [edgeP]; cases v <;> decide⟩
      · exact ⟨[2, 3], by dsimp [edgeP]; cases v <;> decide⟩
      · exact ⟨[5, 6, 7, 8, 9], by dsimp [edgeP]; cases v <;> decide⟩
    obtain ⟨l₁, hl₁⟩ := hto0 j₁ h1
    obtain ⟨l₂, hl₂⟩ := hfrom0 j₂ h2
    refine ⟨l₁ ++ (0 :: l₂), ?_⟩
    change List.IsChain edgeP (j₁ :: ((l₁ ++ 0 :: l₂) ++ [j₂]))
    have hrw : j₁ :: ((l₁ ++ 0 :: l₂) ++ [j₂]) = (j₁ :: l₁) ++ (0 :: (l₂ ++ [j₂])) := by simp
    rw [hrw, List.isChain_append]
    refine ⟨(List.isChain_append.mp hl₁).1, hl₂, fun x hx y hy ↦ ?_⟩
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
    subst hy
    exact (List.isChain_append.mp hl₁).2.2 x hx 0 rfl
  gadget_nonIso_conn v j₀ j₁ j₂ hj₀ hnz := by
    change Fin 25 at j₀ j₁ j₂
    let R (a b : Fin 25) : Prop :=
      witnessBulinData.intEdge v a b ≠ .zero ∨ witnessBulinData.intEdge v b a ≠ .zero
    have sng {a b : Fin 25} (h : R a b) : Relation.ReflTransGen R a b :=
      Relation.ReflTransGen.single h
    have h0 : Relation.ReflTransGen R j₀ 0 := by
      have hmem : j₀ = 1 ∨ j₀ = 4 ∨ j₀ = 10 := by fin_cases j₀ <;> simp_all [wPortOf_eq]
      have hstep : ∀ a b : Fin 25, wIntArc v a.1 b.1 = true → R a b ∧ R b a := fun a b h ↦ by
        simp only [R, witnessBulinData_intEdge]; simp [h]
      rcases hmem with rfl | rfl | rfl
      · exact sng (hstep 0 1 (by cases v <;> rfl)).2
      · exact Relation.ReflTransGen.trans (sng (hstep 3 4 (by cases v <;> rfl)).2)
          (Relation.ReflTransGen.trans (sng (hstep 2 3 (by cases v <;> rfl)).2)
            (sng (hstep 0 2 (by cases v <;> rfl)).2))
      · exact Relation.ReflTransGen.trans (sng (hstep 9 10 (by cases v <;> rfl)).2)
          (Relation.ReflTransGen.trans (sng (hstep 8 9 (by cases v <;> rfl)).2)
            (Relation.ReflTransGen.trans (sng (hstep 7 8 (by cases v <;> rfl)).2)
              (Relation.ReflTransGen.trans (sng (hstep 6 7 (by cases v <;> rfl)).2)
                (Relation.ReflTransGen.trans (sng (hstep 5 6 (by cases v <;> rfl)).2)
                  (sng (hstep 0 5 (by cases v <;> rfl)).2)))))
    have hstep : ∀ a b : Fin 25, wIntArc v a.1 b.1 = true → R a b ∧ R b a := fun a b h ↦ by
      simp only [R, witnessBulinData_intEdge]; simp [h]
    have hact : wIntArc v j₁.1 j₂.1 = true := by
      simp only [witnessBulinData_intEdge] at hnz
      cases hw : wIntArc v j₁.1 j₂.1 <;> simp_all
    -- Build the short path `0 → ... → j₁` for every active vertex `j₁ : Fin 25`.
    suffices Relation.ReflTransGen R 0 j₁ from h0.trans this
    have h0v : j₁.1 ∈ [11, 12, 13, 14, 15, 16, 17] → (.zero : PosetStar) ≤ v := by
      intro hm
      cases v with
      | zero => decide
      | star => decide
      | one =>
        exfalso
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with h | h | h | h | h | h | h <;> simp [wIntArc_eq, h] at hact
    have h1v : j₁.1 ∈ [18, 19, 20, 21, 22, 23, 24] → (.one : PosetStar) ≤ v := by
      intro hm
      cases v with
      | one => decide
      | star => decide
      | zero =>
        exfalso
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with h | h | h | h | h | h | h <;> simp [wIntArc_eq, h] at hact
    have ha0 : (.zero : PosetStar) ≤ v →
        R 0 17 ∧ R 17 16 ∧ R 16 15 ∧ R 15 14 ∧ R 14 13 ∧ R 13 12 ∧ R 12 11 := fun hv ↦ by
      have hv' : v = .zero ∨ v = .star := by cases v <;> simp_all
      rcases hv' with rfl | rfl <;>
        exact ⟨(hstep 17 0 rfl).2, (hstep 16 17 rfl).2, (hstep 15 16 rfl).2, (hstep 14 15 rfl).2,
          (hstep 14 13 rfl).1, (hstep 12 13 rfl).2, (hstep 11 12 rfl).2⟩
    have ha1 : (.one : PosetStar) ≤ v →
        R 0 24 ∧ R 24 23 ∧ R 23 22 ∧ R 22 21 ∧ R 21 20 ∧ R 20 19 ∧ R 19 18 := fun hv ↦ by
      have hv' : v = .one ∨ v = .star := by cases v <;> simp_all
      rcases hv' with rfl | rfl <;>
        exact ⟨(hstep 24 0 rfl).2, (hstep 23 24 rfl).2, (hstep 22 23 rfl).2, (hstep 22 21 rfl).1,
          (hstep 20 21 rfl).2, (hstep 19 20 rfl).2, (hstep 18 19 rfl).2⟩
    have harm : R 0 1 ∧ R 0 2 ∧ R 2 3 ∧ R 3 4 ∧ R 0 5 ∧ R 5 6 ∧ R 6 7 ∧ R 7 8 ∧ R 8 9 ∧ R 9 10 :=
      ⟨(hstep 0 1 (by cases v <;> rfl)).1, (hstep 0 2 (by cases v <;> rfl)).1,
       (hstep 2 3 (by cases v <;> rfl)).1, (hstep 3 4 (by cases v <;> rfl)).1,
       (hstep 0 5 (by cases v <;> rfl)).1, (hstep 5 6 (by cases v <;> rfl)).1,
       (hstep 6 7 (by cases v <;> rfl)).1, (hstep 7 8 (by cases v <;> rfl)).1,
       (hstep 8 9 (by cases v <;> rfl)).1, (hstep 9 10 (by cases v <;> rfl)).1⟩
    fin_cases j₁
    · exact Relation.ReflTransGen.refl
    · exact sng harm.1
    · exact sng harm.2.1
    · exact (sng harm.2.1).tail harm.2.2.1
    · exact ((sng harm.2.1).tail harm.2.2.1).tail harm.2.2.2.1
    · exact sng harm.2.2.2.2.1
    · exact (sng harm.2.2.2.2.1).tail harm.2.2.2.2.2.1
    · exact ((sng harm.2.2.2.2.1).tail harm.2.2.2.2.2.1).tail harm.2.2.2.2.2.2.1
    · exact (((sng harm.2.2.2.2.1).tail harm.2.2.2.2.2.1).tail harm.2.2.2.2.2.2.1).tail
        harm.2.2.2.2.2.2.2.1
    · exact ((((sng harm.2.2.2.2.1).tail harm.2.2.2.2.2.1).tail harm.2.2.2.2.2.2.1).tail
        harm.2.2.2.2.2.2.2.1).tail harm.2.2.2.2.2.2.2.2.1
    · exact (((((sng harm.2.2.2.2.1).tail harm.2.2.2.2.2.1).tail harm.2.2.2.2.2.2.1).tail
        harm.2.2.2.2.2.2.2.1).tail harm.2.2.2.2.2.2.2.2.1).tail harm.2.2.2.2.2.2.2.2.2
    · obtain ⟨s1, s2, s3, s4, s5, s6, s7⟩ := ha0 (h0v (by decide))
      exact ((((((sng s1).tail s2).tail s3).tail s4).tail s5).tail s6).tail s7
    · obtain ⟨s1, s2, s3, s4, s5, s6, _⟩ := ha0 (h0v (by decide))
      exact (((((sng s1).tail s2).tail s3).tail s4).tail s5).tail s6
    · obtain ⟨s1, s2, s3, s4, s5, _, _⟩ := ha0 (h0v (by decide))
      exact ((((sng s1).tail s2).tail s3).tail s4).tail s5
    · obtain ⟨s1, s2, s3, s4, _, _, _⟩ := ha0 (h0v (by decide))
      exact (((sng s1).tail s2).tail s3).tail s4
    · obtain ⟨s1, s2, s3, _, _, _, _⟩ := ha0 (h0v (by decide))
      exact ((sng s1).tail s2).tail s3
    · obtain ⟨s1, s2, _, _, _, _, _⟩ := ha0 (h0v (by decide))
      exact (sng s1).tail s2
    · exact sng (ha0 (h0v (by decide))).1
    · obtain ⟨s1, s2, s3, s4, s5, s6, s7⟩ := ha1 (h1v (by decide))
      exact ((((((sng s1).tail s2).tail s3).tail s4).tail s5).tail s6).tail s7
    · obtain ⟨s1, s2, s3, s4, s5, s6, _⟩ := ha1 (h1v (by decide))
      exact (((((sng s1).tail s2).tail s3).tail s4).tail s5).tail s6
    · obtain ⟨s1, s2, s3, s4, s5, _, _⟩ := ha1 (h1v (by decide))
      exact ((((sng s1).tail s2).tail s3).tail s4).tail s5
    · obtain ⟨s1, s2, s3, s4, _, _, _⟩ := ha1 (h1v (by decide))
      exact (((sng s1).tail s2).tail s3).tail s4
    · obtain ⟨s1, s2, s3, _, _, _, _⟩ := ha1 (h1v (by decide))
      exact ((sng s1).tail s2).tail s3
    · obtain ⟨s1, s2, _, _, _, _, _⟩ := ha1 (h1v (by decide))
      exact (sng s1).tail s2
    · exact sng (ha1 (h1v (by decide))).1
  cond1_ptime := mpStarGraph_witnessGadget_mem_P
  cond1_order_iff v₁ v₂ := by
    have hmon : ∀ {a b : PosetStar}, a ≤ b →
        Nonempty ((witnessBulinData.gadgetGraph a).struct.Hom
          (witnessBulinData.gadgetGraph b).struct) := by
      intro a b hab
      let castV (x : Fin (witnessBulinData.gadgetGraph a).numVerts) :
          Fin (witnessBulinData.gadgetGraph b).numVerts := ⟨x.1, x.2⟩
      refine ⟨⟨castV, fun r u ↦ ?_⟩⟩
      obtain rfl : r = 0 := Fin.eq_zero r
      have hu : u = ![u 0, u 1] := by ext s; fin_cases s <;> rfl
      have hcu : castV ∘ u = ![castV (u 0), castV (u 1)] := by ext s; fin_cases s <;> rfl
      have hlhs : (witnessBulinData.gadgetGraph a).struct.interp 0 u =
          (witnessBulinData.gadgetGraph a).struct.interp 0 ![u 0, u 1] := congrArg _ hu
      have hrhs : (witnessBulinData.gadgetGraph b).struct.interp 0 (castV ∘ u) =
          (witnessBulinData.gadgetGraph b).struct.interp 0 ![castV (u 0), castV (u 1)] :=
        congrArg _ hcu
      rw [hlhs, hrhs]
      by_cases hx : (u 0).1 < 3
      · by_cases hy : (u 1).1 < 3
        · have hx' : (castV (u 0)).1 < 3 := hx
          have hy' : (castV (u 1)).1 < 3 := hy
          rw [witnessBulinData.gadgetGraph_interp_port_port a 0 hx hy,
            witnessBulinData.gadgetGraph_interp_port_port b 0 hx' hy']
        · have hx' : (castV (u 0)).1 < 3 := hx
          have hy' : ¬ (castV (u 1)).1 < 3 := hy
          rw [witnessBulinData.gadgetGraph_interp_port_int a 0 hx hy,
            witnessBulinData.gadgetGraph_interp_port_int b 0 hx' hy']
          change (if _ then PosetStar.zero else .zero) ≤ if _ then .zero else .zero
          simp only [ite_self, le_rfl]
      · by_cases hy : (u 1).1 < 3
        · have hx' : ¬ (castV (u 0)).1 < 3 := hx
          have hy' : (castV (u 1)).1 < 3 := hy
          rw [witnessBulinData.gadgetGraph_interp_int_port a 0 hx hy,
            witnessBulinData.gadgetGraph_interp_int_port b 0 hx' hy']
          change (if wPortOf ⟨(u 0).1 - 3, _⟩ = some ⟨(u 1).1, hy⟩ then
              if (wPortOf ⟨(u 0).1 - 3, _⟩).isSome then PosetStar.star else .zero else .zero) ≤
            if wPortOf ⟨(u 0).1 - 3, _⟩ = some ⟨(u 1).1, hy'⟩ then
              if (wPortOf ⟨(u 0).1 - 3, _⟩).isSome then .star else .zero else .zero
          exact le_rfl
        · have hx' : ¬ (castV (u 0)).1 < 3 := hx
          have hy' : ¬ (castV (u 1)).1 < 3 := hy
          rw [witnessBulinData.gadgetGraph_interp_int_int a 0 hx hy,
            witnessBulinData.gadgetGraph_interp_int_int b 0 hx' hy']
          change (if wIntArc a ((u 0).1 - 3) ((u 1).1 - 3) then PosetStar.star else .zero) ≤
            if wIntArc b ((u 0).1 - 3) ((u 1).1 - 3) then .star else .zero
          by_cases ha : wIntArc a ((u 0).1 - 3) ((u 1).1 - 3) = true
          · simp only [ha, wIntArc_mono hab _ _ ha, ↓reduceIte, le_rfl]
          · rw [ite_eq_right ha]; split_ifs <;> decide
    refine ⟨hmon, fun hhom ↦ ?_⟩
    by_contra hnot
    rcases hhom with ⟨f⟩
    cases v₁ <;> cases v₂
    · exact hnot (by decide)
    · exact not_hom_gadgetGraph_zero_one ⟨f⟩
    · exact hnot (by decide)
    · exact not_hom_gadgetGraph_one_zero ⟨f⟩
    · exact hnot (by decide)
    · exact hnot (by decide)
    · exact not_hom_gadgetGraph_one_zero ⟨f.comp (hmon (a := .one) (b := .star) le_top).some⟩
    · exact not_hom_gadgetGraph_zero_one ⟨f.comp (hmon (a := .zero) (b := .star) le_top).some⟩
    · exact hnot (by decide)
  cond1_mono {v₁ v₂} hv := by
    refine ⟨fun j₁ j₂ ↦ ?_, fun _ ↦ le_rfl, fun _ ↦ le_rfl⟩
    change (if wIntArc v₁ j₁.1 j₂.1 then PosetStar.star else .zero) ≤
      if wIntArc v₂ j₁.1 j₂.1 then .star else .zero
    by_cases h1 : wIntArc v₁ j₁.1 j₂.1 = true
    · simp only [h1, wIntArc_mono hv _ _ h1, ↓reduceIte, le_rfl]
    · rw [ite_eq_right h1]; split_ifs <;> decide
  cond2_base_iff G₃ H₃ h x := by
    have hrel := h.map_rel 0 ![x, x]
    have hco : h ∘ ![x, x] = ![h x, h x] := by ext s; fin_cases s <;> rfl
    rw [hco, witnessBulinData.toGraph_interp, witnessBulinData.toGraph_interp] at hrel
    dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hrel
    simp only [BulinData.isBase_iff]
    constructor <;> intro hx
    · by_contra hy
      simp only [hx, hy, ↓reduceDIte, ↓reduceIte, witnessBulinData_baseEdge,
        witnessBulinData.intEdge_self] at hrel
      exact absurd hrel (by decide)
    · by_contra hy
      simp only [hy, hx, ↓reduceDIte, ↓reduceIte, witnessBulinData_baseEdge,
        witnessBulinData.intEdge_self] at hrel
      exact absurd hrel (by decide)
  cond3_ptime := witness_markBase_ptime
  cond3_spec H₃ A h a := by
    have hgd : ((List.finRange A.numVerts).map fun x ↦ A.struct.interp 0 ![x, x] == .one).getD
        a.1 false = (A.struct.interp 0 ![a, a] == .one) := by
      simp [List.getD_eq_getElem?_getD, a.2]
    rw [hgd, beq_iff_eq]
    have hrel := h.map_rel 0 ![a, a]
    have hco : h ∘ ![a, a] = ![h a, h a] := by ext s; fin_cases s <;> rfl
    rw [hco, witnessBulinData.toGraph_interp] at hrel
    dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hrel
    rw [BulinData.isBase_iff]
    refine ⟨fun hl ↦ ?_, fun h1 ↦ ?_⟩
    · simp only [hl, ↓reduceDIte, witnessBulinData_baseEdge] at hrel
      cases hx : A.struct.interp 0 ![a, a] with
      | zero => rw [hx] at hrel; exact absurd hrel (by decide)
      | one => rfl
      | star => rw [hx] at hrel; exact absurd hrel (by decide)
    · by_contra hge
      rw [h1] at hrel
      simp only [hge, ↓reduceDIte, ↓reduceIte, witnessBulinData.intEdge_self] at hrel
      exact absurd hrel (by decide)
  cond3_gadget_spec v A h a := by
    have hgd : ((List.finRange A.numVerts).map fun x ↦ A.struct.interp 0 ![x, x] == .one).getD
        a.1 false = (A.struct.interp 0 ![a, a] == .one) := by
      simp [List.getD_eq_getElem?_getD, a.2]
    rw [hgd, beq_iff_eq]
    have hrel := h.map_rel 0 ![a, a]
    have hco : h ∘ ![a, a] = ![h a, h a] := by ext s; fin_cases s <;> rfl
    rw [hco] at hrel; rw [BulinData.isGadgetPort_iff]
    refine ⟨fun hl ↦ ?_, fun h1 ↦ ?_⟩
    · rw [witnessBulinData.gadgetGraph_interp_port_port v 0 hl hl, witnessBulinData_baseEdge]
        at hrel
      cases hx : A.struct.interp 0 ![a, a] with
      | zero => rw [hx] at hrel; exact absurd hrel (by decide)
      | one => rfl
      | star => rw [hx] at hrel; exact absurd hrel (by decide)
    · by_contra hge
      rw [h1, witnessBulinData.gadgetGraph_interp_int_int v 0 hge hge,
        witnessBulinData.intEdge_self] at hrel
      exact absurd hrel (by decide)
  cond5_port_rigid A v v' hvv' h hno hconn h' a ha := by
    by_contra hne
    have hps := witness_port_same h h'
    have ha' : (h' a).1 < 3 := (hps a).mp ha
    -- Every non-isolated vertex `x ∈ A` shifts by the constant `δ := wLevel (h' a) - wLevel (h a)`.
    let δ : ℤ := wLevel (h' a) - wLevel (h a)
    have hshift : ∀ x : Fin A.numVerts,
        (∃ c, ¬ ((h x).1 < 3 ∧ (h c).1 < 3) ∧
          (A.struct.interp 0 ![x, c] ≠ .zero ∨ A.struct.interp 0 ![c, x] ≠ .zero)) →
        wLevel (h' x) = wLevel (h x) + δ := by
      intro x hex
      by_cases hxp : (h x).1 < 3
      · obtain ⟨w, hwne, hwi, hwch⟩ := hconn.1 x a hxp ha
        have hnb : List.IsChain (fun u₁ u₂ ↦ ¬ ((h u₁).1 < 3 ∧ (h u₂).1 < 3))
            (x :: (w ++ [a])) := by
          cases w with
          | nil => exact absurd rfl hwne
          | cons c cs =>
            exact List.IsChain.cons_cons (fun ⟨_, hc⟩ ↦ hwi c List.mem_cons_self hc)
              (isChain_not_both c cs a (hwi c List.mem_cons_self) fun y hy ↦
                hwi y (List.mem_cons_of_mem c hy))
        have hdiff := wLevel_diff_along_chain h h' hps x (w ++ [a]) hnb hwch
        dsimp only at hdiff
        rw [getLast_cons_append_singleton] at hdiff
        dsimp [δ]; omega
      · obtain ⟨c, _, hxc⟩ := hex
        obtain ⟨w, hwi, hwch⟩ := hconn.2 x a hxp ha ⟨c, hxc⟩
        have hnb := isChain_not_both x w a hxp hwi
        have hdiff := wLevel_diff_along_chain h h' hps x (w ++ [a]) hnb hwch
        dsimp only at hdiff
        rw [getLast_cons_append_singleton] at hdiff
        dsimp [δ]; omega
    -- Shared remapping `remapV` and `.star`-preservation lemma `hrem_star` for vertices of level `≥
    -- -3`.
    let remap (u : Fin 28) : Fin 28 :=
      if u.1 < 14 then u
      else if (.zero : PosetStar) ≤ v' then
        if wLevel u == -3 then 18 else if wLevel u == -2 then 19 else 20
      else
        if wLevel u == -3 then 25 else if wLevel u == -2 then 26 else 27
    let remapV (u : Fin (witnessBulinData.gadgetGraph v).numVerts) :
        Fin (witnessBulinData.gadgetGraph v').numVerts :=
      let r := remap ⟨u.1, u.2⟩
      ⟨r.1, r.2⟩
    let mkV' (k : ℕ) (hk : k < 28) : Fin (witnessBulinData.gadgetGraph v').numVerts := ⟨k, hk⟩
    have hrem_pair : ∀ (a0 b0 a1 b1 : ℕ) (ha0 : a0 < 28) (hb0 : b0 < 28)
        (ha1 : a1 < 28) (hb1 : b1 < 28),
        ¬ a0 < 3 → ¬ b0 < 3 → ¬ a1 < 3 → ¬ b1 < 3 →
        wIntArc .zero (a0 - 3) (b0 - 3) = true →
        wIntArc .star (a0 - 3) (b0 - 3) = true →
        wIntArc .one (a1 - 3) (b1 - 3) = true →
        (witnessBulinData.gadgetGraph v').struct.interp 0
          ![if (.zero : PosetStar) ≤ v' then mkV' a0 ha0 else mkV' a1 ha1,
            if (.zero : PosetStar) ≤ v' then mkV' b0 hb0 else mkV' b1 hb1] = .star := by
      intro a0 b0 a1 b1 ha0 hb0 ha1 hb1 na0 nb0 na1 nb1 w0 ws w1
      cases v'
      · have hle : (.zero : PosetStar) ≤ .zero := le_rfl
        simp only [hle, ↓reduceIte]
        exact gadgetGraph_int_star .zero _ _ na0 nb0 w0
      · have hnle : ¬ (.zero : PosetStar) ≤ .one := by decide
        simp only [hnle, ↓reduceIte]
        exact gadgetGraph_int_star .one _ _ na1 nb1 w1
      · have hle : (.zero : PosetStar) ≤ .star := le_top
        simp only [hle, ↓reduceIte]
        exact gadgetGraph_int_star .star _ _ na0 nb0 ws
    have hrem_star : ∀ u₁ u₂ : Fin (witnessBulinData.gadgetGraph v).numVerts,
        ¬ (u₁.1 < 3 ∧ u₂.1 < 3) →
        -3 ≤ wLevel ⟨u₁.1, u₁.2⟩ → -3 ≤ wLevel ⟨u₂.1, u₂.2⟩ →
        (witnessBulinData.gadgetGraph v).struct.interp 0 ![u₁, u₂] ≠ .zero →
        (witnessBulinData.gadgetGraph v').struct.interp 0 ![remapV u₁, remapV u₂] = .star := by
      intro u₁ u₂ hnb12 hl1 hl2 hnz12
      have hst := wLevel_step v u₁ u₂ hnb12 hnz12
      by_cases h14_1 : u₁.1 < 14
      · by_cases h14_2 : u₂.1 < 14
        · have hr1 : remapV u₁ = ⟨u₁.1, u₁.2⟩ := by
            ext; dsimp [remapV, remap]; rw [ite_eq_left h14_1]
          have hr2 : remapV u₂ = ⟨u₂.1, u₂.2⟩ := by
            ext; dsimp [remapV, remap]; rw [ite_eq_left h14_2]
          rw [hr1, hr2]
          let u₁' : Fin (witnessBulinData.gadgetGraph v').numVerts := ⟨u₁.1, u₁.2⟩
          let u₂' : Fin (witnessBulinData.gadgetGraph v').numVerts := ⟨u₂.1, u₂.2⟩
          change (witnessBulinData.gadgetGraph v').struct.interp 0 ![u₁', u₂'] = .star
          by_cases hp1 : u₁.1 < 3
          · have hp2 : ¬ u₂.1 < 3 := fun hp2 ↦ hnb12 ⟨hp1, hp2⟩
            rw [witnessBulinData.gadgetGraph_interp_port_int v 0 hp1 hp2] at hnz12
            change (if wPortOf ⟨u₂.1 - 3, _⟩ = some ⟨u₁.1, hp1⟩ then PosetStar.zero else .zero) ≠
              .zero at hnz12
            rw [ite_self] at hnz12
            exact (hnz12 rfl).elim
          · by_cases hp2 : u₂.1 < 3
            · have hp1' : ¬ u₁'.1 < 3 := hp1
              have hp2' : u₂'.1 < 3 := hp2
              rw [witnessBulinData.gadgetGraph_interp_int_port v 0 hp1 hp2] at hnz12
              rw [witnessBulinData.gadgetGraph_interp_int_port v' 0 hp1' hp2']
              change (if wPortOf ⟨u₁.1 - 3, _⟩ = some ⟨u₂.1, hp2⟩ then
                if (wPortOf ⟨u₁.1 - 3, _⟩).isSome then PosetStar.star else .zero else .zero) ≠
                  .zero at hnz12
              change (if wPortOf ⟨u₁.1 - 3, _⟩ = some ⟨u₂.1, hp2'⟩ then
                if (wPortOf ⟨u₁.1 - 3, _⟩).isSome then PosetStar.star else .zero else .zero) =
                  .star
              split_ifs at hnz12 ⊢
              · rfl
              · exact (hnz12 rfl).elim
              · exact (hnz12 rfl).elim
            · have hp1' : ¬ u₁'.1 < 3 := hp1
              have hp2' : ¬ u₂'.1 < 3 := hp2
              rw [witnessBulinData.gadgetGraph_interp_int_int v 0 hp1 hp2] at hnz12
              rw [witnessBulinData.gadgetGraph_interp_int_int v' 0 hp1' hp2']
              have h11 : (u₁.1 - 3 == 11) = false := beq_false_of_ne (by omega)
              have h12 : (u₁.1 - 3 == 12) = false := beq_false_of_ne (by omega)
              have h14 : (u₁.1 - 3 == 14) = false := beq_false_of_ne (by omega)
              have h15 : (u₁.1 - 3 == 15) = false := beq_false_of_ne (by omega)
              have h16 : (u₁.1 - 3 == 16) = false := beq_false_of_ne (by omega)
              have h17 : (u₁.1 - 3 == 17) = false := beq_false_of_ne (by omega)
              have h18 : (u₁.1 - 3 == 18) = false := beq_false_of_ne (by omega)
              have h19 : (u₁.1 - 3 == 19) = false := beq_false_of_ne (by omega)
              have h20 : (u₁.1 - 3 == 20) = false := beq_false_of_ne (by omega)
              have h22 : (u₁.1 - 3 == 22) = false := beq_false_of_ne (by omega)
              have h23 : (u₁.1 - 3 == 23) = false := beq_false_of_ne (by omega)
              have h24 : (u₁.1 - 3 == 24) = false := beq_false_of_ne (by omega)
              have hweq : wIntArc v (u₁.1 - 3) (u₂.1 - 3) =
                  wIntArc v' (u₁.1 - 3) (u₂.1 - 3) := by
                simp only [wIntArc_eq, h11, h12, h14, h15, h16, h17, h18, h19, h20, h22,
                  h23, h24, Bool.false_and, Bool.or_false, Bool.and_false]
              change (if wIntArc v (u₁.1 - 3) (u₂.1 - 3) then PosetStar.star else .zero) ≠
                .zero at hnz12
              change (if wIntArc v' (u₁.1 - 3) (u₂.1 - 3) then PosetStar.star else .zero) = .star
              rw [← hweq]
              split_ifs at hnz12 ⊢
              · rfl
              · exact (hnz12 rfl).elim
        · have := wLevel_lt14_nonneg ⟨u₁.1, u₁.2⟩ h14_1
          have := wLevel_ge14_neg ⟨u₂.1, u₂.2⟩ h14_2
          omega
      · have hl1_neg := wLevel_ge14_neg ⟨u₁.1, u₁.2⟩ h14_1
        by_cases h14_2 : u₂.1 < 14
        · have hl2_nonneg := wLevel_lt14_nonneg ⟨u₂.1, u₂.2⟩ h14_2
          have hl2_z : wLevel ⟨u₂.1, u₂.2⟩ = 0 := by omega
          have hu2_3 : (⟨u₂.1, u₂.2⟩ : Fin 28) = 3 :=
            wLevel_lt14_eq_zero ⟨u₂.1, u₂.2⟩ h14_2 hl2_z
          have hu2_val : u₂.1 = 3 := congrArg Fin.val hu2_3
          have hr2 : remapV u₂ =
              if (.zero : PosetStar) ≤ v' then mkV' 3 (by omega) else mkV' 3 (by omega) := by
            rw [ite_self]
            ext; dsimp [remapV, remap, mkV']; rw [ite_eq_left h14_2]; exact hu2_val
          have hl1_m1 : wLevel ⟨u₁.1, u₁.2⟩ = -1 := by omega
          have hr1 : remapV u₁ =
              if (.zero : PosetStar) ≤ v' then mkV' 20 (by omega) else mkV' 27 (by omega) := by
            ext; dsimp [remapV, remap, mkV']
            rw [ite_eq_right h14_1, hl1_m1]
            by_cases hv0 : (.zero : PosetStar) ≤ v' <;> simp only [hv0, ↓reduceIte] <;> decide
          rw [hr1, hr2]
          exact hrem_pair 20 3 27 3 (by omega) (by omega) (by omega) (by omega)
            (by omega) (by omega) (by omega) (by omega) rfl rfl rfl
        · have hl2_neg := wLevel_ge14_neg ⟨u₂.1, u₂.2⟩ h14_2
          have hcases : (wLevel ⟨u₁.1, u₁.2⟩ = -3 ∧ wLevel ⟨u₂.1, u₂.2⟩ = -2) ∨
              (wLevel ⟨u₁.1, u₁.2⟩ = -2 ∧ wLevel ⟨u₂.1, u₂.2⟩ = -1) := by omega
          rcases hcases with ⟨c1, c2⟩ | ⟨c1, c2⟩
          · have hr1 : remapV u₁ =
                if (.zero : PosetStar) ≤ v' then mkV' 18 (by omega) else mkV' 25 (by omega) := by
              ext; dsimp [remapV, remap, mkV']; rw [ite_eq_right h14_1, c1]
              by_cases hv0 : (.zero : PosetStar) ≤ v' <;> simp only [hv0, ↓reduceIte] <;> decide
            have hr2 : remapV u₂ =
                if (.zero : PosetStar) ≤ v' then mkV' 19 (by omega) else mkV' 26 (by omega) := by
              ext; dsimp [remapV, remap, mkV']; rw [ite_eq_right h14_2, c2]
              by_cases hv0 : (.zero : PosetStar) ≤ v' <;> simp only [hv0, ↓reduceIte] <;> decide
            rw [hr1, hr2]
            exact hrem_pair 18 19 25 26 (by omega) (by omega) (by omega) (by omega)
              (by omega) (by omega) (by omega) (by omega) rfl rfl rfl
          · have hr1 : remapV u₁ =
                if (.zero : PosetStar) ≤ v' then mkV' 19 (by omega) else mkV' 26 (by omega) := by
              ext; dsimp [remapV, remap, mkV']; rw [ite_eq_right h14_1, c1]
              by_cases hv0 : (.zero : PosetStar) ≤ v' <;> simp only [hv0, ↓reduceIte] <;> decide
            have hr2 : remapV u₂ =
                if (.zero : PosetStar) ≤ v' then mkV' 20 (by omega) else mkV' 27 (by omega) := by
              ext; dsimp [remapV, remap, mkV']; rw [ite_eq_right h14_2, c2]
              by_cases hv0 : (.zero : PosetStar) ≤ v' <;> simp only [hv0, ↓reduceIte] <;> decide
            rw [hr1, hr2]
            exact hrem_pair 19 20 26 27 (by omega) (by omega) (by omega) (by omega)
              (by omega) (by omega) (by omega) (by omega) rfl rfl rfl
    have hremap_hom : ∀ (g : A.struct.Hom (witnessBulinData.gadgetGraph v).struct),
        (∀ x : Fin A.numVerts,
          (∃ c, ¬ ((g x).1 < 3 ∧ (g c).1 < 3) ∧
            (A.struct.interp 0 ![x, c] ≠ .zero ∨ A.struct.interp 0 ![c, x] ≠ .zero)) →
          -3 ≤ wLevel (g x)) → False := by
      intro g hg
      refine hno ⟨⟨fun x ↦ remapV (g x), fun r u ↦ ?_⟩⟩
      obtain rfl : r = 0 := Fin.eq_zero r
      have hu : u = ![u 0, u 1] := by ext s; fin_cases s <;> rfl
      rw [hu]
      let x := u 0; let y := u 1
      change A.struct.interp 0 ![x, y] ≤
        (witnessBulinData.gadgetGraph v').struct.interp 0 ![remapV (g x), remapV (g y)]
      by_cases hbb : (g x).1 < 3 ∧ (g y).1 < 3
      · have hle := g.map_rel 0 ![x, y]
        have hco : g ∘ ![x, y] = ![g x, g y] := by ext s; fin_cases s <;> rfl
        rw [hco] at hle
        have hpx' : (remapV (g x)).1 < 3 := by
          dsimp [remapV, remap]; rw [ite_eq_left (by omega)]; exact hbb.1
        have hpy' : (remapV (g y)).1 < 3 := by
          dsimp [remapV, remap]; rw [ite_eq_left (by omega)]; exact hbb.2
        rw [witnessBulinData.gadgetGraph_interp_port_port v' 0 hpx' hpy']
        rwa [witnessBulinData.gadgetGraph_interp_port_port v 0 hbb.1 hbb.2] at hle
      · by_cases hzero : A.struct.interp 0 ![x, y] = .zero
        · rw [hzero]
          have hnb' : ¬ ((remapV (g x)).1 < 3 ∧ (remapV (g y)).1 < 3) := by
            have hrp : ∀ w : Fin (witnessBulinData.gadgetGraph v).numVerts,
                (remapV w).1 < 3 → w.1 < 3 := fun w hw ↦ by
              dsimp [remapV, remap] at hw; split_ifs at hw <;> omega
            exact fun ⟨p1, p2⟩ ↦ hbb ⟨hrp _ p1, hrp _ p2⟩
          by_cases p1 : (remapV (g x)).1 < 3
          · have p2 : ¬ (remapV (g y)).1 < 3 := fun p2 ↦ hnb' ⟨p1, p2⟩
            rw [witnessBulinData.gadgetGraph_interp_port_int v' 0 p1 p2]
            split_ifs
            · exact witnessBulinData.zero_le_portToInt _ _
            · exact le_rfl
          · by_cases p2 : (remapV (g y)).1 < 3
            · rw [witnessBulinData.gadgetGraph_interp_int_port v' 0 p1 p2]
              split_ifs
              · exact witnessBulinData.zero_le_intToPort _ _
              · exact le_rfl
            · rw [witnessBulinData.gadgetGraph_interp_int_int v' 0 p1 p2]
              exact witnessBulinData.zero_le_intEdge _ _ _
        · have hgx : -3 ≤ wLevel (g x) := hg x ⟨y, hbb, Or.inl hzero⟩
          have hgy : -3 ≤ wLevel (g y) :=
            hg y ⟨x, fun ⟨a, b⟩ ↦ hbb ⟨b, a⟩, Or.inr hzero⟩
          have hle := g.map_rel 0 ![x, y]
          have hco : g ∘ ![x, y] = ![g x, g y] := by ext s; fin_cases s <;> rfl
          rw [hco] at hle
          have hnz : (witnessBulinData.gadgetGraph v).struct.interp 0 ![g x, g y] ≠ .zero := by
            intro hz; rw [hz] at hle
            cases hv'' : A.struct.interp 0 ![x, y] with
            | zero => exact hzero hv''
            | one => rw [hv''] at hle; exact absurd hle (by decide)
            | star => rw [hv''] at hle; exact absurd hle (by decide)
          rw [hrem_star (g x) (g y) hbb hgx hgy hnz]; exact le_top
    -- By the `{2, 4, 7}` Golomb gap (`wLevel_port_gap`), either `δ ≤ -2` or `2 ≤ δ`!
    rcases wLevel_port_gap ha ha' hne with hneg_d | hpos_d
    · by_cases hall_ge3 : ∀ x : Fin A.numVerts,
          (∃ c, ¬ ((h x).1 < 3 ∧ (h c).1 < 3) ∧
            (A.struct.interp 0 ![x, c] ≠ .zero ∨ A.struct.interp 0 ![c, x] ≠ .zero)) →
          -3 ≤ wLevel (h x)
      · exact hremap_hom h hall_ge3
      · obtain ⟨z, hz⟩ := Classical.not_forall.mp hall_ge3
        obtain ⟨hzc, hzl⟩ := Classical.not_imp.mp hz
        have hsh := hshift z hzc
        have hlo := (wLevel_bounds (h' z)).1
        omega
    · refine hremap_hom h' fun x ⟨c, hnb', hxc⟩ ↦ ?_
      have hsh := hshift x ⟨c, fun ⟨p1, p2⟩ ↦ hnb' ⟨(hps x).mp p1, (hps c).mp p2⟩, hxc⟩
      have hlo := (wLevel_bounds (h x)).1
      omega
  cond5_port_compat A v₁ v₂ h₁ h₂ hconn := by
    have hps := witness_port_same h₁ h₂
    have hpair_diff : ∀ a b : Fin A.numVerts, (h₁ a).1 < 3 → (h₁ b).1 < 3 →
        wLevel (h₂ b) - wLevel (h₂ a) = wLevel (h₁ b) - wLevel (h₁ a) := by
      intro a b ha hb
      obtain ⟨w, hwne, hwi, hwch⟩ := hconn a b ha hb
      have hnb : List.IsChain (fun u₁ u₂ ↦ ¬ ((h₁ u₁).1 < 3 ∧ (h₁ u₂).1 < 3))
          (a :: (w ++ [b])) := by
        cases w with
        | nil => exact absurd rfl hwne
        | cons c cs =>
          exact List.IsChain.cons_cons (fun ⟨_, hc⟩ ↦ hwi c List.mem_cons_self hc)
            (isChain_not_both c cs b (hwi c List.mem_cons_self) fun y hy ↦
              hwi y (List.mem_cons_of_mem c hy))
      have hdiff := wLevel_diff_along_chain h₁ h₂ hps a (w ++ [b]) hnb hwch
      dsimp only at hdiff
      rw [getLast_cons_append_singleton] at hdiff
      exact hdiff
    by_cases hall : ∀ a b : Fin A.numVerts, (h₁ a).1 < 3 → (h₁ b).1 < 3 → h₁ a = h₁ b
    · left
      intro a b ha hb
      have he1 := hall a b ha hb
      have hd := hpair_diff a b ha hb
      rw [he1, sub_self] at hd
      exact ⟨he1, wLevel_port_inj ((hps a).mp ha) ((hps b).mp hb) (by omega)⟩
    · right
      push Not at hall
      obtain ⟨a₀, b₀, ha₀, hb₀, hne⟩ := hall
      have he0 : h₁ a₀ = h₂ a₀ :=
        wLevel_golomb ha₀ hb₀ ((hps a₀).mp ha₀)
          ((hps b₀).mp hb₀) hne (hpair_diff a₀ b₀ ha₀ hb₀).symm
      intro c hc
      have hd := hpair_diff a₀ c ha₀ hc
      rw [← he0] at hd
      have hec : h₁ c = h₂ c := wLevel_port_inj hc ((hps c).mp hc) (by omega)
      exact congrArg Fin.val hec

/-- Concrete nontrivial three-vertex core ternary `⋆`-structure taking all three values
`{.zero, .one, .star}` (loops `0, 1, 0`, strictly monotone triples `⋆`, remaining triples `0`). -/
@[expose] def witnessTernaryTarget : FinRelStruct ternarySig PosetStar where
  numVerts := 3
  struct :=
    { interp := fun _ t ↦
        if t 0 = t 1 ∧ t 1 = t 2 then (if t 0 = 1 then .one else .zero)
        else if t 0 < t 1 ∧ t 1 < t 2 then .star
        else .zero }

/-- **Unconditional joint non-vacuity for `BulinGadgetScheme` and `prop_twotoincomplete`**: there
exist a valid five-condition Bulín-style tuple-substitution scheme `S` and a nontrivial `3`-vertex
core ternary `⋆`-structure `H_3` attaining all three values `{0, 1, ⋆}` such that both
`MP_⋆^{\tilde{σ}}(H_3) ≤_P MP_⋆(S.toGraph H_3)` and
`MP_⋆(S.toGraph H_3) ≤_P MP_∅^{\tilde{σ}}(H_3)` hold with `MP_⋆^{\tilde{σ}}(H_3)` neither empty nor
`Set.univ`. -/
theorem prop_twotoincomplete_nonvacuous :
    ∃ (S : BulinGadgetScheme) (H₃ : FinRelStruct ternarySig PosetStar),
      H₃.numVerts = 3 ∧
      IsNontrivialTarget H₃ ∧
      (∃ t₀, H₃.struct.interp 0 t₀ = .zero) ∧
      (∃ t₁, H₃.struct.interp 0 t₁ = .one) ∧
      (∃ tS, H₃.struct.interp 0 tS = .star) ∧
      MPStar ternarySig H₃ ≠ ∅ ∧
      MPStar ternarySig H₃ ≠ Set.univ ∧
      PolyTimeReducible (encStar ternarySig) (encStar FinSignature.dirGraphSig)
        (MPStar ternarySig H₃) (MPStarGraph (S.toGraph H₃)) ∧
      PolyTimeReducible (encStar FinSignature.dirGraphSig) (encEmpty ternarySig)
        (MPStarGraph (S.toGraph H₃)) (MPEmpty ternarySig (liftStarToEmpty H₃)) := by
  have hnt : IsNontrivialTarget witnessTernaryTarget := by
    rintro ⟨x, hx⟩
    change Fin 3 at x
    have h0 := hx (0 : Fin 1)
    fin_cases x <;> simp [witnessTernaryTarget] at h0
  refine ⟨witnessBulinScheme, witnessTernaryTarget, rfl, hnt,
    ⟨(![0, 0, 0] : Fin 3 → Fin 3), rfl⟩,
    ⟨(![1, 1, 1] : Fin 3 → Fin 3), rfl⟩,
    ⟨(![0, 1, 2] : Fin 3 → Fin 3), by decide⟩,
    Set.nonempty_iff_ne_empty.mp ⟨witnessTernaryTarget, ⟨RelStruct.Hom.id _⟩⟩,
    fun huniv ↦ ((obs_trivial_star witnessTernaryTarget).2.mp hnt) (huniv ▸ Set.mem_univ _),
    prop_twotoincomplete witnessBulinScheme witnessTernaryTarget hnt⟩

end Papers.arxiv_2107_13809
