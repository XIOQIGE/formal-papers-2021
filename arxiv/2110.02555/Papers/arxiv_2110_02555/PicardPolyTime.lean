module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sofia Simola, David Manlove, "Profile-based
   optimal stable matchings in the Roommates problem", arXiv:2110.02555,
   https://arxiv.org/abs/2110.02555. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import Papers.arxiv_2110_02555.BipartiteMinCut
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import Mathlib.Data.List.GetD
import Papers.arxiv_2110_02555.BipartitePolyTime
import Papers.arxiv_2110_02555.PolyTimeOps

/-!
# Polynomial-Time Certificates for Birkhoff Closure and Picard Min-Cut

Multi-tape Turing machine polynomial-time computability certificates for Birkhoff closure
construction and evaluation (`closureNodes`, `evalClosedSet`), BFS residual reachability and path
tracing (`bfsParent`, `tracePath`), integral Picard max-flow (`picardMaxFlow`), and
`minCostBipStable`.

## Main results

* `computableInPolyTime_minCostBipStable_unary`: `minCostBipStable` runs in polynomial time when
  the cost upper bound `C` is given in unary.
* `computableInPolyTime_minCostBipStable`: `minCostBipStable · · C` runs in polynomial time for
  any fixed cost upper bound `C`.
-/

public section

namespace Papers.arxiv_2110_02555

open Turing.MultiTapeTM SRIInstance

private theorem poly_congr_bp {α β : Type} {encIn : α ↪ List Bool} {encOut : β ↪ List Bool}
    {f g : α → β} (hf : ComputableInPolyTime f encIn encOut) (h : ∀ a, g a = f a) :
    ComputableInPolyTime g encIn encOut :=
  hf.of_enc_eq fun a => congrArg encOut (h a)

private theorem length_encPair_eq {α β : Type*} (e₁ : α ↪ List Bool) (e₂ : β ↪ List Bool)
    (p : α × β) :
    (encPair e₁ e₂ p).length = 2 * (e₁ p.1).length + 1 + (e₂ p.2).length := by
  rw [encPair_apply, List.length_append, length_frame]

/-! ### Birkhoff closure, BFS reachability, Picard max-flow, and `minCostBipStable` -/

private theorem computableInPolyTime_costAt :
    ComputableInPolyTime
      (fun x : ((SRIInstance × List (List ℕ)) × ℕ) × ℕ => costAt x.1.1.1 x.1.1.2 x.1.2 x.2)
      (encPair (encPair (encPair encSRIInstance (encList (encList encNat))) encNat) encNat)
      encNat := by
  let E := encPair (encPair (encPair encSRIInstance (encList (encList encNat))) encNat) encNat
  have hJ : ComputableInPolyTime (fun x : _ × ℕ => x.1.1.1) E encSRIInstance :=
    (ComputableInPolyTime.fst _ _).comp
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
  have hc : ComputableInPolyTime (fun x : _ × ℕ => x.1.1.2) E (encList (encList encNat)) :=
    (ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
  have hp : ComputableInPolyTime (fun x : _ × ℕ => x.1.2) E encNat :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
  have hidx : ComputableInPolyTime (fun x : _ × ℕ => x.2) E encNat :=
    ComputableInPolyTime.snd _ _
  have hr := computableInPolyTime_listGetD_bin 0
    (computableInPolyTime_prefList_binary.comp (hJ.prod hp)) hidx
  have hcpr := computableInPolyTime_listGetD_bin 0 (computableInPolyTime_listGetD_bin [] hc hp) hr
  have hcrp := computableInPolyTime_listGetD_bin 0 (computableInPolyTime_listGetD_bin [] hc hr) hp
  exact ComputableInPolyTime.binary_add.comp (hcpr.prod hcrp)

private theorem computableInPolyTime_nodeWeightPair :
    ComputableInPolyTime
      (fun x : (SRIInstance × List (List ℕ)) × (ℕ × ℕ) => nodeWeightPair x.1.1 x.1.2 x.2)
      (encPair (encPair encSRIInstance (encList (encList encNat))) (encPair encNat encNat))
      (encPair encNat encNat) := by
  let E := encPair (encPair encSRIInstance (encList (encList encNat))) (encPair encNat encNat)
  have hJc : ComputableInPolyTime (fun x : (SRIInstance × List (List ℕ)) × (ℕ × ℕ) => x.1)
      E (encPair encSRIInstance (encList (encList encNat))) := ComputableInPolyTime.fst _ _
  have hv1 := (ComputableInPolyTime.fst encNat encNat).comp
    (ComputableInPolyTime.snd (encPair encSRIInstance (encList (encList encNat)))
      (encPair encNat encNat))
  have hv2 := (ComputableInPolyTime.snd encNat encNat).comp
    (ComputableInPolyTime.snd (encPair encSRIInstance (encList (encList encNat)))
      (encPair encNat encNat))
  have hv2m1 := ComputableInPolyTime.binary_sub.comp (hv2.prod (ComputableInPolyTime.const 1))
  have ha := computableInPolyTime_costAt.comp ((hJc.prod hv1).prod hv2)
  have hb := computableInPolyTime_costAt.comp ((hJc.prod hv1).prod hv2m1)
  exact poly_congr_bp (ComputableInPolyTime.ite'
      (ComputableInPolyTime.binary_le.comp (hb.prod ha))
      ((ComputableInPolyTime.const 0).prod (ComputableInPolyTime.binary_sub.comp (ha.prod hb)))
      ((ComputableInPolyTime.binary_sub.comp (hb.prod ha)).prod (ComputableInPolyTime.const 0)))
    fun x => by dsimp only [Function.comp_def]; simp only [decide_eq_true_eq]; rfl

private theorem computableInPolyTime_closureRow :
    ComputableInPolyTime
      (fun w : (SRIInstance × ℕ) × ℕ =>
        ((List.range (w.1.1.prefList w.1.2).length).filter fun t =>
          decide (w.1.1.rank w.1.2 w.2 ≤ t) && (gsFrom w.1.1 w.1.2 t).isSome).map
          fun t => (w.1.2, t))
      (encPair (encPair encSRIInstance encUnary) encNat)
      (encList (encPair encNat encNat)) := by
  let W := encPair (encPair encSRIInstance encUnary) encNat
  have hJw : ComputableInPolyTime (fun w : (SRIInstance × ℕ) × ℕ => w.1.1) W encSRIInstance :=
    (ComputableInPolyTime.fst encSRIInstance encUnary).comp (ComputableInPolyTime.fst _ _)
  have hpw_u : ComputableInPolyTime (fun w : (SRIInstance × ℕ) × ℕ => w.1.2) W encUnary :=
    (ComputableInPolyTime.snd encSRIInstance encUnary).comp (ComputableInPolyTime.fst _ _)
  have hpw_b := ComputableInPolyTime.unary_to_binary.comp hpw_u
  have hr0 : ComputableInPolyTime (fun w : (SRIInstance × ℕ) × ℕ => w.2) W encNat :=
    ComputableInPolyTime.snd _ _
  have hrt := ComputableInPolyTime.range.comp
    ((ComputableInPolyTime.length_list encNat).comp
      (computableInPolyTime_prefList_unary.comp (hJw.prod hpw_u)))
  have hft : ComputableInPolyTime
      (fun z : ((SRIInstance × ℕ) × ℕ) × ℕ =>
        decide (z.1.1.1.rank z.1.1.2 z.1.2 ≤ z.2) && (gsFrom z.1.1.1 z.1.1.2 z.2).isSome)
      (encPair W encUnary) encBool := by
    have hJz := hJw.comp (ComputableInPolyTime.fst W encUnary)
    have hpz_u := hpw_u.comp (ComputableInPolyTime.fst W encUnary)
    have hpz_b := hpw_b.comp (ComputableInPolyTime.fst W encUnary)
    have hr0z := hr0.comp (ComputableInPolyTime.fst W encUnary)
    have htz_u : ComputableInPolyTime (fun z : _ × ℕ => z.2) (encPair W encUnary) encUnary :=
      ComputableInPolyTime.snd W encUnary
    have htz_b := ComputableInPolyTime.unary_to_binary.comp htz_u
    exact ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.unary_le.comp
        ((computableInPolyTime_rank_unary.comp ((hJz.prod hpz_b).prod hr0z)).prod htz_u))
      (ComputableInPolyTime.optionIsSome
        (computableInPolyTime_gsFrom.comp ((hJz.prod hpz_b).prod htz_b)))
  have hfil := ComputableInPolyTime.filterWithInput
    (test := fun (w : (SRIInstance × ℕ) × ℕ) (t : ℕ) =>
      decide (w.1.1.rank w.1.2 w.2 ≤ t) && (gsFrom w.1.1 w.1.2 t).isSome)
    hrt hft
  have hmap : ComputableInPolyTime
      (fun z : ((SRIInstance × ℕ) × ℕ) × ℕ => (z.1.1.2, z.2))
      (encPair W encUnary) (encPair encNat encNat) :=
    (hpw_b.comp (ComputableInPolyTime.fst W encUnary)).prod
      (ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd W encUnary))
  exact ComputableInPolyTime.mapWith hmap ComputableInPolyTime.id' hfil

private theorem computableInPolyTime_closureNodes :
    ComputableInPolyTime (fun x : SRIInstance × List (Option ℕ) => closureNodes x.1 x.2)
      (encPair encSRIInstance (encList (encOption encNat))) (encList (encPair encNat encNat)) := by
  let E := encPair encSRIInstance (encList (encOption encNat))
  have hJ : ComputableInPolyTime (fun x : SRIInstance × List (Option ℕ) => x.1) E encSRIInstance :=
    ComputableInPolyTime.fst _ _
  have hμ : ComputableInPolyTime (fun x : SRIInstance × List (Option ℕ) => x.2)
      E (encList (encOption encNat)) := ComputableInPolyTime.snd _ _
  have hr := ComputableInPolyTime.range.comp (computableInPolyTime_numAgents.comp hJ)
  have hrow : ComputableInPolyTime
      (fun q : (SRIInstance × List (Option ℕ)) × ℕ =>
        (q.1.2.getD q.2 none).elim [] fun r₀ =>
          ((List.range (q.1.1.prefList q.2).length).filter fun t =>
            decide (q.1.1.rank q.2 r₀ ≤ t) && (gsFrom q.1.1 q.2 t).isSome).map
            fun t => (q.2, t))
      (encPair E encUnary) (encList (encPair encNat encNat)) := by
    let Q := encPair E encUnary
    have hμp := ComputableInPolyTime.listGetDWithInput
      (hμ.comp (ComputableInPolyTime.fst E encUnary)) (ComputableInPolyTime.snd E encUnary) none
    have hsome := computableInPolyTime_closureRow.comp
      ((((hJ.comp (ComputableInPolyTime.fst E encUnary)).comp
          (ComputableInPolyTime.fst Q encNat)).prod
        ((ComputableInPolyTime.snd E encUnary).comp (ComputableInPolyTime.fst Q encNat))).prod
        (ComputableInPolyTime.snd Q encNat))
    exact ComputableInPolyTime.optionElimWithInput
      (body := fun (q : (SRIInstance × List (Option ℕ)) × ℕ) (r₀ : ℕ) =>
        ((List.range (q.1.1.prefList q.2).length).filter fun t =>
          decide (q.1.1.rank q.2 r₀ ≤ t) && (gsFrom q.1.1 q.2 t).isSome).map fun t => (q.2, t))
      hμp (ComputableInPolyTime.const []) hsome
  exact poly_congr_bp (ComputableInPolyTime.flatMapWith hrow ComputableInPolyTime.id' hr)
    fun x => by
      dsimp only [Function.comp_def]
      change ((List.range x.1.numAgents).flatMap fun p =>
        match x.2.getD p none with
        | none => []
        | some r₀ =>
          ((List.range (x.1.prefList p).length).filter fun t =>
            decide (x.1.rank p r₀ ≤ t) && (gsFrom x.1 p t).isSome).map fun t => (p, t)) = _
      congr 1; funext p; cases x.2.getD p none <;> rfl

private theorem computableInPolyTime_inClosedSet :
    ComputableInPolyTime
      (fun x : (SRIInstance × List (Option ℕ)) × (ℕ × ℕ) => inClosedSet x.1.1 x.1.2 x.2)
      (encPair (encPair encSRIInstance (encList (encOption encNat))) (encPair encNat encNat))
      encBool := by
  let E0 := encPair encSRIInstance (encList (encOption encNat))
  let E := encPair E0 (encPair encNat encNat)
  have hJ := (ComputableInPolyTime.fst encSRIInstance (encList (encOption encNat))).comp
    (ComputableInPolyTime.fst E0 (encPair encNat encNat))
  have hν := (ComputableInPolyTime.snd encSRIInstance (encList (encOption encNat))).comp
    (ComputableInPolyTime.fst E0 (encPair encNat encNat))
  have hv1 := (ComputableInPolyTime.fst encNat encNat).comp
    (ComputableInPolyTime.snd E0 (encPair encNat encNat))
  have hv2 := (ComputableInPolyTime.snd encNat encNat).comp
    (ComputableInPolyTime.snd E0 (encPair encNat encNat))
  have hνv := computableInPolyTime_listGetD_bin none hν hv1
  have hbody : ComputableInPolyTime
      (fun w : ((SRIInstance × List (Option ℕ)) × (ℕ × ℕ)) × ℕ =>
        decide (w.1.2.2 + 1 ≤ w.1.1.1.rank w.1.2.1 w.2))
      (encPair E encNat) encBool :=
    ComputableInPolyTime.binary_le.comp
      ((ComputableInPolyTime.binary_add.comp
        ((hv2.comp (ComputableInPolyTime.fst E encNat)).prod (ComputableInPolyTime.const 1))).prod
        (computableInPolyTime_rank_binary.comp
          (((hJ.comp (ComputableInPolyTime.fst E encNat)).prod
            (hv1.comp (ComputableInPolyTime.fst E encNat))).prod (ComputableInPolyTime.snd _ _))))
  exact poly_congr_bp (ComputableInPolyTime.optionElimWithInput
      (body := fun (x : (SRIInstance × List (Option ℕ)) × (ℕ × ℕ)) (r : ℕ) =>
        decide (x.2.2 + 1 ≤ x.1.1.rank x.2.1 r))
      hνv (ComputableInPolyTime.const false) hbody) fun x => by
    dsimp only [Function.comp_def]
    change (match x.1.2.getD x.2.1 none with
      | none => false
      | some r => decide (x.2.2 + 1 ≤ x.1.1.rank x.2.1 r)) = _
    cases x.1.2.getD x.2.1 none <;> rfl

private theorem computableInPolyTime_closureEdge :
    ComputableInPolyTime
      (fun x : (SRIInstance × (ℕ × ℕ)) × (ℕ × ℕ) => closureEdge x.1.1 x.1.2 x.2)
      (encPair (encPair encSRIInstance (encPair encNat encNat)) (encPair encNat encNat))
      encBool := by
  let E0 := encPair encSRIInstance (encPair encNat encNat)
  let E := encPair E0 (encPair encNat encNat)
  have hJ := (ComputableInPolyTime.fst encSRIInstance (encPair encNat encNat)).comp
    (ComputableInPolyTime.fst E0 (encPair encNat encNat))
  have hv := (ComputableInPolyTime.snd encSRIInstance (encPair encNat encNat)).comp
    (ComputableInPolyTime.fst E0 (encPair encNat encNat))
  have hw := ComputableInPolyTime.snd E0 (encPair encNat encNat)
  have hgs := computableInPolyTime_gsFrom.comp
    ((hJ.prod ((ComputableInPolyTime.fst encNat encNat).comp hv)).prod
      ((ComputableInPolyTime.snd encNat encNat).comp hv))
  have hbody : ComputableInPolyTime
      (fun z : ((SRIInstance × (ℕ × ℕ)) × (ℕ × ℕ)) × List (Option ℕ) =>
        inClosedSet z.1.1.1 z.2 z.1.2)
      (encPair E (encList (encOption encNat))) encBool :=
    computableInPolyTime_inClosedSet.comp
      (((hJ.comp (ComputableInPolyTime.fst E (encList (encOption encNat)))).prod
        (ComputableInPolyTime.snd _ _)).prod
        (hw.comp (ComputableInPolyTime.fst E (encList (encOption encNat)))))
  exact poly_congr_bp (ComputableInPolyTime.optionElimWithInput
      (body := fun (x : (SRIInstance × (ℕ × ℕ)) × (ℕ × ℕ)) (μv : List (Option ℕ)) =>
        inClosedSet x.1.1 μv x.2)
      hgs (ComputableInPolyTime.const false) hbody) fun x => by
    dsimp only [Function.comp_def]
    change (match gsFrom x.1.1 x.1.2.1 x.1.2.2 with
      | none => false
      | some μv => inClosedSet x.1.1 μv x.2) = _
    cases gsFrom x.1.1 x.1.2.1 x.1.2.2 <;> rfl

private theorem length_encBipMat_bipJoin_le (J : SRIInstance) (acc μv : List (Option ℕ)) :
    (encList (encOption encNat) (bipJoin J acc μv)).length ≤
      (encList (encOption encNat) acc).length + (encList (encOption encNat) μv).length +
        9 * J.numAgents := by
  have hlen : ∀ (l : List ℕ),
      (encList (encOption encNat) (l.map fun i =>
        match acc.getD i none, μv.getD i none with
        | some a, some b => some (if J.rank i a ≤ J.rank i b then b else a)
        | _, _ => none)).length ≤
      (encList (encOption encNat) (l.map fun i => acc.getD i none)).length +
      (encList (encOption encNat) (l.map fun i => μv.getD i none)).length + 3 * l.length := by
    intro l; induction l with
    | nil => simp
    | cons i is ih =>
      simp only [List.map_cons, encList_cons, List.length_append, length_frame,
        List.length_cons] at ih ⊢
      cases acc.getD i none <;> cases μv.getD i none
      · simp only [encOption_none, List.length_nil]; omega
      · simp only [encOption_none, encOption_some, List.length_cons, List.length_nil]; omega
      · simp only [encOption_none, encOption_some, List.length_cons, List.length_nil]; omega
      · dsimp only; split_ifs <;> simp only [encOption_some, List.length_cons] <;> omega
  have hsub : ∀ (m : ℕ) (xs : List (Option ℕ)),
      (encList (encOption encNat) ((List.range m).map fun i => xs.getD i none)).length ≤
        (encList (encOption encNat) xs).length + 3 * m := by
    intro m; induction m with
    | zero => intro xs; simp
    | succ r ih =>
      intro xs
      cases xs with
      | nil =>
        rw [List.range_succ, List.map_append, List.map_singleton, encList_append,
          List.length_append]
        have h0 := ih []
        have h1 : (encList (encOption encNat) [[].getD r none]).length = 1 := by
          simp [encList_cons, encList_nil, encOption_none]
        omega
      | cons y ys =>
        rw [List.range_succ_eq_map, List.map_cons, List.map_map, encList_cons, encList_cons,
          List.length_append, List.length_append, length_frame, length_frame]
        have htail := ih ys
        have hmap : ((List.range r).map ((fun i => (y :: ys).getD i none) ∘ Nat.succ)) =
            (List.range r).map fun i => ys.getD i none := by
          apply List.map_congr_left; intro j _; rfl
        rw [hmap]
        change 2 * (encOption encNat y).length + 1 + _ ≤ _
        omega
  change (encList (encOption encNat)
    ((List.range J.numAgents).map fun i =>
      match acc.getD i none, μv.getD i none with
      | some a, some b => some (if J.rank i a ≤ J.rank i b then b else a)
      | _, _ => none)).length ≤ _
  have h0 := hlen (List.range J.numAgents)
  have h2 := hsub J.numAgents acc
  have h3 := hsub J.numAgents μv
  simp only [List.length_range] at h0
  exact h0.trans (by omega)

private theorem computableInPolyTime_evalClosedSet :
    ComputableInPolyTime
      (fun x : (SRIInstance × List (Option ℕ)) × List (ℕ × ℕ) => evalClosedSet x.1.1 x.1.2 x.2)
      (encPair (encPair encSRIInstance (encList (encOption encNat)))
        (encList (encPair encNat encNat)))
      (encList (encOption encNat)) := by
  let E := encPair (encPair encSRIInstance (encList (encOption encNat)))
    (encList (encPair encNat encNat))
  have hJ : ComputableInPolyTime (fun x : _ × List (ℕ × ℕ) => x.1.1) E encSRIInstance :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
  have hμ₀ : ComputableInPolyTime (fun x : _ × List (ℕ × ℕ) => x.1.2)
      E (encList (encOption encNat)) :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
  have hS : ComputableInPolyTime (fun x : _ × List (ℕ × ℕ) => x.2)
      E (encList (encPair encNat encNat)) :=
    ComputableInPolyTime.snd _ _
  have hstep : ComputableInPolyTime
      (fun p : (SRIInstance × List (Option ℕ)) × (ℕ × ℕ) =>
        match gsFrom p.1.1 p.2.1 p.2.2 with | none => p.1.2 | some μv => bipJoin p.1.1 p.1.2 μv)
      (encPair (encPair encSRIInstance (encList (encOption encNat))) (encPair encNat encNat))
      (encList (encOption encNat)) := by
    let P0 := encPair encSRIInstance (encList (encOption encNat))
    let P := encPair P0 (encPair encNat encNat)
    have hJp := (ComputableInPolyTime.fst encSRIInstance (encList (encOption encNat))).comp
      (ComputableInPolyTime.fst P0 (encPair encNat encNat))
    have hacc := (ComputableInPolyTime.snd encSRIInstance (encList (encOption encNat))).comp
      (ComputableInPolyTime.fst P0 (encPair encNat encNat))
    have hv := ComputableInPolyTime.snd P0 (encPair encNat encNat)
    have hgs := computableInPolyTime_gsFrom.comp
      ((hJp.prod ((ComputableInPolyTime.fst encNat encNat).comp hv)).prod
        ((ComputableInPolyTime.snd encNat encNat).comp hv))
    have hjoin := computableInPolyTime_bipJoin.comp
      (((hJp.comp (ComputableInPolyTime.fst P (encList (encOption encNat)))).prod
        (hacc.comp (ComputableInPolyTime.fst P (encList (encOption encNat))))).prod
        (ComputableInPolyTime.snd P (encList (encOption encNat))))
    exact poly_congr_bp (ComputableInPolyTime.optionElimWithInput
        (body := fun (p : (SRIInstance × List (Option ℕ)) × (ℕ × ℕ)) (μv : List (Option ℕ)) =>
          bipJoin p.1.1 p.1.2 μv)
        hgs hacc hjoin) fun p => by
      dsimp only [Function.comp_def]; cases gsFrom p.1.1 p.2.1 p.2.2 <;> rfl
  obtain ⟨c, d, hgs_pb⟩ := computableInPolyTime_gsFrom.polyBounded_length.exists_le
  let growth : ((SRIInstance × List (Option ℕ)) × List (ℕ × ℕ)) → ℕ :=
    fun x => c * (4 * (E x).length + 6) ^ d + 9 * x.1.1.numAgents
  have hgrowth_pb : PolyBounded (fun x => (E x).length) growth := by
    have h1 : PolyBounded (fun x => (E x).length) (fun x => 4 * (E x).length + 6) :=
      ((PolyBounded.const 4).mul PolyBounded.self).add (PolyBounded.const 6)
    have hn_pb : PolyBounded (fun x => (E x).length) (fun x => x.1.1.numAgents) := by
      simpa only [Function.comp_def, encUnary_apply, List.length_replicate] using
        (computableInPolyTime_numAgents.comp hJ).polyBounded_length
    exact ((PolyBounded.const c).mul (h1.pow d)).add ((PolyBounded.const 9).mul hn_pb)
  refine ComputableInPolyTime.foldlWith_of_bounded_growth
    (step := fun (J : SRIInstance) (acc : List (Option ℕ)) (v : ℕ × ℕ) =>
      match gsFrom J v.1 v.2 with | none => acc | some μv => bipJoin J acc μv)
    hJ hS hμ₀ hstep hgrowth_pb ?_
  intro x acc v hv
  cases hgs : gsFrom x.1.1 v.1 v.2 with
  | none => exact Nat.le_add_right _ _
  | some μv =>
    have hv_le : (encPair encNat encNat v).length ≤ (encList (encPair encNat encNat) x.2).length :=
      SizedListEncoding.length_elem_le (encA := encPair encNat encNat)
        (encL := encList (encPair encNat encNat)) x.2 v hv
    have hin_le : (encPair (encPair encSRIInstance encNat) encNat ((x.1.1, v.1), v.2)).length ≤
        4 * (E x).length + 5 := by
      simp only [E, length_encPair_eq] at hv_le ⊢
      omega
    have hμv_le : (encList (encOption encNat) μv).length ≤ c * (4 * (E x).length + 6) ^ d := by
      have h1 := hgs_pb ((x.1.1, v.1), v.2)
      rw [hgs, encOption_some, List.length_cons] at h1
      have h2 : (encPair (encPair encSRIInstance encNat) encNat ((x.1.1, v.1), v.2)).length + 1 ≤
          4 * (E x).length + 6 := by omega
      exact (Nat.le_succ _).trans (h1.trans (Nat.mul_le_mul_left c (Nat.pow_le_pow_left h2 d)))
    have hbj := length_encBipMat_bipJoin_le x.1.1 acc μv
    dsimp only [growth]
    omega

private theorem computableInPolyTime_resCapAt :
    ComputableInPolyTime
      (fun x : ((List (List ℕ) × List (List ℕ)) × ℕ) × ℕ => resCapAt x.1.1.1 x.1.1.2 x.1.2 x.2)
      (encPair (encPair (encPair (encList (encList encNat)) (encList (encList encNat))) encNat)
        encNat) encNat := by
  let M := encList (encList encNat)
  let E0 := encPair M M
  let E1 := encPair E0 encNat
  have hcap := (ComputableInPolyTime.fst M M).comp
    ((ComputableInPolyTime.fst E0 encNat).comp (ComputableInPolyTime.fst E1 encNat))
  have hflow := (ComputableInPolyTime.snd M M).comp
    ((ComputableInPolyTime.fst E0 encNat).comp (ComputableInPolyTime.fst E1 encNat))
  have hu := (ComputableInPolyTime.snd E0 encNat).comp (ComputableInPolyTime.fst E1 encNat)
  have hv := ComputableInPolyTime.snd E1 encNat
  have hcuv := computableInPolyTime_listGetD_bin 0 (computableInPolyTime_listGetD_bin [] hcap hu) hv
  have hfuv := computableInPolyTime_listGetD_bin 0
    (computableInPolyTime_listGetD_bin [] hflow hu) hv
  have hfvu := computableInPolyTime_listGetD_bin 0
    (computableInPolyTime_listGetD_bin [] hflow hv) hu
  exact ComputableInPolyTime.binary_add.comp
    ((ComputableInPolyTime.binary_sub.comp (hcuv.prod hfuv)).prod hfvu)

private theorem computableInPolyTime_bfsStep :
    ComputableInPolyTime
      (fun x : ((ℕ × List (List ℕ)) × List (List ℕ)) × List (Option ℕ) =>
        bfsStep x.1.1.1 x.1.1.2 x.1.2 x.2)
      (encPair (encPair (encPair encUnary (encList (encList encNat)))
        (encList (encList encNat))) (encList (encOption encNat)))
      (encList (encOption encNat)) := by
  let P := encPair (encPair encUnary (encList (encList encNat))) (encList (encList encNat))
  let E := encPair P (encList (encOption encNat))
  have hN : ComputableInPolyTime (fun x : _ × List (Option ℕ) => x.1.1.1) E encUnary :=
    (ComputableInPolyTime.fst _ _).comp
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
  have hcap : ComputableInPolyTime (fun x : _ × List (Option ℕ) => x.1.1.2)
      E (encList (encList encNat)) :=
    (ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
  have hflow : ComputableInPolyTime (fun x : _ × List (Option ℕ) => x.1.2)
      E (encList (encList encNat)) :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
  have hpar : ComputableInPolyTime (fun x : _ × List (Option ℕ) => x.2)
      E (encList (encOption encNat)) :=
    ComputableInPolyTime.snd _ _
  have hr := ComputableInPolyTime.range.comp hN
  have hbody : ComputableInPolyTime
      (fun q : (((ℕ × List (List ℕ)) × List (List ℕ)) × List (Option ℕ)) × ℕ =>
        (q.1.2.getD q.2 none).elim
          ((List.range q.1.1.1.1).find? fun u =>
            (q.1.2.getD u none).isSome && decide (0 < resCapAt q.1.1.1.2 q.1.1.2 u q.2))
          some)
      (encPair E encUnary) (encOption encNat) := by
    let Q := encPair E encUnary
    have hNq := hN.comp (ComputableInPolyTime.fst E encUnary)
    have hcapq := hcap.comp (ComputableInPolyTime.fst E encUnary)
    have hflowq := hflow.comp (ComputableInPolyTime.fst E encUnary)
    have hparq := hpar.comp (ComputableInPolyTime.fst E encUnary)
    have hv_u : ComputableInPolyTime (fun q : _ × ℕ => q.2) Q encUnary :=
      ComputableInPolyTime.snd _ _
    have hparv := ComputableInPolyTime.listGetDWithInput hparq hv_u none
    have hfind_test : ComputableInPolyTime
        (fun w : ((((ℕ × List (List ℕ)) × List (List ℕ)) × List (Option ℕ)) × ℕ) × ℕ =>
          (w.1.1.2.getD w.2 none).isSome &&
            decide (0 < resCapAt w.1.1.1.1.2 w.1.1.1.2 w.2 w.1.2))
        (encPair Q encUnary) encBool := by
      have hu_u : ComputableInPolyTime (fun w : _ × ℕ => w.2) (encPair Q encUnary) encUnary :=
        ComputableInPolyTime.snd _ _
      have hu_b := ComputableInPolyTime.unary_to_binary.comp hu_u
      have hv_b := ComputableInPolyTime.unary_to_binary.comp
        (hv_u.comp (ComputableInPolyTime.fst Q encUnary))
      exact ComputableInPolyTime.bool_and'
        (ComputableInPolyTime.optionIsSome
          (ComputableInPolyTime.listGetDWithInput
            (hparq.comp (ComputableInPolyTime.fst Q encUnary)) hu_u none))
        (ComputableInPolyTime.binary_lt.comp
          ((ComputableInPolyTime.const 0).prod
            (computableInPolyTime_resCapAt.comp
              ((((hcapq.comp (ComputableInPolyTime.fst Q encUnary)).prod
                (hflowq.comp (ComputableInPolyTime.fst Q encUnary))).prod hu_b).prod hv_b))))
    have hfind := computableInPolyTime_option_u2b.comp
      (ComputableInPolyTime.findWithInput
        (test := fun (q : (((ℕ × List (List ℕ)) × List (List ℕ)) × List (Option ℕ)) × ℕ)
            (u : ℕ) =>
          (q.1.2.getD u none).isSome && decide (0 < resCapAt q.1.1.1.2 q.1.1.2 u q.2))
        (ComputableInPolyTime.range.comp hNq) hfind_test)
    have hsome := (ComputableInPolyTime.optionSome encNat).comp (ComputableInPolyTime.snd Q encNat)
    exact ComputableInPolyTime.optionElimWithInput
      (body := fun (_ : (((ℕ × List (List ℕ)) × List (List ℕ)) × List (Option ℕ)) × ℕ) (p : ℕ) =>
        some p)
      hparv hfind hsome
  exact poly_congr_bp (ComputableInPolyTime.mapWith hbody ComputableInPolyTime.id' hr) fun x => by
    dsimp only [Function.comp_def]
    change ((List.range x.1.1.1).map fun v =>
      match x.2.getD v none with
      | some p => some p
      | none =>
        (List.range x.1.1.1).find? fun u =>
          (x.2.getD u none).isSome && decide (0 < resCapAt x.1.1.2 x.1.2 u v)) = _
    congr 1; funext v; cases x.2.getD v none <;> rfl

private theorem computableInPolyTime_bfsParent :
    ComputableInPolyTime
      (fun x : ((ℕ × List (List ℕ)) × List (List ℕ)) × ℕ =>
        bfsParent x.1.1.1 x.1.1.2 x.1.2 x.2)
      (encPair (encPair (encPair encUnary (encList (encList encNat)))
        (encList (encList encNat))) encUnary)
      (encList (encOption encNat)) := by
  let P := encPair (encPair encUnary (encList (encList encNat))) (encList (encList encNat))
  let E := encPair P encUnary
  have hP : ComputableInPolyTime (fun x : _ × ℕ => x.1) E P := ComputableInPolyTime.fst _ _
  have hN : ComputableInPolyTime (fun x : _ × ℕ => x.1.1.1) E encUnary :=
    (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp hP)
  have hcnt : ComputableInPolyTime (fun x : _ × ℕ => x.2) E encUnary :=
    ComputableInPolyTime.snd _ _
  have hinit : ComputableInPolyTime
      (fun x : ((ℕ × List (List ℕ)) × List (List ℕ)) × ℕ =>
        (List.replicate x.1.1.1 none).set 0 (some 0)) E (encList (encOption encNat)) :=
    computableInPolyTime_listSet
      (ComputableInPolyTime.replicate hN (ComputableInPolyTime.const none))
      (ComputableInPolyTime.const 0)
      (ComputableInPolyTime.const (some 0))
  let inv : (((ℕ × List (List ℕ)) × List (List ℕ)) × ℕ) → ℕ → List (Option ℕ) → Prop :=
    fun x _ par => par.length = x.1.1.1 ∧ ∀ o ∈ par, ∀ u, o = some u → u ≤ x.1.1.1
  let sz : (((ℕ × List (List ℕ)) × List (List ℕ)) × ℕ) → ℕ :=
    fun x => x.1.1.1 * (2 * (x.1.1.1 + 2) + 1)
  have hN_pb : PolyBounded (fun x => (E x).length) (fun x => x.1.1.1) := by
    simpa only [encUnary_apply, List.length_replicate] using hN.polyBounded_length
  have hsz : PolyBounded (fun x => (E x).length) sz :=
    hN_pb.mul
      (((PolyBounded.const 2).mul (hN_pb.add (PolyBounded.const 2))).add (PolyBounded.const 1))
  refine (ComputableInPolyTime.iterateWith_spec
    (step := fun (p : (ℕ × List (List ℕ)) × List (List ℕ)) (par : List (Option ℕ)) =>
      bfsStep p.1.1 p.1.2 p.2 par)
    hP hcnt hinit computableInPolyTime_bfsStep inv ?_ ?_ hsz ?_).1
  · intro x
    refine ⟨by simp, fun o ho u hu => ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ho
    by_cases hi0 : i = 0
    · subst hi0; rw [List.getElem_set_self] at hu; cases Option.some.inj hu; exact Nat.zero_le _
    · rw [List.getElem_set_ne (Ne.symm hi0), List.getElem_replicate] at hu; cases hu
  · intro x _ par _ hinv
    refine ⟨by change ((List.range x.1.1.1).map _).length = x.1.1.1; simp, fun o ho u hu => ?_⟩
    change o ∈ (List.range x.1.1.1).map (fun v =>
      match par.getD v none with
      | some p => some p
      | none => (List.range x.1.1.1).find? fun u =>
          (par.getD u none).isSome && decide (0 < resCapAt x.1.1.2 x.1.2 u v)) at ho
    obtain ⟨v, _, hv⟩ := List.mem_map.mp ho
    cases hpv : par.getD v none with
    | some p =>
      rw [hpv] at hv; rw [← hv] at hu; cases Option.some.inj hu
      by_cases hlt : v < par.length
      · rw [List.getD_eq_getElem _ _ hlt] at hpv
        exact hinv.2 _ (hpv ▸ List.getElem_mem hlt) u rfl
      · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hlt)] at hpv; cases hpv
    | none =>
      rw [hpv] at hv; rw [hu] at hv
      exact (List.mem_range.mp (List.mem_of_find?_eq_some hv)).le
  · intro x _ par _ hinv
    have h1 := length_encList_le (enc := encOption encNat) par (b := x.1.1.1 + 2) fun o ho =>
      length_encOption_le encNat o (x.1.1.1 + 1) fun u hu =>
        (length_encNat_le_add_one u).trans (Nat.add_le_add_right (hinv.2 o ho u hu) 1)
    rwa [hinv.1] at h1

private theorem computableInPolyTime_traceStep :
    ComputableInPolyTime
      (fun x : List (Option ℕ) × (ℕ × List ℕ) => traceStep x.1 x.2)
      (encPair (encList (encOption encNat)) (encPair encNat (encList encNat)))
      (encPair encNat (encList encNat)) := by
  let E := encPair (encList (encOption encNat)) (encPair encNat (encList encNat))
  have hpar := ComputableInPolyTime.fst (encList (encOption encNat))
    (encPair encNat (encList encNat))
  have hst := ComputableInPolyTime.snd (encList (encOption encNat))
    (encPair encNat (encList encNat))
  have hcur := (ComputableInPolyTime.fst encNat (encList encNat)).comp hst
  have hacc := (ComputableInPolyTime.snd encNat (encList encNat)).comp hst
  have hlookup := computableInPolyTime_listGetD_bin none hpar hcur
  have hbody : ComputableInPolyTime
      (fun w : (List (Option ℕ) × (ℕ × List ℕ)) × ℕ => (w.2, w.2 :: w.1.2.2))
      (encPair E encNat) (encPair encNat (encList encNat)) :=
    (ComputableInPolyTime.snd E encNat).prod
      ((ComputableInPolyTime.cons encNat).comp
        ((ComputableInPolyTime.snd E encNat).prod (hacc.comp (ComputableInPolyTime.fst E encNat))))
  have helse : ComputableInPolyTime
      (fun x : List (Option ℕ) × (ℕ × List ℕ) =>
        match x.1.getD x.2.1 none with | none => x.2 | some u => (u, u :: x.2.2))
      E (encPair encNat (encList encNat)) :=
    poly_congr_bp (ComputableInPolyTime.optionElimWithInput
        (body := fun (x : List (Option ℕ) × (ℕ × List ℕ)) (u : ℕ) => (u, u :: x.2.2))
        hlookup hst hbody) fun x => by
      dsimp only [Function.comp_def]; cases x.1.getD x.2.1 none <;> rfl
  exact poly_congr_bp (ComputableInPolyTime.ite'
      (ComputableInPolyTime.decide_eq' hcur (ComputableInPolyTime.const 0)) hst helse) fun x => by
    dsimp only [Function.comp_def]; simp only [decide_eq_true_eq]; rfl

private theorem computableInPolyTime_tracePath :
    ComputableInPolyTime
      (fun x : (ℕ × List (Option ℕ)) × ℕ => tracePath x.1.1 x.1.2 x.2)
      (encPair (encPair encUnary (encList (encOption encNat))) encNat) (encList encNat) := by
  let E0 := encPair encUnary (encList (encOption encNat))
  let E := encPair E0 encNat
  have hN := (ComputableInPolyTime.fst encUnary (encList (encOption encNat))).comp
    (ComputableInPolyTime.fst E0 encNat)
  have hpar := (ComputableInPolyTime.snd encUnary (encList (encOption encNat))).comp
    (ComputableInPolyTime.fst E0 encNat)
  have ht := ComputableInPolyTime.snd E0 encNat
  have hinit : ComputableInPolyTime (fun x : (ℕ × List (Option ℕ)) × ℕ => (x.2, [x.2]))
      E (encPair encNat (encList encNat)) :=
    ht.prod ((ComputableInPolyTime.cons encNat).comp (ht.prod (ComputableInPolyTime.const [])))
  let growth : ((ℕ × List (Option ℕ)) × ℕ) → ℕ :=
    fun x => 4 * ((encList (encOption encNat)) x.1.2).length + 4
  have hgrowth_pb : PolyBounded (fun x => (E x).length) growth :=
    ((PolyBounded.const 4).mul hpar.polyBounded_length).add (PolyBounded.const 4)
  have hiter : ComputableInPolyTime
      (fun x : (ℕ × List (Option ℕ)) × ℕ => (traceStep x.1.2)^[x.1.1] (x.2, [x.2]))
      E (encPair encNat (encList encNat)) :=
    ComputableInPolyTime.iterateWith_of_bounded_growth hpar hN hinit computableInPolyTime_traceStep
      hgrowth_pb fun x st => by
        change (encPair encNat (encList encNat)
          (if st.1 = 0 then st
           else match x.1.2.getD st.1 none with | none => st | some u => (u, u :: st.2))).length ≤ _
        split_ifs
        · exact Nat.le_add_right _ _
        · cases hu : x.1.2.getD st.1 none with
          | none => exact Nat.le_add_right _ _
          | some u =>
            have hu_len : (encNat u).length ≤ ((encList (encOption encNat)) x.1.2).length := by
              by_cases hlt : st.1 < x.1.2.length
              · rw [List.getD_eq_getElem _ _ hlt] at hu
                have hmem : some u ∈ x.1.2 := hu ▸ List.getElem_mem hlt
                have h1 := SizedListEncoding.length_elem_le (encA := encOption encNat)
                  (encL := encList (encOption encNat)) x.1.2 (some u) hmem
                simp only [encOption_some, List.length_cons] at h1; omega
              · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hlt)] at hu; cases hu
            simp only [length_encPair_eq, encList_cons, List.length_append, length_frame, growth]
            omega
  exact (ComputableInPolyTime.snd encNat (encList encNat)).comp hiter

private theorem computableInPolyTime_pathPairs :
    ComputableInPolyTime pathPairs (encList encNat) (encList (encPair encNat encNat)) := by
  have hr := ComputableInPolyTime.range.comp
    (ComputableInPolyTime.unary_sub' (ComputableInPolyTime.length_list encNat)
      (ComputableInPolyTime.const 1))
  have hbody : ComputableInPolyTime
      (fun q : List ℕ × ℕ => (q.1.getD q.2 0, q.1.getD (q.2 + 1) 0))
      (encPair (encList encNat) encUnary) (encPair encNat encNat) :=
    (ComputableInPolyTime.listGetDWithInput (ComputableInPolyTime.fst _ _)
      (ComputableInPolyTime.snd _ _) 0).prod
    (ComputableInPolyTime.listGetDWithInput (ComputableInPolyTime.fst _ _)
      (ComputableInPolyTime.unary_add' (ComputableInPolyTime.snd _ _)
        (ComputableInPolyTime.const 1)) 0)
  exact ComputableInPolyTime.mapWith hbody ComputableInPolyTime.id' hr

private theorem computableInPolyTime_augmentMat :
    ComputableInPolyTime
      (fun x : (ℕ × List (List ℕ)) × List ℕ => augmentMat x.1.1 x.1.2 x.2)
      (encPair (encPair encUnary (encList (encList encNat))) (encList encNat))
      (encList (encList encNat)) := by
  let M := encList (encList encNat)
  let E0 := encPair encUnary M
  have hN := (ComputableInPolyTime.fst encUnary M).comp
    (ComputableInPolyTime.fst E0 (encList encNat))
  have hflow := (ComputableInPolyTime.snd encUnary M).comp
    (ComputableInPolyTime.fst E0 (encList encNat))
  have hp := ComputableInPolyTime.snd E0 (encList encNat)
  have harcs := computableInPolyTime_pathPairs.comp hp
  have hpar := (hN.prod hflow).prod harcs
  have hrow : ComputableInPolyTime
      (fun q : ((ℕ × List (List ℕ)) × List (ℕ × ℕ)) × ℕ =>
        (List.range q.1.1.1).map fun v =>
          let fuv := (q.1.1.2.getD q.2 []).getD v 0
          let fvu := (q.1.1.2.getD v []).getD q.2 0
          if q.1.2.elem (q.2, v) then if fvu == 0 then fuv + 1 else fuv
          else if q.1.2.elem (v, q.2) then fuv - 1 else fuv)
      (encPair (encPair (encPair encUnary (encList (encList encNat)))
        (encList (encPair encNat encNat))) encUnary) (encList encNat) := by
    let Q0 := encPair E0 (encList (encPair encNat encNat))
    let Q := encPair Q0 encUnary
    have hNq := (ComputableInPolyTime.fst encUnary M).comp
      ((ComputableInPolyTime.fst E0 (encList (encPair encNat encNat))).comp
        (ComputableInPolyTime.fst Q0 encUnary))
    have hcell : ComputableInPolyTime
        (fun w : (((ℕ × List (List ℕ)) × List (ℕ × ℕ)) × ℕ) × ℕ =>
          let fuv := (w.1.1.1.2.getD w.1.2 []).getD w.2 0
          let fvu := (w.1.1.1.2.getD w.2 []).getD w.1.2 0
          if w.1.1.2.elem (w.1.2, w.2) then if fvu == 0 then fuv + 1 else fuv
          else if w.1.1.2.elem (w.2, w.1.2) then fuv - 1 else fuv)
        (encPair Q encUnary) encNat := by
      have hfl := ((ComputableInPolyTime.snd encUnary M).comp
        ((ComputableInPolyTime.fst E0 (encList (encPair encNat encNat))).comp
          (ComputableInPolyTime.fst Q0 encUnary))).comp
        (ComputableInPolyTime.fst Q encUnary)
      have ha := ((ComputableInPolyTime.snd E0 (encList (encPair encNat encNat))).comp
        (ComputableInPolyTime.fst Q0 encUnary)).comp
        (ComputableInPolyTime.fst Q encUnary)
      have hu_u := (ComputableInPolyTime.snd Q0 encUnary).comp
        (ComputableInPolyTime.fst Q encUnary)
      have hv_u : ComputableInPolyTime (fun w : _ × ℕ => w.2) (encPair Q encUnary) encUnary :=
        ComputableInPolyTime.snd Q encUnary
      have hu_b := ComputableInPolyTime.unary_to_binary.comp hu_u
      have hv_b := ComputableInPolyTime.unary_to_binary.comp hv_u
      have hfuv := ComputableInPolyTime.listGetDWithInput
        (ComputableInPolyTime.listGetDWithInput hfl hu_u []) hv_u 0
      have hfvu := ComputableInPolyTime.listGetDWithInput
        (ComputableInPolyTime.listGetDWithInput hfl hv_u []) hu_u 0
      have h1 := poly_congr_bp (ComputableInPolyTime.contains ha (hu_b.prod hv_b)) fun _ => rfl
      have h2 := poly_congr_bp (ComputableInPolyTime.contains ha (hv_b.prod hu_b)) fun _ => rfl
      exact ComputableInPolyTime.ite' h1
        (ComputableInPolyTime.ite'
          (ComputableInPolyTime.decide_eq' hfvu (ComputableInPolyTime.const 0))
          (ComputableInPolyTime.binary_add.comp (hfuv.prod (ComputableInPolyTime.const 1)))
          hfuv)
        (ComputableInPolyTime.ite' h2
          (ComputableInPolyTime.binary_sub.comp (hfuv.prod (ComputableInPolyTime.const 1)))
          hfuv)
    exact ComputableInPolyTime.mapWith hcell ComputableInPolyTime.id'
      (ComputableInPolyTime.range.comp hNq)
  exact ComputableInPolyTime.mapWith hrow hpar (ComputableInPolyTime.range.comp hN)

private theorem computableInPolyTime_picardStep :
    ComputableInPolyTime
      (fun x : (ℕ × List (List ℕ)) × List (List ℕ) => picardStep x.1.1 x.1.2 x.2)
      (encPair (encPair encUnary (encList (encList encNat))) (encList (encList encNat)))
      (encList (encList encNat)) := by
  let M := encList (encList encNat)
  let E0 := encPair encUnary M
  have hN := (ComputableInPolyTime.fst encUnary M).comp (ComputableInPolyTime.fst E0 M)
  have hcap := (ComputableInPolyTime.snd encUnary M).comp (ComputableInPolyTime.fst E0 M)
  have hflow := ComputableInPolyTime.snd E0 M
  have hpar := computableInPolyTime_bfsParent.comp (((hN.prod hcap).prod hflow).prod hN)
  have ht_u := ComputableInPolyTime.unary_sub' hN (ComputableInPolyTime.const 1)
  have ht_b := ComputableInPolyTime.unary_to_binary.comp ht_u
  have hcond := ComputableInPolyTime.optionIsSome
    (ComputableInPolyTime.listGetDWithInput hpar ht_u none)
  have hpath := computableInPolyTime_tracePath.comp ((hN.prod hpar).prod ht_b)
  have haug := computableInPolyTime_augmentMat.comp ((hN.prod hflow).prod hpath)
  exact ComputableInPolyTime.ite' hcond haug hflow

private theorem computableInPolyTime_picardMaxFlow :
    ComputableInPolyTime
      (fun x : (ℕ × List (List ℕ)) × ℕ => picardMaxFlow x.1.1 x.1.2 x.2)
      (encPair (encPair encUnary (encList (encList encNat))) encUnary)
      (encList (encList encNat)) := by
  let P := encPair encUnary (encList (encList encNat))
  let E := encPair P encUnary
  have hP := ComputableInPolyTime.fst P encUnary
  have hN := (ComputableInPolyTime.fst encUnary (encList (encList encNat))).comp hP
  have hcnt := ComputableInPolyTime.snd P encUnary
  have hinit : ComputableInPolyTime
      (fun x : (ℕ × List (List ℕ)) × ℕ => List.replicate x.1.1 (List.replicate x.1.1 0))
      E (encList (encList encNat)) :=
    ComputableInPolyTime.replicate hN
      (ComputableInPolyTime.replicate hN (ComputableInPolyTime.const 0))
  let inv : ((ℕ × List (List ℕ)) × ℕ) → ℕ → List (List ℕ) → Prop :=
    fun x i fl => fl.length = x.1.1 ∧
      ∀ row ∈ fl, row.length = x.1.1 ∧ ∀ v ∈ row, v ≤ i
  let sz : ((ℕ × List (List ℕ)) × ℕ) → ℕ :=
    fun x => x.1.1 * (2 * (x.1.1 * (2 * (x.2 + 1) + 1)) + 1)
  have hN_pb : PolyBounded (fun x => (E x).length) (fun x => x.1.1) := by
    simpa only [Function.comp_def, encUnary_apply, List.length_replicate] using
      hN.polyBounded_length
  have hcnt_pb : PolyBounded (fun x => (E x).length) (fun x => x.2) := by
    simpa only [Function.comp_def, encUnary_apply, List.length_replicate] using
      hcnt.polyBounded_length
  have hsz : PolyBounded (fun x => (E x).length) sz :=
    hN_pb.mul
      (((PolyBounded.const 2).mul
        (hN_pb.mul
          (((PolyBounded.const 2).mul (hcnt_pb.add (PolyBounded.const 1))).add
            (PolyBounded.const 1)))).add (PolyBounded.const 1))
  refine (ComputableInPolyTime.iterateWith_spec
    (step := fun (p : ℕ × List (List ℕ)) (fl : List (List ℕ)) => picardStep p.1 p.2 fl)
    hP hcnt hinit computableInPolyTime_picardStep inv ?_ ?_ hsz ?_).1
  · intro x
    refine ⟨by simp, fun row hrow => ?_⟩
    rw [List.mem_replicate] at hrow; rw [hrow.2]
    refine ⟨by simp, fun v hv => ?_⟩
    rw [List.mem_replicate] at hv; exact hv.2 ▸ le_rfl
  · intro x i fl _ hinv
    change inv x (i + 1)
      (let parent := bfsParent x.1.1 x.1.2 fl x.1.1
       if (parent.getD (x.1.1 - 1) none).isSome then
         augmentMat x.1.1 fl (tracePath x.1.1 parent (x.1.1 - 1))
       else fl)
    dsimp only
    split_ifs
    · change inv x (i + 1)
        (let arcs := pathPairs (tracePath x.1.1 (bfsParent x.1.1 x.1.2 fl x.1.1) (x.1.1 - 1))
         (List.range x.1.1).map fun u =>
           (List.range x.1.1).map fun v =>
             let fuv := (fl.getD u []).getD v 0
             let fvu := (fl.getD v []).getD u 0
             if arcs.elem (u, v) then if fvu == 0 then fuv + 1 else fuv
             else if arcs.elem (v, u) then fuv - 1 else fuv)
      dsimp only
      refine ⟨by simp, fun row hrow => ?_⟩
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hrow
      refine ⟨by simp, fun v hv => ?_⟩
      obtain ⟨w, _, rfl⟩ := List.mem_map.mp hv
      have hle_ij : (fl.getD u []).getD w 0 ≤ i := by
        by_cases hu_lt : u < fl.length
        · rw [List.getD_eq_getElem _ _ hu_lt]
          have hrow_i := hinv.2 fl[u] (List.getElem_mem hu_lt)
          by_cases hw_lt : w < fl[u].length
          · rw [List.getD_eq_getElem _ _ hw_lt]
            exact hrow_i.2 _ (List.getElem_mem hw_lt)
          · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hw_lt)]; exact Nat.zero_le _
        · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hu_lt)]; simp
      split_ifs <;> omega
    · exact ⟨hinv.1, fun row hrow => ⟨(hinv.2 row hrow).1,
        fun v hv => Nat.le_succ_of_le ((hinv.2 row hrow).2 v hv)⟩⟩
  · intro x i fl hi hinv
    have houter := length_encList_le (enc := encList encNat) fl
      (b := x.1.1 * (2 * (x.2 + 1) + 1)) fun row hrow => by
      have hinner := length_encList_le (enc := encNat) row (b := x.2 + 1) fun v hv =>
        (length_encNat_le_add_one v).trans (by have := (hinv.2 row hrow).2 v hv; omega)
      rwa [(hinv.2 row hrow).1] at hinner
    rwa [hinv.1] at houter

private theorem computableInPolyTime_picardCapMat :
    ComputableInPolyTime
      (fun x : ((SRIInstance × List (List ℕ)) × ℕ) × List (ℕ × ℕ) =>
        picardCapMat x.1.1.1 x.1.1.2 x.1.2 x.2)
      (encPair (encPair (encPair encSRIInstance (encList (encList encNat))) encUnary)
        (encList (encPair encNat encNat))) (encList (encList encNat)) := by
  let E0 := encPair encSRIInstance (encList (encList encNat))
  let E1 := encPair E0 encUnary
  let E := encPair E1 (encList (encPair encNat encNat))
  have hV := ComputableInPolyTime.snd E1 (encList (encPair encNat encNat))
  have hm := (ComputableInPolyTime.length_list (encPair encNat encNat)).comp hV
  have hN := ComputableInPolyTime.unary_add' hm (ComputableInPolyTime.const 2)
  have hrow : ComputableInPolyTime
      (fun q : (((SRIInstance × List (List ℕ)) × ℕ) × List (ℕ × ℕ)) × ℕ =>
        let m := q.1.2.length
        let infCap := 2 * q.1.1.2 * m + 1
        (List.range (m + 2)).map fun v =>
          if q.2 = 0 ∧ 1 ≤ v ∧ v ≤ m then
            (nodeWeightPair q.1.1.1.1 q.1.1.1.2 (q.1.2.getD (v - 1) (0, 0))).1
          else if 1 ≤ q.2 ∧ q.2 ≤ m ∧ v = m + 1 then
            (nodeWeightPair q.1.1.1.1 q.1.1.1.2 (q.1.2.getD (q.2 - 1) (0, 0))).2
          else if 1 ≤ q.2 ∧ q.2 ≤ m ∧ 1 ≤ v ∧ v ≤ m ∧ q.2 ≠ v ∧
              closureEdge q.1.1.1.1 (q.1.2.getD (q.2 - 1) (0, 0)) (q.1.2.getD (v - 1) (0, 0)) then
            infCap
          else 0)
      (encPair E encUnary) (encList encNat) := by
    let Q := encPair E encUnary
    have hNq := hN.comp (ComputableInPolyTime.fst E encUnary)
    have hcell : ComputableInPolyTime
        (fun w : ((((SRIInstance × List (List ℕ)) × ℕ) × List (ℕ × ℕ)) × ℕ) × ℕ =>
          let m := w.1.1.2.length
          let infCap := 2 * w.1.1.1.2 * m + 1
          if w.1.2 = 0 ∧ 1 ≤ w.2 ∧ w.2 ≤ m then
            (nodeWeightPair w.1.1.1.1.1 w.1.1.1.1.2 (w.1.1.2.getD (w.2 - 1) (0, 0))).1
          else if 1 ≤ w.1.2 ∧ w.1.2 ≤ m ∧ w.2 = m + 1 then
            (nodeWeightPair w.1.1.1.1.1 w.1.1.1.1.2 (w.1.1.2.getD (w.1.2 - 1) (0, 0))).2
          else if 1 ≤ w.1.2 ∧ w.1.2 ≤ m ∧ 1 ≤ w.2 ∧ w.2 ≤ m ∧ w.1.2 ≠ w.2 ∧
              closureEdge w.1.1.1.1.1 (w.1.1.2.getD (w.1.2 - 1) (0, 0))
                (w.1.1.2.getD (w.2 - 1) (0, 0)) then
            infCap
          else 0)
        (encPair Q encUnary) encNat := by
      have hEx := (ComputableInPolyTime.fst E encUnary).comp (ComputableInPolyTime.fst Q encUnary)
      have hJc := ((ComputableInPolyTime.fst E0 encUnary).comp
        (ComputableInPolyTime.fst E1 (encList (encPair encNat encNat)))).comp hEx
      have hJ := (ComputableInPolyTime.fst encSRIInstance (encList (encList encNat))).comp hJc
      have hC_u := ((ComputableInPolyTime.snd E0 encUnary).comp
        (ComputableInPolyTime.fst E1 (encList (encPair encNat encNat)))).comp hEx
      have hVw := hV.comp hEx
      have hm_u := hm.comp hEx
      have hu_u := (ComputableInPolyTime.snd E encUnary).comp (ComputableInPolyTime.fst Q encUnary)
      have hv_u : ComputableInPolyTime (fun w : _ × ℕ => w.2) (encPair Q encUnary) encUnary :=
        ComputableInPolyTime.snd _ _
      have hC_b := ComputableInPolyTime.unary_to_binary.comp hC_u
      have hm_b := ComputableInPolyTime.unary_to_binary.comp hm_u
      have hinf := ComputableInPolyTime.binary_add.comp
        ((ComputableInPolyTime.binary_mul.comp
          ((ComputableInPolyTime.binary_mul.comp
            ((ComputableInPolyTime.const 2).prod hC_b)).prod hm_b)).prod
          (ComputableInPolyTime.const 1))
      have hum1 := ComputableInPolyTime.unary_sub' hu_u (ComputableInPolyTime.const 1)
      have hvm1 := ComputableInPolyTime.unary_sub' hv_u (ComputableInPolyTime.const 1)
      have hVu := ComputableInPolyTime.listGetDWithInput hVw hum1 (0, 0)
      have hVv := ComputableInPolyTime.listGetDWithInput hVw hvm1 (0, 0)
      have hwu := computableInPolyTime_nodeWeightPair.comp (hJc.prod hVu)
      have hwv := computableInPolyTime_nodeWeightPair.comp (hJc.prod hVv)
      have hu0 := ComputableInPolyTime.decide_eq' hu_u (ComputableInPolyTime.const 0)
      have h1u := ComputableInPolyTime.unary_le.comp ((ComputableInPolyTime.const 1).prod hu_u)
      have hum := ComputableInPolyTime.unary_le.comp (hu_u.prod hm_u)
      have h1v := ComputableInPolyTime.unary_le.comp ((ComputableInPolyTime.const 1).prod hv_u)
      have hvm := ComputableInPolyTime.unary_le.comp (hv_u.prod hm_u)
      have hvm1eq := ComputableInPolyTime.decide_eq' hv_u
        (ComputableInPolyTime.unary_add' hm_u (ComputableInPolyTime.const 1))
      have huv_ne := ComputableInPolyTime.bool_not.comp
        (ComputableInPolyTime.decide_eq' hu_u hv_u)
      have hedge := computableInPolyTime_closureEdge.comp ((hJ.prod hVu).prod hVv)
      have hc1 := ComputableInPolyTime.bool_and' hu0 (ComputableInPolyTime.bool_and' h1v hvm)
      have hc2 := ComputableInPolyTime.bool_and' h1u (ComputableInPolyTime.bool_and' hum hvm1eq)
      have hc3 := ComputableInPolyTime.bool_and' h1u
        (ComputableInPolyTime.bool_and' hum
          (ComputableInPolyTime.bool_and' h1v
            (ComputableInPolyTime.bool_and' hvm
              (ComputableInPolyTime.bool_and' huv_ne hedge))))
      exact poly_congr_bp (ComputableInPolyTime.ite' hc1
          ((ComputableInPolyTime.fst encNat encNat).comp hwv)
          (ComputableInPolyTime.ite' hc2
            ((ComputableInPolyTime.snd encNat encNat).comp hwu)
            (ComputableInPolyTime.ite' hc3 hinf (ComputableInPolyTime.const 0)))) fun w => by
        dsimp only [Function.comp_def]
        simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
          decide_eq_false_iff_not]
    exact ComputableInPolyTime.mapWith hcell ComputableInPolyTime.id'
      (ComputableInPolyTime.range.comp hNq)
  exact ComputableInPolyTime.mapWith hrow ComputableInPolyTime.id'
    (ComputableInPolyTime.range.comp hN)

private def extractClosedSet (parent : List (Option ℕ)) (V : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  ((List.range V.length).filter fun a => (parent.getD (a + 1) none).isSome).map fun a =>
    V.getD a (0, 0)

private theorem computableInPolyTime_extractClosedSet :
    ComputableInPolyTime
      (fun p : List (Option ℕ) × List (ℕ × ℕ) => extractClosedSet p.1 p.2)
      (encPair (encList (encOption encNat)) (encList (encPair encNat encNat)))
      (encList (encPair encNat encNat)) := by
  unfold extractClosedSet
  let W0 := encPair (encList (encOption encNat)) (encList (encPair encNat encNat))
  have hV := ComputableInPolyTime.snd (encList (encOption encNat)) (encList (encPair encNat encNat))
  have hm := (ComputableInPolyTime.length_list (encPair encNat encNat)).comp hV
  have htest : ComputableInPolyTime
      (fun w : (List (Option ℕ) × List (ℕ × ℕ)) × ℕ => (w.1.1.getD (w.2 + 1) none).isSome)
      (encPair W0 encUnary) encBool :=
    ComputableInPolyTime.optionIsSome
      (ComputableInPolyTime.listGetDWithInput
        ((ComputableInPolyTime.fst (encList (encOption encNat))
          (encList (encPair encNat encNat))).comp (ComputableInPolyTime.fst W0 encUnary))
        (ComputableInPolyTime.unary_add' (ComputableInPolyTime.snd W0 encUnary)
          (ComputableInPolyTime.const 1)) none)
  have hfil := ComputableInPolyTime.filterWithInput
    (test := fun (p : List (Option ℕ) × List (ℕ × ℕ)) (a : ℕ) => (p.1.getD (a + 1) none).isSome)
    (ComputableInPolyTime.range.comp hm) htest
  have hgetV : ComputableInPolyTime
      (fun w : (List (Option ℕ) × List (ℕ × ℕ)) × ℕ => w.1.2.getD w.2 (0, 0))
      (encPair W0 encUnary) (encPair encNat encNat) :=
    ComputableInPolyTime.listGetDWithInput
      ((ComputableInPolyTime.snd (encList (encOption encNat))
        (encList (encPair encNat encNat))).comp (ComputableInPolyTime.fst W0 encUnary))
      (ComputableInPolyTime.snd W0 encUnary) (0, 0)
  exact ComputableInPolyTime.mapWith hgetV ComputableInPolyTime.id' hfil

private def minCostBipBody (J : SRIInstance) (c : List (List ℕ)) (C : ℕ)
    (μ₀ : List (Option ℕ)) : Option (List (Option ℕ)) :=
  let V := closureNodes J μ₀
  let m := V.length
  let N := m + 2
  let cap := picardCapMat J c C V
  let flow := picardMaxFlow N cap (2 * C * m)
  let parent := bfsParent N cap flow N
  some (evalClosedSet J μ₀ (extractClosedSet parent V))

private theorem computableInPolyTime_minCostBipBody :
    ComputableInPolyTime
      (fun q : ((SRIInstance × List (List ℕ)) × ℕ) × List (Option ℕ) =>
        minCostBipBody q.1.1.1 q.1.1.2 q.1.2 q.2)
      (encPair (encPair (encPair encSRIInstance (encList (encList encNat))) encUnary)
        (encList (encOption encNat)))
      (encOption (encList (encOption encNat))) := by
  let E0 := encPair encSRIInstance (encList (encList encNat))
  let E := encPair E0 encUnary
  let Q := encPair E (encList (encOption encNat))
  have hEx := ComputableInPolyTime.fst E (encList (encOption encNat))
  have hJq := ((ComputableInPolyTime.fst encSRIInstance (encList (encList encNat))).comp
    (ComputableInPolyTime.fst E0 encUnary)).comp hEx
  have hCq := (ComputableInPolyTime.snd E0 encUnary).comp hEx
  have hμ₀ := ComputableInPolyTime.snd E (encList (encOption encNat))
  have hV := computableInPolyTime_closureNodes.comp (hJq.prod hμ₀)
  have hm := (ComputableInPolyTime.length_list (encPair encNat encNat)).comp hV
  have hN := ComputableInPolyTime.unary_add' hm (ComputableInPolyTime.const 2)
  have hcap := computableInPolyTime_picardCapMat.comp (hEx.prod hV)
  have hsteps := ComputableInPolyTime.unary_mul'
    (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hCq) hm
  have hflow := computableInPolyTime_picardMaxFlow.comp ((hN.prod hcap).prod hsteps)
  have hpar := computableInPolyTime_bfsParent.comp (((hN.prod hcap).prod hflow).prod hN)
  have hS := computableInPolyTime_extractClosedSet.comp (hpar.prod hV)
  exact poly_congr_bp ((ComputableInPolyTime.optionSome (encList (encOption encNat))).comp
    (computableInPolyTime_evalClosedSet.comp ((hJq.prod hμ₀).prod hS))) fun q => by
      unfold minCostBipBody; rfl

/-- **Polynomial-time certificate for `minCostBipStable` with unary cost bound `C`**. -/
@[fun_prop]
theorem computableInPolyTime_minCostBipStable_unary :
    ComputableInPolyTime
      (fun x : (SRIInstance × List (List ℕ)) × ℕ => minCostBipStable x.1.1 x.1.2 x.2)
      (encPair (encPair encSRIInstance (encList (encList encNat))) encUnary)
      (encOption (encList (encOption encNat))) := by
  let E0 := encPair encSRIInstance (encList (encList encNat))
  let E := encPair E0 encUnary
  have hJ : ComputableInPolyTime (fun x : (SRIInstance × List (List ℕ)) × ℕ => x.1.1)
      E encSRIInstance :=
    (ComputableInPolyTime.fst encSRIInstance (encList (encList encNat))).comp
      (ComputableInPolyTime.fst E0 encUnary)
  have hgs0 := computableInPolyTime_gsFrom.comp
    ((hJ.prod (ComputableInPolyTime.const 0)).prod (ComputableInPolyTime.const 0))
  exact poly_congr_bp (ComputableInPolyTime.optionElimWithInput
      (body := fun (x : (SRIInstance × List (List ℕ)) × ℕ) (μ₀ : List (Option ℕ)) =>
        minCostBipBody x.1.1 x.1.2 x.2 μ₀)
      hgs0 (ComputableInPolyTime.const none) computableInPolyTime_minCostBipBody) fun x => by
    unfold minCostBipBody extractClosedSet
    dsimp only [Function.comp_def]
    change (match gsFrom x.1.1 0 0 with
      | none => none
      | some μ₀ =>
        let V := closureNodes x.1.1 μ₀
        let m := V.length
        let N := m + 2
        let cap := picardCapMat x.1.1 x.1.2 x.2 V
        let flow := picardMaxFlow N cap (2 * x.2 * m)
        let parent := bfsParent N cap flow N
        let S := (List.range m).filterMap fun a =>
          if (parent.getD (a + 1) none).isSome then some (V.getD a (0, 0)) else none
        some (evalClosedSet x.1.1 μ₀ S)) = _
    cases gsFrom x.1.1 0 0 with
    | none => rfl
    | some μ₀ =>
      dsimp only
      congr 2
      have hfm : ∀ (l : List ℕ) (p : ℕ → Bool) (f : ℕ → ℕ × ℕ),
          l.filterMap (fun a => if p a then some (f a) else none) = (l.filter p).map f := by
        intro l p f; induction l with
        | nil => rfl
        | cons a as ih =>
          simp only [List.filterMap_cons, List.filter_cons]
          cases p a <;> simp [ih]
      exact hfm _ _ _

/-- **Polynomial-time certificate for `minCostBipStable` with any fixed cost upper bound `C`**. -/
@[fun_prop]
theorem computableInPolyTime_minCostBipStable (C : ℕ) :
    ComputableInPolyTime
      (fun x : SRIInstance × List (List ℕ) => minCostBipStable x.1 x.2 C)
      (encPair encSRIInstance (encList (encList encNat)))
      (encOption (encList (encOption encNat))) :=
  computableInPolyTime_minCostBipStable_unary.comp
    (ComputableInPolyTime.id'.prod (ComputableInPolyTime.const C))

end Papers.arxiv_2110_02555
