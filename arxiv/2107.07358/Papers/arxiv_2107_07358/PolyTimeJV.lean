module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabrizio Grandoni, Rafail Ostrovsky, Yuval
   Rabani, Leonard J. Schulman, Rakesh Venkat, "A Refined Approximation for Euclidean k-Means",
   arXiv:2107.07358, https://arxiv.org/abs/2107.07358. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2107_07358.PolyTimeBase
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Polynomial-Time Jain–Vazirani Phase 1 Dual Growth (`PolyTimeJV`)

Proves `Turing.MultiTapeTM.ComputableInPolyTime` for every Phase 1 dual-growth primitive
(`jvInit`, `facBudget`, `facContrib`, `facActiveSlope`, `facOpenTime`, `nextEventTime`, `jvStep`)
and for the guarded total loop `jvDualGrowthGuarded` via the exact denominator/magnitude bounds
`jvDualGrowth_step_bounds`.

## Main definitions

* `Papers.arxiv_2107_07358.jvDualGrowthGuarded`: total polynomial-time wrapper for `jvDualGrowth`
  coinciding with `jvDualGrowth (costMatrix D F) F.length z` whenever `F ≠ []` and `0 < z`.

## Main results

* `Papers.arxiv_2107_07358.jvStep_polyTime`: one Phase 1 step is polynomial-time.
* `Papers.arxiv_2107_07358.jvDualGrowthGuarded_polyTime`: full Phase 1 dual growth is
  polynomial-time across all rational inputs `(D, F, z)`.
-/

public section

namespace Papers.arxiv_2107_07358

open Turing.MultiTapeTM

/-! ### Phase 1 Dual-Growth Primitives -/

/-- `jvInit` is computable in polynomial time (unary `n, M`). -/
public theorem jvInit_polyTime :
    ComputableInPolyTime (fun p : ℕ × ℕ => jvInit p.1 p.2)
      (encPair encUnary encUnary) encJVState := by
  have htup : ComputableInPolyTime
      (fun p : ℕ × ℕ =>
        ((0 : ℚ),
          (List.replicate p.1 (0 : ℚ),
            (List.replicate p.1 true,
              (List.replicate p.2 false,
                (List.replicate p.2 (0 : ℚ), List.replicate p.1 0))))))
      (encPair encUnary encUnary) encJVStateTuple := by
    fun_prop
  exact (jvState_ofTuple_polyTime.comp htup).of_enc_eq fun _ => rfl

/-- `facBudget` is computable in polynomial time. -/
public theorem facBudget_polyTime :
    ComputableInPolyTime
      (fun p : (List (List ℚ) × List ℚ) × ℕ => facBudget p.1.1 p.1.2 p.2)
      (encPair (encPair (encList (encList encRat)) (encList encRat)) encUnary) encRat := by
  have hterm : ComputableInPolyTime
      (fun q : ℕ × (List ℚ × ℚ) => max 0 (q.2.2 - q.2.1.getD q.1 0))
      (encPair encUnary (encPair (encList encRat) encRat)) encRat := by
    have hget : ComputableInPolyTime
        (fun q : ℕ × (List ℚ × ℚ) => q.2.1.getD q.1 0)
        (encPair encUnary (encPair (encList encRat) encRat)) encRat := by fun_prop
    exact rat_max_polyTime (ComputableInPolyTime.const (encOut := encRat) 0)
      (ComputableInPolyTime.rat_sub' (by fun_prop) hget)
  have hzip : ComputableInPolyTime
      (fun p : (List (List ℚ) × List ℚ) × ℕ => p.1.1.zip p.1.2)
      (encPair (encPair (encList (encList encRat)) (encList encRat)) encUnary)
      (encList (encPair (encList encRat) encRat)) := by fun_prop
  have h := rat_foldl_add_polyTime.comp
    (ComputableInPolyTime.mapWith hterm
      (ComputableInPolyTime.snd (encPair (encList (encList encRat)) (encList encRat)) encUnary)
      hzip)
  exact h.of_enc_eq fun p => by
    congr 1
    exact facBudget_eq_foldl_add p.1.1 p.1.2 p.2

/-- `facContrib` is computable in polynomial time. -/
public theorem facContrib_polyTime :
    ComputableInPolyTime
      (fun p : ((List (List ℚ) × List ℚ) × List Bool) × (ℕ × ℚ) =>
        facContrib p.1.1.1 p.1.1.2 p.1.2 p.2.1 p.2.2)
      (encPair (encPair (encPair (encList (encList encRat)) (encList encRat)) (encList encBool))
        (encPair encUnary encRat)) encRat := by
  let encRow := encPair (encList encRat) (encPair encRat encBool)
  have hterm : ComputableInPolyTime
      (fun q : (ℕ × ℚ) × (List ℚ × (ℚ × Bool)) =>
        max 0 ((if q.2.2.2 then q.1.2 else q.2.2.1) - q.2.1.getD q.1.1 0))
      (encPair (encPair encUnary encRat) encRow) encRat := by
    have hval : ComputableInPolyTime
        (fun q : (ℕ × ℚ) × (List ℚ × (ℚ × Bool)) => if q.2.2.2 then q.1.2 else q.2.2.1)
        (encPair (encPair encUnary encRat) encRow) encRat :=
      ComputableInPolyTime.ite (encC := encBool) (by fun_prop) (by fun_prop) (by fun_prop)
    have hget : ComputableInPolyTime
        (fun q : (ℕ × ℚ) × (List ℚ × (ℚ × Bool)) => q.2.1.getD q.1.1 0)
        (encPair (encPair encUnary encRat) encRow) encRat := by fun_prop
    exact rat_max_polyTime (ComputableInPolyTime.const (encOut := encRat) 0)
      (ComputableInPolyTime.rat_sub' hval hget)
  have hzip : ComputableInPolyTime
      (fun p : ((List (List ℚ) × List ℚ) × List Bool) × (ℕ × ℚ) =>
        p.1.1.1.zip (p.1.1.2.zip p.1.2))
      (encPair (encPair (encPair (encList (encList encRat)) (encList encRat)) (encList encBool))
        (encPair encUnary encRat)) (encList encRow) := by fun_prop
  have h := rat_foldl_add_polyTime.comp
    (ComputableInPolyTime.mapWith hterm
      (ComputableInPolyTime.snd
        (encPair (encPair (encList (encList encRat)) (encList encRat)) (encList encBool))
        (encPair encUnary encRat))
      hzip)
  exact h.of_enc_eq fun p => by
    congr 1
    exact facContrib_eq_foldl_add p.1.1.1 p.1.1.2 p.1.2 p.2.1 p.2.2

/-- `facActiveSlope` is computable in polynomial time (unary output). -/
public theorem facActiveSlope_polyTime :
    ComputableInPolyTime
      (fun p : (List (List ℚ) × List Bool) × (ℕ × ℚ) =>
        facActiveSlope p.1.1 p.1.2 p.2.1 p.2.2)
      (encPair (encPair (encList (encList encRat)) (encList encBool)) (encPair encUnary encRat))
      encUnary := by
  have hpred : ComputableInPolyTime
      (fun q : (ℕ × ℚ) × (List ℚ × Bool) =>
        q.2.2 && decide (q.2.1.getD q.1.1 0 ≤ q.1.2))
      (encPair (encPair encUnary encRat) (encPair (encList encRat) encBool)) encBool :=
    bool_and_polyTime (by fun_prop) (by fun_prop)
  have hzip : ComputableInPolyTime
      (fun p : (List (List ℚ) × List Bool) × (ℕ × ℚ) => p.1.1.zip p.1.2)
      (encPair (encPair (encList (encList encRat)) (encList encBool)) (encPair encUnary encRat))
      (encList (encPair (encList encRat) encBool)) := by fun_prop
  have hcnt : ComputableInPolyTime
      (fun p : (List (List ℚ) × List Bool) × (ℕ × ℚ) =>
        ((p.1.1.zip p.1.2).filter fun r => r.2 && decide (r.1.getD p.2.1 0 ≤ p.2.2)).length)
      (encPair (encPair (encList (encList encRat)) (encList encBool)) (encPair encUnary encRat))
      encUnary :=
    (ComputableInPolyTime.length_list _).comp
      (ComputableInPolyTime.filterWith hpred (by fun_prop) hzip)
  exact hcnt.of_enc_eq fun p => by
    congr 1
    exact facActiveSlope_eq_filter_length p.1.1 p.1.2 p.2.1 p.2.2

/-- Input tuple type for `facOpenTime_polyTime`. -/
public abbrev FacOpenIn := ((List (List ℚ) × ℚ) × JVState) × ℕ

/-- Encoding for `FacOpenIn`. -/
public abbrev encFacOpenIn : FacOpenIn ↪ List Bool :=
  encPair (encPair (encPair (encList (encList encRat)) encRat) encJVState) encUnary

/-- `facOpenTime` is computable in polynomial time. -/
public theorem facOpenTime_polyTime :
    ComputableInPolyTime
      (fun p : FacOpenIn => facOpenTime p.1.1.1 p.1.1.2 p.1.2 p.2)
      encFacOpenIn encRat := by
  have htime : ComputableInPolyTime (fun p : FacOpenIn => p.1.2.time) encFacOpenIn encRat :=
    (jvState_time_polyTime.comp (by fun_prop)).of_enc_eq fun _ => rfl
  have halpha : ComputableInPolyTime (fun p : FacOpenIn => p.1.2.alpha) encFacOpenIn
      (encList encRat) :=
    (jvState_alpha_polyTime.comp (by fun_prop)).of_enc_eq fun _ => rfl
  have hact : ComputableInPolyTime (fun p : FacOpenIn => p.1.2.active) encFacOpenIn
      (encList encBool) :=
    (jvState_active_polyTime.comp (by fun_prop)).of_enc_eq fun _ => rfl
  have hzip : ComputableInPolyTime (fun p : FacOpenIn => p.1.1.1.zip p.1.2.active) encFacOpenIn
      (encList (encPair (encList encRat) encBool)) := by fun_prop
  have hfilt : ComputableInPolyTime
      (fun p : FacOpenIn =>
        (p.1.1.1.zip p.1.2.active).filter
          (fun r => r.2 && decide (p.1.2.time ≤ r.1.getD p.2 0)))
      encFacOpenIn (encList (encPair (encList encRat) encBool)) := by
    refine ComputableInPolyTime.filterWithInput hzip ?_
    exact bool_and_polyTime (by fun_prop)
      (ComputableInPolyTime.rat_le'
        ((htime.comp (ComputableInPolyTime.fst encFacOpenIn _)).of_enc_eq fun _ => rfl)
        (by fun_prop))
  have hbrks : ComputableInPolyTime
      (fun p : FacOpenIn => p.1.2.time ::
        ((p.1.1.1.zip p.1.2.active).filter
          (fun r => r.2 && decide (p.1.2.time ≤ r.1.getD p.2 0))).map
          (fun r => r.1.getD p.2 0))
      encFacOpenIn (encList encRat) := by
    have hmap : ComputableInPolyTime
        (fun p : FacOpenIn =>
          ((p.1.1.1.zip p.1.2.active).filter
            (fun r => r.2 && decide (p.1.2.time ≤ r.1.getD p.2 0))).map
            (fun r => r.1.getD p.2 0))
        encFacOpenIn (encList encRat) :=
      ComputableInPolyTime.mapWithInput hfilt (by fun_prop)
    exact ComputableInPolyTime.cons' htime hmap
  have hcontrib : ComputableInPolyTime
      (fun q : FacOpenIn × ℚ =>
        facContrib q.1.1.1.1 q.1.1.2.alpha q.1.1.2.active q.1.2 q.2)
      (encPair encFacOpenIn encRat) encRat := by
    have ha' : ComputableInPolyTime (fun q : FacOpenIn × ℚ => q.1.1.2.alpha)
        (encPair encFacOpenIn encRat) (encList encRat) :=
      (halpha.comp (ComputableInPolyTime.fst encFacOpenIn encRat)).of_enc_eq fun _ => rfl
    have hc' : ComputableInPolyTime (fun q : FacOpenIn × ℚ => q.1.1.2.active)
        (encPair encFacOpenIn encRat) (encList encBool) :=
      (hact.comp (ComputableInPolyTime.fst encFacOpenIn encRat)).of_enc_eq fun _ => rfl
    have harg : ComputableInPolyTime
        (fun q : FacOpenIn × ℚ =>
          (((q.1.1.1.1, q.1.1.2.alpha), q.1.1.2.active), (q.1.2, q.2)))
        (encPair encFacOpenIn encRat)
        (encPair (encPair (encPair (encList (encList encRat)) (encList encRat)) (encList encBool))
          (encPair encUnary encRat)) := by fun_prop
    exact (facContrib_polyTime.comp harg).of_enc_eq fun _ => rfl
  let brksFn : FacOpenIn → List ℚ := fun p => p.1.2.time ::
    ((p.1.1.1.zip p.1.2.active).filter
      (fun r => r.2 && decide (p.1.2.time ≤ r.1.getD p.2 0))).map (fun r => r.1.getD p.2 0)
  let feasFn : FacOpenIn → List ℚ := fun p =>
    (brksFn p).filter
      (fun b => decide (facContrib p.1.1.1 p.1.2.alpha p.1.2.active p.2 b ≤ p.1.1.2))
  let bMaxFn : FacOpenIn → ℚ := fun p => (feasFn p).foldl max p.1.2.time
  let slopeFn : FacOpenIn → ℕ := fun p => facActiveSlope p.1.1.1 p.1.2.active p.2 (bMaxFn p)
  have hfeas : ComputableInPolyTime feasFn encFacOpenIn (encList encRat) :=
    ComputableInPolyTime.filterWithInput hbrks (ComputableInPolyTime.rat_le' hcontrib (by fun_prop))
  have hbMax : ComputableInPolyTime bMaxFn encFacOpenIn encRat :=
    (rat_foldl_max_polyTime.comp (ComputableInPolyTime.pair hfeas htime)).of_enc_eq fun _ => rfl
  have hslope : ComputableInPolyTime slopeFn encFacOpenIn encUnary := by
    have harg : ComputableInPolyTime
        (fun p : FacOpenIn => ((p.1.1.1, p.1.2.active), (p.2, bMaxFn p)))
        encFacOpenIn
        (encPair (encPair (encList (encList encRat)) (encList encBool))
          (encPair encUnary encRat)) := by fun_prop
    exact (facActiveSlope_polyTime.comp harg).of_enc_eq fun _ => rfl
  have hcb : ComputableInPolyTime
      (fun p : FacOpenIn => facContrib p.1.1.1 p.1.2.alpha p.1.2.active p.2 (bMaxFn p))
      encFacOpenIn encRat :=
    (hcontrib.comp (ComputableInPolyTime.pair ComputableInPolyTime.id' hbMax)).of_enc_eq
      fun _ => rfl
  have hite : ComputableInPolyTime
      (fun p : FacOpenIn =>
        if decide (slopeFn p = 0) then p.1.2.time
        else bMaxFn p +
          (p.1.1.2 - facContrib p.1.1.1 p.1.2.alpha p.1.2.active p.2 (bMaxFn p)) /
            (slopeFn p : ℚ))
      encFacOpenIn encRat := by
    refine ComputableInPolyTime.ite (encC := encBool) (by fun_prop) htime ?_
    have hsr : ComputableInPolyTime (fun p : FacOpenIn => (slopeFn p : ℚ)) encFacOpenIn encRat :=
      (ComputableInPolyTime.rat_natCast.comp
        (ComputableInPolyTime.unary_to_binary.comp hslope)).of_enc_eq fun _ => rfl
    exact ComputableInPolyTime.rat_add' hbMax
      (ComputableInPolyTime.rat_div' (ComputableInPolyTime.rat_sub' (by fun_prop) hcb) hsr)
  exact hite.of_enc_eq fun p => by
    congr 1
    rw [facOpenTime_eq_ite]
    dsimp only [brksFn, feasFn, bMaxFn, slopeFn]
    simp only [decide_eq_true_eq]

/-- Input tuple type for `nextEventTime_polyTime` and `jvStep_polyTime`. -/
public abbrev JVStepIn := ((List (List ℚ) × ℕ) × ℚ) × JVState

/-- Encoding for `JVStepIn`. -/
public abbrev encJVStepIn : JVStepIn ↪ List Bool :=
  encPair (encPair (encPair (encList (encList encRat)) encUnary) encRat) encJVState

/-- `nextEventTime` is computable in polynomial time. -/
public theorem nextEventTime_polyTime :
    ComputableInPolyTime
      (fun p : JVStepIn => nextEventTime p.1.1.1 p.1.1.2 p.1.2 p.2)
      encJVStepIn encRat := by
  have htime : ComputableInPolyTime (fun p : JVStepIn => p.2.time) encJVStepIn encRat :=
    (jvState_time_polyTime.comp (by fun_prop)).of_enc_eq fun _ => rfl
  have hact : ComputableInPolyTime (fun p : JVStepIn => p.2.active) encJVStepIn
      (encList encBool) :=
    (jvState_active_polyTime.comp (by fun_prop)).of_enc_eq fun _ => rfl
  have hisOpen : ComputableInPolyTime (fun p : JVStepIn => p.2.isOpen) encJVStepIn
      (encList encBool) :=
    (jvState_isOpen_polyTime.comp (by fun_prop)).of_enc_eq fun _ => rfl
  have hrange : ComputableInPolyTime (fun p : JVStepIn => List.range p.1.1.2) encJVStepIn
      (encList encUnary) := by fun_prop
  have hclosed : ComputableInPolyTime
      (fun p : JVStepIn =>
        ((List.range p.1.1.2).filter (fun i => !(p.2.isOpen.getD i false))).map
          (fun i => facOpenTime p.1.1.1 p.1.2 p.2 i))
      encJVStepIn (encList encRat) := by
    have hfilt : ComputableInPolyTime
        (fun p : JVStepIn => (List.range p.1.1.2).filter (fun i => !(p.2.isOpen.getD i false)))
        encJVStepIn (encList encUnary) := by
      refine ComputableInPolyTime.filterWithInput hrange ?_
      have ho' : ComputableInPolyTime (fun q : JVStepIn × ℕ => q.1.2.isOpen)
          (encPair encJVStepIn encUnary) (encList encBool) :=
        (hisOpen.comp (ComputableInPolyTime.fst encJVStepIn encUnary)).of_enc_eq fun _ => rfl
      have hget : ComputableInPolyTime (fun q : JVStepIn × ℕ => q.1.2.isOpen.getD q.2 false)
          (encPair encJVStepIn encUnary) encBool := by fun_prop
      exact (ComputableInPolyTime.bool_not.comp hget).of_enc_eq fun _ => rfl
    have hopen : ComputableInPolyTime
        (fun q : JVStepIn × ℕ => facOpenTime q.1.1.1.1 q.1.1.2 q.1.2 q.2)
        (encPair encJVStepIn encUnary) encRat := by
      have harg : ComputableInPolyTime
          (fun q : JVStepIn × ℕ => (((q.1.1.1.1, q.1.1.2), q.1.2), q.2))
          (encPair encJVStepIn encUnary) encFacOpenIn := by fun_prop
      exact (facOpenTime_polyTime.comp harg).of_enc_eq fun _ => rfl
    exact ComputableInPolyTime.mapWithInput hfilt hopen
  have hedge : ComputableInPolyTime
      (fun p : JVStepIn =>
        ((p.1.1.1.zip p.2.active).filter (fun r => r.2)).flatMap fun r =>
          ((List.range p.1.1.2).filter
            (fun i => p.2.isOpen.getD i false && decide (p.2.time ≤ r.1.getD i 0))).map
            (fun i => r.1.getD i 0))
      encJVStepIn (encList encRat) := by
    have hactRows : ComputableInPolyTime
        (fun p : JVStepIn => (p.1.1.1.zip p.2.active).filter (fun r => r.2))
        encJVStepIn (encList (encPair (encList encRat) encBool)) := by
      have hzip : ComputableInPolyTime (fun p : JVStepIn => p.1.1.1.zip p.2.active) encJVStepIn
          (encList (encPair (encList encRat) encBool)) := by fun_prop
      exact ((ComputableInPolyTime.filter (by fun_prop)).comp hzip).of_enc_eq fun _ => rfl
    refine ComputableInPolyTime.flatMapWithInput hactRows ?_
    let encQ := encPair encJVStepIn (encPair (encList encRat) encBool)
    have hsubRange : ComputableInPolyTime (fun q : JVStepIn × (List ℚ × Bool) =>
        List.range q.1.1.1.2) encQ (encList encUnary) := by fun_prop
    have hsubFilt : ComputableInPolyTime
        (fun q : JVStepIn × (List ℚ × Bool) =>
          (List.range q.1.1.1.2).filter
            (fun i => q.1.2.isOpen.getD i false && decide (q.1.2.time ≤ q.2.1.getD i 0)))
        encQ (encList encUnary) := by
      refine ComputableInPolyTime.filterWithInput hsubRange ?_
      have ho' : ComputableInPolyTime
          (fun w : (JVStepIn × (List ℚ × Bool)) × ℕ => w.1.1.2.isOpen)
          (encPair encQ encUnary) (encList encBool) :=
        (hisOpen.comp (by fun_prop)).of_enc_eq fun _ => rfl
      have ht' : ComputableInPolyTime
          (fun w : (JVStepIn × (List ℚ × Bool)) × ℕ => w.1.1.2.time)
          (encPair encQ encUnary) encRat :=
        (htime.comp (by fun_prop)).of_enc_eq fun _ => rfl
      exact bool_and_polyTime (by fun_prop)
        (ComputableInPolyTime.rat_le' ht' (by fun_prop))
    exact ComputableInPolyTime.mapWithInput hsubFilt (by fun_prop)
  exact (listMinRat_polyTime.comp
    (ComputableInPolyTime.pair (ComputableInPolyTime.listAppend' hclosed hedge) htime)).of_enc_eq
    fun _ => rfl

/-- `jvStep` is computable in polynomial time. -/
public theorem jvStep_polyTime :
    ComputableInPolyTime
      (fun p : JVStepIn => jvStep p.1.1.1 p.1.1.2 p.1.2 p.2)
      encJVStepIn encJVState := by
  have halpha : ComputableInPolyTime (fun p : JVStepIn => p.2.alpha) encJVStepIn
      (encList encRat) :=
    (jvState_alpha_polyTime.comp (by fun_prop)).of_enc_eq fun _ => rfl
  have hact : ComputableInPolyTime (fun p : JVStepIn => p.2.active) encJVStepIn
      (encList encBool) :=
    (jvState_active_polyTime.comp (by fun_prop)).of_enc_eq fun _ => rfl
  have hisOpen : ComputableInPolyTime (fun p : JVStepIn => p.2.isOpen) encJVStepIn
      (encList encBool) :=
    (jvState_isOpen_polyTime.comp (by fun_prop)).of_enc_eq fun _ => rfl
  have hopenT : ComputableInPolyTime (fun p : JVStepIn => p.2.openTime) encJVStepIn
      (encList encRat) :=
    (jvState_openTime_polyTime.comp (by fun_prop)).of_enc_eq fun _ => rfl
  have hwit : ComputableInPolyTime (fun p : JVStepIn => p.2.witness) encJVStepIn
      (encList encUnary) :=
    (jvState_witness_polyTime.comp (by fun_prop)).of_enc_eq fun _ => rfl
  let tNextFn : JVStepIn → ℚ := fun p => nextEventTime p.1.1.1 p.1.1.2 p.1.2 p.2
  let alpha1Fn : JVStepIn → List ℚ := fun p =>
    (p.2.alpha.zip p.2.active).map (fun r => if r.2 then tNextFn p else r.1)
  let tightFn : JVStepIn → ℕ → Bool := fun p i =>
    decide (p.1.2 ≤ facBudget p.1.1.1 (alpha1Fn p) i)
  let isOpen1Fn : JVStepIn → List Bool := fun p =>
    (List.range p.1.1.2).map (fun i => p.2.isOpen.getD i false || tightFn p i)
  let openT1Fn : JVStepIn → List ℚ := fun p =>
    (List.range p.1.1.2).map fun i =>
      if p.2.isOpen.getD i false then p.2.openTime.getD i 0
      else if tightFn p i then tNextFn p else 0
  let findWitFn : JVStepIn → ℕ → Option ℕ := fun p j =>
    (List.range p.1.1.2).find? fun i =>
      (isOpen1Fn p).getD i false &&
        decide ((p.1.1.1.getD j []).getD i 0 ≤ (alpha1Fn p).getD j 0)
  let active1Fn : JVStepIn → List Bool := fun p =>
    (List.range p.1.1.1.length).map fun j =>
      if !(p.2.active.getD j false) then false else (findWitFn p j).isNone
  let witness1Fn : JVStepIn → List ℕ := fun p =>
    (List.range p.1.1.1.length).map fun j =>
      if !(p.2.active.getD j false) then p.2.witness.getD j 0 else (findWitFn p j).getD 0
  have htNext : ComputableInPolyTime tNextFn encJVStepIn encRat := nextEventTime_polyTime
  have halpha1 : ComputableInPolyTime alpha1Fn encJVStepIn (encList encRat) := by
    have hzip : ComputableInPolyTime (fun p : JVStepIn => p.2.alpha.zip p.2.active)
        encJVStepIn (encList (encPair encRat encBool)) := by fun_prop
    refine ComputableInPolyTime.mapWithInput hzip ?_
    exact ComputableInPolyTime.ite (encC := encBool) (by fun_prop)
      ((htNext.comp (ComputableInPolyTime.fst encJVStepIn _)).of_enc_eq fun _ => rfl) (by fun_prop)
  have htight : ComputableInPolyTime (fun q : JVStepIn × ℕ => tightFn q.1 q.2)
      (encPair encJVStepIn encUnary) encBool := by
    have hbud : ComputableInPolyTime
        (fun q : JVStepIn × ℕ => facBudget q.1.1.1.1 (alpha1Fn q.1) q.2)
        (encPair encJVStepIn encUnary) encRat := by
      have ha' : ComputableInPolyTime (fun q : JVStepIn × ℕ => alpha1Fn q.1)
          (encPair encJVStepIn encUnary) (encList encRat) :=
        (halpha1.comp (ComputableInPolyTime.fst encJVStepIn encUnary)).of_enc_eq fun _ => rfl
      have harg : ComputableInPolyTime
          (fun q : JVStepIn × ℕ => ((q.1.1.1.1, alpha1Fn q.1), q.2))
          (encPair encJVStepIn encUnary)
          (encPair (encPair (encList (encList encRat)) (encList encRat)) encUnary) := by fun_prop
      exact (facBudget_polyTime.comp harg).of_enc_eq fun _ => rfl
    exact ComputableInPolyTime.rat_le' (by fun_prop) hbud
  have hisOpen1 : ComputableInPolyTime isOpen1Fn encJVStepIn (encList encBool) := by
    refine ComputableInPolyTime.mapWithInput (by fun_prop) ?_
    have ho' : ComputableInPolyTime (fun q : JVStepIn × ℕ => q.1.2.isOpen)
        (encPair encJVStepIn encUnary) (encList encBool) :=
      (hisOpen.comp (ComputableInPolyTime.fst encJVStepIn encUnary)).of_enc_eq fun _ => rfl
    exact ComputableInPolyTime.bool_or' (by fun_prop) htight
  have hopenT1 : ComputableInPolyTime openT1Fn encJVStepIn (encList encRat) := by
    refine ComputableInPolyTime.mapWithInput (by fun_prop) ?_
    have ho' : ComputableInPolyTime (fun q : JVStepIn × ℕ => q.1.2.isOpen)
        (encPair encJVStepIn encUnary) (encList encBool) :=
      (hisOpen.comp (ComputableInPolyTime.fst encJVStepIn encUnary)).of_enc_eq fun _ => rfl
    have hot' : ComputableInPolyTime (fun q : JVStepIn × ℕ => q.1.2.openTime)
        (encPair encJVStepIn encUnary) (encList encRat) :=
      (hopenT.comp (ComputableInPolyTime.fst encJVStepIn encUnary)).of_enc_eq fun _ => rfl
    exact ComputableInPolyTime.ite (encC := encBool) (by fun_prop) (by fun_prop)
      (ComputableInPolyTime.ite (encC := encBool) htight
        ((htNext.comp (ComputableInPolyTime.fst encJVStepIn encUnary)).of_enc_eq fun _ => rfl)
        (ComputableInPolyTime.const (encOut := encRat) 0))
  have hfindWit : ComputableInPolyTime (fun q : JVStepIn × ℕ => findWitFn q.1 q.2)
      (encPair encJVStepIn encUnary) (encOption encUnary) := by
    refine ComputableInPolyTime.findWithInput (by fun_prop) ?_
    have hop' : ComputableInPolyTime
        (fun w : (JVStepIn × ℕ) × ℕ => isOpen1Fn w.1.1)
        (encPair (encPair encJVStepIn encUnary) encUnary) (encList encBool) :=
      (hisOpen1.comp (by fun_prop)).of_enc_eq fun _ => rfl
    have ha' : ComputableInPolyTime
        (fun w : (JVStepIn × ℕ) × ℕ => alpha1Fn w.1.1)
        (encPair (encPair encJVStepIn encUnary) encUnary) (encList encRat) :=
      (halpha1.comp (by fun_prop)).of_enc_eq fun _ => rfl
    exact bool_and_polyTime (by fun_prop) (by fun_prop)
  have hact1 : ComputableInPolyTime active1Fn encJVStepIn (encList encBool) := by
    have hnone : ComputableInPolyTime (fun q : JVStepIn × ℕ => (findWitFn q.1 q.2).isNone)
        (encPair encJVStepIn encUnary) encBool :=
      (ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.optionIsSome hfindWit)).of_enc_eq
        fun q => by
          congr 1
          dsimp only [Function.comp_apply]
          cases findWitFn q.1 q.2 <;> rfl
    refine ComputableInPolyTime.mapWithInput (by fun_prop) ?_
    have hact' : ComputableInPolyTime (fun q : JVStepIn × ℕ => q.1.2.active)
        (encPair encJVStepIn encUnary) (encList encBool) :=
      (hact.comp (ComputableInPolyTime.fst encJVStepIn encUnary)).of_enc_eq fun _ => rfl
    have hgetA : ComputableInPolyTime (fun q : JVStepIn × ℕ => q.1.2.active.getD q.2 false)
        (encPair encJVStepIn encUnary) encBool := by fun_prop
    exact ComputableInPolyTime.ite (encC := encBool)
      ((ComputableInPolyTime.bool_not.comp hgetA).of_enc_eq fun _ => rfl)
      (ComputableInPolyTime.const (encOut := encBool) false) hnone
  have hwit1 : ComputableInPolyTime witness1Fn encJVStepIn (encList encUnary) := by
    refine ComputableInPolyTime.mapWithInput (by fun_prop) ?_
    have hact' : ComputableInPolyTime (fun q : JVStepIn × ℕ => q.1.2.active)
        (encPair encJVStepIn encUnary) (encList encBool) :=
      (hact.comp (ComputableInPolyTime.fst encJVStepIn encUnary)).of_enc_eq fun _ => rfl
    have hwit' : ComputableInPolyTime (fun q : JVStepIn × ℕ => q.1.2.witness)
        (encPair encJVStepIn encUnary) (encList encUnary) :=
      (hwit.comp (ComputableInPolyTime.fst encJVStepIn encUnary)).of_enc_eq fun _ => rfl
    have hgetA : ComputableInPolyTime (fun q : JVStepIn × ℕ => q.1.2.active.getD q.2 false)
        (encPair encJVStepIn encUnary) encBool := by fun_prop
    exact ComputableInPolyTime.ite (encC := encBool)
      ((ComputableInPolyTime.bool_not.comp hgetA).of_enc_eq fun _ => rfl)
      (by fun_prop)
      (ComputableInPolyTime.optionGetDWithInput hfindWit
        (ComputableInPolyTime.const (encOut := encUnary) 0))
  have hnextSt : ComputableInPolyTime
      (fun p : JVStepIn =>
        ({ time := tNextFn p
           alpha := alpha1Fn p
           active := active1Fn p
           isOpen := isOpen1Fn p
           openTime := openT1Fn p
           witness := witness1Fn p } : JVState))
      encJVStepIn encJVState := by
    have htup : ComputableInPolyTime
        (fun p : JVStepIn =>
          (tNextFn p, (alpha1Fn p, (active1Fn p, (isOpen1Fn p, (openT1Fn p, witness1Fn p))))))
        encJVStepIn encJVStateTuple := by fun_prop
    exact (jvState_ofTuple_polyTime.comp htup).of_enc_eq fun _ => rfl
  have hany : ComputableInPolyTime (fun p : JVStepIn => !(p.2.active.any id))
      encJVStepIn encBool :=
    (ComputableInPolyTime.bool_not.comp
      (ComputableInPolyTime.anyWithInput hact (by fun_prop))).of_enc_eq fun _ => rfl
  have hite := ComputableInPolyTime.ite (encC := encBool) hany
    (ComputableInPolyTime.snd _ encJVState) hnextSt
  exact hite.of_enc_eq fun _ => rfl

/-! ### Guarded Total Phase 1 Dual Growth in Polynomial Time -/

/-- Guarded Phase 1 dual growth: runs `jvDualGrowth (costMatrix D F) F.length z` whenever `F ≠ []`
and `0 < z`, returning `jvInit D.length F.length` otherwise. -/
@[expose] public def jvDualGrowthGuarded (D F : List RatPoint) (z : ℚ) : JVState :=
  if F.isEmpty || decide (z ≤ 0) then jvInit D.length F.length
  else jvDualGrowth (costMatrix D F) F.length z

/-- On nonempty `F` and `0 < z`, `jvDualGrowthGuarded` equals `jvDualGrowth`. -/
public theorem jvDualGrowthGuarded_eq {D F : List RatPoint} {z : ℚ}
    (hF : F ≠ []) (hz : 0 < z) :
    jvDualGrowthGuarded D F z = jvDualGrowth (costMatrix D F) F.length z := by
  unfold jvDualGrowthGuarded
  have h1 : F.isEmpty = false := List.isEmpty_eq_false_iff.mpr hF
  have h2 : decide (z ≤ 0) = false := decide_eq_false (not_le.mpr hz)
  simp [h1, h2]

private theorem length_encList_flatten_le' {α : Type*} (enc : α ↪ List Bool) (l : List (List α)) :
    (encList enc l.flatten).length ≤ (encList (encList enc) l).length := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.flatten_cons, encList_append, List.length_append, encList_cons, length_frame]
    omega

private theorem factorial_le_two_pow_sq (n : ℕ) : Nat.factorial n ≤ 2 ^ (n * n) := by
  have h1 : Nat.factorial n ≤ n ^ n := Nat.factorial_le_pow n
  have h2 : n ≤ 2 ^ n := Nat.le_of_lt Nat.lt_two_pow_self
  calc Nat.factorial n ≤ n ^ n := h1
    _ ≤ (2 ^ n) ^ n := Nat.pow_le_pow_left h2 n
    _ = 2 ^ (n * n) := (pow_mul 2 n n).symm

private theorem rat_le_natAbs_num (r : ℚ) : r ≤ (r.num.natAbs : ℚ) := by
  have hr : r = (r.num : ℚ) / (r.den : ℚ) := (Rat.num_div_den r).symm
  have hd_pos : (0 : ℚ) < (r.den : ℚ) := by exact_mod_cast r.pos
  have hd1 : (1 : ℚ) ≤ (r.den : ℚ) := by exact_mod_cast r.pos
  have hnum_le : (r.num : ℚ) ≤ (r.num.natAbs : ℚ) := by
    have h1 : (r.num : ℚ) ≤ ((r.num.natAbs : ℤ) : ℚ) := Int.cast_le.mpr Int.le_natAbs
    simpa only [Int.cast_natCast] using h1
  conv_lhs => rw [hr]
  rw [div_le_iff₀ hd_pos]
  nlinarith [Nat.cast_nonneg (α := ℚ) r.num.natAbs]

private theorem encRat_le_of_bound {q maxCost z : ℚ} {D₀ n step L : ℕ}
    (hq_nn : 0 ≤ q) (hq_le : q ≤ maxCost + z)
    (hq_den : q.den ∣ D₀ * (Nat.factorial n) ^ step)
    (hD0_pos : 1 ≤ D₀) (hD0_lt : D₀ ≤ 2 ^ L)
    (hstep : step ≤ n) (hn : n ≤ L)
    (hmax_num : maxCost.num.natAbs ≤ 2 ^ L) (hz_num : z.num.natAbs ≤ 2 ^ L) :
    (encRat q).length ≤ 5 * L + 3 * L ^ 3 + 12 := by
  have hfac : (Nat.factorial n) ^ step ≤ 2 ^ (L ^ 3) := by
    calc (Nat.factorial n) ^ step ≤ (2 ^ (n * n)) ^ step := Nat.pow_le_pow_left
          (factorial_le_two_pow_sq n) step
      _ = 2 ^ (n * n * step) := (pow_mul 2 (n * n) step).symm
      _ ≤ 2 ^ (L ^ 3) := by
            apply Nat.pow_le_pow_right (by omega)
            have : n * n * step ≤ L * L * L :=
              Nat.mul_le_mul (Nat.mul_le_mul hn hn) (hstep.trans hn)
            simpa only [pow_succ, pow_zero, one_mul] using this
  have hprod_pos : 0 < D₀ * (Nat.factorial n) ^ step :=
    Nat.mul_pos hD0_pos (Nat.pow_pos (Nat.factorial_pos n))
  have hden_le : q.den ≤ 2 ^ (L + L ^ 3) := by
    calc q.den ≤ D₀ * (Nat.factorial n) ^ step := Nat.le_of_dvd hprod_pos hq_den
      _ ≤ 2 ^ L * 2 ^ (L ^ 3) := Nat.mul_le_mul hD0_lt hfac
      _ = 2 ^ (L + L ^ 3) := (pow_add 2 L (L ^ 3)).symm
  have hq_eq : (q.num.natAbs : ℚ) = q * (q.den : ℚ) := by
    have h1 : (q.num.natAbs : ℤ) = q.num := Int.natAbs_of_nonneg (Rat.num_nonneg.mpr hq_nn)
    have h1q : (q.num.natAbs : ℚ) = (q.num : ℚ) := by rw [← Int.cast_natCast, h1]
    have hdz : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_nz
    have h2 : (q.num : ℚ) = q * (q.den : ℚ) := by
      have hdiv : q = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
      exact ((eq_div_iff hdz).mp hdiv).symm
    exact h1q.trans h2
  have hnum_le_q : (q.num.natAbs : ℚ) ≤
      ((maxCost.num.natAbs + z.num.natAbs : ℕ) : ℚ) * (q.den : ℚ) := by
    rw [hq_eq]
    push_cast
    exact mul_le_mul_of_nonneg_right
      (hq_le.trans (add_le_add (rat_le_natAbs_num maxCost) (rat_le_natAbs_num z)))
      (Nat.cast_nonneg _)
  have hnum_nat : q.num.natAbs ≤ (maxCost.num.natAbs + z.num.natAbs) * q.den := by
    exact_mod_cast hnum_le_q
  have hnum_pow : q.num.natAbs ≤ 2 ^ (2 * L + L ^ 3 + 1) := by
    have hsum : maxCost.num.natAbs + z.num.natAbs ≤ 2 ^ (L + 1) := by
      rw [pow_succ]; omega
    calc q.num.natAbs ≤ (maxCost.num.natAbs + z.num.natAbs) * q.den := hnum_nat
      _ ≤ 2 ^ (L + 1) * 2 ^ (L + L ^ 3) := Nat.mul_le_mul hsum hden_le
      _ = 2 ^ (2 * L + L ^ 3 + 1) := by rw [← pow_add]; congr 1; omega
  have hsz := length_encRat_le q hnum_pow hden_le
  have hs1 : (2 ^ (2 * L + L ^ 3 + 1)).size = 2 * L + L ^ 3 + 2 := Nat.size_pow
  have hs2 : (2 ^ (L + L ^ 3)).size = L + L ^ 3 + 1 := Nat.size_pow
  omega

private theorem jvDualGrowth_state_enc_le (D F : List RatPoint) (z : ℚ) (step : ℕ)
    (hstep_le : step ≤ if F.isEmpty || decide (z ≤ 0) then 0 else D.length) :
    let L := (encList (encList encRat) (costMatrix D F)).length + (encRat z).length +
      D.length + F.length + 4
    let Bq := 5 * L + 3 * L ^ 3 + 12
    (encJVState ((jvStep (costMatrix D F) F.length z)^[step] (jvInit D.length F.length))).length ≤
      128 * (Bq + L * (2 * Bq + 1) + L * (2 * L + 1) + 4) := by
  dsimp only []
  set costs := costMatrix D F
  set L := (encList (encList encRat) costs).length + (encRat z).length + D.length + F.length + 4
  set Bq := 5 * L + 3 * L ^ 3 + 12
  by_cases hb : (F.isEmpty || decide (z ≤ 0)) = true
  · have hstep0 : step = 0 := by simp [hb] at hstep_le; omega
    subst hstep0
    simp only [Function.iterate_zero, id_eq]
    have h0 : (encRat 0).length ≤ Bq := by
      have : (encRat 0).length ≤ 12 := by decide
      dsimp only [Bq, L]; omega
    have hal : (encList encRat (List.replicate D.length 0)).length ≤ L * (2 * Bq + 1) := by
      have h1 := length_encList_le encRat (List.replicate D.length 0) (b := Bq)
        (fun q hq => by rw [List.eq_of_mem_replicate hq]; exact h0)
      simp only [List.length_replicate] at h1
      exact h1.trans (Nat.mul_le_mul_right _ (by dsimp only [L]; omega))
    have hot : (encList encRat (List.replicate F.length 0)).length ≤ L * (2 * Bq + 1) := by
      have h1 := length_encList_le encRat (List.replicate F.length 0) (b := Bq)
        (fun q hq => by rw [List.eq_of_mem_replicate hq]; exact h0)
      simp only [List.length_replicate] at h1
      exact h1.trans (Nat.mul_le_mul_right _ (by dsimp only [L]; omega))
    have hac : (encList encBool (List.replicate D.length true)).length ≤ L * (2 * L + 1) := by
      have h1 := length_encList_le encBool (List.replicate D.length true) (b := 1)
        (fun _ _ => by simp [encBool_apply])
      simp only [List.length_replicate] at h1
      exact h1.trans (Nat.mul_le_mul (by dsimp only [L]; omega) (by dsimp only [L]; omega))
    have hop : (encList encBool (List.replicate F.length false)).length ≤ L * (2 * L + 1) := by
      have h1 := length_encList_le encBool (List.replicate F.length false) (b := 1)
        (fun _ _ => by simp [encBool_apply])
      simp only [List.length_replicate] at h1
      exact h1.trans (Nat.mul_le_mul (by dsimp only [L]; omega) (by dsimp only [L]; omega))
    have hwi : (encList encUnary (List.replicate D.length 0)).length ≤ L * (2 * L + 1) := by
      have h1 := length_encList_le encUnary (List.replicate D.length 0) (b := L)
        (fun w hw => by rw [List.eq_of_mem_replicate hw]; simp [encUnary_apply])
      simp only [List.length_replicate] at h1
      exact h1.trans (Nat.mul_le_mul_right _ (by dsimp only [L]; omega))
    have hp := encJVState_length_le (jvInit D.length F.length)
    obtain ⟨hf1, hf2, hf3, hf4, hf5, hf6⟩ := jvInit_fields D.length F.length
    rw [hf1, hf2, hf3, hf4, hf5, hf6] at hp
    omega
  · have hbf : (F.isEmpty || decide (z ≤ 0)) = false := Bool.eq_false_iff.mpr hb
    have hF_ne : F ≠ [] := List.isEmpty_eq_false_iff.mp (Bool.or_eq_false_iff.mp hbf).1
    have hz_pos : 0 < z := not_le.mp (of_decide_eq_false (Bool.or_eq_false_iff.mp hbf).2)
    have hM_pos : 1 ≤ F.length := List.length_pos_of_ne_nil hF_ne
    have hstep_D : step ≤ D.length := by simpa [hbf] using hstep_le
    have hclen : costs.length = D.length := costMatrix_length D F
    set maxCost : ℚ := maxMatrixEntry costs
    have hmax_nn : 0 ≤ maxCost := maxMatrixEntry_nonneg costs
    have hrow_len : ∀ j : Fin costs.length, (costs[j]).length = F.length :=
      costMatrix_row_length D F
    have hcost_mem : ∀ (j : Fin costs.length) (i : Fin F.length),
        (costs[j]).getD i.val 0 ∈ costs.flatten := by
      intro j i
      have hi : i.val < (costs[j]).length := (hrow_len j).symm ▸ i.isLt
      rw [List.mem_flatten]
      refine ⟨costs[j], List.getElem_mem j.isLt, ?_⟩
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
      exact List.getElem_mem hi
    have hcosts_nn : ∀ (j : Fin costs.length) (i : Fin F.length),
        0 ≤ (costs[j]).getD i.val 0 := fun j i => costMatrix_getD_nonneg D F j i.val
    have hcosts_le : ∀ (j : Fin costs.length) (i : Fin F.length),
        (costs[j]).getD i.val 0 ≤ maxCost := fun j i => le_maxMatrixEntry_of_mem (hcost_mem j i)
    let D₀ : ℕ := z.den * ((costs.flatten).map Rat.den).prod
    have hD0_pos : 1 ≤ D₀ := by
      have hp : 1 ≤ ((costs.flatten).map Rat.den).prod := by
        induction costs.flatten with
        | nil => simp
        | cons q t ih => simp only [List.map_cons, List.prod_cons]; exact Nat.mul_pos q.pos ih
      exact Nat.mul_pos z.pos hp
    have hD0_le : D₀ ≤ 2 ^ L := by
      have h1 : z.den ≤ 2 ^ (encRat z).length := (den_lt_two_pow_length_encRat z).le
      have h2 : ((costs.flatten).map Rat.den).prod ≤ 2 ^ (encList encRat costs.flatten).length :=
        prod_den_le_two_pow_encList costs.flatten
      have h3 := length_encList_flatten_le' encRat costs
      have hmul : D₀ ≤ 2 ^ ((encRat z).length + (encList (encList encRat) costs).length) := by
        rw [pow_add]
        exact Nat.mul_le_mul h1 (h2.trans (Nat.pow_le_pow_right (by omega) h3))
      exact hmul.trans (Nat.pow_le_pow_right (by omega) (by dsimp only [L]; omega))
    have hmax_num : maxCost.num.natAbs ≤ 2 ^ L := by
      rcases maxMatrixEntry_eq_zero_or_mem costs with h0 | hm
      · change maxCost = 0 at h0; rw [h0]; simp
      · have h1 := (natAbs_num_lt_two_pow_length_encRat maxCost).le
        have h2 := SizedListEncoding.length_elem_le (encA := encRat)
          (encL := encList encRat) costs.flatten maxCost hm
        have h3 := length_encList_flatten_le' encRat costs
        have hle : (encRat maxCost).length ≤ L :=
          h2.trans (h3.trans (by dsimp only [L]; omega))
        exact h1.trans (Nat.pow_le_pow_right (by omega) hle)
    have hz_num : z.num.natAbs ≤ 2 ^ L :=
      (natAbs_num_lt_two_pow_length_encRat z).le.trans
        (Nat.pow_le_pow_right (by omega) (by dsimp only [L]; omega))
    have hcosts_den : ∀ (j : Fin costs.length) (i : Fin F.length),
        ((costs[j]).getD i.val 0).den ∣ D₀ := fun j i =>
      (List.dvd_prod (List.mem_map_of_mem (hcost_mem j i))).trans (Nat.dvd_mul_left _ _)
    have hjb := jvDualGrowth_step_bounds costs F.length hM_pos z maxCost D₀ hz_pos hmax_nn
      hcosts_nn hcosts_le (Nat.dvd_mul_right _ _) hcosts_den step
    rw [hclen] at hjb
    obtain ⟨hal_len, hac_len, hop_len, hot_len, hwi_len, ht_nn, ht_le, ht_den,
      hal_b, hot_b, hwi_lt⟩ := hjb
    set st1 := (jvStep costs F.length z)^[step] (jvInit D.length F.length)
    have hq_enc : ∀ q : ℚ, 0 ≤ q → q ≤ maxCost + z →
        q.den ∣ D₀ * (Nat.factorial D.length) ^ step → (encRat q).length ≤ Bq :=
      fun q hnn hle hd => encRat_le_of_bound hnn hle hd hD0_pos hD0_le hstep_D
        (by dsimp only [L]; omega) hmax_num hz_num
    have ht_enc : (encRat st1.time).length ≤ Bq := hq_enc st1.time ht_nn ht_le ht_den
    have hal_enc : (encList encRat st1.alpha).length ≤ L * (2 * Bq + 1) := by
      have h1 := length_encList_le encRat st1.alpha (b := Bq) fun q hq =>
        let ⟨h1, h2, h3⟩ := hal_b q hq
        hq_enc q h1 h2 h3
      rw [hal_len] at h1
      exact h1.trans (Nat.mul_le_mul_right _ (by dsimp only [L]; omega))
    have hot_enc : (encList encRat st1.openTime).length ≤ L * (2 * Bq + 1) := by
      have h1 := length_encList_le encRat st1.openTime (b := Bq) fun q hq =>
        let ⟨h1, h2, h3⟩ := hot_b q hq
        hq_enc q h1 h2 h3
      rw [hot_len] at h1
      exact h1.trans (Nat.mul_le_mul_right _ (by dsimp only [L]; omega))
    have hac_enc : (encList encBool st1.active).length ≤ L * (2 * L + 1) := by
      have h1 := length_encList_le encBool st1.active (b := 1)
        (fun _ _ => by simp [encBool_apply])
      rw [hac_len] at h1
      exact h1.trans (Nat.mul_le_mul (by dsimp only [L]; omega) (by dsimp only [L]; omega))
    have hop_enc : (encList encBool st1.isOpen).length ≤ L * (2 * L + 1) := by
      have h1 := length_encList_le encBool st1.isOpen (b := 1)
        (fun _ _ => by simp [encBool_apply])
      rw [hop_len] at h1
      exact h1.trans (Nat.mul_le_mul (by dsimp only [L]; omega) (by dsimp only [L]; omega))
    have hwi_enc : (encList encUnary st1.witness).length ≤ L * (2 * L + 1) := by
      have h1 := length_encList_le encUnary st1.witness (b := L) fun w hw => by
        have hlt := hwi_lt w hw
        simp only [encUnary_apply, List.length_replicate]
        dsimp only [L]; omega
      rw [hwi_len] at h1
      exact h1.trans (Nat.mul_le_mul_right _ (by dsimp only [L]; omega))
    have hp := encJVState_length_le st1
    omega

/-- `jvDualGrowthGuarded` is computable in polynomial time across all rational inputs `(D, F, z)`.
-/
public theorem jvDualGrowthGuarded_polyTime :
    ComputableInPolyTime
      (fun p : (List RatPoint × List RatPoint) × ℚ => jvDualGrowthGuarded p.1.1 p.1.2 p.2)
      (encPair (encPair encRatPointList encRatPointList) encRat) encJVState := by
  let encIn := encPair (encPair encRatPointList encRatPointList) encRat
  have hcosts : ComputableInPolyTime
      (fun p : (List RatPoint × List RatPoint) × ℚ => costMatrix p.1.1 p.1.2)
      encIn (encList (encList encRat)) :=
    (costMatrix_polyTime.comp (ComputableInPolyTime.fst _ _)).of_enc_eq fun _ => rfl
  have hN : ComputableInPolyTime (fun p : (List RatPoint × List RatPoint) × ℚ => p.1.1.length)
      encIn encUnary := by fun_prop
  have hM : ComputableInPolyTime (fun p : (List RatPoint × List RatPoint) × ℚ => p.1.2.length)
      encIn encUnary := by fun_prop
  have hbad : ComputableInPolyTime
      (fun p : (List RatPoint × List RatPoint) × ℚ => p.1.2.isEmpty || decide (p.2 ≤ 0))
      encIn encBool :=
    (ComputableInPolyTime.bool_or' (by fun_prop)
      (ComputableInPolyTime.rat_le' (ComputableInPolyTime.snd _ _)
        (ComputableInPolyTime.const (encOut := encRat) 0))).of_enc_eq fun _ => rfl
  have hcount : ComputableInPolyTime
      (fun p : (List RatPoint × List RatPoint) × ℚ =>
        if p.1.2.isEmpty || decide (p.2 ≤ 0) then 0 else p.1.1.length)
      encIn encUnary :=
    (ComputableInPolyTime.ite (encC := encBool) hbad
      (ComputableInPolyTime.const (encOut := encUnary) 0) hN).of_enc_eq fun _ => rfl
  have hinit : ComputableInPolyTime
      (fun p : (List RatPoint × List RatPoint) × ℚ => jvInit p.1.1.length p.1.2.length)
      encIn encJVState :=
    (jvInit_polyTime.comp (ComputableInPolyTime.pair hN hM)).of_enc_eq fun _ => rfl
  have hpar : ComputableInPolyTime
      (fun p : (List RatPoint × List RatPoint) × ℚ =>
        ((costMatrix p.1.1 p.1.2, p.1.2.length), p.2))
      encIn (encPair (encPair (encList (encList encRat)) encUnary) encRat) :=
    ((hcosts.prod hM).prod (ComputableInPolyTime.snd _ _)).of_enc_eq fun _ => rfl
  let Lfun : (List RatPoint × List RatPoint) × ℚ → ℕ := fun p =>
    (encList (encList encRat) (costMatrix p.1.1 p.1.2)).length + (encRat p.2).length +
    p.1.1.length + p.1.2.length + 4
  have hL_pb : PolyBounded (fun p => (encIn p).length) Lfun := by
    have h1 := hcosts.polyBounded_length
    have h2 : PolyBounded (fun p => (encIn p).length) (fun p => (encRat p.2).length) :=
      PolyBounded.self.mono fun p => length_le_encPair_right _ _ p
    exact (((h1.add h2).add hN.polyBounded).add hM.polyBounded).add (.const 4)
  let Bq : (List RatPoint × List RatPoint) × ℚ → ℕ := fun p => 5 * Lfun p + 3 * (Lfun p) ^ 3 + 12
  let sizeFun : (List RatPoint × List RatPoint) × ℚ → ℕ := fun p =>
    128 * (Bq p + Lfun p * (2 * Bq p + 1) + Lfun p * (2 * Lfun p + 1) + 4)
  have hsize_pb : PolyBounded (fun p => (encIn p).length) sizeFun := by
    have hBq : PolyBounded (fun p => (encIn p).length) Bq :=
      ((PolyBounded.const 5 |>.mul hL_pb).add ((PolyBounded.const 3).mul (hL_pb.pow 3))).add
        (.const 12)
    have ht1 : PolyBounded (fun p => (encIn p).length) (fun p => Lfun p * (2 * Bq p + 1)) :=
      hL_pb.mul (((PolyBounded.const 2).mul hBq).add (.const 1))
    have ht2 : PolyBounded (fun p => (encIn p).length) (fun p => Lfun p * (2 * Lfun p + 1)) :=
      hL_pb.mul (((PolyBounded.const 2).mul hL_pb).add (.const 1))
    exact (PolyBounded.const 128).mul (((hBq.add ht1).add ht2).add (.const 4))
  have hstep' : ComputableInPolyTime
      (fun p : ((List (List ℚ) × ℕ) × ℚ) × JVState =>
        (fun (par : (List (List ℚ) × ℕ) × ℚ) (st : JVState) =>
          jvStep par.1.1 par.1.2 par.2 st) p.1 p.2)
      (encPair (encPair (encPair (encList (encList encRat)) encUnary) encRat) encJVState)
      encJVState :=
    jvStep_polyTime.of_enc_eq fun _ => rfl
  have hiter := ComputableInPolyTime.iterateWith
    (encIn := encIn)
    (step := fun (par : (List (List ℚ) × ℕ) × ℚ) (st : JVState) =>
      jvStep par.1.1 par.1.2 par.2 st)
    hpar hcount hinit hstep'
    hsize_pb
    (fun p step hstep_le => jvDualGrowth_state_enc_le p.1.1 p.1.2 p.2 step hstep_le)
  exact hiter.of_enc_eq fun p => by
    congr 1
    unfold jvDualGrowthGuarded
    rw [jvDualGrowth_eq_iterate]
    have hclen : (costMatrix p.1.1 p.1.2).length = p.1.1.length := costMatrix_length p.1.1 p.1.2
    by_cases hb : (p.1.2.isEmpty || decide (p.2 ≤ 0)) = true
    · simp only [hb, ↓reduceIte, Function.iterate_zero, id_eq]
    · have hbf : (p.1.2.isEmpty || decide (p.2 ≤ 0)) = false := Bool.eq_false_iff.mpr hb
      simp only [hbf, Bool.false_eq_true, ↓reduceIte, hclen]

end Papers.arxiv_2107_07358
