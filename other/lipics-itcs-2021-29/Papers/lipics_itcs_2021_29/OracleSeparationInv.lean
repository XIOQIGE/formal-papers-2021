module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikito Nanashima, "On Basing
   Auxiliary-Input Cryptography on NP-Hardness via Nonadaptive Black-Box Reductions",
   lipics-itcs-2021-29, DOI: https://doi.org/10.4230/LIPIcs.ITCS.2021.29. Original paper
   copyright (c) the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.lipics_itcs_2021_29.OracleSeparationDef
public import CslibFrontier.Computability.Complexity.Classes.Oracle.TQBF
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.Replay.Oracle
public import CslibFrontier.Foundations.Data.BitString.Enumeration

import CslibFrontier.Computability.Complexity.Classes.SharpP.Space
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolySpace.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.Replay.ListOracle
import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import CslibFrontier.Computability.Probabilistic.Oracle.Traverse
import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Foundations.Data.BitString.List.Binary
import CslibFrontier.Languages.Probabilistic.BitString
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Size
import Mathlib.Tactic.Ring

/-!
# Half 2 OWF Inverter Program via PSPACE Simulation and `#P` Prefix Counting

This module builds the uniform strict oracle-PPT inverter program used in Half 2 of Theorem 12:

1. `tableBuilder`: queries all words `true :: w` with `w.length ≤ 3 * D * Nat.size (n + 2)` to
   collect the finite table `tableOfSet F D n`.
2. `tableSimFn`: deterministically replays a candidate machine `cand : AdvCandidate` against
   `oracleOf {w | w ∈ F_table}` in `PSPACE` using `decTQBF` for `false`-prefixed queries.
3. `countPref` & `exists_countPrefProg`: computes in `#P ⊆ PSPACE` the prefix preimage counts
   for `tableSimFn` and reconstructs them bit-by-bit in oracle-PPT via `image_TQBF_pspaceHard`.
4. `exists_relInverter_aux`: packages the bit-by-bit sampler as an `IsOraclePPTOn` program and
   expresses its exact output distribution as `pmfIterate (s.eval n) step []`.
-/

public section

namespace Papers.lipics_itcs_2021_29

open Finset Cslib Cslib.Complexity Cslib.BitString Cslib.Probability
open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapePTM

/-! ### Logarithmic query-table builder -/

/-- All words of length at most `3 * D * Nat.size (n + 2)`. -/
@[expose, irreducible] def allWordsCutoff (D n : ℕ) : List (List Bool) :=
  (List.range (3 * D * Nat.size (n + 2) + 1)).flatMap fun len =>
    Cslib.BitString.enumList (min len (3 * D * Nat.size (n + 2)))

theorem mem_allWordsCutoff {D n : ℕ} {w : List Bool}
    (hw : w.length ≤ 3 * D * Nat.size (n + 2)) :
    w ∈ allWordsCutoff D n := by
  unfold allWordsCutoff
  rw [List.mem_flatMap]
  refine ⟨w.length, List.mem_range.mpr (by omega), ?_⟩
  rw [Nat.min_eq_left hw]
  exact Cslib.BitString.mem_enumList.mpr rfl

theorem nat_size_add_two_eq_log (n : ℕ) : Nat.size (n + 2) = Nat.log 2 (n + 2) + 1 := by
  have h1 : n + 2 ≠ 0 := by omega
  have hlt1 := Nat.lt_size_self (n + 2)
  have hlt2 := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (n + 2)
  have hle1 : 2 ^ Nat.log 2 (n + 2) ≤ n + 2 := Nat.pow_log_le_self 2 h1
  have hsz1 : Nat.log 2 (n + 2) + 1 ≤ Nat.size (n + 2) := by
    by_contra hcon
    have hle : Nat.size (n + 2) ≤ Nat.log 2 (n + 2) := by omega
    have hle2 : 2 ^ Nat.size (n + 2) ≤ n + 2 :=
      (Nat.pow_le_pow_right (by decide : 0 < 2) hle).trans hle1
    omega
  have hsz2 : Nat.size (n + 2) ≤ Nat.log 2 (n + 2) + 1 := Nat.size_le.mpr hlt2
  omega

private theorem size_add_two_le_three_log_add_one (n N : ℕ) (hn : n ≤ N) :
    Nat.size (n + 2) ≤ 3 * (Nat.log 2 N + 1) := by
  have h1 : n + 2 ≤ N + 2 := by omega
  have h2 : Nat.size (n + 2) ≤ Nat.size (N + 2) := Nat.size_le_size h1
  rw [nat_size_add_two_eq_log N] at h2
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have hlog2 : Nat.log 2 (0 + 2) = 1 := by decide
    omega
  · have h3 : N + 2 ≤ 4 * N := by omega
    have hlog : Nat.log 2 (N + 2) ≤ Nat.log 2 (4 * N) := Nat.log_mono_right h3
    have hlog4 : Nat.log 2 (4 * N) = Nat.log 2 N + 2 := by
      have h4 : 4 * N = N * 2 * 2 := by ring
      rw [h4, Nat.log_mul_base (by decide) (by omega), Nat.log_mul_base (by decide) hN.ne']
    omega

private theorem cutSize_pt (D : ℕ) :
    ComputableInPolyTime (fun p : ℕ × List Bool => 3 * D * Nat.size (p.1 + 2))
      (encPair encUnary encBits) encUnary := by
  have hn : ComputableInPolyTime (fun p : ℕ × List Bool => p.1 + 2)
      (encPair encUnary encBits) encUnary :=
    ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.fst encUnary encBits) (ComputableInPolyTime.const 2)
  have hbin : ComputableInPolyTime (fun p : ℕ × List Bool => p.1 + 2)
      (encPair encUnary encBits) encNat :=
    ComputableInPolyTime.unary_to_binary.comp hn
  have hsize : ComputableInPolyTime (fun p : ℕ × List Bool => Nat.size (p.1 + 2))
      (encPair encUnary encBits) encUnary :=
    ComputableInPolyTime.binary_size.comp hbin
  exact ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const (3 * D)) hsize

private theorem allWordsCutoff_pt (D : ℕ) :
    ComputableInPolyTime (fun p : ℕ × List Bool => allWordsCutoff D p.1)
      (encPair encUnary encBits) (encList encBits) := by
  have hcut := cutSize_pt D
  have hrange : ComputableInPolyTime
      (fun p : ℕ × List Bool => List.range (3 * D * Nat.size (p.1 + 2) + 1))
      (encPair encUnary encBits) (encList encUnary) :=
    ComputableInPolyTime.range.comp
      (ComputableInPolyTime.unary_add' hcut (ComputableInPolyTime.const 1))
  have hmin : ComputableInPolyTime
      (fun x : (ℕ × List Bool) × ℕ => min x.2 (3 * D * Nat.size (x.1.1 + 2)))
      (encPair (encPair encUnary encBits) encUnary) encUnary :=
    ComputableInPolyTime.unary_min.comp
      ((ComputableInPolyTime.snd _ _).prod (hcut.comp (ComputableInPolyTime.fst _ _)))
  have henum : ComputableInPolyTime
      (fun x : (ℕ × List Bool) × ℕ =>
        Cslib.BitString.enumList (min x.2 (3 * D * Nat.size (x.1.1 + 2))))
      (encPair (encPair encUnary encBits) encUnary) (encList encBits) := by
    refine ComputableInPolyTime.bitsEnumList_of_le_mul_log (c := 9 * D) hmin fun x => ?_
    have hlen : x.1.1 ≤ (encPair (encPair encUnary encBits) encUnary x).length := by
      simp only [length_encPair, encUnary_apply, List.length_replicate]
      omega
    have hsz := size_add_two_le_three_log_add_one x.1.1
      (encPair (encPair encUnary encBits) encUnary x).length hlen
    calc min x.2 (3 * D * Nat.size (x.1.1 + 2))
        ≤ 3 * D * Nat.size (x.1.1 + 2) := Nat.min_le_right _ _
      _ ≤ 3 * D * (3 * (Nat.log 2 (encPair (encPair encUnary encBits) encUnary x).length + 1)) :=
          Nat.mul_le_mul_left _ hsz
      _ = 9 * D * (Nat.log 2 (encPair (encPair encUnary encBits) encUnary x).length + 1) := by
          ring
  have hdef : ∀ n, allWordsCutoff D n =
      (List.range (3 * D * Nat.size (n + 2) + 1)).flatMap fun len =>
        Cslib.BitString.enumList (min len (3 * D * Nat.size (n + 2))) := fun n => by
    unfold allWordsCutoff; rfl
  simp_rw [hdef]
  exact ComputableInPolyTime.flatMapWith henum ComputableInPolyTime.id' hrange

/-- Finite prefix of `F` containing all words in `allWordsCutoff D n` that belong to `F`. -/
noncomputable def tableOfSet (F : Set (List Bool)) (D n : ℕ) : List (List Bool) :=
  (allWordsCutoff D n).filter fun w => by
    classical exact decide (w ∈ F)

theorem mem_tableOfSet_iff {F : Set (List Bool)} {D n : ℕ} {w : List Bool}
    (hw : w.length ≤ 3 * D * Nat.size (n + 2)) :
    w ∈ tableOfSet F D n ↔ w ∈ F := by
  classical
  simp only [tableOfSet, List.mem_filter, decide_eq_true_eq]
  exact ⟨And.right, fun h => ⟨mem_allWordsCutoff hw, h⟩⟩

theorem mem_tableOfSet_imp {F : Set (List Bool)} {D n : ℕ} {w : List Bool}
    (hw : w ∈ tableOfSet F D n) :
    w ∈ F ∧ w.length ≤ 3 * D * Nat.size (n + 2) := by
  classical
  simp only [tableOfSet, List.mem_filter, decide_eq_true_eq] at hw
  refine ⟨hw.2, ?_⟩
  have hmem := hw.1
  unfold allWordsCutoff at hmem
  rw [List.mem_flatMap] at hmem
  rcases hmem with ⟨len, -, hlen⟩
  rw [Cslib.BitString.length_of_mem_enumList hlen]
  exact Nat.min_le_right _ _

/-- Oracle-PPT subroutine querying `true :: w` for all words `w` of length at most
`3 * D * Nat.size (n + 2)`. -/
@[expose] def tableBuilder (D : ℕ) (p : ℕ × List Bool) :
    WordOracleComp Unit (List (List Bool)) :=
  (fun rs => (((allWordsCutoff D p.1).zip rs).filter fun q =>
    decide (q.2 = [true])).map Prod.fst) <$>
    (((allWordsCutoff D p.1).map (true :: ·)).mapM fun w =>
      List.take 1 <$>
        ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool) ((), w))

private theorem listFilterFst_pt :
    ComputableInPolyTime
      (fun l : List (List Bool × List Bool) =>
        (l.filter fun q => decide (q.2 = [true])).map Prod.fst)
      (encList (encPair encBits encBits)) (encList encBits) := by
  have hfilt : ComputableInPolyTime
      (List.filter fun q : List Bool × List Bool => decide (q.2 = [true]))
      (encList (encPair encBits encBits)) (encList (encPair encBits encBits)) :=
    ComputableInPolyTime.filter
      (ComputableInPolyTime.decide_eq' (ComputableInPolyTime.snd _ _)
        (ComputableInPolyTime.const [true]))
  have hmap : ComputableInPolyTime
      (fun l : List (List Bool × List Bool) =>
        (l.filter fun q => decide (q.2 = [true])).map (fun q => (false, q).2.1))
      (encList (encPair encBits encBits)) (encList encBits) :=
    ComputableInPolyTime.mapWith
      ((ComputableInPolyTime.fst encBits encBits).comp
        (ComputableInPolyTime.snd encBool (encPair encBits encBits)))
      (ComputableInPolyTime.const false) hfilt
  exact hmap.of_enc_eq fun _ => rfl

private theorem tableQueries_pt (D : ℕ) :
    ComputableInPolyTime
      (fun p : ℕ × List Bool => (allWordsCutoff D p.1).map (true :: ·))
      (encPair encUnary encBits) (encList encBits) :=
  ComputableInPolyTime.mapWith
    (ComputableInPolyTime.bitsAppend (ComputableInPolyTime.const [true])
      (ComputableInPolyTime.snd encBool encBits))
    (ComputableInPolyTime.const false) (allWordsCutoff_pt D)

private theorem tablePost_pt (D : ℕ) :
    ComputableInPolyTime
      (fun pair : (ℕ × List Bool) × List (List Bool) =>
        (((allWordsCutoff D pair.1.1).zip pair.2).filter fun q =>
          decide (q.2 = [true])).map Prod.fst)
      (encPair (encPair encUnary encBits) (encList encBits)) (encList encBits) := by
  have hzip : ComputableInPolyTime
      (fun pair : (ℕ × List Bool) × List (List Bool) =>
        (allWordsCutoff D pair.1.1).zip pair.2)
      (encPair (encPair encUnary encBits) (encList encBits))
      (encList (encPair encBits encBits)) :=
    (ComputableInPolyTime.zip encBits encBits).comp
      (((allWordsCutoff_pt D).comp (ComputableInPolyTime.fst _ _)).prod
        (ComputableInPolyTime.snd _ _))
  exact listFilterFst_pt.comp hzip

theorem isOraclePPTOn_tableBuilder (D : ℕ) :
    IsOraclePPTOn (encPair encUnary encBits) (encList encBits) (tableBuilder D) := by
  have hmapM := IsOraclePPTOn.mapM_query_take (Operation := Unit) () (tableQueries_pt D)
    (ComputableInPolyTime.const 1)
  exact IsOraclePPTOn.map_with
    (f := fun p rs => (((allWordsCutoff D p.1).zip rs).filter fun q =>
      decide (q.2 = [true])).map Prod.fst)
    hmapM (tablePost_pt D)

/-! ### `runWithLanguageOracle` monad laws -/

theorem runWithLanguageOracle_pure {β : Type} (O : Set (List Bool)) (b : β) :
    runWithLanguageOracle O (pure b) = PMF.pure b := by
  simp [runWithLanguageOracle_eq]

theorem runWithLanguageOracle_bind {β γ : Type} (O : Set (List Bool))
    (p : WordOracleComp Unit β) (f : β → WordOracleComp Unit γ) :
    runWithLanguageOracle O (p >>= f) =
      (runWithLanguageOracle O p).bind (fun b => runWithLanguageOracle O (f b)) := by
  simp only [runWithLanguageOracle_eq, ProbOracleComp.runWith_bind, PMF.map_bind, PMF.bind_map]
  congr 1

theorem runWithLanguageOracle_sample {β : Type} (O : Set (List Bool)) (p : ProbComp β) :
    runWithLanguageOracle O (ProbOracleComp.sample p) = ProbComp.eval p := by
  simp only [runWithLanguageOracle_eq, ProbOracleComp.runWith_sample, PMF.map_comp]
  exact PMF.map_id p.eval

theorem runWithLanguageOracle_query_take_one (O : Set (List Bool)) (w : List Bool) :
    runWithLanguageOracle O
      (List.take 1 <$>
        ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool) ((), w)) =
      PMF.pure [by classical exact decide (w ∈ O)] := by
  classical
  simp only [runWithLanguageOracle_eq, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
    PMF.map, PMF.pure_bind, Function.comp_apply, languageOracle_apply]
  rfl

private theorem runWithLanguageOracle_mapM_query_take (O : Set (List Bool)) (l : List (List Bool)) :
    runWithLanguageOracle O
      (l.mapM fun w => List.take 1 <$>
        ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool) ((), w)) =
      PMF.pure (l.map fun w => [by classical exact decide (w ∈ O)]) := by
  classical
  induction l with
  | nil => simp [runWithLanguageOracle_eq]
  | cons w l ih =>
    simp only [List.mapM_cons, bind_pure_comp]
    rw [runWithLanguageOracle_bind, runWithLanguageOracle_query_take_one]
    simp only [PMF.pure_bind]
    have hcomp : runWithLanguageOracle O
        ((fun rs => [decide (w ∈ O)] :: rs) <$>
          l.mapM fun w' => List.take 1 <$>
            ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool) ((), w')) =
        (runWithLanguageOracle O
          (l.mapM fun w' => List.take 1 <$>
            ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool) ((), w'))).bind
          (fun rs => PMF.pure ([decide (w ∈ O)] :: rs)) := by
      rw [← bind_pure_comp, runWithLanguageOracle_bind]
      congr 1; funext rs
      exact runWithLanguageOracle_pure O _
    rw [hcomp, ih, PMF.pure_bind, List.map_cons]

theorem runWithLanguageOracle_tableBuilder (F : Set (List Bool)) (D : ℕ) (p : ℕ × List Bool) :
    runWithLanguageOracle (oracleOf F) (tableBuilder D p) = PMF.pure (tableOfSet F D p.1) := by
  classical
  unfold tableBuilder
  rw [← bind_pure_comp, runWithLanguageOracle_bind, runWithLanguageOracle_mapM_query_take,
    PMF.pure_bind, runWithLanguageOracle_pure]
  congr 1
  dsimp only [tableOfSet]
  simp only [List.map_map, Function.comp_def, true_cons_mem_oracleOf]
  induction allWordsCutoff D p.1 with
  | nil => simp
  | cons w ws ih =>
    simp only [List.map_cons, List.zip_cons_cons, List.filter_cons]
    by_cases hw : w ∈ F <;> simp [hw, ih]

/-! ### Deterministic PSPACE simulation and `#P` prefix counting -/

/-- One replay step answering `true`-words via `F_table` and `false`-words via `decTQBF`. -/
@[expose] def pspaceReplyStep (decTQBF : List Bool → Bool) {k m : ℕ}
    (machine : MultiTapePTM k Bool (Fin m) Unit)
    (state : (List Bool × List (List Bool)) × List Bool) :
    (List Bool × List (List Bool)) × List Bool :=
  let cfg := Turing.MultiTapePTM.replayConfig machine state.1.1 state.2
  let bit :=
    if (Turing.MultiTapePTM.pendingQuery machine cfg).isSome then
      match Turing.MultiTapePTM.pendingRequest machine cfg with
      | true :: w => decide (w ∈ state.1.2)
      | false :: w => decTQBF w
      | [] => false
    else false
  (state.1, state.2 ++ [bit])

private theorem iterate_pspaceReplyStep (decTQBF : List Bool → Bool) {k m : ℕ}
    (machine : MultiTapePTM k Bool (Fin m) Unit) (inp : List Bool)
    (F_table : List (List Bool)) (fuel : ℕ) :
    ((pspaceReplyStep decTQBF machine)^[fuel] ((inp, F_table), [])).2 =
      Turing.MultiTapePTM.oracleReplies machine
        (fun req => match req with
          | true :: w => decide (w ∈ F_table)
          | false :: w => decTQBF w
          | [] => false)
        fuel inp := by
  have hpair : ∀ t : ℕ, ((pspaceReplyStep decTQBF machine)^[t] ((inp, F_table), [])).1 =
      (inp, F_table) := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih => simp [Function.iterate_succ_apply', pspaceReplyStep, ih]
  induction fuel with
  | zero => rfl
  | succ fuel ih =>
    rw [Function.iterate_succ_apply']
    have h1 := hpair fuel
    dsimp only [pspaceReplyStep]
    rw [h1, ih, Turing.MultiTapePTM.oracleReplies_succ]

private theorem pspaceReplyStep_ps (decTQBF : List Bool → Bool)
    (hdec : ComputableInPolySpace decTQBF encBits encBool) {k m : ℕ}
    (machine : MultiTapePTM k Bool (Fin m) Unit) :
    ComputableInPolySpace (pspaceReplyStep decTQBF machine)
      (encPair (encPair encBits (encList encBits)) encBits)
      (encPair (encPair encBits (encList encBits)) encBits) := by
  classical
  let _ := Fintype.ofFinite Unit
  let encS := encPair (encPair encBits (encList encBits)) encBits
  let encM := encPair (encPair encBool encBits) (encList encBits)
  have hfst : ComputableInPolyTime (fun s : (List Bool × List (List Bool)) × List Bool => s.1)
      encS (encPair encBits (encList encBits)) := ComputableInPolyTime.fst _ _
  have hsnd : ComputableInPolyTime (fun s : (List Bool × List (List Bool)) × List Bool => s.2)
      encS encBits := ComputableInPolyTime.snd _ _
  have hinp : ComputableInPolyTime (fun s : (List Bool × List (List Bool)) × List Bool => s.1.1)
      encS encBits := (ComputableInPolyTime.fst _ _).comp hfst
  have htab : ComputableInPolyTime (fun s : (List Bool × List (List Bool)) × List Bool => s.1.2)
      encS (encList encBits) := (ComputableInPolyTime.snd _ _).comp hfst
  have hcfg := (Turing.MultiTapePTM.replayConfig_pt machine).comp (hinp.prod hsnd)
  have hisQ : ComputableInPolyTime
      (fun s : (List Bool × List (List Bool)) × List Bool =>
        (Turing.MultiTapePTM.pendingQuery machine
          (Turing.MultiTapePTM.replayConfig machine s.1.1 s.2)).isSome)
      encS encBool :=
    (ComputableInPolyTime.of_finite (encOut := encBool) Option.isSome).comp
      ((Turing.MultiTapePTM.pendingQuery_pt machine).comp hcfg)
  have hreq : ComputableInPolyTime
      (fun s : (List Bool × List (List Bool)) × List Bool =>
        Turing.MultiTapePTM.pendingRequest machine
          (Turing.MultiTapePTM.replayConfig machine s.1.1 s.2))
      encS encBits :=
    (Turing.MultiTapePTM.pendingRequest_pt machine).comp hcfg
  have hextract : ComputableInPolyTime
      (fun s : (List Bool × List (List Bool)) × List Bool =>
        (((Turing.MultiTapePTM.pendingQuery machine
            (Turing.MultiTapePTM.replayConfig machine s.1.1 s.2)).isSome,
          Turing.MultiTapePTM.pendingRequest machine
            (Turing.MultiTapePTM.replayConfig machine s.1.1 s.2)),
         s.1.2))
      encS encM :=
    (hisQ.prod hreq).prod htab
  let decBit : (Bool × List Bool) × List (List Bool) → Bool := fun q =>
    if q.1.1 then
      if !q.1.2.isEmpty then
        if q.1.2.headD false then decide (q.1.2.drop 1 ∈ q.2)
        else decTQBF (q.1.2.drop 1)
      else false
    else false
  have hq11 : ComputableInPolyTime
      (fun q : (Bool × List Bool) × List (List Bool) => q.1.1) encM encBool :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
  have hq12 : ComputableInPolyTime
      (fun q : (Bool × List Bool) × List (List Bool) => q.1.2) encM encBits :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
  have hq2 : ComputableInPolyTime
      (fun q : (Bool × List Bool) × List (List Bool) => q.2) encM (encList encBits) :=
    ComputableInPolyTime.snd _ _
  have hnonempty : ComputableInPolyTime
      (fun q : (Bool × List Bool) × List (List Bool) => !q.1.2.isEmpty) encM encBool :=
    ComputableInPolyTime.bool_not.comp
      ((ComputableInPolyTime.listIsEmpty' encBool).comp (ComputableInPolyTime.bitsToList.comp hq12))
  have hhead : ComputableInPolyTime
      (fun q : (Bool × List Bool) × List (List Bool) => q.1.2.headD false) encM encBool :=
    (ComputableInPolyTime.headD false).comp (ComputableInPolyTime.bitsToList.comp hq12)
  have htail : ComputableInPolyTime
      (fun q : (Bool × List Bool) × List (List Bool) => q.1.2.drop 1) encM encBits :=
    ComputableInPolyTime.bitsDropWithInput hq12 (ComputableInPolyTime.const 1)
  have hmem : ComputableInPolySpace
      (fun q : (Bool × List Bool) × List (List Bool) => decide (q.1.2.drop 1 ∈ q.2)) encM encBool :=
    ComputableInPolySpace.of_polyTime (ComputableInPolyTime.decide_mem hq2 htail)
  have htqbf : ComputableInPolySpace
      (fun q : (Bool × List Bool) × List (List Bool) => decTQBF (q.1.2.drop 1)) encM encBool :=
    hdec.comp (ComputableInPolySpace.of_polyTime htail)
  have hdecBit : ComputableInPolySpace decBit encM encBool :=
    ComputableInPolySpace.ite (ComputableInPolySpace.of_polyTime hq11)
      (ComputableInPolySpace.ite (ComputableInPolySpace.of_polyTime hnonempty)
        (ComputableInPolySpace.ite (ComputableInPolySpace.of_polyTime hhead) hmem htqbf)
        (ComputableInPolySpace.of_polyTime (ComputableInPolyTime.const false)))
      (ComputableInPolySpace.of_polyTime (ComputableInPolyTime.const false))
  have hbit : ComputableInPolySpace
      (fun s : (List Bool × List (List Bool)) × List Bool =>
        decBit (((Turing.MultiTapePTM.pendingQuery machine
            (Turing.MultiTapePTM.replayConfig machine s.1.1 s.2)).isSome,
          Turing.MultiTapePTM.pendingRequest machine
            (Turing.MultiTapePTM.replayConfig machine s.1.1 s.2)),
         s.1.2))
      encS encBool :=
    hdecBit.comp (ComputableInPolySpace.of_polyTime hextract)
  have hsingle : ComputableInPolySpace (fun b : Bool => [b]) encBool encBits :=
    ComputableInPolySpace.of_polyTime (ComputableInPolyTime.of_eq fun _ => rfl)
  have happ : ComputableInPolySpace
      (fun s : (List Bool × List (List Bool)) × List Bool =>
        s.2 ++ [decBit (((Turing.MultiTapePTM.pendingQuery machine
            (Turing.MultiTapePTM.replayConfig machine s.1.1 s.2)).isSome,
          Turing.MultiTapePTM.pendingRequest machine
            (Turing.MultiTapePTM.replayConfig machine s.1.1 s.2)),
         s.1.2)])
      encS encBits :=
    (ComputableInPolySpace.of_polyTime
      (ComputableInPolyTime.bitsAppend
        (ComputableInPolyTime.fst _ _) (ComputableInPolyTime.snd _ _))).comp
      ((ComputableInPolySpace.of_polyTime hsnd).prod (hsingle.comp hbit))
  refine ((ComputableInPolySpace.of_polyTime hfst).prod happ).congr fun s => ?_
  dsimp only [pspaceReplyStep, decBit]
  cases hq : (Turing.MultiTapePTM.pendingQuery machine
      (Turing.MultiTapePTM.replayConfig machine s.1.1 s.2)).isSome
  · simp
  · simp only [↓reduceIte]
    cases hr : Turing.MultiTapePTM.pendingRequest machine
        (Turing.MultiTapePTM.replayConfig machine s.1.1 s.2) with
    | nil => simp
    | cons b w => cases b <;> simp

/-- Simulated output of `cand` against `oracleOf {w | w ∈ F_table}` using `decTQBF`. -/
@[expose] def tableSimFn (decTQBF : List Bool → Bool) (cand : AdvCandidate)
    (p : (ℕ × List Bool) × List (List Bool)) : List Bool :=
  let inp := encPair encUnary encBits p.1
  let ans := ((pspaceReplyStep decTQBF cand.2.2.1)^[cand.clock inp.length]
    ((inp, p.2), [])).2
  Turing.MultiTapePTM.replayOutput cand.2.2.1 inp ans

theorem tableSimFn_eq (decTQBF : List Bool → Bool)
    (hTQBF : ∀ w, w ∈ encQBF '' TQBF ↔ decTQBF w = true) (cand : AdvCandidate)
    (n : ℕ) (x : List Bool) (F_table : List (List Bool)) :
    tableSimFn decTQBF cand ((n, x), F_table) =
      OracleComp.interpret (m := Id) (languageOracle (oracleOf {w | w ∈ F_table}))
        (cand.detRunFalse (cand.clock (encPair encUnary encBits (n, x)).length)
          (encPair encUnary encBits (n, x))) := by
  classical
  dsimp only [tableSimFn]
  rw [iterate_pspaceReplyStep]
  have hg :
      (fun req : List Bool => match req with
        | true :: w => decide (w ∈ F_table)
        | false :: w => decTQBF w
        | [] => false) =
      fun req : List Bool => decide (req ∈ oracleOf {w | w ∈ F_table}) := by
    funext req
    cases req with
    | nil => simp [oracleOf_eq]
    | cons b w =>
      cases b
      · simp only [false_cons_mem_oracleOf]
        rw [Bool.eq_iff_iff, decide_eq_true_eq, hTQBF]
      · simp [true_cons_mem_oracleOf]
  rw [hg, Turing.MultiTapePTM.replayOutput_oracleReplies]
  rfl

private theorem computableInPolySpace_tableSimFn (decTQBF : List Bool → Bool)
    (hdec : ComputableInPolySpace decTQBF encBits encBool) (cand : AdvCandidate) :
    ComputableInPolySpace (tableSimFn decTQBF cand)
      (encPair (encPair encUnary encBits) (encList encBits)) encBits := by
  let _ := Fintype.ofFinite Unit
  let encIn := encPair (encPair encUnary encBits) (encList encBits)
  let encS := encPair (encPair encBits (encList encBits)) encBits
  have hinp : ComputableInPolyTime (fun p : (ℕ × List Bool) × List (List Bool) =>
      encPair encUnary encBits p.1) encIn encBits :=
    (ComputableInPolyTime.of_eq (encIn := encPair encUnary encBits) (encOut := encBits)
      fun _ => rfl).comp (ComputableInPolyTime.fst _ _)
  have htab : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × List (List Bool) => p.2) encIn (encList encBits) :=
    ComputableInPolyTime.snd _ _
  have hclockUnary : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × List (List Bool) =>
        cand.clock (encPair encUnary encBits p.1).length)
      encIn encUnary := by
    let q : Polynomial ℕ :=
      Polynomial.C cand.2.2.2.1 * (Polynomial.X + 1) ^ cand.2.2.2.2
    have h1 := (ComputableInPolyTime.unary_eval q).comp
      ((ComputableInPolyTime.length encBool).comp hinp)
    exact h1.of_enc_eq fun p => by simp [q, AdvCandidate.clock_eq]
  have hclockNat : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × List (List Bool) =>
        cand.clock (encPair encUnary encBits p.1).length)
      encIn encNat :=
    ComputableInPolyTime.unary_to_binary.comp hclockUnary
  have hinit : ComputableInPolySpace
      (fun p : (ℕ × List Bool) × List (List Bool) =>
        ((encPair encUnary encBits p.1, p.2), ([] : List Bool)))
      encIn encS :=
    ComputableInPolySpace.of_polyTime
      ((hinp.prod htab).prod (ComputableInPolyTime.const []))
  have hB : PolyBounded (fun p => (encIn p).length)
      (fun p => (encS ((encPair encUnary encBits p.1, p.2), [])).length +
        cand.clock (encPair encUnary encBits p.1).length) := by
    have hinitLen : PolyBounded (fun p => (encIn p).length)
        (fun p => (encS ((encPair encUnary encBits p.1, p.2), [])).length) := by
      have hp : ComputableInPolyTime
          (fun p : (ℕ × List Bool) × List (List Bool) =>
            ((encPair encUnary encBits p.1, p.2), ([] : List Bool)))
          encIn encS :=
        (hinp.prod htab).prod (ComputableInPolyTime.const [])
      exact hp.polyBounded_length
    have hclkLen : PolyBounded (fun p => (encIn p).length)
        (fun p => cand.clock (encPair encUnary encBits p.1).length) := by
      simpa only [encUnary_apply, List.length_replicate] using hclockUnary.polyBounded_length
    exact hinitLen.add hclkLen
  have hstepLen : ∀ (p : (ℕ × List Bool) × List (List Bool)) (u : ℕ),
      ((pspaceReplyStep decTQBF cand.2.2.1)^[u]
        ((encPair encUnary encBits p.1, p.2), [])).1 =
          (encPair encUnary encBits p.1, p.2) ∧
      ((pspaceReplyStep decTQBF cand.2.2.1)^[u]
        ((encPair encUnary encBits p.1, p.2), [])).2.length = u := by
    intro p u
    induction u with
    | zero => simp
    | succ u ih =>
      simp only [Function.iterate_succ_apply', pspaceReplyStep, ih.1, ih.2,
        List.length_append, List.length_singleton, and_self]
  have hstate : ∀ (p : (ℕ × List Bool) × List (List Bool)) (t : ℕ),
      t ≤ cand.clock (encPair encUnary encBits p.1).length →
      (encS ((pspaceReplyStep decTQBF cand.2.2.1)^[t]
        ((encPair encUnary encBits p.1, p.2), []))).length ≤
      (encS ((encPair encUnary encBits p.1, p.2), [])).length +
        cand.clock (encPair encUnary encBits p.1).length := by
    intro p t ht
    obtain ⟨h1, h2⟩ := hstepLen p t
    have hlen1 :
        (encS ((pspaceReplyStep decTQBF cand.2.2.1)^[t]
          ((encPair encUnary encBits p.1, p.2), []))).length =
        2 * (2 * (encPair encUnary encBits p.1).length + 1 +
          (encList encBits p.2).length) + 1 + t := by
      dsimp only [encS]
      rw [Prod.ext_iff] at h1
      simp only [length_encPair, encBits_apply]
      rw [h1.1, h1.2, h2]
      dsimp only
      simp only [length_encPair, encBits_apply]
    have hlen2 :
        (encS ((encPair encUnary encBits p.1, p.2), [])).length =
        2 * (2 * (encPair encUnary encBits p.1).length + 1 +
          (encList encBits p.2).length) + 1 := by
      dsimp only [encS]
      simp only [length_encPair, encBits_apply, List.length_nil, add_zero]
    omega
  have hiter := ComputableInPolySpace.iterate hclockNat hinit
    (pspaceReplyStep_ps decTQBF hdec cand.2.2.1) hB hstate
  have hout : ComputableInPolyTime
      (fun s : (List Bool × List (List Bool)) × List Bool =>
        Turing.MultiTapePTM.replayOutput cand.2.2.1 s.1.1 s.2)
      encS encBits :=
    (Turing.MultiTapePTM.computableInPolyTime_replayOutput cand.2.2.1).comp
      (((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)).prod
        (ComputableInPolyTime.snd _ _))
  exact ((ComputableInPolySpace.of_polyTime hout).comp hiter).congr fun p => by
    dsimp only [tableSimFn, Function.comp_apply]
    rw [(hstepLen p _).1]

/-- Exact prefix preimage count for `tableSimFn decTQBF cand`. -/
@[expose] def countPref (decTQBF : List Bool → Bool) (cand : AdvCandidate) (s : Polynomial ℕ)
    (a : (ℕ × List Bool × List Bool) × List (List Bool)) : ℕ :=
  acceptCount
    (fun (a', suf) =>
      let n := a'.1.1
      let y := a'.1.2.1
      let pref := a'.1.2.2
      let x := pref ++ suf
      decide (x.length = s.eval n ∧ tableSimFn decTQBF cand ((n, x), a'.2) = y))
    a (s.eval a.1.1 - a.1.2.2.length)

theorem countPref_eq (decTQBF : List Bool → Bool) (cand : AdvCandidate) (s : Polynomial ℕ)
    (a : (ℕ × List Bool × List Bool) × List (List Bool)) :
    countPref decTQBF cand s a =
      acceptCount
        (fun (a', suf) =>
          let n := a'.1.1
          let y := a'.1.2.1
          let pref := a'.1.2.2
          let x := pref ++ suf
          decide (x.length = s.eval n ∧ tableSimFn decTQBF cand ((n, x), a'.2) = y))
        a (s.eval a.1.1 - a.1.2.2.length) := rfl

private abbrev encCountArg : ((ℕ × List Bool × List Bool) × List (List Bool)) ↪ List Bool :=
  encPair (encPair encUnary (encPair encBits encBits)) (encList encBits)

private theorem computableInPolySpace_countPref (decTQBF : List Bool → Bool)
    (hdec : ComputableInPolySpace decTQBF encBits encBool) (cand : AdvCandidate)
    (s : Polynomial ℕ) :
    ComputableInPolySpace (countPref decTQBF cand s) encCountArg encNat := by
  have hn : ComputableInPolyTime
      (fun p : ((ℕ × List Bool × List Bool) × List (List Bool)) × List Bool => p.1.1.1)
      (encPair encCountArg encBits) encUnary :=
    (ComputableInPolyTime.fst _ _).comp
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
  have hy : ComputableInPolyTime
      (fun p : ((ℕ × List Bool × List Bool) × List (List Bool)) × List Bool => p.1.1.2.1)
      (encPair encCountArg encBits) encBits :=
    (ComputableInPolyTime.fst _ _).comp
      ((ComputableInPolyTime.snd _ _).comp
        ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)))
  have hpref : ComputableInPolyTime
      (fun p : ((ℕ × List Bool × List Bool) × List (List Bool)) × List Bool => p.1.1.2.2)
      (encPair encCountArg encBits) encBits :=
    (ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.snd _ _).comp
        ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)))
  have htab : ComputableInPolyTime
      (fun p : ((ℕ × List Bool × List Bool) × List (List Bool)) × List Bool => p.1.2)
      (encPair encCountArg encBits) (encList encBits) :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
  have hsuf : ComputableInPolyTime
      (fun p : ((ℕ × List Bool × List Bool) × List (List Bool)) × List Bool => p.2)
      (encPair encCountArg encBits) encBits :=
    ComputableInPolyTime.snd _ _
  have hx : ComputableInPolyTime
      (fun p : ((ℕ × List Bool × List Bool) × List (List Bool)) × List Bool => p.1.1.2.2 ++ p.2)
      (encPair encCountArg encBits) encBits :=
    ComputableInPolyTime.bitsAppend hpref hsuf
  have hxlen : ComputableInPolyTime
      (fun p : ((ℕ × List Bool × List Bool) × List (List Bool)) × List Bool =>
        (p.1.1.2.2 ++ p.2).length)
      (encPair encCountArg encBits) encUnary :=
    (ComputableInPolyTime.length encBool).comp hx
  have hsn : ComputableInPolyTime
      (fun p : ((ℕ × List Bool × List Bool) × List (List Bool)) × List Bool => s.eval p.1.1.1)
      (encPair encCountArg encBits) encUnary :=
    (ComputableInPolyTime.unary_eval s).comp hn
  have hlenEq : ComputableInPolyTime
      (fun p : ((ℕ × List Bool × List Bool) × List (List Bool)) × List Bool =>
        decide ((p.1.1.2.2 ++ p.2).length = s.eval p.1.1.1))
      (encPair encCountArg encBits) encBool :=
    ComputableInPolyTime.decide_eq' hxlen hsn
  have hsim : ComputableInPolySpace
      (fun p : ((ℕ × List Bool × List Bool) × List (List Bool)) × List Bool =>
        tableSimFn decTQBF cand ((p.1.1.1, p.1.1.2.2 ++ p.2), p.1.2))
      (encPair encCountArg encBits) encBits :=
    (computableInPolySpace_tableSimFn decTQBF hdec cand).comp
      (ComputableInPolySpace.of_polyTime ((hn.prod hx).prod htab))
  have hsimEq : ComputableInPolySpace
      (fun p : ((ℕ × List Bool × List Bool) × List (List Bool)) × List Bool =>
        decide (tableSimFn decTQBF cand ((p.1.1.1, p.1.1.2.2 ++ p.2), p.1.2) = p.1.1.2.1))
      (encPair encCountArg encBits) encBool :=
    (ComputableInPolySpace.of_polyTime
      (ComputableInPolyTime.decide_eq'
        (ComputableInPolyTime.fst encBits encBits) (ComputableInPolyTime.snd encBits encBits))).comp
      (hsim.prod (ComputableInPolySpace.of_polyTime hy))
  have hV : ComputableInPolySpace
      (fun p : ((ℕ × List Bool × List Bool) × List (List Bool)) × List Bool =>
        decide ((p.1.1.2.2 ++ p.2).length = s.eval p.1.1.1 ∧
          tableSimFn decTQBF cand ((p.1.1.1, p.1.1.2.2 ++ p.2), p.1.2) = p.1.1.2.1))
      (encPair encCountArg encBits) encBool := by
    have hconj : ComputableInPolySpace
        (fun p : ((ℕ × List Bool × List Bool) × List (List Bool)) × List Bool =>
          decide ((p.1.1.2.2 ++ p.2).length = s.eval p.1.1.1) &&
          decide (tableSimFn decTQBF cand ((p.1.1.1, p.1.1.2.2 ++ p.2), p.1.2) = p.1.1.2.1))
        (encPair encCountArg encBits) encBool :=
      (ComputableInPolySpace.of_polyTime
        (ComputableInPolyTime.of_finite fun q : Bool × Bool => q.1 && q.2)).comp
        ((ComputableInPolySpace.of_polyTime hlenEq).prod hsimEq)
    exact hconj.congr fun p => by
      rw [Bool.eq_iff_iff]
      simp
  have hr : ComputableInPolyTime
      (fun a : (ℕ × List Bool × List Bool) × List (List Bool) =>
        s.eval a.1.1 - a.1.2.2.length)
      encCountArg encUnary :=
    ComputableInPolyTime.unary_sub'
      ((ComputableInPolyTime.unary_eval s).comp
        ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)))
      ((ComputableInPolyTime.length encBool).comp
        ((ComputableInPolyTime.snd _ _).comp
          ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))))
  exact computableInPolySpace_acceptCount hV hr

theorem ofBits_range_testBit {m k : ℕ} (hm : m < 2 ^ k) :
    ofBits ((List.range k).map m.testBit) = m := by
  have h1 := Nat.foldr_bit_testBit (Nat.size_le.mpr hm)
  simpa [ofBits] using h1

private theorem exists_countPrefProg (decTQBF : List Bool → Bool)
    (hdec : ComputableInPolySpace decTQBF encBits encBool) (cand : AdvCandidate)
    (s : Polynomial ℕ) :
    ∃ prog : (ℕ × List Bool × List Bool) × List (List Bool) → WordOracleComp Unit ℕ,
      IsOraclePPTOn encCountArg encNat prog ∧
      ∀ F : Set (List Bool), ∀ a,
        runWithLanguageOracle (oracleOf F) (prog a) =
          PMF.pure (countPref decTQBF cand s a) := by
  have hcp := computableInPolySpace_countPref decTQBF hdec cand s
  let bitPred : ((ℕ × List Bool × List Bool) × List (List Bool)) × ℕ → Bool :=
    fun (a, j) => (countPref decTQBF cand s a).testBit j
  have hbitPS : ComputableInPolySpace bitPred (encPair encCountArg encUnary) encBool := by
    have ha : ComputableInPolySpace
        (fun p : ((ℕ × List Bool × List Bool) × List (List Bool)) × ℕ =>
          countPref decTQBF cand s p.1)
        (encPair encCountArg encUnary) encNat :=
      hcp.comp (ComputableInPolySpace.of_polyTime (ComputableInPolyTime.fst _ _))
    have hj : ComputableInPolySpace
        (fun p : ((ℕ × List Bool × List Bool) × List (List Bool)) × ℕ => p.2)
        (encPair encCountArg encUnary) encUnary :=
      ComputableInPolySpace.of_polyTime (ComputableInPolyTime.snd _ _)
    have htb : ComputableInPolySpace (fun q : ℕ × ℕ => q.1.testBit q.2)
        (encPair encNat encUnary) encBool :=
      ComputableInPolySpace.of_polyTime
        (ComputableInPolyTime.binary_testBit
          (ComputableInPolyTime.fst _ _) (ComputableInPolyTime.snd _ _))
    exact htb.comp (ha.prod hj)
  have hmemPS : {p | bitPred p = true} ∈ PSPACE (encPair encCountArg encUnary) :=
    ⟨bitPred, hbitPS, fun _ => Iff.rfl⟩
  obtain ⟨red, hred_pt, hred_iff⟩ := image_TQBF_pspaceHard (encPair encCountArg encUnary)
    {p | bitPred p = true} hmemPS
  let qs (a : (ℕ × List Bool × List Bool) × List (List Bool)) : List (List Bool) :=
    (List.range (s.eval a.1.1 + 1)).map fun j => false :: red (a, j)
  let prog (a : (ℕ × List Bool × List Bool) × List (List Bool)) : WordOracleComp Unit ℕ :=
    (fun rs : List (List Bool) => ofBits (rs.map fun r => decide (r = [true]))) <$>
      ((qs a).mapM fun w =>
        List.take 1 <$>
          ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool) ((), w))
  have hqs_pt : ComputableInPolyTime qs encCountArg (encList encBits) := by
    have hlen : ComputableInPolyTime
        (fun a : (ℕ × List Bool × List Bool) × List (List Bool) => s.eval a.1.1 + 1)
        encCountArg encUnary :=
      ComputableInPolyTime.unary_add'
        ((ComputableInPolyTime.unary_eval s).comp
          ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)))
        (ComputableInPolyTime.const 1)
    have hstep : ComputableInPolyTime
        (fun p : ((ℕ × List Bool × List Bool) × List (List Bool)) × ℕ => false :: red p)
        (encPair encCountArg encUnary) encBits :=
      ComputableInPolyTime.bitsAppend (ComputableInPolyTime.const [false]) hred_pt
    exact ComputableInPolyTime.mapWith hstep ComputableInPolyTime.id'
      (ComputableInPolyTime.range.comp hlen)
  have hmapM := IsOraclePPTOn.mapM_query_take (Operation := Unit) () hqs_pt
    (ComputableInPolyTime.const 1)
  have hpost : ComputableInPolyTime
      (fun rs : List (List Bool) => ofBits (rs.map fun r => decide (r = [true])))
      (encList encBits) encNat := by
    have hb : ComputableInPolyTime
        (fun rs : List (List Bool) => rs.map fun r => decide (r = [true]))
        (encList encBits) encBits :=
      ComputableInPolyTime.mapToBitsWithInput ComputableInPolyTime.id'
        (ComputableInPolyTime.decide_eq' (ComputableInPolyTime.snd _ _)
          (ComputableInPolyTime.const [true]))
    exact ComputableInPolyTime.bitsToNat.comp hb
  refine ⟨prog, hmapM.map hpost, fun F a => ?_⟩
  classical
  dsimp only [prog]
  rw [← bind_pure_comp, runWithLanguageOracle_bind, runWithLanguageOracle_mapM_query_take,
    PMF.pure_bind, runWithLanguageOracle_pure]
  congr 1
  have hmap : ((qs a).map (fun w => [decide (w ∈ oracleOf F)])).map
      (fun r => decide (r = [true])) =
      (List.range (s.eval a.1.1 + 1)).map (countPref decTQBF cand s a).testBit := by
    simp only [qs, List.map_map, Function.comp_def]
    refine List.map_congr_left fun j _ => ?_
    simp only [false_cons_mem_oracleOf, List.cons.injEq, and_true, decide_eq_true_eq]
    rw [Bool.eq_iff_iff, decide_eq_true_eq]
    have hiff := hred_iff (a, j)
    dsimp only [Set.mem_ofPred_eq, bitPred] at hiff
    exact hiff.symm
  rw [hmap]
  have hlt : countPref decTQBF cand s a < 2 ^ (s.eval a.1.1 + 1) := by
    dsimp only [countPref, acceptCount]
    calc (Finset.univ.filter _).card
        ≤ (Finset.univ : Finset (BitString (s.eval a.1.1 - a.1.2.2.length))).card :=
          Finset.card_filter_le _ _
      _ = 2 ^ (s.eval a.1.1 - a.1.2.2.length) := by
          simp [Fintype.card_pi, Fintype.card_bool]
      _ ≤ 2 ^ s.eval a.1.1 := Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)
      _ < 2 ^ (s.eval a.1.1 + 1) :=
          Nat.pow_lt_pow_right (by decide) (Nat.lt_add_one _)
  exact ofBits_range_testBit hlt

/-! ### Bit-by-bit oracle-PPT inverter -/

private noncomputable def exists_decTQBF :
    Σ' dec : List Bool → Bool,
      ComputableInPolySpace dec encBits encBool ∧ ∀ w, w ∈ encQBF '' TQBF ↔ dec w = true :=
  let h := image_TQBF_mem_PSPACE
  ⟨h.choose, h.choose_spec⟩

/-- `k`-step Markov iteration matching `OracleComp.iterate`. -/
@[expose] noncomputable def pmfIterate (k : ℕ) (step : List Bool → PMF (List Bool))
    (init : List Bool) : PMF (List Bool) :=
  match k with
  | 0 => PMF.pure init
  | k + 1 => (step init).bind (pmfIterate k step)

@[simp] theorem pmfIterate_zero (step : List Bool → PMF (List Bool)) (init : List Bool) :
    pmfIterate 0 step init = PMF.pure init := rfl

@[simp] theorem pmfIterate_succ (k : ℕ) (step : List Bool → PMF (List Bool)) (init : List Bool) :
    pmfIterate (k + 1) step init = (step init).bind (pmfIterate k step) := rfl

private theorem runWithLanguageOracle_iterate {O : Set (List Bool)}
    (k : ℕ) (progStep : List Bool → WordOracleComp Unit (List Bool))
    (pmfStep : List Bool → PMF (List Bool))
    (hstep : ∀ pref, runWithLanguageOracle O (progStep pref) = pmfStep pref)
    (init : List Bool) :
    runWithLanguageOracle O (OracleComp.iterate k progStep init) =
      pmfIterate k pmfStep init := by
  induction k generalizing init with
  | zero => exact runWithLanguageOracle_pure O init
  | succ k ih =>
    rw [OracleComp.iterate_succ_bind, runWithLanguageOracle_bind, hstep]
    simp only [pmfIterate]
    congr 1; funext x
    exact ih x

private abbrev InvCtx : Type := (ℕ × List Bool) × List (List Bool)
private abbrev InvLoopState : Type := InvCtx × List Bool
private abbrev encInvCtx : InvCtx ↪ List Bool :=
  encPair (encPair encUnary encBits) (encList encBits)
private abbrev encInvLoop : InvLoopState ↪ List Bool := encPair encInvCtx encBits
private abbrev encStage2 : (InvLoopState × ℕ) × ℕ ↪ List Bool :=
  encPair (encPair encInvLoop encNat) encNat

private theorem invStepFin_pt (s : Polynomial ℕ) :
    ComputableInPolyTime
      (fun r : ((InvLoopState × ℕ) × ℕ) × List Bool =>
        r.1.1.1.2 ++ [decide (0 < r.1.1.2 + r.1.2 ∧
          Cslib.BitString.binaryValue r.2 * (r.1.1.2 + r.1.2) <
            r.1.2 * 2 ^ (s.eval r.1.1.1.1.1.1 + r.1.1.1.1.1.1 + 5))])
      (encPair encStage2 encBits) encBits := by
  have hr1 := ComputableInPolyTime.fst encStage2 encBits
  have hn : ComputableInPolyTime
      (fun r : ((InvLoopState × ℕ) × ℕ) × List Bool => r.1.1.1.1.1.1)
      (encPair encStage2 encBits) encUnary :=
    (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp
      ((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp
        ((ComputableInPolyTime.fst _ _).comp hr1))))
  have hpref : ComputableInPolyTime
      (fun r : ((InvLoopState × ℕ) × ℕ) × List Bool => r.1.1.1.2)
      (encPair encStage2 encBits) encBits :=
    (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp
      ((ComputableInPolyTime.fst _ _).comp hr1))
  have hc0' : ComputableInPolyTime
      (fun r : ((InvLoopState × ℕ) × ℕ) × List Bool => r.1.1.2)
      (encPair encStage2 encBits) encNat :=
    (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp hr1)
  have hc1' : ComputableInPolyTime
      (fun r : ((InvLoopState × ℕ) × ℕ) × List Bool => r.1.2)
      (encPair encStage2 encBits) encNat :=
    (ComputableInPolyTime.snd _ _).comp hr1
  have hu : ComputableInPolyTime
      (fun r : ((InvLoopState × ℕ) × ℕ) × List Bool => Cslib.BitString.binaryValue r.2)
      (encPair encStage2 encBits) encNat :=
    ComputableInPolyTime.bitsBinaryValue.comp (ComputableInPolyTime.snd _ _)
  have hsum : ComputableInPolyTime
      (fun r : ((InvLoopState × ℕ) × ℕ) × List Bool => r.1.1.2 + r.1.2)
      (encPair encStage2 encBits) encNat :=
    ComputableInPolyTime.binary_add' hc0' hc1'
  have hpos : ComputableInPolyTime
      (fun r : ((InvLoopState × ℕ) × ℕ) × List Bool => decide (0 < r.1.1.2 + r.1.2))
      (encPair encStage2 encBits) encBool :=
    ComputableInPolyTime.binary_lt' (ComputableInPolyTime.const 0) hsum
  have hK : ComputableInPolyTime
      (fun r : ((InvLoopState × ℕ) × ℕ) × List Bool =>
        s.eval r.1.1.1.1.1.1 + r.1.1.1.1.1.1 + 5)
      (encPair encStage2 encBits) encUnary :=
    ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_add' ((ComputableInPolyTime.unary_eval s).comp hn) hn)
      (ComputableInPolyTime.const 5)
  have htwoPow : ComputableInPolyTime
      (fun r : ((InvLoopState × ℕ) × ℕ) × List Bool =>
        2 ^ (s.eval r.1.1.1.1.1.1 + r.1.1.1.1.1.1 + 5))
      (encPair encStage2 encBits) encNat :=
    ComputableInPolyTime.binary_two_pow.comp hK
  have hcmp : ComputableInPolyTime
      (fun r : ((InvLoopState × ℕ) × ℕ) × List Bool =>
        decide (Cslib.BitString.binaryValue r.2 * (r.1.1.2 + r.1.2) <
          r.1.2 * 2 ^ (s.eval r.1.1.1.1.1.1 + r.1.1.1.1.1.1 + 5)))
      (encPair encStage2 encBits) encBool :=
    ComputableInPolyTime.binary_lt'
      (ComputableInPolyTime.binary_mul' hu hsum)
      (ComputableInPolyTime.binary_mul' hc1' htwoPow)
  have hconj := (ComputableInPolyTime.of_finite (encOut := encBool)
    fun q : Bool × Bool => q.1 && q.2).comp (hpos.prod hcmp)
  have hbit : ComputableInPolyTime
      (fun r : ((InvLoopState × ℕ) × ℕ) × List Bool =>
        decide (0 < r.1.1.2 + r.1.2 ∧
          Cslib.BitString.binaryValue r.2 * (r.1.1.2 + r.1.2) <
            r.1.2 * 2 ^ (s.eval r.1.1.1.1.1.1 + r.1.1.1.1.1.1 + 5)))
      (encPair encStage2 encBits) encBool :=
    hconj.of_enc_eq fun r => congrArg encBool (Bool.decide_and _ _).symm
  have hsing : ComputableInPolyTime
      (fun r : ((InvLoopState × ℕ) × ℕ) × List Bool =>
        [decide (0 < r.1.1.2 + r.1.2 ∧
          Cslib.BitString.binaryValue r.2 * (r.1.1.2 + r.1.2) <
            r.1.2 * 2 ^ (s.eval r.1.1.1.1.1.1 + r.1.1.1.1.1.1 + 5))])
      (encPair encStage2 encBits) encBits :=
    (ComputableInPolyTime.of_eq (encIn := encBool) (encOut := encBits) fun _ => rfl).comp hbit
  exact ComputableInPolyTime.bitsAppend hpref hsing

private theorem isOraclePPTOn_invStep (s : Polynomial ℕ)
    (cProg : (ℕ × List Bool × List Bool) × List (List Bool) → WordOracleComp Unit ℕ)
    (hcProg_ppt : IsOraclePPTOn encCountArg encNat cProg) :
    IsOraclePPTOn encInvLoop encBits (fun pair : InvCtx × List Bool =>
      cProg ((pair.1.1.1, pair.1.1.2, pair.2 ++ [false]), pair.1.2) >>= fun c0 =>
      cProg ((pair.1.1.1, pair.1.1.2, pair.2 ++ [true]), pair.1.2) >>= fun c1 =>
      (fun uBits => pair.2 ++ [decide (0 < c0 + c1 ∧
          Cslib.BitString.binaryValue uBits * (c0 + c1) <
            c1 * 2 ^ (s.eval pair.1.1.1 + pair.1.1.1 + 5))]) <$>
        ProbOracleComp.sample (BitString.sampleList (s.eval pair.1.1.1 + pair.1.1.1 + 5))) := by
  have harg : ∀ b : Bool,
      ComputableInPolyTime
        (fun a : InvLoopState => ((a.1.1.1, a.1.1.2, a.2 ++ [b]), a.1.2))
        encInvLoop encCountArg := by
    intro b
    have hn : ComputableInPolyTime (fun a : InvLoopState => a.1.1.1) encInvLoop encUnary :=
      (ComputableInPolyTime.fst _ _).comp
        ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
    have hy : ComputableInPolyTime (fun a : InvLoopState => a.1.1.2) encInvLoop encBits :=
      (ComputableInPolyTime.snd _ _).comp
        ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
    have hpref : ComputableInPolyTime (fun a : InvLoopState => a.2 ++ [b]) encInvLoop encBits :=
      ComputableInPolyTime.bitsAppend (ComputableInPolyTime.snd _ _)
        (ComputableInPolyTime.const [b])
    have htab : ComputableInPolyTime (fun a : InvLoopState => a.1.2)
        encInvLoop (encList encBits) :=
      (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
    exact (hn.prod (hy.prod hpref)).prod htab
  have hc0 : IsOraclePPTOn encInvLoop encNat
      (fun a => cProg ((a.1.1.1, a.1.1.2, a.2 ++ [false]), a.1.2)) :=
    hcProg_ppt.preprocess (harg false)
  have hc1 : IsOraclePPTOn (encPair encInvLoop encNat) encNat
      (fun q => cProg ((q.1.1.1.1, q.1.1.1.2, q.1.2 ++ [true]), q.1.1.2)) :=
    hcProg_ppt.preprocess ((harg true).comp (ComputableInPolyTime.fst _ _))
  have hK : ComputableInPolyTime
      (fun q : (InvLoopState × ℕ) × ℕ => s.eval q.1.1.1.1.1 + q.1.1.1.1.1 + 5)
      encStage2 encUnary := by
    have hn : ComputableInPolyTime
        (fun q : (InvLoopState × ℕ) × ℕ => q.1.1.1.1.1) encStage2 encUnary :=
      (ComputableInPolyTime.fst _ _).comp
        ((ComputableInPolyTime.fst _ _).comp
          ((ComputableInPolyTime.fst _ _).comp
            ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))))
    exact ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_add' ((ComputableInPolyTime.unary_eval s).comp hn) hn)
      (ComputableInPolyTime.const 5)
  have huBits : IsOraclePPTOn encStage2 encBits
      (fun q => ProbOracleComp.sample
        (BitString.sampleList (s.eval q.1.1.1.1.1 + q.1.1.1.1.1 + 5))) :=
    IsPPTOn.isOraclePPTOn (Operation := Unit) (ComputableInPolyTime.sampleList hK)
  exact hc0.bind_with (hc1.bind_with (huBits.map_with (invStepFin_pt s)))

theorem exists_relInverter_aux (D : ℕ) (cand : AdvCandidate) (s : Polynomial ℕ) :
    ∃ A : ℕ × List Bool → WordOracleComp Unit (List Bool),
      IsOraclePPTOn (encPair encUnary encBits) encBits A ∧
      ∃ decTQBF : List Bool → Bool,
        (∀ w, w ∈ encQBF '' TQBF ↔ decTQBF w = true) ∧
        ∀ (F : Set (List Bool)) (n : ℕ) (y : List Bool),
          let cPref (pref : List Bool) :=
            countPref decTQBF cand s ((n, y, pref), tableOfSet F D n)
          let K := s.eval n + n + 5
          let step (pref : List Bool) : PMF (List Bool) :=
            (BitString.uniformList K).map fun uBits =>
              let c0 := cPref (pref ++ [false])
              let c1 := cPref (pref ++ [true])
              let u := Cslib.BitString.binaryValue uBits
              pref ++ [decide (0 < c0 + c1 ∧ u * (c0 + c1) < c1 * 2 ^ K)]
          runWithLanguageOracle (oracleOf F) (A (n, y)) =
            pmfIterate (s.eval n) step [] := by
  let decTQBF := exists_decTQBF.1
  have hdec : ComputableInPolySpace decTQBF encBits encBool := exists_decTQBF.2.1
  have hTQBF : ∀ w, w ∈ encQBF '' TQBF ↔ decTQBF w = true := exists_decTQBF.2.2
  obtain ⟨cProg, hcProg_ppt, hcProg_eval⟩ := exists_countPrefProg decTQBF hdec cand s
  let stepAlg (ctx : InvCtx) (pref : List Bool) : WordOracleComp Unit (List Bool) := do
    let c0 ← cProg ((ctx.1.1, ctx.1.2, pref ++ [false]), ctx.2)
    let c1 ← cProg ((ctx.1.1, ctx.1.2, pref ++ [true]), ctx.2)
    (fun uBits => pref ++ [decide (0 < c0 + c1 ∧
        Cslib.BitString.binaryValue uBits * (c0 + c1) <
          c1 * 2 ^ (s.eval ctx.1.1 + ctx.1.1 + 5))]) <$>
      ProbOracleComp.sample (BitString.sampleList (s.eval ctx.1.1 + ctx.1.1 + 5))
  let A (p : ℕ × List Bool) : WordOracleComp Unit (List Bool) := do
    let F_table ← tableBuilder D p
    OracleComp.iterate (s.eval p.1) (stepAlg (p, F_table)) []
  have hstep_ppt : IsOraclePPTOn encInvLoop encBits (fun pair => stepAlg pair.1 pair.2) :=
    isOraclePPTOn_invStep s cProg hcProg_ppt
  have hloop_ppt : IsOraclePPTOn encInvCtx encBits
      (fun ctx => OracleComp.iterate (s.eval ctx.1.1) (stepAlg ctx) []) := by
    have hcount : ComputableInPolyTime (fun ctx : InvCtx => s.eval ctx.1.1) encInvCtx encUnary :=
      (ComputableInPolyTime.unary_eval s).comp
        ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
    refine IsOraclePPTOn.iterateWith_of_bounded_growth hcount (ComputableInPolyTime.const [])
      hstep_ppt (PolyBounded.const 1) fun ctx pref next hnext => ?_
    dsimp only [stepAlg] at hnext
    simp only [OracleComp.support, OracleComp.mem_supportWith_bind_iff,
      OracleComp.mem_supportWith_map_iff] at hnext
    rcases hnext with ⟨c0, -, c1, -, uBits, -, rfl⟩
    simp only [encBits_apply, List.length_append, List.length_singleton, le_refl]
  have hA_ppt : IsOraclePPTOn (encPair encUnary encBits) encBits A :=
    (isOraclePPTOn_tableBuilder D).bind_with hloop_ppt
  refine ⟨A, hA_ppt, decTQBF, hTQBF, fun F n y => ?_⟩
  dsimp only [A]
  rw [runWithLanguageOracle_bind, runWithLanguageOracle_tableBuilder, PMF.pure_bind]
  refine runWithLanguageOracle_iterate (s.eval n) (stepAlg ((n, y), tableOfSet F D n)) _
    (fun pref => ?_) []
  dsimp only [stepAlg]
  rw [runWithLanguageOracle_bind, hcProg_eval, PMF.pure_bind,
    runWithLanguageOracle_bind, hcProg_eval, PMF.pure_bind,
    ← bind_pure_comp, runWithLanguageOracle_bind, runWithLanguageOracle_sample,
    BitString.eval_sampleList]
  simp only [Function.comp_def, runWithLanguageOracle_pure, PMF.map]

end Papers.lipics_itcs_2021_29
