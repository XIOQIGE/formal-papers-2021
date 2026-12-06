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

public import Papers.lipics_itcs_2021_29.Defs
public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Computability.Complexity.Classes.Oracle.QueryBit
public import CslibFrontier.Computability.Complexity.Classes.Oracle.TQBF
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.CoinTape
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.Replay.Deterministic
public import CslibFrontier.Languages.Probabilistic.QueriesWith

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import CslibFrontier.Computability.Probabilistic.Oracle.Replay
import CslibFrontier.Computability.Probabilistic.Oracle.Traverse
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Oracle Separation Infrastructure for Theorem 12

This module sets up the oracle encoding, the relativized auxiliary-input function `relAIOWF`,
the countable candidate types (`AdvCandidate` and `OWFCandidate`), and the Half 2 probabilistic
stage-selection bound (`exists_z_avoid_owfs`) for Theorem 12:

* `oracleOf`: disjointly combines `encQBF '' TQBF` on `false`-prefixed words and a set `F` on
  `true`-prefixed words.
* `permEntry`, `permQuery`, `stageSlice`: fixed-length (`3 * m`) injective encoding of a
  permutation `π : Equiv.Perm (BitString m)` at secret auxiliary input `z : BitString m`.
* `relAIOWF`: the relativized auxiliary-input function querying `permQuery z x i` for
  `i ∈ List.range z.length`.
* `AdvCandidate` & `exists_advCandidate_of_isOraclePPTOn`: saved-coin normal form for oracle-PPT
  adversaries.
* `OWFCandidate` & `exists_z_avoid_owfs`: probabilistic-method selection of `z : BitString m`
  rarely queried by all earlier candidate OWF machines at all lengths below the logarithmic cutoff.
-/

public section

namespace Papers.lipics_itcs_2021_29

open Finset Cslib Cslib.Complexity Cslib.BitString Cslib.Probability
open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapePTM

/-! ### Oracle slice encoding and permutation entries -/

/-- Combine the `PSPACE`-complete language `encQBF '' TQBF` (on `false`-prefixed words) with a
custom oracle set `F` (on `true`-prefixed words). -/
@[expose] def oracleOf (F : Set (List Bool)) : Set (List Bool) :=
  {w | match w with
    | false :: w' => w' ∈ encQBF '' TQBF
    | true :: w' => w' ∈ F
    | [] => False}

theorem oracleOf_eq (F : Set (List Bool)) :
    oracleOf F = {w | match w with
      | false :: w' => w' ∈ encQBF '' TQBF
      | true :: w' => w' ∈ F
      | [] => False} := rfl

@[simp] theorem false_cons_mem_oracleOf (F : Set (List Bool)) (w : List Bool) :
    (false :: w) ∈ oracleOf F ↔ w ∈ encQBF '' TQBF := Iff.rfl

@[simp] theorem true_cons_mem_oracleOf (F : Set (List Bool)) (w : List Bool) :
    (true :: w) ∈ oracleOf F ↔ w ∈ F := Iff.rfl

@[simp] theorem nil_notMem_oracleOf (F : Set (List Bool)) :
    [] ∉ oracleOf F := fun h => h

/-- Fixed-length payload encoding `(z, x, i)` inside the `true`-slice of the oracle.
When `z.length = m`, `x.length = m`, and `i ≤ m`, the encoding has exact length `3 * m`. -/
@[expose] def permEntry (z x : List Bool) (i : ℕ) : List Bool :=
  z ++ x ++ List.replicate i true ++ List.replicate (z.length - i) false

theorem permEntry_eq (z x : List Bool) (i : ℕ) :
    permEntry z x i = z ++ x ++ List.replicate i true ++ List.replicate (z.length - i) false := rfl

/-- Full `true`-tagged oracle query for the `i`-th output bit of `f_z(x)`. -/
@[expose] def permQuery (z x : List Bool) (i : ℕ) : List Bool :=
  true :: permEntry z x i

theorem permQuery_eq (z x : List Bool) (i : ℕ) :
    permQuery z x i = true :: permEntry z x i := rfl

theorem length_permEntry {z x : List Bool} {i : ℕ} (hx : x.length = z.length) (hi : i ≤ z.length) :
    (permEntry z x i).length = 3 * z.length := by
  simp only [permEntry, List.length_append, List.length_replicate]
  omega

theorem permEntry_take_z {z x : List Bool} {i : ℕ} :
    (permEntry z x i).take z.length = z := by
  simp only [permEntry, List.append_assoc]
  rw [List.take_append_of_le_length le_rfl, List.take_length]

theorem permEntry_injective {z₁ x₁ z₂ x₂ : List Bool} {i₁ i₂ : ℕ}
    (hlen : z₁.length = z₂.length) (hx₁ : x₁.length = z₁.length) (hx₂ : x₂.length = z₂.length)
    (_hi₁ : i₁ ≤ z₁.length) (_hi₂ : i₂ ≤ z₂.length)
    (heq : permEntry z₁ x₁ i₁ = permEntry z₂ x₂ i₂) :
    z₁ = z₂ ∧ x₁ = x₂ ∧ i₁ = i₂ := by
  have hz : z₁ = z₂ := by
    have h1 := congrArg (List.take z₁.length) heq
    rw [permEntry_take_z, hlen, permEntry_take_z] at h1
    exact h1
  subst hz
  have hrest : x₁ ++ List.replicate i₁ true ++ List.replicate (z₁.length - i₁) false =
      x₂ ++ List.replicate i₂ true ++ List.replicate (z₁.length - i₂) false := by
    simp only [permEntry, List.append_assoc] at heq
    have := List.append_cancel_left heq
    simpa only [List.append_assoc] using this
  have hx : x₁ = x₂ := by
    have h1 := congrArg (List.take z₁.length) hrest
    simp only [List.append_assoc] at h1
    have hL : (x₁ ++ (List.replicate i₁ true ++ List.replicate (z₁.length - i₁) false)).take
        z₁.length = x₁ := by
      rw [List.take_append_of_le_length hx₁.symm.le, ← hx₁, List.take_length]
    have hR : (x₂ ++ (List.replicate i₂ true ++ List.replicate (z₁.length - i₂) false)).take
        z₁.length = x₂ := by
      rw [List.take_append_of_le_length hx₂.symm.le, ← hx₂, List.take_length]
    exact hL.symm.trans (h1.trans hR)
  subst hx
  have htail : List.replicate i₁ true ++ List.replicate (z₁.length - i₁) false =
      List.replicate i₂ true ++ List.replicate (z₁.length - i₂) false := by
    simp only [List.append_assoc] at hrest
    exact List.append_cancel_left hrest
  have hi : i₁ = i₂ := by
    have hc := congrArg (List.count true) htail
    simp only [List.count_append, List.count_replicate] at hc
    simpa using hc
  exact ⟨rfl, rfl, hi⟩

theorem permQuery_pt :
    ComputableInPolyTime (fun p : (List Bool × List Bool) × ℕ => permQuery p.1.1 p.1.2 p.2)
      (encPair (encPair encBits encBits) encUnary) encBits := by
  unfold permQuery permEntry
  have hz : ComputableInPolyTime (fun p : (List Bool × List Bool) × ℕ => p.1.1)
      (encPair (encPair encBits encBits) encUnary) encBits :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
  have hx : ComputableInPolyTime (fun p : (List Bool × List Bool) × ℕ => p.1.2)
      (encPair (encPair encBits encBits) encUnary) encBits :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
  have hi : ComputableInPolyTime (fun p : (List Bool × List Bool) × ℕ => p.2)
      (encPair (encPair encBits encBits) encUnary) encUnary :=
    ComputableInPolyTime.snd _ _
  have hzlen : ComputableInPolyTime (fun p : (List Bool × List Bool) × ℕ => p.1.1.length)
      (encPair (encPair encBits encBits) encUnary) encUnary :=
    ComputableInPolyTime.length_bits.comp hz
  have hsub : ComputableInPolyTime (fun p : (List Bool × List Bool) × ℕ => p.1.1.length - p.2)
      (encPair (encPair encBits encBits) encUnary) encUnary :=
    ComputableInPolyTime.unary_sub.comp (hzlen.prod hi)
  have hrepT : ComputableInPolyTime (fun p : (List Bool × List Bool) × ℕ =>
      List.replicate p.2 true)
      (encPair (encPair encBits encBits) encUnary) encBits :=
    (ComputableInPolyTime.bitsReplicate true).comp hi
  have hrepF : ComputableInPolyTime (fun p : (List Bool × List Bool) × ℕ =>
      List.replicate (p.1.1.length - p.2) false)
      (encPair (encPair encBits encBits) encUnary) encBits :=
    (ComputableInPolyTime.bitsReplicate false).comp hsub
  have hbody := ((hz.bitsAppend hx).bitsAppend hrepT).bitsAppend hrepF
  have hcons : ComputableInPolyTime (fun w : List Bool => true :: w) encBits encBits :=
    ComputableInPolyTime.bitsAppend (ComputableInPolyTime.const [true]) ComputableInPolyTime.id'
  exact hcons.comp hbody

/-- The stage-`m` slice encoding a permutation `π : Equiv.Perm (BitString m)` at secret auxiliary
input `z : BitString m`. -/
@[expose] def stageSlice (m : ℕ) (z : BitString m) (π : Equiv.Perm (BitString m)) :
    Set (List Bool) :=
  {w | ∃ (x : BitString m) (i : Fin m),
    π x i = true ∧ w = permEntry (List.ofFn z) (List.ofFn x) i.val}

theorem length_of_mem_stageSlice {m : ℕ} {z : BitString m} {π : Equiv.Perm (BitString m)}
    {w : List Bool} (hw : w ∈ stageSlice m z π) : w.length = 3 * m := by
  rcases hw with ⟨x, i, -, rfl⟩
  simpa [List.length_ofFn] using
    length_permEntry (z := List.ofFn z) (x := List.ofFn x) (i := i.val)
      (by simp) (by simp [i.isLt.le])

theorem take_of_mem_stageSlice {m : ℕ} {z : BitString m} {π : Equiv.Perm (BitString m)}
    {w : List Bool} (hw : w ∈ stageSlice m z π) : w.take m = List.ofFn z := by
  rcases hw with ⟨x, i, -, rfl⟩
  simpa [List.length_ofFn] using permEntry_take_z (z := List.ofFn z) (x := List.ofFn x) (i := i.val)

theorem permEntry_mem_stageSlice_iff {m : ℕ} {z : BitString m} {π : Equiv.Perm (BitString m)}
    (x : BitString m) (i : Fin m) :
    permEntry (List.ofFn z) (List.ofFn x) i.val ∈ stageSlice m z π ↔ π x i = true := by
  constructor
  · rintro ⟨x', i', hπ, heq⟩
    obtain ⟨-, hx, hi⟩ := permEntry_injective (by simp) (by simp) (by simp)
      (by simp [i.isLt.le]) (by simp [i'.isLt.le]) heq
    have hx' : x = x' := by
      ext j
      have := congrArg (fun l => l[j.val]?) hx
      simpa [j.isLt] using this
    have hi' : i = i' := Fin.ext hi
    rwa [hx', hi']
  · intro hπ
    exact ⟨x, i, hπ, rfl⟩

theorem mem_stageSlice_iff_of_swap {m : ℕ} {z : BitString m} {π : Equiv.Perm (BitString m)}
    {u v : BitString m} {w : List Bool}
    (hu : ∀ i : Fin m, w ≠ permEntry (List.ofFn z) (List.ofFn u) i.val)
    (hv : ∀ i : Fin m, w ≠ permEntry (List.ofFn z) (List.ofFn v) i.val) :
    w ∈ stageSlice m z (π * Equiv.swap u v) ↔ w ∈ stageSlice m z π := by
  constructor <;> rintro ⟨x, i, hπ, rfl⟩
  · have hxu : x ≠ u := fun h => hu i (h ▸ rfl)
    have hxv : x ≠ v := fun h => hv i (h ▸ rfl)
    refine ⟨x, i, ?_, rfl⟩
    simpa [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hxu hxv] using hπ
  · have hxu : x ≠ u := fun h => hu i (h ▸ rfl)
    have hxv : x ≠ v := fun h => hv i (h ▸ rfl)
    refine ⟨x, i, ?_, rfl⟩
    simpa [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hxu hxv] using hπ

/-! ### The relativized auxiliary-input function `relAIOWF` -/

/-- Deterministic oracle program computing `(relAIOWF F).eval z x`. -/
@[expose] def relAIOWFProg (p : List Bool × List Bool) : WordQueryComp Unit (List Bool) :=
  (List.range p.1.length).mapM fun i => queryBit (permQuery p.1 p.2 i)

private theorem interpret_relAIOWFProg (O : Set (List Bool)) (z x : List Bool) :
    OracleComp.interpret (m := Id) (languageOracle O) (relAIOWFProg (z, x)) =
      (List.range z.length).map fun i => by
        classical exact decide (permQuery z x i ∈ O) := by
  classical
  have hgen : ∀ l : List ℕ,
      OracleComp.interpret (m := Id) (languageOracle O)
        (l.mapM fun i => queryBit (permQuery z x i)) =
      l.map fun i => decide (permQuery z x i ∈ O) := by
    intro l
    induction l with
    | nil => rfl
    | cons a l ih =>
      simp only [List.mapM_cons, bind_pure_comp, OracleComp.interpret_bind,
        OracleComp.interpret_map, interpret_queryBit, ih, List.map_cons]
      rfl
  simpa only [relAIOWFProg] using hgen (List.range z.length)

private theorem isOraclePPTOn_relAIOWFProg :
    IsOraclePPTOn (encPair encBits encBits) encBits
      (fun p => OracleComp.interpret ProbOracleComp.query (relAIOWFProg p)) := by
  have hlist : ComputableInPolyTime
      (fun p : List Bool × List Bool => (List.range p.1.length).map (permQuery p.1 p.2))
      (encPair encBits encBits) (encList encBits) := by
    have hrange : ComputableInPolyTime (fun p : List Bool × List Bool => List.range p.1.length)
        (encPair encBits encBits) (encList encUnary) :=
      ComputableInPolyTime.range.comp
        (ComputableInPolyTime.length_bits.comp (ComputableInPolyTime.fst encBits encBits))
    exact ComputableInPolyTime.mapWith permQuery_pt ComputableInPolyTime.id' hrange
  have hmapM := IsOraclePPTOn.mapM_query_take (Operation := Unit) () hlist
    (ComputableInPolyTime.const 1)
  have hpost : ComputableInPolyTime
      (fun rs : List (List Bool) => rs.map (fun r => decide (r = [true])))
      (encList encBits) encBits := by
    have htest : ComputableInPolyTime (fun p : List (List Bool) × List Bool =>
        decide (p.2 = [true])) (encPair (encList encBits) encBits) encBool :=
      ComputableInPolyTime.decide_eq' (ComputableInPolyTime.snd _ _)
        (ComputableInPolyTime.const [true])
    exact ComputableInPolyTime.mapToBitsWithInput ComputableInPolyTime.id' htest
  have hcert := hmapM.map hpost
  refine hcert.congr fun p State oracle s => ?_
  have hprogEq : ∀ l : List ℕ,
      OracleComp.interpret ProbOracleComp.query
        (l.mapM fun i => queryBit (permQuery p.1 p.2 i)) =
      (fun rs : List (List Bool) => rs.map fun r => decide (r = [true])) <$>
        (l.map (permQuery p.1 p.2)).mapM
          (fun w => List.take 1 <$>
            ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool) ((), w)) := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.mapM_cons, List.map_cons, OracleComp.interpret_bind,
        OracleComp.interpret_pure, ih]
      simp only [queryBit, OracleComp.interpret_map, OracleComp.interpret_query,
        bind_pure_comp, map_bind, bind_map_left, Functor.map_map]
      rfl
  rw [relAIOWFProg, hprogEq]

/-- The relativized auxiliary-input function `f^O_z(x)` built from `oracleOf F`. -/
noncomputable def relAIOWF (F : Set (List Bool)) : RelAuxInputFunction (oracleOf F) where
  inputLen := id
  outputLen := id
  eval := fun z x => (List.range z.length).map fun i => by
    classical exact decide (permQuery z x i ∈ oracleOf F)
  polyTime := ⟨relAIOWFProg, isOraclePPTOn_relAIOWFProg,
    fun p => interpret_relAIOWFProg (oracleOf F) p.1 p.2⟩
  inputLen_poly := ComputableInPolyTime.id'
  outputLen_poly := ComputableInPolyTime.id'
  inputLen_polyRelated := ⟨1, 1, fun k => by simp⟩
  outputLen_polyRelated := ⟨1, 1, fun k => by simp⟩
  inputLen_mono := monotone_id
  outputLen_mono := monotone_id
  length_eval := fun z x _ => by simp

@[simp] theorem relAIOWF_inputLen (F : Set (List Bool)) (k : ℕ) :
    (relAIOWF F).inputLen k = k := by rfl

theorem relAIOWF_eval_eq_of_stageSlice {F : Set (List Bool)} {m : ℕ} {z : BitString m}
    {π : Equiv.Perm (BitString m)}
    (hF : ∀ w : List Bool, w.length = 3 * m → (w ∈ F ↔ w ∈ stageSlice m z π))
    (x : BitString m) :
    (relAIOWF F).eval (List.ofFn z) (List.ofFn x) = List.ofFn (π x) := by
  classical
  refine List.ext_getElem (by simp [relAIOWF]) fun i h1 h2 => ?_
  have hi : i < m := by simpa using h2
  simp only [relAIOWF, List.length_ofFn, List.getElem_map, List.getElem_range, List.getElem_ofFn,
    permQuery, true_cons_mem_oracleOf]
  have hlen : (permEntry (List.ofFn z) (List.ofFn x) i).length = 3 * m := by
    simpa [List.length_ofFn] using
      length_permEntry (z := List.ofFn z) (x := List.ofFn x) (i := i) (by simp) (by simp [hi.le])
  by_cases hπ : π x ⟨i, hi⟩ = true
  · have hmem : permEntry (List.ofFn z) (List.ofFn x) i ∈ F :=
      (hF _ hlen).mpr ((permEntry_mem_stageSlice_iff x ⟨i, hi⟩).mpr hπ)
    rw [decide_eq_true hmem, hπ]
  · have hnmem : permEntry (List.ofFn z) (List.ofFn x) i ∉ F := by
      intro hmem
      exact hπ ((permEntry_mem_stageSlice_iff x ⟨i, hi⟩).mp ((hF _ hlen).mp hmem))
    have hbf : π x ⟨i, hi⟩ = false := Bool.eq_false_iff.mpr hπ
    rw [decide_eq_false hnmem, hbf]

/-! ### Countable candidate machines and deterministic coin-fixed runs -/

/-- A candidate oracle-PPT machine with control states `Fin m` and clock `c * (n + 1) ^ d`. -/
abbrev AdvCandidate : Type := Σ k m : ℕ, MultiTapePTM k Bool (Fin m) Unit × ℕ × ℕ

/-- The clock `c * (n + 1) ^ d` of a candidate machine on encoded inputs of length `n`. -/
@[expose] def AdvCandidate.clock (cand : AdvCandidate) (n : ℕ) : ℕ :=
  cand.2.2.2.1 * (n + 1) ^ cand.2.2.2.2

theorem AdvCandidate.clock_eq (cand : AdvCandidate) (n : ℕ) :
    cand.clock n = cand.2.2.2.1 * (n + 1) ^ cand.2.2.2.2 := rfl

/-- Deterministic word-query program obtained by fixing the coin tape of `cand`. -/
@[expose] def AdvCandidate.detRunCoins (cand : AdvCandidate) (coins input : List Bool) :
    WordQueryComp Unit (List Bool) :=
  cand.2.2.1.runCoins
    (fun op word => OracleComp.query (spec := fun _ : Unit × List Bool => List Bool) (op, word))
    coins input

/-- Deterministic word-query program obtained by fixing all coins of `cand` to `false`. -/
@[expose] def AdvCandidate.detRunFalse (cand : AdvCandidate) (fuel : ℕ) (input : List Bool) :
    WordQueryComp Unit (List Bool) :=
  cand.2.2.1.run (pure false)
    (fun op word => OracleComp.query (spec := fun _ : Unit × List Bool => List Bool) (op, word))
    fuel input

theorem AdvCandidate.detRunFalse_eq (cand : AdvCandidate) (fuel : ℕ) (input : List Bool) :
    cand.detRunFalse fuel input =
      cand.2.2.1.run (pure false)
        (fun op word => OracleComp.query (spec := fun _ : Unit × List Bool => List Bool) (op, word))
        fuel input := rfl

theorem detRunCoins_queries_bound {k : ℕ} {State : Type}
    (machine : MultiTapePTM k Bool State Unit) (answer : Unit × List Bool → List Bool)
    (coins : List Bool) {inp : List Bool} (cfg : MultiTapeMachine.Config k Bool State Unit inp)
    (bound : ℕ) (hbuf : (cfg.channels ()).queryBuffer.length ≤ bound) :
    let qfn : Unit → List Bool → WordQueryComp Unit (List Bool) :=
      fun op w => OracleComp.query (spec := fun _ : Unit × List Bool => List Bool) (op, w)
    let prog := machine.runConfigFromCoins qfn coins cfg
    (OracleComp.queriesWith answer prog).length ≤ coins.length ∧
      ∀ q ∈ OracleComp.queriesWith answer prog, q.2.length ≤ bound + coins.length := by
  let qfn : Unit → List Bool → WordQueryComp Unit (List Bool) :=
    fun op w => OracleComp.query (spec := fun _ : Unit × List Bool => List Bool) (op, w)
  induction coins generalizing cfg bound with
  | nil =>
    simp [MultiTapePTM.runConfigFromCoins]
  | cons bit coins ih =>
    simp only [MultiTapePTM.runConfigFromCoins_cons, OracleComp.queriesWith_bind,
      List.length_append, List.length_cons, List.mem_append]
    cases hs : cfg.tapes.state with
    | none =>
      have h1 : machine.runConfigFrom (pure bit) qfn 1 cfg = pure cfg := by
        simp [MultiTapePTM.runConfigFrom, MultiTapeMachine.runConfigFrom, hs]
      rw [h1]
      simp only [OracleComp.queriesWith_pure, List.length_nil, zero_add, List.not_mem_nil,
        false_or]
      obtain ⟨hl, hq⟩ := ih cfg bound hbuf
      exact ⟨hl.trans (Nat.le_succ _), fun q hqm => (hq q hqm).trans (by omega)⟩
    | some st =>
      have h1 : machine.runConfigFrom (pure bit) qfn 1 cfg =
          match machine.tr st cfg.tapes.inputSymbol cfg.tapes.workTapeSymbols
              cfg.answerSymbols bit with
          | .step action symbol move => pure (cfg.step action symbol move)
          | .query op next =>
            qfn op (cfg.channels op).queryBuffer >>= fun ans =>
              pure (cfg.receive op next ans) := by
        simp only [MultiTapePTM.runConfigFrom, MultiTapeMachine.runConfigFrom, hs, map_pure,
          pure_bind]
        cases machine.tr st cfg.tapes.inputSymbol cfg.tapes.workTapeSymbols cfg.answerSymbols bit
          with
        | step action symbol move => simp
        | query op next => rfl
      rw [h1]
      cases htr : machine.tr st cfg.tapes.inputSymbol cfg.tapes.workTapeSymbols
          cfg.answerSymbols bit with
      | step action symbol move =>
        simp only [OracleComp.queriesWith_pure, List.length_nil, zero_add, List.not_mem_nil,
          false_or, OracleComp.interpret_pure]
        have hbuf' : ((cfg.step action symbol move).channels ()).queryBuffer.length ≤
            bound + 1 := by
          simpa only [MultiTapeMachine.Config.step, List.length_append] using
            Nat.add_le_add hbuf (symbol ()).length_toList_le
        obtain ⟨hl, hq⟩ := ih (cfg.step action symbol move) (bound + 1) hbuf'
        exact ⟨hl.trans (Nat.le_succ _), fun q hqm => (hq q hqm).trans (by omega)⟩
      | query op next =>
        cases op
        simp only [qfn, OracleComp.queriesWith_query_bind, List.length_cons,
          OracleComp.interpret_id_query_bind, List.mem_cons]
        have hqnil : OracleComp.queriesWith answer
            (pure (cfg.receive () next (answer ((), (cfg.channels ()).queryBuffer)))) = [] := by
          simp
        have hipure : OracleComp.interpret (m := Id) answer
            (pure (cfg.receive () next (answer ((), (cfg.channels ()).queryBuffer)))) =
            cfg.receive () next (answer ((), (cfg.channels ()).queryBuffer)) := rfl
        rw [hqnil, hipure]
        simp only [List.length_nil, List.not_mem_nil, or_false]
        have hbuf' : ((cfg.receive () next (answer ((), (cfg.channels ()).queryBuffer))).channels
            ()).queryBuffer.length ≤ bound := by
          simp [MultiTapeMachine.Config.receive]
        obtain ⟨hl, hq⟩ := ih _ bound hbuf'
        refine ⟨by omega, fun q hqm => ?_⟩
        rcases hqm with rfl | hqm
        · exact hbuf.trans (by omega)
        · exact (hq q hqm).trans (by omega)

theorem AdvCandidate.queries_bound_detRunCoins (cand : AdvCandidate)
    (answer : Unit × List Bool → List Bool) (coins input : List Bool) :
    (OracleComp.queriesWith answer (cand.detRunCoins coins input)).length ≤ coins.length ∧
      ∀ q ∈ OracleComp.queriesWith answer (cand.detRunCoins coins input),
        q.2.length ≤ coins.length := by
  have h := detRunCoins_queries_bound cand.2.2.1 answer coins
    (MultiTapeMachine.initialConfig cand.2.2.1 input) 0
    (by simp [MultiTapeMachine.initialConfig])
  simpa only [detRunCoins, MultiTapePTM.runCoins, MultiTapePTM.runFromCoins,
    OracleComp.queriesWith_map, zero_add] using h

theorem AdvCandidate.queries_bound_detRunFalse (cand : AdvCandidate)
    (answer : Unit × List Bool → List Bool) (fuel : ℕ) (input : List Bool) :
    (OracleComp.queriesWith answer (cand.detRunFalse fuel input)).length ≤ fuel ∧
      ∀ q ∈ OracleComp.queriesWith answer (cand.detRunFalse fuel input), q.2.length ≤ fuel := by
  let qfn : Unit → List Bool → WordQueryComp Unit (List Bool) :=
    fun op w => OracleComp.query (spec := fun _ : Unit × List Bool => List Bool) (op, w)
  have hcoin : ∀ (cfg : MultiTapeMachine.Config cand.1 Bool (Fin cand.2.1) Unit input) (n : ℕ),
      cand.2.2.1.runConfigFrom (pure false) qfn n cfg =
      cand.2.2.1.runConfigFromCoins qfn (List.replicate n false) cfg := by
    intro cfg n
    induction n generalizing cfg with
    | zero => rfl
    | succ n ih =>
      rw [show n + 1 = 1 + n by omega, MultiTapePTM.runConfigFrom,
        MultiTapeMachine.runConfigFrom_add, Nat.add_comm 1 n, List.replicate_succ,
        MultiTapePTM.runConfigFromCoins_cons]
      change cand.2.2.1.runConfigFrom (pure false) qfn 1 cfg >>=
        cand.2.2.1.runConfigFrom (pure false) qfn n = _
      congr 1; funext cfg'
      exact ih cfg'
  have h := detRunCoins_queries_bound cand.2.2.1 answer (List.replicate fuel false)
    (MultiTapeMachine.initialConfig cand.2.2.1 input) 0
    (by simp [MultiTapeMachine.initialConfig])
  dsimp only [detRunFalse, MultiTapePTM.run, MultiTapePTM.runFrom]
  rw [show (OracleComp.queriesWith answer
      ((fun c : MultiTapeMachine.Config cand.1 Bool (Fin cand.2.1) Unit input =>
          c.tapes.output) <$>
        cand.2.2.1.runConfigFrom (pure false) qfn fuel
          (MultiTapeMachine.initialConfig cand.2.2.1 input))) =
      OracleComp.queriesWith answer
        ((fun c : MultiTapeMachine.Config cand.1 Bool (Fin cand.2.1) Unit input =>
            c.tapes.output) <$>
          cand.2.2.1.runConfigFromCoins qfn (List.replicate fuel false)
            (MultiTapeMachine.initialConfig cand.2.2.1 input)) by rw [hcoin]]
  simpa only [OracleComp.queriesWith_map, List.length_replicate, zero_add] using h

private theorem runWith_runCoins_eq_pure {k : ℕ} {State : Type}
    (machine : MultiTapePTM k Bool State Unit) (O : Set (List Bool))
    (coins input : List Bool) :
    let qP : Unit → List Bool → WordOracleComp Unit (List Bool) :=
      fun op w => ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool) (op, w)
    let qD : Unit → List Bool → WordQueryComp Unit (List Bool) :=
      fun op w => OracleComp.query (spec := fun _ : Unit × List Bool => List Bool) (op, w)
    (ProbOracleComp.runWith (fun q (_ : Unit) => PMF.pure (languageOracle O q, ()))
      (machine.runCoins qP coins input) ()).map Prod.fst =
    PMF.pure (OracleComp.interpret (m := Id) (languageOracle O)
      (machine.runCoins qD coins input)) := by
  let qP : Unit → List Bool → WordOracleComp Unit (List Bool) :=
    fun op w => ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool) (op, w)
  let qD : Unit → List Bool → WordQueryComp Unit (List Bool) :=
    fun op w => OracleComp.query (spec := fun _ : Unit × List Bool => List Bool) (op, w)
  have hstep : ∀ (cs : List Bool) (cfg : MultiTapeMachine.Config k Bool State Unit input),
      ProbOracleComp.runWith (fun q (_ : Unit) => PMF.pure (languageOracle O q, ()))
        (machine.runConfigFromCoins qP cs cfg) () =
      PMF.pure (OracleComp.interpret (m := Id) (languageOracle O)
        (machine.runConfigFromCoins qD cs cfg), ()) := by
    intro cs
    induction cs with
    | nil =>
      intro cfg
      rfl
    | cons bit cs ih =>
      intro cfg
      simp only [MultiTapePTM.runConfigFromCoins_cons, ProbOracleComp.runWith_bind,
        OracleComp.interpret_bind]
      cases hs : cfg.tapes.state with
      | none =>
        have hP : machine.runConfigFrom (pure bit) qP 1 cfg = pure cfg := by
          simp [MultiTapePTM.runConfigFrom, MultiTapeMachine.runConfigFrom, hs]
        have hD : machine.runConfigFrom (pure bit) qD 1 cfg = pure cfg := by
          simp [MultiTapePTM.runConfigFrom, MultiTapeMachine.runConfigFrom, hs]
        rw [hP, hD, ProbOracleComp.runWith_pure, PMF.pure_bind, OracleComp.interpret_pure]
        exact ih cfg
      | some st =>
        have hP : machine.runConfigFrom (pure bit) qP 1 cfg =
            match machine.tr st cfg.tapes.inputSymbol cfg.tapes.workTapeSymbols
                cfg.answerSymbols bit with
            | .step action symbol move => pure (cfg.step action symbol move)
            | .query op next =>
              qP op (cfg.channels op).queryBuffer >>= fun ans =>
                pure (cfg.receive op next ans) := by
          simp only [MultiTapePTM.runConfigFrom, MultiTapeMachine.runConfigFrom, hs, map_pure,
            pure_bind]
          cases machine.tr st cfg.tapes.inputSymbol cfg.tapes.workTapeSymbols cfg.answerSymbols bit
            with
          | step action symbol move => simp
          | query op next => rfl
        have hD : machine.runConfigFrom (pure bit) qD 1 cfg =
            match machine.tr st cfg.tapes.inputSymbol cfg.tapes.workTapeSymbols
                cfg.answerSymbols bit with
            | .step action symbol move => pure (cfg.step action symbol move)
            | .query op next =>
              qD op (cfg.channels op).queryBuffer >>= fun ans =>
                pure (cfg.receive op next ans) := by
          simp only [MultiTapePTM.runConfigFrom, MultiTapeMachine.runConfigFrom, hs, map_pure,
            pure_bind]
          cases machine.tr st cfg.tapes.inputSymbol cfg.tapes.workTapeSymbols cfg.answerSymbols bit
            with
          | step action symbol move => simp
          | query op next => rfl
        rw [hP, hD]
        cases machine.tr st cfg.tapes.inputSymbol cfg.tapes.workTapeSymbols cfg.answerSymbols bit
          with
        | step action symbol move =>
          simp only [ProbOracleComp.runWith_pure, PMF.pure_bind, OracleComp.interpret_pure]
          exact ih _
        | query op next =>
          simp only [qP, qD, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
            ProbOracleComp.runWith_pure, PMF.pure_bind, OracleComp.interpret_id_query_bind,
            OracleComp.interpret_pure]
          exact ih _
  have hst := hstep coins (machine.initialConfig input)
  dsimp only [MultiTapePTM.runCoins, MultiTapePTM.runFromCoins]
  rw [ProbOracleComp.runWith_map, OracleComp.interpret_map, hst]
  simp [PMF.map, PMF.pure_bind]
  rfl

private theorem runCoins_relabel {k : ℕ} {State State' : Type} (e : State ≃ State')
    (machine : MultiTapePTM k Bool State Unit) {Query : Type} {spec : OracleSpec.{0, 0} Query}
    (query : Unit → List Bool → OracleComp spec (List Bool))
    (coins input : List Bool) :
    (machine.relabel e).runCoins query coins input = machine.runCoins query coins input := by
  have hgen : ∀ (cs : List Bool) (cfg : MultiTapeMachine.Config k Bool State Unit input),
      (machine.relabel e).runConfigFromCoins query cs (cfg.mapState e) =
        MultiTapeMachine.Config.mapState e <$> machine.runConfigFromCoins query cs cfg := by
    intro cs
    induction cs with
    | nil => intro cfg; simp [MultiTapePTM.runConfigFromCoins]
    | cons bit cs ih =>
      intro cfg
      simp only [MultiTapePTM.runConfigFromCoins_cons, MultiTapePTM.runConfigFrom_relabel,
        bind_map_left, map_bind]
      congr 1; funext cfg'
      exact ih cfg'
  simp only [MultiTapePTM.runCoins, MultiTapePTM.runFromCoins, MultiTapePTM.initialConfig_relabel,
    hgen, Functor.map_map, MultiTapeMachine.Config.mapState_tapes_output]

/-- Every oracle-PPT adversary `A` on `encPair encBits encBits → encBits` is realized by some
`cand : AdvCandidate` via saved coins. -/
theorem exists_advCandidate_of_isOraclePPTOn
    {A : List Bool × List Bool → WordOracleComp Unit (List Bool)}
    (hA : IsOraclePPTOn (encPair encBits encBits) encBits A) :
    ∃ cand : AdvCandidate, ∀ (O : Set (List Bool)) (a : List Bool × List Bool),
      runWithLanguageOracle O (A a) =
        (BitString.uniformList (cand.clock (encPair encBits encBits a).length)).map fun coins =>
          OracleComp.interpret (m := Id) (languageOracle O)
            (cand.detRunCoins coins (encPair encBits encBits a)) := by
  obtain ⟨k, Control, hfin, machine, c, d, -, hrun⟩ := hA.exists_savedCoins
  have _ := Fintype.ofFinite Control
  let e := Fintype.equivFin Control
  let cand : AdvCandidate := ⟨k, Fintype.card Control, machine.relabel e, c, d⟩
  refine ⟨cand, fun O a => ?_⟩
  have h := congrArg (PMF.map Prod.fst)
    (hrun a Unit (fun q _ => PMF.pure (languageOracle O q, ())) ())
  simp only [encBits, Function.Embedding.coe_refl, id_map] at h
  rw [runWithLanguageOracle_eq, h, PMF.map_bind]
  change (BitString.uniformList (cand.clock (encPair encBits encBits a).length)).bind _ =
    (BitString.uniformList (cand.clock (encPair encBits encBits a).length)).bind _
  congr 1; funext coins
  dsimp only [Function.comp_def, AdvCandidate.detRunCoins, cand]
  rw [← runCoins_relabel e machine
    (fun op w => ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool) (op, w))]
  exact runWith_runCoins_eq_pure (machine.relabel e) O coins (encPair encBits encBits a)

/-! ### Half 2 combinatorial core: avoiding all earlier candidate OWFs -/

/-- A candidate relativized OWF triple `(M, s, e)`: deterministic oracle machine `M`, input-length
polynomial `s`, and hardness exponent `e` bounding `p(n) ≤ (n + 2)^e`. -/
abbrev OWFCandidate : Type := AdvCandidate × Polynomial ℕ × ℕ

/-- Clock bound for an `OWFCandidate` on `(1^n, x)` with `x.length = s.eval n`. -/
@[expose] def OWFCandidate.clockAt (owf : OWFCandidate) (n : ℕ) : ℕ :=
  owf.1.clock (2 * n + 1 + owf.2.1.eval n)

theorem OWFCandidate.clockAt_polyBound (owf : OWFCandidate) :
    ∃ A E : ℕ, 1 ≤ A ∧ ∀ n : ℕ, owf.clockAt n ≤ A * (n + 2) ^ E := by
  have hpoly : ∃ cs ds : ℕ, ∀ n : ℕ, owf.2.1.eval n ≤ cs * (n + 1) ^ ds := by
    induction owf.2.1 using Polynomial.induction_on' with
    | add p q ihp ihq =>
      obtain ⟨cp, dp, hp⟩ := ihp
      obtain ⟨cq, dq, hq⟩ := ihq
      refine ⟨cp + cq, max dp dq, fun n => ?_⟩
      rw [Polynomial.eval_add]
      have h1 : (n + 1) ^ dp ≤ (n + 1) ^ max dp dq :=
        Nat.pow_le_pow_right (Nat.succ_pos n) (le_max_left _ _)
      have h2 : (n + 1) ^ dq ≤ (n + 1) ^ max dp dq :=
        Nat.pow_le_pow_right (Nat.succ_pos n) (le_max_right _ _)
      calc p.eval n + q.eval n
          ≤ cp * (n + 1) ^ dp + cq * (n + 1) ^ dq := Nat.add_le_add (hp n) (hq n)
        _ ≤ cp * (n + 1) ^ max dp dq + cq * (n + 1) ^ max dp dq :=
            Nat.add_le_add (Nat.mul_le_mul_left _ h1) (Nat.mul_le_mul_left _ h2)
        _ = (cp + cq) * (n + 1) ^ max dp dq := (Nat.add_mul _ _ _).symm
    | monomial k a =>
      exact ⟨a, k, fun n => by
        simp only [Polynomial.eval_monomial]
        exact Nat.mul_le_mul_left a (Nat.pow_le_pow_left (Nat.le_succ n) k)⟩
  obtain ⟨cs, ds, hcs⟩ := hpoly
  let c := owf.1.2.2.2.1
  let d := owf.1.2.2.2.2
  let D := max 1 ds
  refine ⟨max 1 (c * (cs + 3) ^ d), d * D, le_max_left _ _, fun n => ?_⟩
  have hbase : 2 * n + 1 + owf.2.1.eval n + 1 ≤ (cs + 3) * (n + 2) ^ D := by
    have h1 : n + 2 ≤ (n + 2) ^ D := Nat.le_self_pow (by omega) _
    have h2 : owf.2.1.eval n ≤ cs * (n + 2) ^ D := by
      calc owf.2.1.eval n ≤ cs * (n + 1) ^ ds := hcs n
        _ ≤ cs * (n + 2) ^ ds := Nat.mul_le_mul_left cs (Nat.pow_le_pow_left (by omega) ds)
        _ ≤ cs * (n + 2) ^ D := Nat.mul_le_mul_left cs
            (Nat.pow_le_pow_right (by omega) (le_max_right 1 ds))
    have h3 : 2 * n + 2 ≤ 3 * (n + 2) ^ D := by omega
    calc 2 * n + 1 + owf.2.1.eval n + 1 = (2 * n + 2) + owf.2.1.eval n := by omega
      _ ≤ 3 * (n + 2) ^ D + cs * (n + 2) ^ D := Nat.add_le_add h3 h2
      _ = (cs + 3) * (n + 2) ^ D := by ring
  calc owf.clockAt n
      = c * (2 * n + 1 + owf.2.1.eval n + 1) ^ d := rfl
    _ ≤ c * ((cs + 3) * (n + 2) ^ D) ^ d := Nat.mul_le_mul_left c (Nat.pow_le_pow_left hbase d)
    _ = c * (cs + 3) ^ d * ((n + 2) ^ D) ^ d := by rw [Nat.mul_pow, mul_assoc]
    _ = c * (cs + 3) ^ d * (n + 2) ^ (d * D) := by rw [← pow_mul, mul_comm D d]
    _ ≤ max 1 (c * (cs + 3) ^ d) * (n + 2) ^ (d * D) :=
        Nat.mul_le_mul_right _ (le_max_right _ _)

/-- Canonical multiplicative constant `A` in `clockAt owf n ≤ A * (n + 2)^E`. -/
noncomputable def OWFCandidate.boundA (owf : OWFCandidate) : ℕ :=
  owf.clockAt_polyBound.choose

/-- Canonical exponent `E` in `clockAt owf n ≤ A * (n + 2)^E`. -/
noncomputable def OWFCandidate.boundE (owf : OWFCandidate) : ℕ :=
  owf.clockAt_polyBound.choose_spec.choose

theorem OWFCandidate.boundA_pos (owf : OWFCandidate) : 1 ≤ owf.boundA :=
  owf.clockAt_polyBound.choose_spec.choose_spec.1

theorem OWFCandidate.clockAt_le (owf : OWFCandidate) (n : ℕ) :
    owf.clockAt n ≤ owf.boundA * (n + 2) ^ owf.boundE :=
  owf.clockAt_polyBound.choose_spec.choose_spec.2 n

/-- Logarithmic query cutoff for `owf` at security parameter `n`. -/
@[expose] noncomputable def OWFCandidate.cut (owf : OWFCandidate) (n : ℕ) : ℕ :=
  (owf.boundE + owf.2.2 + 4) * (Nat.log 2 (n + 2) + 1)

theorem OWFCandidate.cut_eq (owf : OWFCandidate) (n : ℕ) :
    owf.cut n = (owf.boundE + owf.2.2 + 4) * (Nat.log 2 (n + 2) + 1) := rfl

/-- Whether a query list `qs` contains any `true`-tagged word of length `3 * m` whose `m`-bit
prefix equals `List.ofFn z`. -/
@[expose] def queriesHitZ (m : ℕ) (z : BitString m) (qs : List (Unit × List Bool)) : Bool :=
  qs.any fun q => match q.2 with
    | true :: w => decide (w.length = 3 * m ∧ w.take m = List.ofFn z)
    | _ => false

theorem queriesHitZ_of_mem {m : ℕ} {z : BitString m} {qs : List (Unit × List Bool)}
    {w : List Bool} (hmem : ((), true :: w) ∈ qs) (hlen : w.length = 3 * m)
    (htake : w.take m = List.ofFn z) :
    queriesHitZ m z qs = true := by
  rw [queriesHitZ, List.any_eq_true]
  exact ⟨((), true :: w), hmem, by simp [hlen, htake]⟩

theorem card_z_queriesHitZ_le (m : ℕ) (qs : List (Unit × List Bool)) :
    (Finset.univ.filter fun z : BitString m => queriesHitZ m z qs = true).card ≤ qs.length := by
  classical
  let extractZ (q : Unit × List Bool) : Option (BitString m) :=
    match q.2 with
    | true :: w =>
      if hlen : w.length = 3 * m then
        some (fun j : Fin m => w[j.val]'(by omega))
      else none
    | _ => none
  have hsub : (Finset.univ.filter fun z : BitString m => queriesHitZ m z qs = true) ⊆
      (Finset.univ : Finset (Fin qs.length)).biUnion fun i =>
        (extractZ (qs[i.val]'i.isLt)).toFinset := by
    intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, queriesHitZ, List.any_eq_true] at hz
    rcases hz with ⟨q, hq, hmatch⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hq
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Option.mem_toFinset]
    refine ⟨⟨i, hi⟩, ?_⟩
    rcases hqeq : qs[i]'hi with ⟨⟨⟩, u⟩
    cases u with
    | nil => simp [hqeq] at hmatch
    | cons b w =>
      cases b
      · simp [hqeq] at hmatch
      · simp only [hqeq, decide_eq_true_eq] at hmatch
        simp only [extractZ, hmatch.1, ↓reduceDIte]
        refine congrArg some (funext fun j => ?_)
        have hg := congrArg (fun l => l[j.val]?) hmatch.2
        rw [List.getElem?_take_of_lt j.isLt, List.getElem?_eq_getElem (by omega),
          List.getElem?_eq_getElem (by simp [j.isLt]), List.getElem_ofFn] at hg
        exact Option.some.inj hg
  calc (Finset.univ.filter fun z : BitString m => queriesHitZ m z qs = true).card
      ≤ ((Finset.univ : Finset (Fin qs.length)).biUnion fun i =>
          (extractZ (qs[i.val]'i.isLt)).toFinset).card := Finset.card_le_card hsub
    _ ≤ ∑ i : Fin qs.length, ((extractZ (qs[i.val]'i.isLt)).toFinset).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _i : Fin qs.length, 1 := Finset.sum_le_sum fun i _ => by
        cases extractZ (qs[i.val]'i.isLt) <;> simp
    _ = qs.length := by simp

private noncomputable def owfHitProb (owf : OWFCandidate) (F_base : Set (List Bool))
    (m n : ℕ) (z : BitString m) : ℝ :=
  ((Finset.univ.filter fun x : BitString (owf.2.1.eval n) =>
    queriesHitZ m z (OracleComp.queriesWith (languageOracle (oracleOf F_base))
      (owf.1.detRunFalse (owf.clockAt n)
        (encPair encUnary encBits (n, List.ofFn x)))) = true).card : ℝ) /
    (2 ^ (owf.2.1.eval n) : ℝ)

private theorem owfHitProb_nonneg (owf : OWFCandidate) (F_base : Set (List Bool))
    (m n : ℕ) (z : BitString m) : 0 ≤ owfHitProb owf F_base m n z := by
  dsimp only [owfHitProb]; positivity

private noncomputable def owfStageScore (k : ℕ) (owfs : Fin (k + 1) → OWFCandidate)
    (F_base : Set (List Bool)) (m : ℕ) (z : BitString m) : ℝ :=
  ∑ j : Fin (k + 1),
    ∑ n ∈ (Finset.range (2 ^ m)).filter (fun n => (owfs j).cut n < m),
      (8 * (2 ^ (k + 1) : ℝ) * ((n + 2) ^ (owfs j).2.2 : ℝ)) *
        owfHitProb (owfs j) F_base m n z

private theorem owfHitProb_sum_le (owf : OWFCandidate) (F_base : Set (List Bool)) (m n : ℕ) :
    ∑ z : BitString m, owfHitProb owf F_base m n z ≤ (owf.clockAt n : ℝ) := by
  dsimp only [owfHitProb]
  rw [← Finset.sum_div]
  have hdenPos : (0 : ℝ) < (2 ^ (owf.2.1.eval n) : ℝ) := by positivity
  rw [div_le_iff₀ hdenPos]
  have hdouble :
      (∑ z : BitString m,
        ((Finset.univ.filter fun x : BitString (owf.2.1.eval n) =>
          queriesHitZ m z (OracleComp.queriesWith (languageOracle (oracleOf F_base))
            (owf.1.detRunFalse (owf.clockAt n)
              (encPair encUnary encBits (n, List.ofFn x)))) = true).card : ℝ)) =
      ∑ x : BitString (owf.2.1.eval n),
        ((Finset.univ.filter fun z : BitString m =>
          queriesHitZ m z (OracleComp.queriesWith (languageOracle (oracleOf F_base))
            (owf.1.detRunFalse (owf.clockAt n)
              (encPair encUnary encBits (n, List.ofFn x)))) = true).card : ℝ) := by
    simp only [Finset.card_filter, Nat.cast_sum]
    exact Finset.sum_comm
  rw [hdouble]
  calc ∑ x : BitString (owf.2.1.eval n),
        ((Finset.univ.filter fun z : BitString m =>
          queriesHitZ m z (OracleComp.queriesWith (languageOracle (oracleOf F_base))
            (owf.1.detRunFalse (owf.clockAt n)
              (encPair encUnary encBits (n, List.ofFn x)))) = true).card : ℝ)
      ≤ ∑ _x : BitString (owf.2.1.eval n), (owf.clockAt n : ℝ) := by
        refine Finset.sum_le_sum fun x _ => ?_
        have h1 := card_z_queriesHitZ_le m (OracleComp.queriesWith
          (languageOracle (oracleOf F_base))
          (owf.1.detRunFalse (owf.clockAt n)
            (encPair encUnary encBits (n, List.ofFn x))))
        have h2 := (owf.1.queries_bound_detRunFalse
          (languageOracle (oracleOf F_base)) (owf.clockAt n)
          (encPair encUnary encBits (n, List.ofFn x))).1
        exact_mod_cast h1.trans h2
    _ = (owf.clockAt n : ℝ) * (2 ^ (owf.2.1.eval n) : ℝ) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_bool,
          Finset.prod_const, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
        ring

private theorem owfStageScore_sum_lt (k : ℕ) (owfs : Fin (k + 1) → OWFCandidate)
    (F_base : Set (List Bool)) {m : ℕ}
    (hm : (Finset.univ.sup (fun j : Fin (k + 1) =>
      ((owfs j).boundE + (owfs j).2.2 + 4) *
        (Nat.log 2 (8 * (k + 1) * 2 ^ (k + 1) * (owfs j).boundA + 1) + 2))) + 1 ≤ m) :
    ∑ z : BitString m, owfStageScore k owfs F_base m z < (2 ^ m : ℝ) := by
  let D (j : Fin (k + 1)) : ℕ := (owfs j).boundE + (owfs j).2.2 + 4
  let C (j : Fin (k + 1)) : ℕ := 8 * (k + 1) * 2 ^ (k + 1) * (owfs j).boundA
  let M_each (j : Fin (k + 1)) : ℕ := D j * (Nat.log 2 (C j + 1) + 2)
  have hswap : ∑ z : BitString m, owfStageScore k owfs F_base m z =
      ∑ j : Fin (k + 1),
        ∑ n ∈ (Finset.range (2 ^ m)).filter (fun n => (owfs j).cut n < m),
          (8 * (2 ^ (k + 1) : ℝ) * ((n + 2) ^ (owfs j).2.2 : ℝ)) *
            (∑ z : BitString m, owfHitProb (owfs j) F_base m n z) := by
    dsimp only [owfStageScore]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ => (Finset.mul_sum ..).symm
  rw [hswap]
  have hjBound : ∀ j : Fin (k + 1),
      ∑ n ∈ (Finset.range (2 ^ m)).filter (fun n => (owfs j).cut n < m),
        (8 * (2 ^ (k + 1) : ℝ) * ((n + 2) ^ (owfs j).2.2 : ℝ)) *
          (∑ z : BitString m, owfHitProb (owfs j) F_base m n z) <
      (2 ^ m : ℝ) / ((k + 1 : ℕ) : ℝ) := by
    intro j
    set Dj := D j
    have hDjPos : 0 < Dj := by dsimp only [Dj, D]; omega
    set Lmax := m / Dj
    have hLmax_mul : Dj * Lmax ≤ m := Nat.mul_div_le m Dj
    have hLmax_gt : Nat.log 2 (C j + 1) + 2 ≤ Lmax := by
      have hmJ : M_each j ≤ m :=
        (Finset.le_sup (f := M_each) (Finset.mem_univ j)).trans (Nat.le_of_succ_le hm)
      dsimp only [M_each] at hmJ
      exact (Nat.le_div_iff_mul_le hDjPos).mpr (by simpa [Nat.mul_comm] using hmJ)
    have hn_lt : ∀ n, (owfs j).cut n < m → n + 2 < 2 ^ Lmax := by
      intro n hcut
      have h1 : Dj * (Nat.log 2 (n + 2) + 1) < m := hcut
      have h2 : Nat.log 2 (n + 2) + 1 ≤ Lmax :=
        (Nat.le_div_iff_mul_le hDjPos).mpr (by rw [Nat.mul_comm]; exact h1.le)
      have h3 : n + 2 < 2 ^ (Nat.log 2 (n + 2) + 1) := Nat.lt_pow_succ_log_self (by decide) _
      exact h3.trans_le (Nat.pow_le_pow_right (by decide) h2)
    have hfiltSub : (Finset.range (2 ^ m)).filter (fun n => (owfs j).cut n < m) ⊆
        Finset.range (2 ^ Lmax) := by
      intro n hn
      simp only [Finset.mem_filter, Finset.mem_range] at hn ⊢
      have := hn_lt n hn.2
      omega
    have hsumJ :
        ∑ n ∈ (Finset.range (2 ^ m)).filter (fun n => (owfs j).cut n < m),
          (8 * (2 ^ (k + 1) : ℝ) * ((n + 2) ^ (owfs j).2.2 : ℝ)) *
            (∑ z : BitString m, owfHitProb (owfs j) F_base m n z) ≤
        (8 * (2 ^ (k + 1) : ℝ) * ((owfs j).boundA : ℝ)) *
          ((2 ^ Lmax : ℝ) ^ ((owfs j).boundE + (owfs j).2.2 + 1)) := by
      calc ∑ n ∈ (Finset.range (2 ^ m)).filter (fun n => (owfs j).cut n < m),
            (8 * (2 ^ (k + 1) : ℝ) * ((n + 2) ^ (owfs j).2.2 : ℝ)) *
              (∑ z : BitString m, owfHitProb (owfs j) F_base m n z)
          ≤ ∑ n ∈ (Finset.range (2 ^ m)).filter (fun n => (owfs j).cut n < m),
              (8 * (2 ^ (k + 1) : ℝ) * ((owfs j).boundA : ℝ)) *
                ((2 ^ Lmax : ℝ) ^ ((owfs j).boundE + (owfs j).2.2)) := by
            refine Finset.sum_le_sum fun n hn => ?_
            have hcut := (Finset.mem_filter.mp hn).2
            have hle1 := owfHitProb_sum_le (owfs j) F_base m n
            have hle2 : ((owfs j).clockAt n : ℝ) ≤
                ((owfs j).boundA : ℝ) * ((n + 2 : ℝ) ^ (owfs j).boundE) := by
              exact_mod_cast (owfs j).clockAt_le n
            have hle3 : ((n + 2 : ℝ)) ≤ (2 ^ Lmax : ℝ) := by
              exact_mod_cast (hn_lt n hcut).le
            have hnonneg : (0 : ℝ) ≤ 8 * (2 ^ (k + 1) : ℝ) * ((n + 2) ^ (owfs j).2.2 : ℝ) := by
              positivity
            calc (8 * (2 ^ (k + 1) : ℝ) * ((n + 2) ^ (owfs j).2.2 : ℝ)) *
                    (∑ z : BitString m, owfHitProb (owfs j) F_base m n z)
                ≤ (8 * (2 ^ (k + 1) : ℝ) * ((n + 2) ^ (owfs j).2.2 : ℝ)) *
                    (((owfs j).boundA : ℝ) * ((n + 2 : ℝ) ^ (owfs j).boundE)) :=
                  mul_le_mul_of_nonneg_left (hle1.trans hle2) hnonneg
              _ = (8 * (2 ^ (k + 1) : ℝ) * ((owfs j).boundA : ℝ)) *
                    ((n + 2 : ℝ) ^ ((owfs j).boundE + (owfs j).2.2)) := by
                  rw [pow_add]; ring
              _ ≤ (8 * (2 ^ (k + 1) : ℝ) * ((owfs j).boundA : ℝ)) *
                    ((2 ^ Lmax : ℝ) ^ ((owfs j).boundE + (owfs j).2.2)) := by
                  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                  exact pow_le_pow_left₀ (by positivity) hle3 _
        _ ≤ ((2 ^ Lmax : ℕ) : ℝ) * ((8 * (2 ^ (k + 1) : ℝ) * ((owfs j).boundA : ℝ)) *
              ((2 ^ Lmax : ℝ) ^ ((owfs j).boundE + (owfs j).2.2))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            have hcard := (Finset.card_le_card hfiltSub).trans
              (by simp : (Finset.range (2 ^ Lmax)).card ≤ 2 ^ Lmax)
            exact_mod_cast hcard
        _ = (8 * (2 ^ (k + 1) : ℝ) * ((owfs j).boundA : ℝ)) *
              ((2 ^ Lmax : ℝ) ^ ((owfs j).boundE + (owfs j).2.2 + 1)) := by
            push_cast; rw [pow_succ]; ring
    refine hsumJ.trans_lt ?_
    have hkPos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    rw [lt_div_iff₀ hkPos]
    have hpowC : (C j : ℝ) < (2 ^ Lmax : ℝ) := by
      have h1 : C j + 1 < 2 ^ (Nat.log 2 (C j + 1) + 1) :=
        Nat.lt_pow_succ_log_self (by decide) _
      have h2 : 2 ^ (Nat.log 2 (C j + 1) + 1) ≤ 2 ^ Lmax :=
        Nat.pow_le_pow_right (by decide) (by omega)
      exact_mod_cast (show C j < 2 ^ Lmax by omega)
    have hpowM : ((2 ^ Lmax : ℝ) ^ ((owfs j).boundE + (owfs j).2.2 + 2)) ≤ (2 ^ m : ℝ) := by
      rw [← pow_mul]
      have hexp : Lmax * ((owfs j).boundE + (owfs j).2.2 + 2) ≤ m := by
        have : ((owfs j).boundE + (owfs j).2.2 + 2) ≤ Dj := by dsimp only [Dj, D]; omega
        calc Lmax * ((owfs j).boundE + (owfs j).2.2 + 2) ≤ Lmax * Dj :=
              Nat.mul_le_mul_left Lmax this
          _ = Dj * Lmax := Nat.mul_comm _ _
          _ ≤ m := hLmax_mul
      exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) hexp
    have hCeq : (8 * (2 ^ (k + 1) : ℝ) * ((owfs j).boundA : ℝ)) * ((k + 1 : ℕ) : ℝ) =
        (C j : ℝ) := by
      simp only [C, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      ring
    calc (8 * (2 ^ (k + 1) : ℝ) * ((owfs j).boundA : ℝ)) *
            ((2 ^ Lmax : ℝ) ^ ((owfs j).boundE + (owfs j).2.2 + 1)) * ((k + 1 : ℕ) : ℝ)
        = (C j : ℝ) * ((2 ^ Lmax : ℝ) ^ ((owfs j).boundE + (owfs j).2.2 + 1)) := by
            rw [← hCeq]; ring
      _ < (2 ^ Lmax : ℝ) * ((2 ^ Lmax : ℝ) ^ ((owfs j).boundE + (owfs j).2.2 + 1)) := by
            exact mul_lt_mul_of_pos_right hpowC (by positivity)
      _ = (2 ^ Lmax : ℝ) ^ ((owfs j).boundE + (owfs j).2.2 + 2) := by
            rw [← pow_succ']
      _ ≤ (2 ^ m : ℝ) := hpowM
  calc ∑ j : Fin (k + 1),
        ∑ n ∈ (Finset.range (2 ^ m)).filter (fun n => (owfs j).cut n < m),
          (8 * (2 ^ (k + 1) : ℝ) * ((n + 2) ^ (owfs j).2.2 : ℝ)) *
            (∑ z : BitString m, owfHitProb (owfs j) F_base m n z)
      < ∑ _j : Fin (k + 1), (2 ^ m : ℝ) / ((k + 1 : ℕ) : ℝ) :=
        Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun j _ => hjBound j)
    _ = (2 ^ m : ℝ) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hkNe : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp [hkNe]

/-- **Half 2 stage selection**: given `k + 1` candidate OWFs and a base set `F_base`, for all
sufficiently large `m`, there exists `z : BitString m` such that for every `j : Fin (k + 1)` and
every `n` with `owf.cut n < m`, the fraction of `x : BitString (s_j(n))` whose run against
`oracleOf F_base` queries `z` is strictly less than `1 / (8 * 2^(k+1) * (n + 2)^e_j)`. -/
theorem exists_z_avoid_owfs (k : ℕ) (owfs : Fin (k + 1) → OWFCandidate)
    (F_base : Set (List Bool)) :
    ∃ M₀ : ℕ, ∀ m ≥ M₀, ∃ z : BitString m,
      ∀ (j : Fin (k + 1)) (n : ℕ), (owfs j).cut n < m →
        ((Finset.univ.filter fun x : BitString ((owfs j).2.1.eval n) =>
          queriesHitZ m z (OracleComp.queriesWith (languageOracle (oracleOf F_base))
            ((owfs j).1.detRunFalse ((owfs j).clockAt n)
              (encPair encUnary encBits (n, List.ofFn x)))) = true).card : ℝ) /
          (2 ^ ((owfs j).2.1.eval n) : ℝ) <
        1 / (8 * (2 ^ (k + 1) : ℝ) * ((n + 2) ^ (owfs j).2.2 : ℝ)) := by
  let M₀ : ℕ := (Finset.univ.sup (fun j : Fin (k + 1) =>
    ((owfs j).boundE + (owfs j).2.2 + 4) *
      (Nat.log 2 (8 * (k + 1) * 2 ^ (k + 1) * (owfs j).boundA + 1) + 2))) + 1
  refine ⟨M₀, fun m hm => ?_⟩
  have hcut_lt_pow : ∀ (j : Fin (k + 1)) (n : ℕ), (owfs j).cut n < m → n < 2 ^ m := by
    intro j n hcut
    have hlog : n + 2 < 2 ^ (Nat.log 2 (n + 2) + 1) := Nat.lt_pow_succ_log_self (by decide) _
    have hle : Nat.log 2 (n + 2) + 1 ≤ (owfs j).cut n := by
      simp only [OWFCandidate.cut]
      exact Nat.le_mul_of_pos_left _ (by omega)
    have hpow : 2 ^ (Nat.log 2 (n + 2) + 1) ≤ 2 ^ m :=
      Nat.pow_le_pow_right (by decide) (hle.trans hcut.le)
    omega
  have hsum_lt := owfStageScore_sum_lt k owfs F_base hm
  have hexZ : ∃ z : BitString m, owfStageScore k owfs F_base m z < 1 := by
    by_contra hnot
    push Not at hnot
    have hge : (2 ^ m : ℝ) ≤ ∑ z : BitString m, owfStageScore k owfs F_base m z := by
      have h1 : ∑ _z : BitString m, (1 : ℝ) ≤ ∑ z : BitString m, owfStageScore k owfs F_base m z :=
        Finset.sum_le_sum fun z _ => hnot z
      simpa [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_bool,
        Finset.prod_const, Fintype.card_fin] using h1
    linarith
  obtain ⟨z, hz⟩ := hexZ
  refine ⟨z, fun j n hcut => ?_⟩
  have hnMem : n ∈ (Finset.range (2 ^ m)).filter (fun n => (owfs j).cut n < m) :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hcut_lt_pow j n hcut), hcut⟩
  have htermNN : ∀ j' (n' : ℕ),
      0 ≤ (8 * (2 ^ (k + 1) : ℝ) * ((n' + 2) ^ (owfs j').2.2 : ℝ)) *
        owfHitProb (owfs j') F_base m n' z :=
    fun j' n' => mul_nonneg (by positivity) (owfHitProb_nonneg _ _ _ _ _)
  have h1 : (8 * (2 ^ (k + 1) : ℝ) * ((n + 2) ^ (owfs j).2.2 : ℝ)) *
        owfHitProb (owfs j) F_base m n z ≤
      ∑ n' ∈ (Finset.range (2 ^ m)).filter (fun n' => (owfs j).cut n' < m),
        (8 * (2 ^ (k + 1) : ℝ) * ((n' + 2) ^ (owfs j).2.2 : ℝ)) *
          owfHitProb (owfs j) F_base m n' z :=
    Finset.single_le_sum (fun n' _ => htermNN j n') hnMem
  have h2 : ∑ n' ∈ (Finset.range (2 ^ m)).filter (fun n' => (owfs j).cut n' < m),
        (8 * (2 ^ (k + 1) : ℝ) * ((n' + 2) ^ (owfs j).2.2 : ℝ)) *
          owfHitProb (owfs j) F_base m n' z ≤ owfStageScore k owfs F_base m z := by
    dsimp only [owfStageScore]
    exact Finset.single_le_sum
      (f := fun j' => ∑ n' ∈ (Finset.range (2 ^ m)).filter (fun n' => (owfs j').cut n' < m),
        (8 * (2 ^ (k + 1) : ℝ) * ((n' + 2) ^ (owfs j').2.2 : ℝ)) *
          owfHitProb (owfs j') F_base m n' z)
      (fun j' _ => Finset.sum_nonneg fun n' _ => htermNN j' n')
      (Finset.mem_univ j)
  have hlt1 : (8 * (2 ^ (k + 1) : ℝ) * ((n + 2) ^ (owfs j).2.2 : ℝ)) *
      owfHitProb (owfs j) F_base m n z < 1 := (h1.trans h2).trans_lt hz
  have hpos : (0 : ℝ) < 8 * (2 ^ (k + 1) : ℝ) * ((n + 2) ^ (owfs j).2.2 : ℝ) := by positivity
  have hlt2 : owfHitProb (owfs j) F_base m n z <
      1 / (8 * (2 ^ (k + 1) : ℝ) * ((n + 2) ^ (owfs j).2.2 : ℝ)) :=
    (lt_div_iff₀' hpos).mpr hlt1
  simpa only [owfHitProb] using hlt2

end Papers.lipics_itcs_2021_29
