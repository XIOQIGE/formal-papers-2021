module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Larrauri, Roderick Bloem,
   "Minimization and Synthesis of the Tail in Sequential Compositions of Mealy Machines",
   arXiv:2105.10292, https://arxiv.org/abs/2105.10292. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_10292.Machines
public import Papers.arxiv_2105_10292.Synthesis
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Words
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Lists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import CslibFrontier.Tactic.EncLen
import Mathlib.Data.List.GetD

/-!
# Concrete Encodings of Finite Mealy and IS Mealy Machines

This module defines concrete finite-table representations and bit-string encodings
for completely specified Mealy machines (`FinMealy`), incompletely specified Mealy
machines (`FinISMealy`), and the three decision-problem instances studied in
arXiv:2105.10292 under fixed finite alphabets `Fin kX`, `Fin kY`, `Fin kZ`:

* `TailReplaceInstance` and `TailNReplaceable kX kY kZ` (Problem 2, $n$-replaceability
  of the tail in a cascade composition $T \circ H$);
* `ISMealyInstance` and `ISMealyNImplementable kY kZ` ($n$-implementability of an IS
  Mealy machine, Pfleeger 1973);
* `TailSynthesisInstance` and `TailSynthesisFeasible kX kY kZ` (feasibility of the
  Tail Synthesis Problem, Section 5.1).

The state-transition tables use unary encodings for state indices and fixed-alphabet
symbols (polynomially equivalent to binary table encodings since every state index is
bounded by the number of rows), while the state-count bound `bound` in
`TailReplaceInstance` and `ISMealyInstance` is encoded in binary (`encNat`).

## Main definitions

* `Papers.arxiv_2105_10292.FinMealy`, `encFinMealy`, `decoderFinMealy`.
* `Papers.arxiv_2105_10292.FinISMealy`, `encFinISMealy`.
* `Papers.arxiv_2105_10292.TailReplaceInstance`, `encTailReplaceInstance`,
  `TailNReplaceable`.
* `Papers.arxiv_2105_10292.ISMealyInstance`, `encISMealyInstance`,
  `ISMealyNImplementable`.
* `Papers.arxiv_2105_10292.TailSynthesisInstance`, `encTailSynthesisInstance`,
  `TailSynthesisFeasible`.

## Main results

* `Papers.arxiv_2105_10292.FinMealy.wellFormedBool_eq_true_iff`,
  `Papers.arxiv_2105_10292.FinMealy.computableInPolyTime_wellFormedBool`.
* `Papers.arxiv_2105_10292.FinISMealy.wellFormedBool_eq_true_iff`,
  `Papers.arxiv_2105_10292.FinISMealy.computableInPolyTime_wellFormedBool`.
* `Papers.arxiv_2105_10292.FinMealy.toMealyMachine_ofMealyMachine_equiv`.
* `Papers.arxiv_2105_10292.FinISMealy.toISMealyMachine_ofISMealyMachine_evalFrom`.
* `Papers.arxiv_2105_10292.FinMealy.length_encFinMealy_le`.
-/

public section

namespace Papers.arxiv_2105_10292

open Turing.MultiTapeTM ComputableInPolyTime

/-! ### Concrete finite Mealy machines -/

/-- A concrete finite Mealy machine given by its initial state index and a transition-output
table `rows`, where `rows[s][x] = (nextState, output)`. -/
@[ext]
structure FinMealy where
  /-- Initial state index (in `0 .. rows.length - 1` when well-formed). -/
  init : ℕ
  /-- Transition-output table: `rows[s][x] = (nextState, output)`. -/
  rows : List (List (ℕ × ℕ))
  deriving DecidableEq, Repr, Inhabited

/-- Bit-string encoding of `FinMealy` using unary state indices and alphabet symbols. -/
enc_structure encFinMealy : FinMealy where
  init : encUnary,
  rows : (encList (encList (encPair encUnary encUnary)))

/-- Total polynomial-time decoder for `encFinMealy`. -/
def decoderFinMealy : Decoder encFinMealy :=
  (Decoder.pair Decoder.unary
    (Decoder.list (Decoder.list (Decoder.pair Decoder.unary Decoder.unary)))).map
    (fun p => ⟨p.1, p.2⟩) (fun M => (M.init, M.rows)) (fun _ => rfl) (fun _ => rfl)

namespace FinMealy

/-- Well-formedness of a `FinMealy` for input alphabet size `kX` and output alphabet size
`kY`: at least one state, valid initial state, every row has length `kX`, and every
transition target and output lies in bounds. -/
@[expose]
def WellFormed (kX kY : ℕ) (M : FinMealy) : Prop :=
  0 < M.rows.length ∧ M.init < M.rows.length ∧
    ∀ row ∈ M.rows, row.length = kX ∧ ∀ e ∈ row, e.1 < M.rows.length ∧ e.2 < kY

/-- Executable Boolean check for `FinMealy.WellFormed`. -/
def wellFormedBool (kX kY : ℕ) (M : FinMealy) : Bool :=
  decide (0 < M.rows.length) && decide (M.init < M.rows.length) &&
    M.rows.all fun row =>
      decide (row.length = kX) &&
        row.all fun e => decide (e.1 < M.rows.length) && decide (e.2 < kY)

theorem wellFormedBool_eq_true_iff (kX kY : ℕ) (M : FinMealy) :
    M.wellFormedBool kX kY = true ↔ M.WellFormed kX kY := by
  simp only [wellFormedBool, WellFormed, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  tauto

/-- Checking well-formedness of a `FinMealy` is polynomial-time for fixed alphabets. -/
@[fun_prop]
theorem computableInPolyTime_wellFormedBool (kX kY : ℕ) :
    ComputableInPolyTime (wellFormedBool kX kY) encFinMealy encBool := by
  unfold wellFormedBool
  have h1 : ComputableInPolyTime (fun M : FinMealy => decide (0 < M.rows.length))
      encFinMealy encBool := by fun_prop
  have h2 : ComputableInPolyTime (fun M : FinMealy => decide (M.init < M.rows.length))
      encFinMealy encBool := by fun_prop
  have hrow : ComputableInPolyTime
      (fun p : FinMealy × List (ℕ × ℕ) =>
        decide (p.2.length = kX) &&
          p.2.all fun e => decide (e.1 < p.1.rows.length) && decide (e.2 < kY))
      (encPair encFinMealy (encList (encPair encUnary encUnary))) encBool := by
    have hlen : ComputableInPolyTime
        (fun p : FinMealy × List (ℕ × ℕ) => decide (p.2.length = kX))
        (encPair encFinMealy (encList (encPair encUnary encUnary))) encBool := by
      have : (fun p : FinMealy × List (ℕ × ℕ) => decide (p.2.length = kX)) =
          (fun p => p.2.length == kX) := by
        funext p; exact Bool.eq_iff_iff.mpr (by simp)
      rw [this]
      fun_prop
    have hentry : ComputableInPolyTime
        (fun q : (FinMealy × List (ℕ × ℕ)) × (ℕ × ℕ) =>
          decide (q.2.1 < q.1.1.rows.length) && decide (q.2.2 < kY))
        (encPair (encPair encFinMealy (encList (encPair encUnary encUnary)))
          (encPair encUnary encUnary)) encBool := by
      fun_prop
    have hall : ComputableInPolyTime
        (fun p : FinMealy × List (ℕ × ℕ) =>
          p.2.all fun e => decide (e.1 < p.1.rows.length) && decide (e.2 < kY))
        (encPair encFinMealy (encList (encPair encUnary encUnary))) encBool :=
      allWith hentry id' (snd _ _)
    exact bool_and.comp (hlen.prod hall)
  have hallRows : ComputableInPolyTime
      (fun M : FinMealy => M.rows.all fun row =>
        decide (row.length = kX) &&
          row.all fun e => decide (e.1 < M.rows.length) && decide (e.2 < kY))
      encFinMealy encBool :=
    allWith hrow id' (encFinMealy_rows_polyTime id')
  exact bool_and.comp ((bool_and.comp (h1.prod h2)).prod hallRows)

/-- Totalized transition-output lookup on a `FinMealy` table. -/
@[expose]
def stepAt (M : FinMealy) (s x : ℕ) : ℕ × ℕ :=
  (M.rows.getD s []).getD x (0, 0)

/-- Projection equation for `FinMealy.stepAt`. -/
theorem stepAt_eq_getD (M : FinMealy) (s x : ℕ) :
    M.stepAt s x = (M.rows.getD s []).getD x (0, 0) := rfl

/-- A well-formed `FinMealy` has at least one state. -/
theorem WellFormed.rows_pos {kX kY : ℕ} {M : FinMealy} (hM : M.WellFormed kX kY) :
    0 < M.rows.length := hM.1

theorem stepAt_eq_getElem {kX kY : ℕ} {M : FinMealy} (hM : M.WellFormed kX kY)
    {s x : ℕ} (hs : s < M.rows.length) (hx : x < kX) :
    M.stepAt s x = (M.rows[s]'hs)[x]'(by
      have hrow := (hM.2.2 _ (List.getElem_mem hs)).1
      omega) := by
  have hrow := (hM.2.2 _ (List.getElem_mem hs)).1
  have hx' : x < (M.rows[s]'hs).length := by omega
  simp [stepAt, List.getElem?_eq_getElem hs, List.getElem?_eq_getElem hx']

theorem stepAt_lt {kX kY : ℕ} {M : FinMealy} (hM : M.WellFormed kX kY)
    {s x : ℕ} (hs : s < M.rows.length) (hx : x < kX) :
    (M.stepAt s x).1 < M.rows.length ∧ (M.stepAt s x).2 < kY := by
  rw [stepAt_eq_getElem hM hs hx]
  exact (hM.2.2 _ (List.getElem_mem hs)).2 _ (List.getElem_mem _)

/-- Reading an entry of `M.rows` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_stepAt {γ : Type} {enc : γ ↪ List Bool}
    {M : γ → FinMealy} {s x : γ → ℕ}
    (hM : ComputableInPolyTime M enc encFinMealy)
    (hs : ComputableInPolyTime s enc encUnary)
    (hx : ComputableInPolyTime x enc encUnary) :
    ComputableInPolyTime (fun a => (M a).stepAt (s a) (x a)) enc (encPair encUnary encUnary) := by
  unfold stepAt
  fun_prop

/-- Convert a well-formed `FinMealy` into an abstract `MealyMachine` over `Fin kX`, `Fin kY`,
and `Fin M.rows.length`. -/
def toMealyMachine (kX kY : ℕ) (M : FinMealy) (hM : M.WellFormed kX kY) :
    MealyMachine (Fin kX) (Fin kY) (Fin M.rows.length) where
  delta s x := ⟨(M.stepAt s.1 x.1).1, (stepAt_lt hM s.2 x.2).1⟩
  lambda s x := ⟨(M.stepAt s.1 x.1).2, (stepAt_lt hM s.2 x.2).2⟩
  init := ⟨M.init, hM.2.1⟩

theorem toMealyMachine_delta (kX kY : ℕ) (M : FinMealy) (hM : M.WellFormed kX kY)
    (s : Fin M.rows.length) (x : Fin kX) :
    ((M.toMealyMachine kX kY hM).delta s x).1 = (M.stepAt s.1 x.1).1 := by rfl

theorem toMealyMachine_lambda (kX kY : ℕ) (M : FinMealy) (hM : M.WellFormed kX kY)
    (s : Fin M.rows.length) (x : Fin kX) :
    ((M.toMealyMachine kX kY hM).lambda s x).1 = (M.stepAt s.1 x.1).2 := by rfl

theorem toMealyMachine_init (kX kY : ℕ) (M : FinMealy) (hM : M.WellFormed kX kY) :
    ((M.toMealyMachine kX kY hM).init).1 = M.init := by rfl

/-- Tabulate an abstract `MealyMachine (Fin kX) (Fin kY) (Fin n)` into a concrete `FinMealy`. -/
def ofMealyMachine {kX kY n : ℕ} (M : MealyMachine (Fin kX) (Fin kY) (Fin n)) : FinMealy where
  init := M.init.1
  rows := (List.finRange n).map fun s =>
    (List.finRange kX).map fun x => ((M.delta s x).1, (M.lambda s x).1)

@[simp]
theorem ofMealyMachine_rows_length {kX kY n : ℕ}
    (M : MealyMachine (Fin kX) (Fin kY) (Fin n)) :
    (ofMealyMachine M).rows.length = n := by
  simp [ofMealyMachine]

theorem ofMealyMachine_wellFormed {kX kY n : ℕ} (hn : 0 < n)
    (M : MealyMachine (Fin kX) (Fin kY) (Fin n)) :
    (ofMealyMachine M).WellFormed kX kY := by
  refine ⟨by simp [hn], by simp [ofMealyMachine, M.init.2], ?_⟩
  intro row hrow
  simp only [ofMealyMachine, List.mem_map, List.mem_finRange, true_and] at hrow
  rcases hrow with ⟨s, rfl⟩
  refine ⟨by simp, ?_⟩
  intro e he
  simp only [List.mem_map, List.mem_finRange, true_and] at he
  rcases he with ⟨x, rfl⟩
  simp [(M.delta s x).2, (M.lambda s x).2]

theorem ofMealyMachine_stepAt {kX kY n : ℕ}
    (M : MealyMachine (Fin kX) (Fin kY) (Fin n)) (s : Fin n) (x : Fin kX) :
    (ofMealyMachine M).stepAt s.1 x.1 = ((M.delta s x).1, (M.lambda s x).1) := by
  simp [stepAt, ofMealyMachine]

theorem toMealyMachine_ofMealyMachine_evalFrom {kX kY n : ℕ} (hn : 0 < n)
    (M : MealyMachine (Fin kX) (Fin kY) (Fin n))
    (s : Fin n) (w : List (Fin kX)) :
    let M' := (ofMealyMachine M).toMealyMachine kX kY (ofMealyMachine_wellFormed hn M)
    let s' : Fin (ofMealyMachine M).rows.length := ⟨s.1, by simp [s.2]⟩
    (M'.evalDeltaFrom s' w).1 = (M.evalDeltaFrom s w).1 ∧
      M'.evalLambdaFrom s' w = M.evalLambdaFrom s w := by
  induction w generalizing s with
  | nil => simp [MealyMachine.evalDeltaFrom_nil, MealyMachine.evalLambdaFrom_nil]
  | cons x w ih =>
    have hstep := ofMealyMachine_stepAt M s x
    have hd : (((ofMealyMachine M).toMealyMachine kX kY
        (ofMealyMachine_wellFormed hn M)).delta ⟨s.1, by simp [s.2]⟩ x) =
        ⟨(M.delta s x).1, by simp [(M.delta s x).2]⟩ := by
      ext
      simp [toMealyMachine, hstep]
    have ho : (((ofMealyMachine M).toMealyMachine kX kY
        (ofMealyMachine_wellFormed hn M)).lambda ⟨s.1, by simp [s.2]⟩ x) = M.lambda s x := by
      ext
      simp [toMealyMachine, hstep]
    obtain ⟨ihd, iho⟩ := ih (M.delta s x)
    refine ⟨?_, ?_⟩
    · simp only [MealyMachine.evalDeltaFrom_cons, hd]
      exact ihd
    · simp only [MealyMachine.evalLambdaFrom_cons, hd, ho]
      exact congrArg (M.lambda s x :: ·) iho

theorem toMealyMachine_ofMealyMachine_equiv {kX kY n : ℕ} (hn : 0 < n)
    (M : MealyMachine (Fin kX) (Fin kY) (Fin n)) :
    ((ofMealyMachine M).toMealyMachine kX kY (ofMealyMachine_wellFormed hn M)).Equiv M := by
  intro w
  exact (toMealyMachine_ofMealyMachine_evalFrom hn M M.init w).2

/-- The number of states is bounded by the encoded length of a `FinMealy`. -/
theorem length_rows_le_encFinMealy (M : FinMealy) :
    M.rows.length ≤ (encFinMealy M).length := by
  have h1 := length_le_length_encList (encList (encPair encUnary encUnary)) M.rows
  enc_len [encFinMealy_apply]

/-- A well-formed `FinMealy` with `n` states over fixed alphabets `(kX, kY)` has encoded
length bounded by an explicit quadratic expression in `n`. -/
theorem length_encFinMealy_le {kX kY : ℕ} {M : FinMealy} (hM : M.WellFormed kX kY) :
    (encFinMealy M).length ≤
      2 * M.rows.length + 1 +
        M.rows.length * (2 * (kX * (4 * M.rows.length + 2 * kY + 3)) + 1) := by
  have hinit : (encUnary M.init).length ≤ M.rows.length := by
    simp only [encUnary_apply, List.length_replicate]
    exact hM.2.1.le
  have hrows :
      (encList (encList (encPair encUnary encUnary)) M.rows).length ≤
        M.rows.length * (2 * (kX * (4 * M.rows.length + 2 * kY + 3)) + 1) := by
    refine length_encList_le _ M.rows fun row hrow => ?_
    obtain ⟨hlen, hentry⟩ := hM.2.2 row hrow
    have hrowLen :
        (encList (encPair encUnary encUnary) row).length ≤
          row.length * (2 * (2 * M.rows.length + kY + 1) + 1) := by
      refine length_encList_le _ row fun e he => ?_
      obtain ⟨he1, he2⟩ := hentry e he
      rw [length_encPair]
      simp only [encUnary_apply, List.length_replicate]
      omega
    rw [hlen] at hrowLen
    have hmul : 2 * (2 * M.rows.length + kY + 1) + 1 = 4 * M.rows.length + 2 * kY + 3 := by
      omega
    rwa [hmul] at hrowLen
  rw [encFinMealy_apply, length_encPair]
  dsimp only
  omega

end FinMealy

/-! ### Concrete finite incompletely specified Mealy machines -/

/-- A concrete finite incompletely specified Mealy machine given by its initial state index
and a partial transition-output table `rows`. -/
@[ext]
structure FinISMealy where
  /-- Initial state index (in `0 .. rows.length - 1` when well-formed). -/
  init : ℕ
  /-- Partial transition-output table: `rows[s][y] = some (nextState, output)` if defined. -/
  rows : List (List (Option (ℕ × ℕ)))
  deriving DecidableEq, Repr, Inhabited

/-- Bit-string encoding of `FinISMealy`. -/
enc_structure encFinISMealy : FinISMealy where
  init : encUnary,
  rows : (encList (encList (encOption (encPair encUnary encUnary))))

namespace FinISMealy

/-- Well-formedness of a `FinISMealy` for input alphabet size `kY` and output alphabet size
`kZ`. -/
@[expose]
def WellFormed (kY kZ : ℕ) (N : FinISMealy) : Prop :=
  0 < N.rows.length ∧ N.init < N.rows.length ∧
    ∀ row ∈ N.rows, row.length = kY ∧
      ∀ o ∈ row, ∀ e, o = some e → e.1 < N.rows.length ∧ e.2 < kZ

/-- Executable Boolean check for `FinISMealy.WellFormed`. -/
def wellFormedBool (kY kZ : ℕ) (N : FinISMealy) : Bool :=
  decide (0 < N.rows.length) && decide (N.init < N.rows.length) &&
    N.rows.all fun row =>
      decide (row.length = kY) &&
        row.all fun o =>
          o.elim true fun e => decide (e.1 < N.rows.length) && decide (e.2 < kZ)

theorem wellFormedBool_eq_true_iff (kY kZ : ℕ) (N : FinISMealy) :
    N.wellFormedBool kY kZ = true ↔ N.WellFormed kY kZ := by
  simp only [wellFormedBool, WellFormed, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  constructor
  · rintro ⟨⟨h0, hi⟩, hrows⟩
    refine ⟨h0, hi, fun row hrow => ?_⟩
    obtain ⟨hlen, hent⟩ := hrows row hrow
    refine ⟨hlen, fun o ho e he => ?_⟩
    have h := hent o ho
    simpa [he] using h
  · rintro ⟨h0, hi, hrows⟩
    refine ⟨⟨h0, hi⟩, fun row hrow => ?_⟩
    obtain ⟨hlen, hent⟩ := hrows row hrow
    refine ⟨hlen, fun o ho => ?_⟩
    cases o with
    | none => simp
    | some e =>
      simpa using hent (some e) ho e rfl

/-- Checking well-formedness of a `FinISMealy` is polynomial-time for fixed alphabets. -/
@[fun_prop]
theorem computableInPolyTime_wellFormedBool (kY kZ : ℕ) :
    ComputableInPolyTime (wellFormedBool kY kZ) encFinISMealy encBool := by
  unfold wellFormedBool
  have h1 : ComputableInPolyTime (fun N : FinISMealy => decide (0 < N.rows.length))
      encFinISMealy encBool := by fun_prop
  have h2 : ComputableInPolyTime (fun N : FinISMealy => decide (N.init < N.rows.length))
      encFinISMealy encBool := by fun_prop
  have hrow : ComputableInPolyTime
      (fun p : FinISMealy × List (Option (ℕ × ℕ)) =>
        decide (p.2.length = kY) &&
          p.2.all fun o =>
            o.elim true fun e => decide (e.1 < p.1.rows.length) && decide (e.2 < kZ))
      (encPair encFinISMealy (encList (encOption (encPair encUnary encUnary)))) encBool := by
    have hlen : ComputableInPolyTime
        (fun p : FinISMealy × List (Option (ℕ × ℕ)) => decide (p.2.length = kY))
        (encPair encFinISMealy (encList (encOption (encPair encUnary encUnary)))) encBool := by
      have : (fun p : FinISMealy × List (Option (ℕ × ℕ)) => decide (p.2.length = kY)) =
          (fun p => p.2.length == kY) := by
        funext p; exact Bool.eq_iff_iff.mpr (by simp)
      rw [this]
      fun_prop
    have hentry : ComputableInPolyTime
        (fun q : (FinISMealy × List (Option (ℕ × ℕ))) × Option (ℕ × ℕ) =>
          q.2.elim true fun e => decide (e.1 < q.1.1.rows.length) && decide (e.2 < kZ))
        (encPair (encPair encFinISMealy (encList (encOption (encPair encUnary encUnary))))
          (encOption (encPair encUnary encUnary))) encBool := by
      exact optionElimWithInput (snd _ _) (const true) (by fun_prop)
    have hall : ComputableInPolyTime
        (fun p : FinISMealy × List (Option (ℕ × ℕ)) =>
          p.2.all fun o =>
            o.elim true fun e => decide (e.1 < p.1.rows.length) && decide (e.2 < kZ))
        (encPair encFinISMealy (encList (encOption (encPair encUnary encUnary)))) encBool :=
      allWith hentry id' (snd _ _)
    exact bool_and.comp (hlen.prod hall)
  have hallRows : ComputableInPolyTime
      (fun N : FinISMealy => N.rows.all fun row =>
        decide (row.length = kY) &&
          row.all fun o =>
            o.elim true fun e => decide (e.1 < N.rows.length) && decide (e.2 < kZ))
      encFinISMealy encBool :=
    allWith hrow id' (encFinISMealy_rows_polyTime id')
  exact bool_and.comp ((bool_and.comp (h1.prod h2)).prod hallRows)

/-- Totalized partial transition-output lookup on a `FinISMealy` table. -/
@[expose]
def stepAt (N : FinISMealy) (s y : ℕ) : Option (ℕ × ℕ) :=
  (N.rows.getD s []).getD y none

/-- Projection equation for `FinISMealy.stepAt`. -/
theorem stepAt_eq_getD (N : FinISMealy) (s y : ℕ) :
    N.stepAt s y = (N.rows.getD s []).getD y none := rfl

theorem stepAt_eq_getElem {kY kZ : ℕ} {N : FinISMealy} (hN : N.WellFormed kY kZ)
    {s y : ℕ} (hs : s < N.rows.length) (hy : y < kY) :
    N.stepAt s y = (N.rows[s]'hs)[y]'(by
      have hrow := (hN.2.2 _ (List.getElem_mem hs)).1
      omega) := by
  have hrow := (hN.2.2 _ (List.getElem_mem hs)).1
  have hy' : y < (N.rows[s]'hs).length := by omega
  simp [stepAt, List.getElem?_eq_getElem hs, List.getElem?_eq_getElem hy']

theorem stepAt_lt {kY kZ : ℕ} {N : FinISMealy} (hN : N.WellFormed kY kZ)
    {s y : ℕ} (hs : s < N.rows.length) (hy : y < kY) {e : ℕ × ℕ}
    (he : N.stepAt s y = some e) :
    e.1 < N.rows.length ∧ e.2 < kZ := by
  rw [stepAt_eq_getElem hN hs hy] at he
  exact (hN.2.2 _ (List.getElem_mem hs)).2 _ (List.getElem_mem _) e he

/-- Reading an entry of `N.rows` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_stepAt {γ : Type} {enc : γ ↪ List Bool}
    {N : γ → FinISMealy} {s y : γ → ℕ}
    (hN : ComputableInPolyTime N enc encFinISMealy)
    (hs : ComputableInPolyTime s enc encUnary)
    (hy : ComputableInPolyTime y enc encUnary) :
    ComputableInPolyTime (fun a => (N a).stepAt (s a) (y a)) enc
      (encOption (encPair encUnary encUnary)) := by
  unfold stepAt
  fun_prop

/-- Convert a well-formed `FinISMealy` into an abstract `ISMealyMachine` over `Fin kY`,
`Fin kZ`, and `Fin N.rows.length`. -/
def toISMealyMachine (kY kZ : ℕ) (N : FinISMealy) (hN : N.WellFormed kY kZ) :
    ISMealyMachine (Fin kY) (Fin kZ) (Fin N.rows.length) where
  step s y :=
    match h : N.stepAt s.1 y.1 with
    | none => none
    | some e =>
      have hlt := stepAt_lt hN s.2 y.2 h
      some (⟨e.1, hlt.1⟩, ⟨e.2, hlt.2⟩)
  init := ⟨N.init, hN.2.1⟩

theorem toISMealyMachine_step_eq_none_iff (kY kZ : ℕ) (N : FinISMealy) (hN : N.WellFormed kY kZ)
    (s : Fin N.rows.length) (y : Fin kY) :
    (N.toISMealyMachine kY kZ hN).step s y = none ↔ N.stepAt s.1 y.1 = none := by
  unfold toISMealyMachine
  dsimp only
  split <;> simp_all

theorem toISMealyMachine_step_eq_some_iff (kY kZ : ℕ) (N : FinISMealy) (hN : N.WellFormed kY kZ)
    (s t : Fin N.rows.length) (y : Fin kY) (z : Fin kZ) :
    (N.toISMealyMachine kY kZ hN).step s y = some (t, z) ↔ N.stepAt s.1 y.1 = some (t.1, z.1) := by
  unfold toISMealyMachine
  dsimp only
  split
  · rename_i h
    simp [h]
  · rename_i e h
    rcases e with ⟨e1, e2⟩
    simp [h, Fin.ext_iff]

theorem toISMealyMachine_init (kY kZ : ℕ) (N : FinISMealy) (hN : N.WellFormed kY kZ) :
    ((N.toISMealyMachine kY kZ hN).init).1 = N.init := by rfl

/-- Tabulate an abstract `ISMealyMachine (Fin kY) (Fin kZ) (Fin n)` into a `FinISMealy`. -/
def ofISMealyMachine {kY kZ n : ℕ} (N : ISMealyMachine (Fin kY) (Fin kZ) (Fin n)) : FinISMealy where
  init := N.init.1
  rows := (List.finRange n).map fun s =>
    (List.finRange kY).map fun y =>
      (N.step s y).map fun p => (p.1.1, p.2.1)

@[simp]
theorem ofISMealyMachine_rows_length {kY kZ n : ℕ}
    (N : ISMealyMachine (Fin kY) (Fin kZ) (Fin n)) :
    (ofISMealyMachine N).rows.length = n := by
  simp [ofISMealyMachine]

theorem ofISMealyMachine_wellFormed {kY kZ n : ℕ} (hn : 0 < n)
    (N : ISMealyMachine (Fin kY) (Fin kZ) (Fin n)) :
    (ofISMealyMachine N).WellFormed kY kZ := by
  refine ⟨by simp [hn], by simp [ofISMealyMachine, N.init.2], ?_⟩
  intro row hrow
  simp only [ofISMealyMachine, List.mem_map, List.mem_finRange, true_and] at hrow
  rcases hrow with ⟨s, rfl⟩
  refine ⟨by simp, ?_⟩
  intro o ho e he
  simp only [List.mem_map, List.mem_finRange, true_and] at ho
  rcases ho with ⟨y, rfl⟩
  cases hstep : N.step s y with
  | none => simp [hstep] at he
  | some p =>
    simp only [hstep, Option.map_some, Option.some.injEq] at he
    subst he
    simp [p.1.2, p.2.2]

theorem ofISMealyMachine_stepAt {kY kZ n : ℕ}
    (N : ISMealyMachine (Fin kY) (Fin kZ) (Fin n)) (s : Fin n) (y : Fin kY) :
    (ofISMealyMachine N).stepAt s.1 y.1 = (N.step s y).map fun p => (p.1.1, p.2.1) := by
  simp [stepAt, ofISMealyMachine]

theorem toISMealyMachine_ofISMealyMachine_evalFrom {kY kZ n : ℕ} (hn : 0 < n)
    (N : ISMealyMachine (Fin kY) (Fin kZ) (Fin n))
    (s : Fin n) (w : List (Fin kY)) :
    let N' := (ofISMealyMachine N).toISMealyMachine kY kZ (ofISMealyMachine_wellFormed hn N)
    let s' : Fin (ofISMealyMachine N).rows.length := ⟨s.1, by simp [s.2]⟩
    (N'.evalFrom s' w).map (fun p => (p.1.1, p.2)) =
      (N.evalFrom s w).map (fun p => (p.1.1, p.2)) := by
  induction w generalizing s with
  | nil => simp [ISMealyMachine.evalFrom_nil]
  | cons y w ih =>
    have hstep := ofISMealyMachine_stepAt N s y
    cases hN : N.step s y with
    | none =>
      have hnone : ((ofISMealyMachine N).toISMealyMachine kY kZ
          (ofISMealyMachine_wellFormed hn N)).step ⟨s.1, by simp [s.2]⟩ y = none := by
        rw [toISMealyMachine_step_eq_none_iff, hstep, hN]; rfl
      simp [ISMealyMachine.evalFrom_cons, hN, hnone]
    | some p =>
      have hsome : ((ofISMealyMachine N).toISMealyMachine kY kZ
          (ofISMealyMachine_wellFormed hn N)).step ⟨s.1, by simp [s.2]⟩ y =
          some (⟨p.1.1, by simp [p.1.2]⟩, p.2) := by
        rw [toISMealyMachine_step_eq_some_iff, hstep, hN]; rfl
      simp only [ISMealyMachine.evalFrom_cons, hN, hsome]
      have hrec := ih p.1
      cases h1 : ((ofISMealyMachine N).toISMealyMachine kY kZ
          (ofISMealyMachine_wellFormed hn N)).evalFrom ⟨p.1.1, by simp [p.1.2]⟩ w <;>
        cases h2 : N.evalFrom p.1 w <;> simp_all

theorem toISMealyMachine_ofISMealyMachine_eval {kY kZ n : ℕ} (hn : 0 < n)
    (N : ISMealyMachine (Fin kY) (Fin kZ) (Fin n)) (w : List (Fin kY)) :
    (((ofISMealyMachine N).toISMealyMachine kY kZ (ofISMealyMachine_wellFormed hn N)).eval w).map
        Prod.snd =
      (N.eval w).map Prod.snd := by
  have h := toISMealyMachine_ofISMealyMachine_evalFrom hn N N.init w
  simp only [ISMealyMachine.eval_eq_evalFrom]
  have hinit : ((ofISMealyMachine N).toISMealyMachine kY kZ
      (ofISMealyMachine_wellFormed hn N)).init = ⟨N.init.1, by simp [N.init.2]⟩ := by
    ext; rw [toISMealyMachine_init]; rfl
  rw [hinit]
  cases h1 : ((ofISMealyMachine N).toISMealyMachine kY kZ
      (ofISMealyMachine_wellFormed hn N)).evalFrom ⟨N.init.1, by simp [N.init.2]⟩ w <;>
    cases h2 : N.evalFrom N.init w <;> simp_all

/-- The number of states is bounded by the encoded length of a `FinISMealy`. -/
theorem length_rows_le_encFinISMealy (N : FinISMealy) :
    N.rows.length ≤ (encFinISMealy N).length := by
  have h1 := length_le_length_encList
    (encList (encOption (encPair encUnary encUnary))) N.rows
  enc_len [encFinISMealy_apply]

end FinISMealy

/-! ### Decision problem instances and encodings -/

/-- Instance of the $n$-replaceability decision problem (Problem 2 in arXiv:2105.10292):
a cascade composition `tail ∘ head` and a binary-encoded state bound `bound`. -/
@[ext]
structure TailReplaceInstance where
  /-- The head Mealy machine `H`. -/
  head : FinMealy
  /-- The tail Mealy machine `T`. -/
  tail : FinMealy
  /-- Target upper bound `n` on the state count of a replacement `T'`. -/
  bound : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Bit-string encoding of `TailReplaceInstance` (with `bound` encoded in binary). -/
enc_structure encTailReplaceInstance : TailReplaceInstance where
  head : encFinMealy,
  tail : encFinMealy,
  bound : encNat

/-- Instance of the IS Mealy machine $n$-implementability decision problem (Pfleeger 1973):
an IS Mealy machine `machine` and a binary-encoded state bound `bound`. -/
@[ext]
structure ISMealyInstance where
  /-- The incompletely specified Mealy machine `N`. -/
  machine : FinISMealy
  /-- Target upper bound `n` on the state count of an implementation. -/
  bound : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Bit-string encoding of `ISMealyInstance` (with `bound` encoded in binary). -/
enc_structure encISMealyInstance : ISMealyInstance where
  machine : encFinISMealy,
  bound : encNat

/-- Instance of the Tail Synthesis feasibility decision problem (Section 5.1):
a head Mealy machine `head` and a target Mealy machine `target`. -/
@[ext]
structure TailSynthesisInstance where
  /-- The head Mealy machine `H`. -/
  head : FinMealy
  /-- The target Mealy machine `M`. -/
  target : FinMealy
  deriving DecidableEq, Repr, Inhabited

/-- Bit-string encoding of `TailSynthesisInstance`. -/
enc_structure encTailSynthesisInstance : TailSynthesisInstance where
  head : encFinMealy,
  target : encFinMealy

/-! ### Semantic decision languages -/

/-- The $n$-replaceability decision problem (Problem 2) over fixed alphabets
`Fin kX`, `Fin kY`, `Fin kZ`: `(H, T, n)` is a YES-instance iff `H` and `T` are well-formed
and `T` is `n`-replaceable in the cascade composition `T ∘ H`. -/
@[expose]
def TailNReplaceable (kX kY kZ : ℕ) : Set TailReplaceInstance :=
  {inst | ∃ (hH : inst.head.WellFormed kX kY) (hT : inst.tail.WellFormed kY kZ),
    MealyMachine.IsNReplaceable (inst.tail.toMealyMachine kY kZ hT)
      (inst.head.toMealyMachine kX kY hH) inst.bound}

/-- The IS Mealy machine $n$-implementability decision problem (Pfleeger 1973) over fixed
alphabets `Fin kY`, `Fin kZ`: `(N, n)` is a YES-instance iff `N` is well-formed and
`n`-implementable. -/
@[expose]
def ISMealyNImplementable (kY kZ : ℕ) : Set ISMealyInstance :=
  {inst | ∃ (hN : inst.machine.WellFormed kY kZ),
    (inst.machine.toISMealyMachine kY kZ hN).IsNImplementable inst.bound}

/-- The Tail Synthesis feasibility decision problem (Section 5.1) over fixed alphabets
`Fin kX`, `Fin kY`, `Fin kZ`: `(H, M)` is a YES-instance iff `H` and `M` are well-formed
and there exists a finite Mealy machine `T` with `T ∘ H ≡ M`. -/
@[expose]
def TailSynthesisFeasible (kX kY kZ : ℕ) : Set TailSynthesisInstance :=
  {inst | ∃ (hH : inst.head.WellFormed kX kY) (hM : inst.target.WellFormed kX kZ)
      (S_T : Type) (_ : Finite S_T) (T : MealyMachine (Fin kY) (Fin kZ) S_T),
    (T.cascade (inst.head.toMealyMachine kX kY hH)).Equiv (inst.target.toMealyMachine kX kZ hM)}

end Papers.arxiv_2105_10292
