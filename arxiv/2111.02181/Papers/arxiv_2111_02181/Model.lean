module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Helmut Prodinger, "Kn\"odel walks in a
   B\"ohm-Hornik environment", arXiv:2111.02181, https://arxiv.org/abs/2111.02181. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Rat.Defs
public import Mathlib.Logic.Encodable.Basic
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Knödel Walks in a Böhm–Hornik Environment: Walk Model and Univariate Recursions

This module formalizes the state-space, transition, enumerative, and univariate generating-function
foundations for Knödel's online bin-packing walk in a two-periodic Böhm–Hornik environment under
standard Lean axioms.

Unit-capacity bins receive arriving small items (`1 / 3`) and large items (`2 / 3`) without
look-ahead. Open-bin states consist either of `count` partially filled `2 / 3` bins
(`BinConfig.bins count`) or one `1 / 3` bin (`BinConfig.partialOneThird`). In a two-periodic
Böhm–Hornik environment with parameter `α`, large items arrive with weight `α` and small items with
weight `1 - α` at even-indexed steps, and the weights swap at odd-indexed steps. Pairing
`BinConfig` with the step-parity boolean yields the two-layer graph `KbhState` via `binParityEquiv`.

## Main declarations

* `Item`, `Item.size`, `BinConfig`, `BinConfig.openVolume`, `BinConfig.step`,
  `BinConfig.completedBins`, `BinConfig.openVolume_step_add_completedBins`: Knödel's online
  bin-packing items, open-bin states, transitions, and exact volume conservation.
* `arrivalWeight`, `runItems`, `wordWeight`: two-periodic Böhm–Hornik arrival weights and item
  word execution.
* `KbhState`, `binParityEquiv`, `stepWeight`, `outNeighbors`, `inNeighbors`,
  `sum_outNeighbors_stepWeight`, `hasSum_stepWeight`: the two-layer state graph, conjugation with
  `(BinConfig.step, arrivalWeight)`, finite neighborhoods, and row-sum conservation.
* `reachProb`, `supportFinset`, `reachProb_eq_sum_words`, `sum_supportFinset_reachProb`,
  `hasSum_reachProb`, `tsum_reachProb`: exact `n`-step weights from `.upper 0`, word-sum
  equivalence, forward Kolmogorov step, support and parity vanishing laws, and probability
  conservation.
* `upperGF`, `lowerGF`, `extraPGF`, `extraQGF`, `upperEval`, `lowerEval`, `extraPEval`,
  `extraQEval`: formal (`R⟦X⟧`) and real analytic (`|z| < 1`) generating functions, summability
  across states, all 10 single-step recursions, and all 18 low-degree Taylor coefficients.

## Source correspondence

* `Item`, `BinConfig`, `arrivalWeight`, `runItems`, `wordWeight`: Section 1,
  `main.tex`, lines 196–206.
* `KbhState`, `binParityEquiv`, `stepWeight`, `outNeighbors`, `inNeighbors`: Section 1, Figure 3
  (``), `main.tex`, lines 207–292.
* `reachProb`, formal/analytic generating functions, and the 10 recursions: Section 2,
  `main.tex`, lines 302–318.
* Low-degree Taylor coefficients of `f_0..f_3` and `g_0..g_3`: Section 2,
  `main.tex`, lines 518–544.

## Formalization Notes

None in the scope of this module.
-/

public section

open scoped PowerSeries

namespace Papers.arxiv_2111_02181

/-! ### 1. Knödel online bin-packing and two-periodic Böhm–Hornik arrivals -/

/-- Arriving item types in Knödel's online bin-packing model (`1 / 3` small, `2 / 3` large). -/
inductive Item : Type | small | large deriving DecidableEq

/-- Finite enumeration of `{.small, .large}`. -/
instance instFintypeItem : Fintype Item where
  elems := {.small, .large}
  complete := by rintro (_ | _) <;> simp

/-- Summing a function over `Item` evaluates it on `.small` and `.large`. -/
@[simp] theorem sum_item {M : Type*} [AddCommMonoid M] (f : Item → M) :
    (∑ it : Item, f it) = f .small + f .large := by
  change (∑ it ∈ ({Item.small, Item.large} : Finset Item), f it) = f .small + f .large; simp

/-- Rational volume of an arriving item (`1 / 3` for `.small` and `2 / 3` for `.large`). -/
def Item.size : Item → ℚ | .small => 1 / 3 | .large => 2 / 3

/-- Explicit case-split formula for `Item.size`. -/
theorem Item.size_def (it : Item) :
    it.size = match it with | .small => 1 / 3 | .large => 2 / 3 := by rfl
/-- A small item has rational volume `1 / 3`. -/
@[simp, grind =] theorem Item.size_small : Item.small.size = 1 / 3 := by rfl
/-- A large item has rational volume `2 / 3`. -/
@[simp, grind =] theorem Item.size_large : Item.large.size = 2 / 3 := by rfl
/-- Every item has strictly positive volume. -/
theorem Item.size_pos (it : Item) : 0 < it.size := by cases it <;> norm_num [Item.size]

/-- Open-bin configuration in Knödel's online bin-packing algorithm: either `count` bins filled to
`2 / 3` each (`bins count`) or one `1 / 3` bin (`partialOneThird`). -/
inductive BinConfig : Type | bins (count : ℕ) | partialOneThird deriving DecidableEq

/-- Total rational volume currently stored in partially filled bins. -/
def BinConfig.openVolume : BinConfig → ℚ
  | .bins count => (2 / 3 : ℚ) * count | .partialOneThird => 1 / 3

/-- Explicit definition of `BinConfig.openVolume`. -/
theorem BinConfig.openVolume_def (c : BinConfig) : c.openVolume =
    match c with | .bins count => (2 / 3 : ℚ) * count | .partialOneThird => 1 / 3 := by rfl
/-- Open volume of `i` bins filled to `2 / 3` each. -/
@[simp, grind =] theorem BinConfig.openVolume_bins (i : ℕ) :
    (BinConfig.bins i).openVolume = (2 / 3 : ℚ) * i := by rfl
/-- Open volume of the single `1 / 3`-filled bin configuration. -/
@[simp, grind =] theorem BinConfig.openVolume_partialOneThird :
    BinConfig.partialOneThird.openVolume = 1 / 3 := by rfl

/-- Online transition of an open-bin configuration upon arrival of an item. -/
def BinConfig.step : BinConfig → Item → BinConfig
  | .bins 0, .large => .bins 1 | .bins 0, .small => .partialOneThird
  | .bins (i + 1), .large => .bins (i + 2) | .bins (i + 1), .small => .bins i
  | .partialOneThird, .large => .bins 0 | .partialOneThird, .small => .bins 1

/-- Explicit definition of `BinConfig.step`. -/
theorem BinConfig.step_def (c : BinConfig) (it : Item) : c.step it =
    match c, it with
    | .bins 0, .large => .bins 1 | .bins 0, .small => .partialOneThird
    | .bins (i + 1), .large => .bins (i + 2) | .bins (i + 1), .small => .bins i
    | .partialOneThird, .large => .bins 0 | .partialOneThird, .small => .bins 1 := by rfl
/-- A large item arriving at `bins i` opens one additional `2 / 3` bin. -/
@[simp, grind =] theorem BinConfig.step_bins_large (i : ℕ) :
    (BinConfig.bins i).step .large = .bins (i + 1) := by cases i <;> rfl
/-- A small item arriving at `bins 0` creates a single `1 / 3`-filled bin. -/
@[simp, grind =] theorem BinConfig.step_bins_zero_small :
    (BinConfig.bins 0).step .small = .partialOneThird := by rfl
/-- A small item arriving at `bins (i + 1)` completes one `2 / 3` bin. -/
@[simp, grind =] theorem BinConfig.step_bins_succ_small (i : ℕ) :
    (BinConfig.bins (i + 1)).step .small = .bins i := by rfl
/-- A large item arriving at `partialOneThird` completes the `1 / 3` bin, leaving `bins 0`. -/
@[simp, grind =] theorem BinConfig.step_partialOneThird_large :
    BinConfig.partialOneThird.step .large = .bins 0 := by rfl
/-- A small item arriving at `partialOneThird` combines to `bins 1`. -/
@[simp, grind =] theorem BinConfig.step_partialOneThird_small :
    BinConfig.partialOneThird.step .small = .bins 1 := by rfl

/-- Number of unit-capacity bins closed during a single arrival step (`0` or `1`). -/
def BinConfig.completedBins : BinConfig → Item → ℕ
  | .bins (_ + 1), .small => 1 | .partialOneThird, .large => 1 | _, _ => 0

/-- Explicit definition of `BinConfig.completedBins`. -/
theorem BinConfig.completedBins_def (c : BinConfig) (it : Item) : c.completedBins it =
    match c, it with
    | .bins (_ + 1), .small => 1 | .partialOneThird, .large => 1 | _, _ => 0 := by rfl
/-- Large arrivals at `bins i` never close a bin. -/
@[simp, grind =] theorem BinConfig.completedBins_bins_large (i : ℕ) :
    (BinConfig.bins i).completedBins .large = 0 := by cases i <;> rfl
/-- A small arrival at `bins 0` does not close a bin. -/
@[simp, grind =] theorem BinConfig.completedBins_bins_zero_small :
    (BinConfig.bins 0).completedBins .small = 0 := by rfl
/-- A small arrival at `bins (i + 1)` closes one unit-capacity bin. -/
@[simp, grind =] theorem BinConfig.completedBins_bins_succ_small (i : ℕ) :
    (BinConfig.bins (i + 1)).completedBins .small = 1 := by rfl
/-- A large arrival at `partialOneThird` closes the open `1 / 3` bin. -/
@[simp, grind =] theorem BinConfig.completedBins_partialOneThird_large :
    BinConfig.partialOneThird.completedBins .large = 1 := by rfl
/-- A small arrival at `partialOneThird` does not close a bin. -/
@[simp, grind =] theorem BinConfig.completedBins_partialOneThird_small :
    BinConfig.completedBins .partialOneThird .small = 0 := by rfl

/-- Exact volume conservation for Knödel's online bin-packing transition. -/
theorem BinConfig.openVolume_step_add_completedBins (c : BinConfig) (it : Item) :
    (c.step it).openVolume + (c.completedBins it : ℚ) = c.openVolume + it.size := by
  rcases c with (_ | i) | _ <;> cases it <;> simp <;> ring

/-- Small and large arrivals from the same `BinConfig` always lead to distinct configurations. -/
theorem BinConfig.step_small_ne_step_large (c : BinConfig) : c.step .small ≠ c.step .large := by
  rcases c with (_ | i) | _ <;> simp; omega

section Arrival

variable {R : Type*}

/-- Single-step arrival weight in a two-periodic Böhm–Hornik environment with parameter `α`. -/
def arrivalWeight [Ring R] (α : R) (oddStep : Bool) (it : Item) : R :=
  match oddStep, it with
  | false, .large => α | false, .small => 1 - α
  | true, .large => 1 - α | true, .small => α

/-- Explicit definition of `arrivalWeight`. -/
theorem arrivalWeight_def [Ring R] (α : R) (oddStep : Bool) (it : Item) :
    arrivalWeight α oddStep it = match oddStep, it with
      | false, .large => α | false, .small => 1 - α
      | true, .large => 1 - α | true, .small => α := by rfl
/-- Even-step arrival weight of a large item is `α`. -/
@[simp, grind =] theorem arrivalWeight_false_large [Ring R] (α : R) :
    arrivalWeight α false .large = α := by rfl
/-- Even-step arrival weight of a small item is `1 - α`. -/
@[simp, grind =] theorem arrivalWeight_false_small [Ring R] (α : R) :
    arrivalWeight α false .small = 1 - α := by rfl
/-- Odd-step arrival weight of a large item is `1 - α`. -/
@[simp, grind =] theorem arrivalWeight_true_large [Ring R] (α : R) :
    arrivalWeight α true .large = 1 - α := by rfl
/-- Odd-step arrival weight of a small item is `α`. -/
@[simp, grind =] theorem arrivalWeight_true_small [Ring R] (α : R) :
    arrivalWeight α true .small = α := by rfl
/-- At either step parity, the arrival weights of `.small` and `.large` sum to `1`. -/
theorem sum_arrivalWeight [Ring R] (α : R) (oddStep : Bool) :
    (∑ it : Item, arrivalWeight α oddStep it) = 1 := by cases oddStep <;> simp

/-- Executes a list of arriving items from an initial `(BinConfig, Bool)` state, toggling parity. -/
def runItems : BinConfig × Bool → List Item → BinConfig × Bool
  | st, [] => st | (c, p), it :: rest => runItems (c.step it, !p) rest

/-- Explicit definition of `runItems`. -/
theorem runItems_def (st : BinConfig × Bool) (w : List Item) : runItems st w =
    match st, w with | st, [] => st | (c, p), it :: rest => runItems (c.step it, !p) rest := by
  cases st; cases w <;> rfl
/-- Running `[]` leaves the configuration and parity unchanged. -/
@[simp, grind =] theorem runItems_nil (st : BinConfig × Bool) : runItems st [] = st := by rfl
/-- Running `it :: rest` steps once by `it`, flips parity, and runs `rest`. -/
@[simp, grind =] theorem runItems_cons (c : BinConfig) (p : Bool) (it : Item) (rest : List Item) :
    runItems (c, p) (it :: rest) = runItems (c.step it, !p) rest := by rfl
/-- Running `w₁ ++ w₂` composes `runItems` sequentially. -/
@[simp, grind =] theorem runItems_append (st : BinConfig × Bool) (w₁ w₂ : List Item) :
    runItems st (w₁ ++ w₂) = runItems (runItems st w₁) w₂ := by
  induction w₁ generalizing st with
  | nil => rfl
  | cons it rest ih => rcases st with ⟨c, p⟩; exact ih (c.step it, !p)

/-- Product of two-periodic Böhm–Hornik arrival weights along an item word. -/
def wordWeight [CommRing R] (α : R) : Bool → List Item → R
  | _, [] => 1 | oddStep, it :: rest => arrivalWeight α oddStep it * wordWeight α (!oddStep) rest

/-- Explicit definition of `wordWeight`. -/
theorem wordWeight_def [CommRing R] (α : R) (oddStep : Bool) (w : List Item) :
    wordWeight α oddStep w = match w with
      | [] => 1 | it :: rest => arrivalWeight α oddStep it * wordWeight α (!oddStep) rest := by
  cases w <;> rfl
/-- The empty arrival word has weight `1`. -/
@[simp, grind =] theorem wordWeight_nil [CommRing R] (α : R) (oddStep : Bool) :
    wordWeight α oddStep [] = 1 := by rfl
/-- Consing an item multiplies the remaining word weight (at flipped parity) by its weight. -/
@[simp, grind =] theorem wordWeight_cons [CommRing R] (α : R) (p : Bool) (it : Item)
    (w : List Item) : wordWeight α p (it :: w) = arrivalWeight α p it * wordWeight α (!p) w := by
  rfl
/-- Appending `it` to `w` multiplies `wordWeight α p w` by the arrival weight at the end parity. -/
theorem wordWeight_append_singleton [CommRing R] (α : R) (c : BinConfig) (p : Bool)
    (w : List Item) (it : Item) :
    wordWeight α p (w ++ [it]) = wordWeight α p w * arrivalWeight α (runItems (c, p) w).2 it := by
  induction w generalizing c p with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.cons_append, wordWeight_cons, runItems_cons, ih (c.step hd) (!p), mul_assoc]

end Arrival

/-! ### 2. Two-layer Knödel–Böhm–Hornik state graph -/

/-- States of the two-layer Knödel–Böhm–Hornik directed graph (`upper i`, `lower i`, `extraP`,
`extraQ`). -/
inductive KbhState : Type | upper (i : ℕ) | lower (i : ℕ) | extraP | extraQ deriving DecidableEq

/-- Explicit encoding of `KbhState` via `(ℕ ⊕ ℕ) ⊕ Bool`. -/
instance instEncodableKbhState : Encodable KbhState :=
  Encodable.ofEquiv ((ℕ ⊕ ℕ) ⊕ Bool)
    { toFun := fun
        | .upper i => .inl (.inl i) | .lower i => .inl (.inr i)
        | .extraP => .inr true | .extraQ => .inr false
      invFun := fun
        | .inl (.inl i) => .upper i | .inl (.inr i) => .lower i
        | .inr true => .extraP | .inr false => .extraQ
      left_inv := by rintro (_ | _ | _ | _) <;> rfl
      right_inv := by rintro ((_ | _) | (_ | _)) <;> rfl }

/-- Countability of `KbhState`. -/
instance instCountableKbhState : Countable KbhState := instEncodableKbhState.countable

/-- Bijection between `(BinConfig, Bool)` and `KbhState`: `(.bins i, p)` maps to `.upper i` iff
`p = decide (i % 2 = 1)`, `(.partialOneThird, true) ↦ .extraP`, and
`(.partialOneThird, false) ↦ .extraQ`. -/
def binParityEquiv : BinConfig × Bool ≃ KbhState where
  toFun
    | (.bins i, p) => if p = decide (i % 2 = 1) then .upper i else .lower i
    | (.partialOneThird, true) => .extraP | (.partialOneThird, false) => .extraQ
  invFun
    | .upper i => (.bins i, decide (i % 2 = 1)) | .lower i => (.bins i, !decide (i % 2 = 1))
    | .extraP => (.partialOneThird, true) | .extraQ => (.partialOneThird, false)
  left_inv := by rintro ⟨_ | _, _ | _⟩ <;> simp <;> split_ifs with h <;> simp_all
  right_inv := by rintro (i | i | _ | _) <;> simp

/-- Image of `(.bins i, p)` under `binParityEquiv`. -/
@[simp, grind =] theorem binParityEquiv_bins (i : ℕ) (p : Bool) :
    binParityEquiv (.bins i, p) = if p = decide (i % 2 = 1) then .upper i else .lower i := by rfl
/-- Image of `(.partialOneThird, true)` under `binParityEquiv`. -/
@[simp, grind =] theorem binParityEquiv_partialOneThird_true :
    binParityEquiv (.partialOneThird, true) = .extraP := by rfl
/-- Image of `(.partialOneThird, false)` under `binParityEquiv`. -/
@[simp, grind =] theorem binParityEquiv_partialOneThird_false :
    binParityEquiv (.partialOneThird, false) = .extraQ := by rfl
/-- Inverse image of `.upper i` under `binParityEquiv`. -/
@[simp, grind =] theorem binParityEquiv_symm_upper (i : ℕ) :
    binParityEquiv.symm (.upper i) = (.bins i, decide (i % 2 = 1)) := by rfl
/-- Inverse image of `.lower i` under `binParityEquiv`. -/
@[simp, grind =] theorem binParityEquiv_symm_lower (i : ℕ) :
    binParityEquiv.symm (.lower i) = (.bins i, !decide (i % 2 = 1)) := by rfl
/-- Inverse image of `.extraP` under `binParityEquiv`. -/
@[simp, grind =] theorem binParityEquiv_symm_extraP :
    binParityEquiv.symm .extraP = (.partialOneThird, true) := by rfl
/-- Inverse image of `.extraQ` under `binParityEquiv`. -/
@[simp, grind =] theorem binParityEquiv_symm_extraQ :
    binParityEquiv.symm .extraQ = (.partialOneThird, false) := by rfl

section Graph

variable {R : Type*}

/-- Single-step directed edge weight on the Knödel–Böhm–Hornik graph with parameter `α`. -/
def stepWeight [Ring R] (α : R) : KbhState → KbhState → R
  | .upper 0, .upper 1 => α | .upper 0, .extraP => 1 - α
  | .upper (i + 1), s' =>
      if (i + 1) % 2 = 0 then
        if s' = .upper (i + 2) then α else if s' = .upper i then 1 - α else 0
      else
        if s' = .upper (i + 2) then 1 - α else if s' = .upper i then α else 0
  | .extraP, .upper 0 => 1 - α | .extraP, .lower 1 => α
  | .lower 0, .lower 1 => 1 - α | .lower 0, .extraQ => α
  | .lower (i + 1), s' =>
      if (i + 1) % 2 = 0 then
        if s' = .lower (i + 2) then 1 - α else if s' = .lower i then α else 0
      else
        if s' = .lower (i + 2) then α else if s' = .lower i then 1 - α else 0
  | .extraQ, .lower 0 => α | .extraQ, .upper 1 => 1 - α
  | _, _ => 0

/-- Outgoing edge weights from `.upper 0`. -/
@[simp, grind =] theorem stepWeight_upper_zero [Ring R] (α : R) (s' : KbhState) :
    stepWeight α (.upper 0) s' =
      if s' = .upper 1 then α else if s' = .extraP then 1 - α else 0 := by
  rcases s' with (_ | _ | _) | _ | _ | _ <;> rfl
/-- Outgoing edge weights from `.upper (i + 1)`. -/
@[simp, grind =] theorem stepWeight_upper_succ [Ring R] (α : R) (i : ℕ) (s' : KbhState) :
    stepWeight α (.upper (i + 1)) s' =
      if (i + 1) % 2 = 0 then
        if s' = .upper (i + 2) then α else if s' = .upper i then 1 - α else 0
      else
        if s' = .upper (i + 2) then 1 - α else if s' = .upper i then α else 0 := by rfl
/-- Outgoing edge weights from `.extraP`. -/
@[simp, grind =] theorem stepWeight_extraP [Ring R] (α : R) (s' : KbhState) :
    stepWeight α .extraP s' =
      if s' = .upper 0 then 1 - α else if s' = .lower 1 then α else 0 := by
  rcases s' with (_ | _) | (_ | _ | _) | _ | _ <;> rfl
/-- Outgoing edge weights from `.lower 0`. -/
@[simp, grind =] theorem stepWeight_lower_zero [Ring R] (α : R) (s' : KbhState) :
    stepWeight α (.lower 0) s' =
      if s' = .lower 1 then 1 - α else if s' = .extraQ then α else 0 := by
  rcases s' with _ | (_ | _ | _) | _ | _ <;> rfl
/-- Outgoing edge weights from `.lower (i + 1)`. -/
@[simp, grind =] theorem stepWeight_lower_succ [Ring R] (α : R) (i : ℕ) (s' : KbhState) :
    stepWeight α (.lower (i + 1)) s' =
      if (i + 1) % 2 = 0 then
        if s' = .lower (i + 2) then 1 - α else if s' = .lower i then α else 0
      else
        if s' = .lower (i + 2) then α else if s' = .lower i then 1 - α else 0 := by rfl
/-- Outgoing edge weights from `.extraQ`. -/
@[simp, grind =] theorem stepWeight_extraQ [Ring R] (α : R) (s' : KbhState) :
    stepWeight α .extraQ s' =
      if s' = .lower 0 then α else if s' = .upper 1 then 1 - α else 0 := by
  rcases s' with (_ | _ | _) | (_ | _) | _ | _ <;> rfl

/-- Conjugating `(BinConfig.step, !·)` via `binParityEquiv` maps `arrivalWeight` to `stepWeight`. -/
theorem stepWeight_binParityEquiv_step [Ring R] (α : R) (c : BinConfig) (p : Bool) (it : Item) :
    stepWeight α (binParityEquiv (c, p)) (binParityEquiv (c.step it, !p)) =
      arrivalWeight α p it := by
  rcases c with (_ | i) | _
  · cases p <;> cases it <;> simp
  · rcases Nat.mod_two_eq_zero_or_one i with hi | hi <;> cases p <;> cases it
    all_goals
      have h1 : (i + 1) % 2 = (i % 2 + 1) % 2 := Nat.add_mod i 1 2
      have h2 : (i + 2) % 2 = i % 2 := by omega
      simp [hi, h1, h2]
  · cases p <;> cases it <;> simp

/-- Exact compatibility of `stepWeight` with `binParityEquiv`, `BinConfig.step`, and
`arrivalWeight` summed over arriving items. -/
theorem stepWeight_binParityEquiv_eq_sum [Ring R] (α : R) (c : BinConfig) (p : Bool)
    (s' : KbhState) : stepWeight α (binParityEquiv (c, p)) s' =
      ∑ it : Item, if binParityEquiv (c.step it, !p) = s' then arrivalWeight α p it else 0 := by
  rw [sum_item]
  have hne : binParityEquiv (c.step .small, !p) ≠ binParityEquiv (c.step .large, !p) := fun h ↦
    c.step_small_ne_step_large (Prod.mk.inj (binParityEquiv.injective h)).1
  rcases eq_or_ne (binParityEquiv (c.step .small, !p)) s' with rfl | hs
  · rw [ite_eq_left rfl, ite_eq_right hne.symm, add_zero]
    exact stepWeight_binParityEquiv_step α c p .small
  · rw [ite_eq_right hs, zero_add]
    rcases eq_or_ne (binParityEquiv (c.step .large, !p)) s' with rfl | hl
    · rw [ite_eq_left rfl]; exact stepWeight_binParityEquiv_step α c p .large
    · rw [ite_eq_right hl]
      rcases c with (_ | i) | _
      · cases p <;> simp at hs hl <;> simp [Ne.symm hs, Ne.symm hl]
      · rcases Nat.mod_two_eq_zero_or_one i with hi | hi <;> cases p
        all_goals
          have h1 : (i + 1) % 2 = (i % 2 + 1) % 2 := Nat.add_mod i 1 2
          have h2 : (i + 2) % 2 = i % 2 := by omega
          simp [hi, h1, h2] at hs hl ⊢; simp [Ne.symm hs, Ne.symm hl]
      · cases p <;> simp at hs hl <;> simp [Ne.symm hs, Ne.symm hl]

/-- Finite set of out-neighbors of a state in the Knödel–Böhm–Hornik graph. -/
def outNeighbors : KbhState → Finset KbhState
  | .upper 0 => {.upper 1, .extraP} | .upper (i + 1) => {.upper (i + 2), .upper i}
  | .extraP => {.upper 0, .lower 1} | .lower 0 => {.lower 1, .extraQ}
  | .lower (i + 1) => {.lower (i + 2), .lower i} | .extraQ => {.lower 0, .upper 1}

/-- Finite set of in-neighbors of a state in the Knödel–Böhm–Hornik graph. -/
def inNeighbors : KbhState → Finset KbhState
  | .upper 0 => {.upper 1, .extraP} | .upper 1 => {.upper 0, .upper 2, .extraQ}
  | .upper (i + 2) => {.upper (i + 1), .upper (i + 3)} | .extraP => {.upper 0}
  | .lower 0 => {.lower 1, .extraQ} | .lower 1 => {.lower 0, .lower 2, .extraP}
  | .lower (i + 2) => {.lower (i + 1), .lower (i + 3)} | .extraQ => {.lower 0}

/-- Duality between `outNeighbors` and `inNeighbors`: `s' ∈ outNeighbors s ↔ s ∈ inNeighbors s'`. -/
@[simp] theorem mem_outNeighbors_iff_mem_inNeighbors (s s' : KbhState) :
    s' ∈ outNeighbors s ↔ s ∈ inNeighbors s' := by
  rcases s with (_ | _ | i) | (_ | _ | i) | _ | _ <;>
    rcases s' with (_ | _ | j) | (_ | _ | j) | _ | _ <;>
    simp [outNeighbors, inNeighbors] <;> omega

/-- `stepWeight α s s'` vanishes whenever `s' ∉ outNeighbors s`. -/
theorem stepWeight_eq_zero_of_notMem_outNeighbors [Ring R] (α : R) {s s' : KbhState}
    (h : s' ∉ outNeighbors s) : stepWeight α s s' = 0 := by
  rcases s with (_ | i) | (_ | i) | _ | _ <;> simp [outNeighbors] at h
  · simp [h.1, h.2]
  · rw [stepWeight_upper_succ]; split_ifs <;> simp_all
  · simp [h.1, h.2]
  · rw [stepWeight_lower_succ]; split_ifs <;> simp_all
  · simp [h.1, h.2]
  · simp [h.1, h.2]

/-- `stepWeight α s s'` vanishes whenever `s ∉ inNeighbors s'`. -/
theorem stepWeight_eq_zero_of_notMem_inNeighbors [Ring R] (α : R) {s s' : KbhState}
    (h : s ∉ inNeighbors s') : stepWeight α s s' = 0 :=
  stepWeight_eq_zero_of_notMem_outNeighbors α (mt (mem_outNeighbors_iff_mem_inNeighbors s s').mp h)

/-- Outgoing transition weights from any state `s` sum to `1`. -/
@[simp] theorem sum_outNeighbors_stepWeight [Ring R] (α : R) (s : KbhState) :
    (∑ s' ∈ outNeighbors s, stepWeight α s s') = 1 := by
  rcases s with (_ | i) | (_ | i) | _ | _
  · simp [outNeighbors]
  · have hne : KbhState.upper (i + 2) ≠ KbhState.upper i := by simp
    rw [outNeighbors, Finset.sum_pair hne, stepWeight_upper_succ, stepWeight_upper_succ]
    rcases Nat.mod_two_eq_zero_or_one (i + 1) with h | h <;> simp [h]
  · simp [outNeighbors]
  · have hne : KbhState.lower (i + 2) ≠ KbhState.lower i := by simp
    rw [outNeighbors, Finset.sum_pair hne, stepWeight_lower_succ, stepWeight_lower_succ]
    rcases Nat.mod_two_eq_zero_or_one (i + 1) with h | h <;> simp [h]
  · simp [outNeighbors]
  · simp [outNeighbors]

end Graph

/-- For `α ∈ [0, 1]`, every single-step transition weight is nonnegative. -/
theorem stepWeight_nonneg {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (s s' : KbhState) :
    0 ≤ stepWeight α s s' := by
  rcases s with (_ | i) | (_ | i) | _ | _ <;> simp <;> split_ifs <;> linarith

/-- Over `ℝ`, the outgoing weights from any state `s` have unconditional infinite sum `1`. -/
theorem hasSum_stepWeight (α : ℝ) (s : KbhState) : HasSum (stepWeight α s) 1 := by
  rw [← sum_outNeighbors_stepWeight α s]
  exact hasSum_sum_of_ne_finset_zero fun _ hs' ↦ stepWeight_eq_zero_of_notMem_outNeighbors α hs'

/-! ### 3. Exact `n`-step reachability weights and structural laws -/

section ReachProb

variable {R : Type*} [CommRing R]

/-- Exact `n`-step transition weight from `.upper 0` to `s` in the Knödel–Böhm–Hornik graph. -/
def reachProb (α : R) : ℕ → KbhState → R
  | 0, s => if s = .upper 0 then 1 else 0
  | n + 1, s' => ∑ s ∈ inNeighbors s', reachProb α n s * stepWeight α s s'

/-- Explicit case-split definition of `reachProb`. -/
theorem reachProb_def (α : R) (n : ℕ) (s : KbhState) : reachProb α n s =
    match n with
    | 0 => if s = .upper 0 then 1 else 0
    | m + 1 => ∑ s₀ ∈ inNeighbors s, reachProb α m s₀ * stepWeight α s₀ s := by cases n <;> rfl
/-- Zero-step reachability weight from `.upper 0`. -/
theorem reachProb_zero (α : R) (s : KbhState) :
    reachProb α 0 s = if s = .upper 0 then 1 else 0 := by rfl
/-- Backward one-step sum defining `reachProb α (n + 1) s'`. -/
theorem reachProb_succ (α : R) (n : ℕ) (s' : KbhState) :
    reachProb α (n + 1) s' = ∑ s ∈ inNeighbors s', reachProb α n s * stepWeight α s s' := by rfl
/-- At `n = 0`, `.upper 0` has reachability weight `1`. -/
@[simp, grind =] theorem reachProb_zero_upper_zero (α : R) : reachProb α 0 (.upper 0) = 1 := by rfl
/-- At `n = 0`, `.upper (i + 1)` has reachability weight `0`. -/
@[simp, grind =] theorem reachProb_zero_upper_succ (α : R) (i : ℕ) :
    reachProb α 0 (.upper (i + 1)) = 0 := by rfl
/-- At `n = 0`, every lower-layer state `.lower i` has reachability weight `0`. -/
@[simp, grind =] theorem reachProb_zero_lower (α : R) (i : ℕ) :
    reachProb α 0 (.lower i) = 0 := by rfl
/-- At `n = 0`, `.extraP` has reachability weight `0`. -/
@[simp, grind =] theorem reachProb_zero_extraP (α : R) : reachProb α 0 .extraP = 0 := by rfl
/-- At `n = 0`, `.extraQ` has reachability weight `0`. -/
@[simp, grind =] theorem reachProb_zero_extraQ (α : R) : reachProb α 0 .extraQ = 0 := by rfl

/-- Single-step recurrence for `reachProb` at `.upper 0`. -/
@[simp, grind =] theorem reachProb_succ_upper_zero (α : R) (n : ℕ) :
    reachProb α (n + 1) (.upper 0) =
      (1 - α) * reachProb α n .extraP + α * reachProb α n (.upper 1) := by
  simp [reachProb_succ, inNeighbors]; ring

/-- Single-step recurrence for `reachProb` at `.upper 1`. -/
@[simp, grind =] theorem reachProb_succ_upper_one (α : R) (n : ℕ) : reachProb α (n + 1) (.upper 1) =
    α * reachProb α n (.upper 0) + (1 - α) * reachProb α n (.upper 2) +
      (1 - α) * reachProb α n .extraQ := by
  rw [reachProb_succ, inNeighbors, Finset.sum_insert (by simp), Finset.sum_pair (by simp)]
  simp; ring

/-- General single-step recurrence for `reachProb` at `.upper (i + 2)`. -/
theorem reachProb_succ_upper_add_two (α : R) (n i : ℕ) : reachProb α (n + 1) (.upper (i + 2)) =
    if i % 2 = 0 then (1 - α) * reachProb α n (.upper (i + 1)) + α * reachProb α n (.upper (i + 3))
    else α * reachProb α n (.upper (i + 1)) + (1 - α) * reachProb α n (.upper (i + 3)) := by
  rw [reachProb_succ, inNeighbors, Finset.sum_pair (by simp)]
  have h1 : (i + 1) % 2 = (i % 2 + 1) % 2 := Nat.add_mod i 1 2
  have h3 : (i + 3) % 2 = (i % 2 + 1) % 2 := by omega
  rcases Nat.mod_two_eq_zero_or_one i with hi | hi <;> simp [hi, h1, h3] <;> ring

/-- Single-step recurrence for `reachProb` at `.upper (2 * k + 2)`. -/
@[simp, grind =] theorem reachProb_succ_upper_even (α : R) (n k : ℕ) :
    reachProb α (n + 1) (.upper (2 * k + 2)) =
      (1 - α) * reachProb α n (.upper (2 * k + 1)) + α * reachProb α n (.upper (2 * k + 3)) := by
  simpa using reachProb_succ_upper_add_two α n (2 * k)
/-- Single-step recurrence for `reachProb` at `.upper (2 * k + 3)`. -/
@[simp, grind =] theorem reachProb_succ_upper_odd (α : R) (n k : ℕ) :
    reachProb α (n + 1) (.upper (2 * k + 3)) =
      α * reachProb α n (.upper (2 * k + 2)) + (1 - α) * reachProb α n (.upper (2 * k + 4)) := by
  simpa [Nat.add_assoc] using reachProb_succ_upper_add_two α n (2 * k + 1)
/-- Single-step recurrence for `reachProb` at `.extraP`. -/
@[simp, grind =] theorem reachProb_succ_extraP (α : R) (n : ℕ) :
    reachProb α (n + 1) .extraP = (1 - α) * reachProb α n (.upper 0) := by
  simp [reachProb_succ, inNeighbors, mul_comm]

/-- Single-step recurrence for `reachProb` at `.lower 0`. -/
@[simp, grind =] theorem reachProb_succ_lower_zero (α : R) (n : ℕ) :
    reachProb α (n + 1) (.lower 0) =
      α * reachProb α n .extraQ + (1 - α) * reachProb α n (.lower 1) := by
  simp [reachProb_succ, inNeighbors]; ring

/-- Single-step recurrence for `reachProb` at `.lower 1`. -/
@[simp, grind =] theorem reachProb_succ_lower_one (α : R) (n : ℕ) : reachProb α (n + 1) (.lower 1) =
    (1 - α) * reachProb α n (.lower 0) + α * reachProb α n (.lower 2) +
      α * reachProb α n .extraP := by
  rw [reachProb_succ, inNeighbors, Finset.sum_insert (by simp), Finset.sum_pair (by simp)]
  simp; ring

/-- General single-step recurrence for `reachProb` at `.lower (i + 2)`. -/
theorem reachProb_succ_lower_add_two (α : R) (n i : ℕ) : reachProb α (n + 1) (.lower (i + 2)) =
    if i % 2 = 0 then α * reachProb α n (.lower (i + 1)) + (1 - α) * reachProb α n (.lower (i + 3))
    else (1 - α) * reachProb α n (.lower (i + 1)) + α * reachProb α n (.lower (i + 3)) := by
  rw [reachProb_succ, inNeighbors, Finset.sum_pair (by simp)]
  have h1 : (i + 1) % 2 = (i % 2 + 1) % 2 := Nat.add_mod i 1 2
  have h3 : (i + 3) % 2 = (i % 2 + 1) % 2 := by omega
  rcases Nat.mod_two_eq_zero_or_one i with hi | hi <;> simp [hi, h1, h3] <;> ring

/-- Single-step recurrence for `reachProb` at `.lower (2 * k + 2)`. -/
@[simp, grind =] theorem reachProb_succ_lower_even (α : R) (n k : ℕ) :
    reachProb α (n + 1) (.lower (2 * k + 2)) =
      α * reachProb α n (.lower (2 * k + 1)) + (1 - α) * reachProb α n (.lower (2 * k + 3)) := by
  simpa using reachProb_succ_lower_add_two α n (2 * k)
/-- Single-step recurrence for `reachProb` at `.lower (2 * k + 3)`. -/
@[simp, grind =] theorem reachProb_succ_lower_odd (α : R) (n k : ℕ) :
    reachProb α (n + 1) (.lower (2 * k + 3)) =
      (1 - α) * reachProb α n (.lower (2 * k + 2)) + α * reachProb α n (.lower (2 * k + 4)) := by
  simpa [Nat.add_assoc] using reachProb_succ_lower_add_two α n (2 * k + 1)
/-- Single-step recurrence for `reachProb` at `.extraQ`. -/
@[simp, grind =] theorem reachProb_succ_extraQ (α : R) (n : ℕ) :
    reachProb α (n + 1) .extraQ = α * reachProb α n (.lower 0) := by
  simp [reachProb_succ, inNeighbors, mul_comm]

end ReachProb

/-- Finite superset containing all states reachable in at most `n` steps from `.upper 0`. -/
def supportFinset (n : ℕ) : Finset KbhState :=
  {.extraP, .extraQ} ∪ (Finset.range (n + 1)).image KbhState.upper ∪
    (Finset.range (n + 1)).image KbhState.lower

/-- Explicit definition of `supportFinset`. -/
theorem supportFinset_def (n : ℕ) : supportFinset n =
    {.extraP, .extraQ} ∪ (Finset.range (n + 1)).image KbhState.upper ∪
      (Finset.range (n + 1)).image KbhState.lower := by rfl
/-- Membership characterization for `supportFinset n`. -/
@[simp, grind =] theorem mem_supportFinset (n : ℕ) (s : KbhState) : s ∈ supportFinset n ↔
    match s with
    | .upper i => i ≤ n | .lower i => i ≤ n | .extraP => True | .extraQ => True := by
  rcases s with i | i | _ | _ <;> simp [supportFinset]

/-- Every out-neighbor of a state in `supportFinset n` belongs to `supportFinset (n + 1)`. -/
theorem outNeighbors_subset_supportFinset_succ {n : ℕ} {s : KbhState} (hs : s ∈ supportFinset n) :
    outNeighbors s ⊆ supportFinset (n + 1) := by
  intro s' hs'
  rcases s with (_ | i) | (_ | i) | _ | _
  all_goals
    simp only [outNeighbors, Finset.mem_insert, Finset.mem_singleton] at hs'
    simp only [mem_supportFinset] at hs ⊢
    rcases hs' with rfl | rfl <;> simp <;> omega

section SupportAndWords

variable {R : Type*} [CommRing R]

/-- `reachProb α n s` vanishes outside `supportFinset n`. -/
theorem reachProb_eq_zero_of_notMem_supportFinset (α : R) {n : ℕ} {s : KbhState}
    (hs : s ∉ supportFinset n) : reachProb α n s = 0 := by
  induction n generalizing s with
  | zero =>
    have h0 : s ≠ .upper 0 := by rintro rfl; simp at hs
    simp [reachProb_zero, h0]
  | succ n ih =>
    rw [reachProb_succ]
    refine Finset.sum_eq_zero fun s₀ hs₀ ↦ ?_
    have hs₀_not : s₀ ∉ supportFinset n := fun hmem ↦
      hs (outNeighbors_subset_supportFinset_succ hmem
        ((mem_outNeighbors_iff_mem_inNeighbors s₀ s).mpr hs₀))
    rw [ih hs₀_not, zero_mul]

/-- Upper-layer states with index `i > n` are unreachable in `n` steps. -/
theorem reachProb_upper_eq_zero_of_lt (α : R) {n i : ℕ} (h : n < i) :
    reachProb α n (.upper i) = 0 :=
  reachProb_eq_zero_of_notMem_supportFinset α (by simp [Nat.not_le.mpr h])
/-- Lower-layer states with index `i > n` are unreachable in `n` steps. -/
theorem reachProb_lower_eq_zero_of_lt (α : R) {n i : ℕ} (h : n < i) :
    reachProb α n (.lower i) = 0 :=
  reachProb_eq_zero_of_notMem_supportFinset α (by simp [Nat.not_le.mpr h])

/-- Forward Kolmogorov equation over `supportFinset n`. -/
theorem reachProb_succ_eq_sum_supportFinset (α : R) (n : ℕ) (s' : KbhState) :
    reachProb α (n + 1) s' = ∑ s ∈ supportFinset n, reachProb α n s * stepWeight α s s' := by
  rw [reachProb_succ]
  have h1 : (∑ s ∈ inNeighbors s', reachProb α n s * stepWeight α s s') =
      ∑ s ∈ supportFinset n ∩ inNeighbors s', reachProb α n s * stepWeight α s s' := by
    refine (Finset.sum_subset Finset.inter_subset_right fun s hs hnot ↦ ?_).symm
    have hs_not : s ∉ supportFinset n := fun hmem ↦ hnot (Finset.mem_inter.mpr ⟨hmem, hs⟩)
    rw [reachProb_eq_zero_of_notMem_supportFinset α hs_not, zero_mul]
  have h2 : (∑ s ∈ supportFinset n, reachProb α n s * stepWeight α s s') =
      ∑ s ∈ supportFinset n ∩ inNeighbors s', reachProb α n s * stepWeight α s s' := by
    refine (Finset.sum_subset Finset.inter_subset_left fun s hs hnot ↦ ?_).symm
    have hs_not : s ∉ inNeighbors s' := fun hmem ↦ hnot (Finset.mem_inter.mpr ⟨hs, hmem⟩)
    rw [stepWeight_eq_zero_of_notMem_inNeighbors α hs_not, mul_zero]
  exact h1.trans h2.symm

/-- Total `n`-step weight over `supportFinset n` equals `1` in every commutative ring `R`. -/
@[simp] theorem sum_supportFinset_reachProb (α : R) (n : ℕ) :
    (∑ s ∈ supportFinset n, reachProb α n s) = 1 := by
  induction n with
  | zero => rw [Finset.sum_eq_single (.upper 0)] <;> simp +contextual [reachProb_zero]
  | succ n ih =>
    simp_rw [reachProb_succ_eq_sum_supportFinset]; rw [Finset.sum_comm]
    have hrow : ∀ s ∈ supportFinset n,
        (∑ s' ∈ supportFinset (n + 1), reachProb α n s * stepWeight α s s') = reachProb α n s := by
      intro s hs; rw [← Finset.mul_sum]
      have hsub := outNeighbors_subset_supportFinset_succ hs
      have hzero : ∀ s' ∈ supportFinset (n + 1), s' ∉ outNeighbors s → stepWeight α s s' = 0 :=
        fun _ _ hs' ↦ stepWeight_eq_zero_of_notMem_outNeighbors α hs'
      rw [← Finset.sum_subset hsub hzero, sum_outNeighbors_stepWeight, mul_one]
    rw [Finset.sum_congr rfl hrow, ih]

private theorem binParityEquiv_step_mem_outNeighbors (c : BinConfig) (p : Bool) (it : Item) :
    binParityEquiv (c.step it, !p) ∈ outNeighbors (binParityEquiv (c, p)) := by
  rcases c with (_ | i) | _
  · cases p <;> cases it <;> simp [outNeighbors]
  · rcases Nat.mod_two_eq_zero_or_one i with hi | hi <;> cases p <;> cases it
    all_goals
      have h1 : (i + 1) % 2 = (i % 2 + 1) % 2 := Nat.add_mod i 1 2
      have h2 : (i + 2) % 2 = i % 2 := by omega
      simp [outNeighbors, hi, h1, h2]
  · cases p <;> cases it <;> simp [outNeighbors]

private theorem binParityEquiv_runItems_mem_supportFinset :
    ∀ (w : List Item) (c : BinConfig) (p : Bool) (n : ℕ),
      binParityEquiv (c, p) ∈ supportFinset n →
        binParityEquiv (runItems (c, p) w) ∈ supportFinset (n + w.length)
  | [], c, p, n, h => by simpa using h
  | it :: rest, c, p, n, h => by
    have hstep := outNeighbors_subset_supportFinset_succ h
      (binParityEquiv_step_mem_outNeighbors c p it)
    simpa [Nat.add_assoc, Nat.add_comm 1] using
      binParityEquiv_runItems_mem_supportFinset rest (c.step it) (!p) (n + 1) hstep

private theorem snd_runItems (w : List Item) (c : BinConfig) (p : Bool) :
    (runItems (c, p) w).2 = Bool.xor p (decide (w.length % 2 = 1)) := by
  induction w generalizing c p with
  | nil => simp
  | cons it rest ih =>
    rw [runItems_cons, ih]
    change Bool.xor (!p) (decide (rest.length % 2 = 1)) =
      Bool.xor p (decide ((rest.length + 1) % 2 = 1))
    rcases Nat.mod_two_eq_zero_or_one rest.length with hr | hr
    · have hr' : (rest.length + 1) % 2 = 1 := by omega
      cases p <;> simp [hr, hr']
    · have hr' : (rest.length + 1) % 2 = 0 := by omega
      cases p <;> simp [hr, hr']

/-- Path/word-sum characterization of `reachProb` over all arrival words `w : Fin n → Item`. -/
theorem reachProb_eq_sum_words (α : R) (n : ℕ) (s : KbhState) : reachProb α n s =
    ∑ w : Fin n → Item,
      if binParityEquiv (runItems (.bins 0, false) (List.ofFn w)) = s then
        wordWeight α false (List.ofFn w)
      else 0 := by
  induction n generalizing s with
  | zero => simp [reachProb_zero, eq_comm]
  | succ n ih =>
    rw [reachProb_succ_eq_sum_supportFinset]; simp_rw [ih, Finset.sum_mul]; rw [Finset.sum_comm]
    symm; rw [← (Fin.snocEquiv fun _ : Fin (n + 1) ↦ Item).sum_comp, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun w₀ _ ↦ ?_
    let l₀ := List.ofFn w₀
    let st := runItems (.bins 0, false) l₀
    have hmem : binParityEquiv st ∈ supportFinset n := by
      have h0 : binParityEquiv (.bins 0, false) ∈ supportFinset 0 := by simp
      simpa [l₀, st] using binParityEquiv_runItems_mem_supportFinset l₀ (.bins 0) false 0 h0
    have hcollapse : (∑ s₀ ∈ supportFinset n,
          (if binParityEquiv st = s₀ then wordWeight α false l₀ else 0) * stepWeight α s₀ s) =
        wordWeight α false l₀ * stepWeight α (binParityEquiv st) s := by
      rw [Finset.sum_eq_single (binParityEquiv st)]
      · simp
      · intro s₀ _ hs₀; rw [ite_eq_right hs₀.symm, zero_mul]
      · intro hnot; exact absurd hmem hnot
    rw [hcollapse, stepWeight_binParityEquiv_eq_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun it _ ↦ ?_
    have hsnoc : List.ofFn (Fin.snocEquiv (fun _ : Fin (n + 1) ↦ Item) (it, w₀)) = l₀ ++ [it] := by
      rw [Fin.snocEquiv_apply, List.ofFn_succ', List.concat_eq_append]; simp [l₀]
    have hrun1 : runItems st [it] = (st.1.step it, !st.2) := by rcases st with ⟨c, p⟩; rfl
    change (if binParityEquiv (runItems (.bins 0, false) _) = s then
        wordWeight α false _ else 0) =
      wordWeight α false l₀ *
        if binParityEquiv (st.1.step it, !st.2) = s then arrivalWeight α st.2 it else 0
    rw [hsnoc, runItems_append, wordWeight_append_singleton α (.bins 0) false l₀ it]
    change (if binParityEquiv (runItems st [it]) = s then
        wordWeight α false l₀ * arrivalWeight α st.2 it else 0) = _
    rw [hrun1, mul_ite, mul_zero]

private theorem reachProb_eq_zero_of_parity_ne (α : R) (n : ℕ) (s : KbhState)
    (h : (binParityEquiv.symm s).2 ≠ decide (n % 2 = 1)) : reachProb α n s = 0 := by
  rw [reachProb_eq_sum_words]
  refine Finset.sum_eq_zero fun w _ ↦ ite_eq_right fun hw ↦ h ?_
  have hsymm : runItems (.bins 0, false) (List.ofFn w) = binParityEquiv.symm s :=
    (binParityEquiv.symm_apply_apply _).symm.trans (congrArg binParityEquiv.symm hw)
  have hp := congrArg Prod.snd hsymm
  rw [snd_runItems, List.length_ofFn, Bool.false_xor] at hp; exact hp.symm

/-- Parity vanishing: `.upper (2 * j + 1)` has weight `0` at even step `2 * m`. -/
theorem reachProb_even_upper_odd (α : R) (m j : ℕ) : reachProb α (2 * m) (.upper (2 * j + 1)) = 0 :=
  reachProb_eq_zero_of_parity_ne α (2 * m) (.upper (2 * j + 1)) (by simp [Nat.add_mod])
/-- Parity vanishing: `.upper (2 * j)` has weight `0` at odd step `2 * m + 1`. -/
theorem reachProb_odd_upper_even (α : R) (m j : ℕ) : reachProb α (2 * m + 1) (.upper (2 * j)) = 0 :=
  reachProb_eq_zero_of_parity_ne α (2 * m + 1) (.upper (2 * j)) (by simp [Nat.add_mod])
/-- Parity vanishing: `.lower (2 * j)` has weight `0` at even step `2 * m`. -/
theorem reachProb_even_lower_even (α : R) (m j : ℕ) : reachProb α (2 * m) (.lower (2 * j)) = 0 :=
  reachProb_eq_zero_of_parity_ne α (2 * m) (.lower (2 * j)) (by simp)
/-- Parity vanishing: `.lower (2 * j + 1)` has weight `0` at odd step `2 * m + 1`. -/
theorem reachProb_odd_lower_odd (α : R) (m j : ℕ) :
    reachProb α (2 * m + 1) (.lower (2 * j + 1)) = 0 :=
  reachProb_eq_zero_of_parity_ne α (2 * m + 1) (.lower (2 * j + 1)) (by simp [Nat.add_mod])
/-- Parity vanishing: `.extraP` has weight `0` at even step `2 * m`. -/
theorem reachProb_even_extraP (α : R) (m : ℕ) : reachProb α (2 * m) .extraP = 0 :=
  reachProb_eq_zero_of_parity_ne α (2 * m) .extraP (by simp)
/-- Parity vanishing: `.extraQ` has weight `0` at odd step `2 * m + 1`. -/
theorem reachProb_odd_extraQ (α : R) (m : ℕ) : reachProb α (2 * m + 1) .extraQ = 0 :=
  reachProb_eq_zero_of_parity_ne α (2 * m + 1) .extraQ (by simp [Nat.add_mod])

end SupportAndWords

/-- For `α ∈ [0, 1]`, every `n`-step reachability probability is nonnegative. -/
theorem reachProb_nonneg {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (n : ℕ) (s : KbhState) :
    0 ≤ reachProb α n s := by
  induction n generalizing s with
  | zero => rw [reachProb_zero]; split_ifs <;> norm_num
  | succ n ih =>
    rw [reachProb_succ]
    exact Finset.sum_nonneg fun s₀ _ ↦ mul_nonneg (ih s₀) (stepWeight_nonneg hα0 hα1 s₀ s)
/-- For `α ∈ [0, 1]`, every `n`-step reachability probability is bounded above by `1`. -/
theorem reachProb_le_one {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (n : ℕ) (s : KbhState) :
    reachProb α n s ≤ 1 := by
  by_cases hs : s ∈ supportFinset n
  · rw [← sum_supportFinset_reachProb α n]
    exact Finset.single_le_sum (fun s₀ _ ↦ reachProb_nonneg hα0 hα1 n s₀) hs
  · rw [reachProb_eq_zero_of_notMem_supportFinset α hs]; norm_num
/-- Over `ℝ`, the `n`-step reachability weights over all states in `KbhState` have sum `1`. -/
theorem hasSum_reachProb (α : ℝ) (n : ℕ) : HasSum (reachProb α n) 1 := by
  rw [← sum_supportFinset_reachProb α n]
  exact hasSum_sum_of_ne_finset_zero fun _ hs ↦ reachProb_eq_zero_of_notMem_supportFinset α hs
/-- Over `ℝ`, `∑' s : KbhState, reachProb α n s = 1`. -/
@[simp] theorem tsum_reachProb (α : ℝ) (n : ℕ) : (∑' s : KbhState, reachProb α n s) = 1 :=
  (hasSum_reachProb α n).tsum_eq

/-! ### 4. Formal power series, real analytic evaluations, recursions, and low-degree terms -/

section FormalGF

open PowerSeries

variable {R : Type*} [CommRing R]

/-- Univariate formal power series `f_i(X)` for upper-layer state `.upper i`. -/
def upperGF (α : R) (i : ℕ) : R⟦X⟧ := mk fun n ↦ reachProb α n (.upper i)
/-- Univariate formal power series `g_i(X)` for lower-layer state `.lower i`. -/
def lowerGF (α : R) (i : ℕ) : R⟦X⟧ := mk fun n ↦ reachProb α n (.lower i)
/-- Univariate formal power series `P(X)` for `.extraP`. -/
def extraPGF (α : R) : R⟦X⟧ := mk fun n ↦ reachProb α n .extraP
/-- Univariate formal power series `Q(X)` for `.extraQ`. -/
def extraQGF (α : R) : R⟦X⟧ := mk fun n ↦ reachProb α n .extraQ

/-- Explicit definition of `upperGF`. -/
theorem upperGF_def (α : R) (i : ℕ) : upperGF α i = mk fun n ↦ reachProb α n (.upper i) := by rfl
/-- Explicit definition of `lowerGF`. -/
theorem lowerGF_def (α : R) (i : ℕ) : lowerGF α i = mk fun n ↦ reachProb α n (.lower i) := by rfl
/-- Explicit definition of `extraPGF`. -/
theorem extraPGF_def (α : R) : extraPGF α = mk fun n ↦ reachProb α n .extraP := by rfl
/-- Explicit definition of `extraQGF`. -/
theorem extraQGF_def (α : R) : extraQGF α = mk fun n ↦ reachProb α n .extraQ := by rfl

/-- `n`-th coefficient of `upperGF α i`. -/
@[simp, grind =] theorem coeff_upperGF (α : R) (i n : ℕ) :
    coeff n (upperGF α i) = reachProb α n (.upper i) := coeff_mk n _
/-- `n`-th coefficient of `lowerGF α i`. -/
@[simp, grind =] theorem coeff_lowerGF (α : R) (i n : ℕ) :
    coeff n (lowerGF α i) = reachProb α n (.lower i) := coeff_mk n _
/-- `n`-th coefficient of `extraPGF α`. -/
@[simp, grind =] theorem coeff_extraPGF (α : R) (n : ℕ) :
    coeff n (extraPGF α) = reachProb α n .extraP := coeff_mk n _
/-- `n`-th coefficient of `extraQGF α`. -/
@[simp, grind =] theorem coeff_extraQGF (α : R) (n : ℕ) :
    coeff n (extraQGF α) = reachProb α n .extraQ := coeff_mk n _

/-- Constant term of `upperGF α 0` is `1`. -/
@[simp, grind =] theorem constantCoeff_upperGF_zero (α : R) : constantCoeff (upperGF α 0) = 1 := by
  rfl
/-- Constant term of `upperGF α (i + 1)` is `0`. -/
@[simp, grind =] theorem constantCoeff_upperGF_succ (α : R) (i : ℕ) :
    constantCoeff (upperGF α (i + 1)) = 0 := by rfl
/-- Constant term of `lowerGF α i` is `0`. -/
@[simp, grind =] theorem constantCoeff_lowerGF (α : R) (i : ℕ) :
    constantCoeff (lowerGF α i) = 0 := by rfl
/-- Constant term of `extraPGF α` is `0`. -/
@[simp, grind =] theorem constantCoeff_extraPGF (α : R) : constantCoeff (extraPGF α) = 0 := by rfl
/-- Constant term of `extraQGF α` is `0`. -/
@[simp, grind =] theorem constantCoeff_extraQGF (α : R) : constantCoeff (extraQGF α) = 0 := by rfl

private theorem coeff_succ_C_mul_X_mul (c : R) (φ : R⟦X⟧) (n : ℕ) :
    coeff (n + 1) (C c * X * φ) = c * coeff n φ := by
  rw [mul_assoc, coeff_C_mul, coeff_succ_X_mul]

private theorem coeff_succ_one_sub_C_mul_X_mul (α : R) (φ : R⟦X⟧) (n : ℕ) :
    coeff (n + 1) ((1 - C α) * X * φ) = (1 - α) * coeff n φ := by
  rw [← map_one C, ← map_sub, coeff_succ_C_mul_X_mul]

/-- Formal power series recursion `f_{2k+2} = (1 - α) X f_{2k+1} + α X f_{2k+3}`. -/
theorem upperGF_even_succ (α : R) (k : ℕ) : upperGF α (2 * k + 2) =
    C (1 - α) * X * upperGF α (2 * k + 1) + C α * X * upperGF α (2 * k + 3) := by
  ext (_ | n); · simp
  simp [coeff_succ_C_mul_X_mul, coeff_succ_one_sub_C_mul_X_mul]
/-- Formal power series recursion `f_{2k+3} = α X f_{2k+2} + (1 - α) X f_{2k+4}`. -/
theorem upperGF_odd_succ (α : R) (k : ℕ) : upperGF α (2 * k + 3) =
    C α * X * upperGF α (2 * k + 2) + C (1 - α) * X * upperGF α (2 * k + 4) := by
  ext (_ | n); · simp
  simp [coeff_succ_C_mul_X_mul, coeff_succ_one_sub_C_mul_X_mul]
/-- Formal power series recursion `P = (1 - α) X f_0`. -/
theorem extraPGF_eq (α : R) : extraPGF α = C (1 - α) * X * upperGF α 0 := by
  ext (_ | n); · simp
  simp [coeff_succ_one_sub_C_mul_X_mul]
/-- Formal power series recursion `Q = α X g_0`. -/
theorem extraQGF_eq (α : R) : extraQGF α = C α * X * lowerGF α 0 := by
  ext (_ | n); · simp
  simp [coeff_succ_C_mul_X_mul]
/-- Formal power series recursion `f_1 = α X f_0 + (1 - α) X f_2 + (1 - α) X Q`. -/
theorem upperGF_one_extraQ (α : R) : upperGF α 1 =
    C α * X * upperGF α 0 + C (1 - α) * X * upperGF α 2 + C (1 - α) * X * extraQGF α := by
  ext (_ | n); · simp
  simp [coeff_succ_C_mul_X_mul, coeff_succ_one_sub_C_mul_X_mul]
/-- Eliminated formal power series recursion `f_1 = α X f_0 + (1 - α) X f_2 + (1 - α) α X^2 g_0`. -/
theorem upperGF_one (α : R) : upperGF α 1 =
    C α * X * upperGF α 0 + C (1 - α) * X * upperGF α 2 +
      C (1 - α) * C α * X ^ 2 * lowerGF α 0 := by
  rw [upperGF_one_extraQ, extraQGF_eq]; ring
/-- Formal power series recursion `f_0 = 1 + (1 - α) X P + α X f_1`. -/
theorem upperGF_zero_extraP (α : R) :
    upperGF α 0 = 1 + C (1 - α) * X * extraPGF α + C α * X * upperGF α 1 := by
  ext (_ | n); · simp
  simp [coeff_succ_C_mul_X_mul, coeff_succ_one_sub_C_mul_X_mul]
/-- Eliminated formal power series recursion `f_0 = 1 + (1 - α)^2 X^2 f_0 + α X f_1`. -/
theorem upperGF_zero (α : R) :
    upperGF α 0 = 1 + C (1 - α) ^ 2 * X ^ 2 * upperGF α 0 + C α * X * upperGF α 1 := by
  refine (upperGF_zero_extraP α).trans ?_; rw [extraPGF_eq]; ring
/-- Formal power series recursion `g_{2k+2} = α X g_{2k+1} + (1 - α) X g_{2k+3}`. -/
theorem lowerGF_even_succ (α : R) (k : ℕ) : lowerGF α (2 * k + 2) =
    C α * X * lowerGF α (2 * k + 1) + C (1 - α) * X * lowerGF α (2 * k + 3) := by
  ext (_ | n); · simp
  simp [coeff_succ_C_mul_X_mul, coeff_succ_one_sub_C_mul_X_mul]
/-- Formal power series recursion `g_{2k+3} = (1 - α) X g_{2k+2} + α X g_{2k+4}`. -/
theorem lowerGF_odd_succ (α : R) (k : ℕ) : lowerGF α (2 * k + 3) =
    C (1 - α) * X * lowerGF α (2 * k + 2) + C α * X * lowerGF α (2 * k + 4) := by
  ext (_ | n); · simp
  simp [coeff_succ_C_mul_X_mul, coeff_succ_one_sub_C_mul_X_mul]
/-- Formal power series recursion `g_1 = (1 - α) X g_0 + α X g_2 + α X P`. -/
theorem lowerGF_one_extraP (α : R) :
    lowerGF α 1 = C (1 - α) * X * lowerGF α 0 + C α * X * lowerGF α 2 + C α * X * extraPGF α := by
  ext (_ | n); · simp
  simp [coeff_succ_C_mul_X_mul, coeff_succ_one_sub_C_mul_X_mul]
/-- Eliminated formal power series recursion `g_1 = (1 - α) X g_0 + α X g_2 + α (1 - α) X^2 f_0`. -/
theorem lowerGF_one (α : R) : lowerGF α 1 =
    C (1 - α) * X * lowerGF α 0 + C α * X * lowerGF α 2 +
      C α * C (1 - α) * X ^ 2 * upperGF α 0 := by
  rw [lowerGF_one_extraP, extraPGF_eq]; ring
/-- Formal power series recursion `g_0 = α X Q + (1 - α) X g_1`. -/
theorem lowerGF_zero_extraQ (α : R) :
    lowerGF α 0 = C α * X * extraQGF α + C (1 - α) * X * lowerGF α 1 := by
  ext (_ | n); · simp
  simp [coeff_succ_C_mul_X_mul, coeff_succ_one_sub_C_mul_X_mul]
/-- Eliminated formal power series recursion `g_0 = α^2 X^2 g_0 + (1 - α) X g_1`. -/
theorem lowerGF_zero (α : R) :
    lowerGF α 0 = C α ^ 2 * X ^ 2 * lowerGF α 0 + C (1 - α) * X * lowerGF α 1 := by
  refine (lowerGF_zero_extraQ α).trans ?_; rw [extraQGF_eq]; ring

end FormalGF

/-- Real analytic generating function `f_i(z) = ∑' n, reachProb α n (.upper i) * z ^ n`. -/
noncomputable def upperEval (α z : ℝ) (i : ℕ) : ℝ := ∑' n : ℕ, reachProb α n (.upper i) * z ^ n
/-- Real analytic generating function `g_i(z) = ∑' n, reachProb α n (.lower i) * z ^ n`. -/
noncomputable def lowerEval (α z : ℝ) (i : ℕ) : ℝ := ∑' n : ℕ, reachProb α n (.lower i) * z ^ n
/-- Real analytic generating function `P(z) = ∑' n, reachProb α n .extraP * z ^ n`. -/
noncomputable def extraPEval (α z : ℝ) : ℝ := ∑' n : ℕ, reachProb α n .extraP * z ^ n
/-- Real analytic generating function `Q(z) = ∑' n, reachProb α n .extraQ * z ^ n`. -/
noncomputable def extraQEval (α z : ℝ) : ℝ := ∑' n : ℕ, reachProb α n .extraQ * z ^ n

/-- Explicit definition of `upperEval`. -/
theorem upperEval_def (α z : ℝ) (i : ℕ) :
    upperEval α z i = ∑' n : ℕ, reachProb α n (.upper i) * z ^ n := by rfl
/-- Explicit definition of `lowerEval`. -/
theorem lowerEval_def (α z : ℝ) (i : ℕ) :
    lowerEval α z i = ∑' n : ℕ, reachProb α n (.lower i) * z ^ n := by rfl
/-- Explicit definition of `extraPEval`. -/
theorem extraPEval_def (α z : ℝ) : extraPEval α z = ∑' n : ℕ, reachProb α n .extraP * z ^ n := by
  rfl
/-- Explicit definition of `extraQEval`. -/
theorem extraQEval_def (α z : ℝ) : extraQEval α z = ∑' n : ℕ, reachProb α n .extraQ * z ^ n := by
  rfl

/-- At `z = 0`, `upperEval α 0 0 = 1`. -/
@[simp, grind =] theorem upperEval_zero_zero (α : ℝ) : upperEval α 0 0 = 1 := by
  rw [upperEval_def, tsum_eq_single 0] <;> simp +contextual
/-- At `z = 0`, `upperEval α 0 (i + 1) = 0`. -/
@[simp, grind =] theorem upperEval_zero_succ (α : ℝ) (i : ℕ) : upperEval α 0 (i + 1) = 0 := by
  rw [upperEval_def, tsum_eq_single 0] <;> simp +contextual
/-- At `z = 0`, `lowerEval α 0 i = 0`. -/
@[simp, grind =] theorem lowerEval_zero (α : ℝ) (i : ℕ) : lowerEval α 0 i = 0 := by
  rw [lowerEval_def, tsum_eq_single 0] <;> simp +contextual
/-- At `z = 0`, `extraPEval α 0 = 0`. -/
@[simp, grind =] theorem extraPEval_zero (α : ℝ) : extraPEval α 0 = 0 := by
  rw [extraPEval_def, tsum_eq_single 0] <;> simp +contextual
/-- At `z = 0`, `extraQEval α 0 = 0`. -/
@[simp, grind =] theorem extraQEval_zero (α : ℝ) : extraQEval α 0 = 0 := by
  rw [extraQEval_def, tsum_eq_single 0] <;> simp +contextual

/-- Absolute summability of `reachProb α n s * z ^ n` for `α ∈ [0, 1]` and `|z| < 1`. -/
theorem summable_abs_reachProb_mul_pow {α z : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hz : |z| < 1)
    (s : KbhState) : Summable (fun n : ℕ ↦ |reachProb α n s * z ^ n|) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun n ↦ ?_)
    (summable_geometric_of_lt_one (abs_nonneg z) hz)
  rw [abs_mul, abs_pow, abs_of_nonneg (reachProb_nonneg hα0 hα1 n s)]
  exact mul_le_of_le_one_left (pow_nonneg (abs_nonneg z) n) (reachProb_le_one hα0 hα1 n s)
/-- Summability of `reachProb α n s * z ^ n` for `α ∈ [0, 1]` and `|z| < 1`. -/
theorem summable_reachProb_mul_pow {α z : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hz : |z| < 1)
    (s : KbhState) : Summable (fun n : ℕ ↦ reachProb α n s * z ^ n) :=
  (summable_abs_reachProb_mul_pow hα0 hα1 hz s).of_norm

private theorem abs_tsum_reachProb_le {α z : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hz : |z| < 1)
    (s : KbhState) : |∑' n : ℕ, reachProb α n s * z ^ n| ≤ ∑' n : ℕ, reachProb α n s * |z| ^ n := by
  have hnorm : Summable (fun n : ℕ ↦ ‖reachProb α n s * z ^ n‖) :=
    summable_abs_reachProb_mul_pow hα0 hα1 hz s
  refine (Real.norm_eq_abs _ ▸ norm_tsum_le_tsum_norm hnorm).trans_eq (tsum_congr fun n ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (reachProb_nonneg hα0 hα1 n s)]

/-- Triangle-inequality bound `|upperEval α z i| ≤ ∑' n, reachProb α n (.upper i) * |z| ^ n`. -/
theorem abs_upperEval_le {α z : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hz : |z| < 1) (i : ℕ) :
    |upperEval α z i| ≤ ∑' n : ℕ, reachProb α n (.upper i) * |z| ^ n :=
  abs_tsum_reachProb_le hα0 hα1 hz (.upper i)
/-- Triangle-inequality bound `|lowerEval α z i| ≤ ∑' n, reachProb α n (.lower i) * |z| ^ n`. -/
theorem abs_lowerEval_le {α z : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hz : |z| < 1) (i : ℕ) :
    |lowerEval α z i| ≤ ∑' n : ℕ, reachProb α n (.lower i) * |z| ^ n :=
  abs_tsum_reachProb_le hα0 hα1 hz (.lower i)

private theorem sum_range_inj_reachProb_le_one {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {f : ℕ → KbhState} (hf : Function.Injective f) (N n : ℕ) :
    (∑ i ∈ Finset.range N, reachProb α n (f i)) ≤ 1 := by
  rw [← Finset.sum_image (f := reachProb α n) (fun _ _ _ _ h ↦ hf h)]
  have hsub : (∑ s ∈ (Finset.range N).image f, reachProb α n s) =
      ∑ s ∈ (Finset.range N).image f ∩ supportFinset n, reachProb α n s := by
    refine (Finset.sum_subset Finset.inter_subset_left fun s hs hnot ↦ ?_).symm
    exact reachProb_eq_zero_of_notMem_supportFinset α fun hm ↦ hnot (Finset.mem_inter.mpr ⟨hs, hm⟩)
  rw [hsub, ← sum_supportFinset_reachProb α n]
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
    fun s _ _ ↦ reachProb_nonneg hα0 hα1 n s

private theorem summable_tsum_inj_abs_pow {α z : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hz : |z| < 1)
    {f : ℕ → KbhState} (hf : Function.Injective f) :
    Summable (fun i : ℕ ↦ ∑' n : ℕ, reachProb α n (f i) * |z| ^ n) := by
  have hgeom : Summable (fun n : ℕ ↦ |z| ^ n) := summable_geometric_of_lt_one (abs_nonneg z) hz
  refine summable_of_sum_range_le (c := ∑' n : ℕ, |z| ^ n)
    (fun i ↦ tsum_nonneg fun n ↦
      mul_nonneg (reachProb_nonneg hα0 hα1 n (f i)) (pow_nonneg (abs_nonneg z) n))
    fun N ↦ ?_
  have hrow : ∀ i ∈ Finset.range N, Summable (fun n : ℕ ↦ reachProb α n (f i) * |z| ^ n) :=
    fun i _ ↦ summable_reachProb_mul_pow hα0 hα1 (by simpa using hz) (f i)
  rw [← Summable.tsum_finsetSum hrow]
  refine Summable.tsum_le_tsum (fun n ↦ ?_)
    (hasSum_sum fun i hi ↦ (hrow i hi).hasSum).summable hgeom
  rw [← Finset.sum_mul]
  exact mul_le_of_le_one_left (pow_nonneg (abs_nonneg z) n)
    (sum_range_inj_reachProb_le_one hα0 hα1 hf N n)

/-- Summability across `i : ℕ` of `∑' n, reachProb α n (.upper i) * |z| ^ n`. -/
theorem summable_tsum_upper_abs_pow {α z : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hz : |z| < 1) :
    Summable (fun i : ℕ ↦ ∑' n : ℕ, reachProb α n (.upper i) * |z| ^ n) :=
  summable_tsum_inj_abs_pow hα0 hα1 hz fun _ _ h ↦ KbhState.upper.inj h
/-- Summability across `i : ℕ` of `∑' n, reachProb α n (.lower i) * |z| ^ n`. -/
theorem summable_tsum_lower_abs_pow {α z : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hz : |z| < 1) :
    Summable (fun i : ℕ ↦ ∑' n : ℕ, reachProb α n (.lower i) * |z| ^ n) :=
  summable_tsum_inj_abs_pow hα0 hα1 hz fun _ _ h ↦ KbhState.lower.inj h
/-- Absolute summability of `upperEval α z` across `i : ℕ` for `α ∈ [0, 1]` and `|z| < 1`. -/
theorem summable_abs_upperEval {α z : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hz : |z| < 1) :
    Summable (fun i : ℕ ↦ |upperEval α z i|) :=
  Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (abs_upperEval_le hα0 hα1 hz)
    (summable_tsum_upper_abs_pow hα0 hα1 hz)
/-- Absolute summability of `lowerEval α z` across `i : ℕ` for `α ∈ [0, 1]` and `|z| < 1`. -/
theorem summable_abs_lowerEval {α z : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hz : |z| < 1) :
    Summable (fun i : ℕ ↦ |lowerEval α z i|) :=
  Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (abs_lowerEval_le hα0 hα1 hz)
    (summable_tsum_lower_abs_pow hα0 hα1 hz)

private theorem tsum_reachProb_eq_zero_add {α z : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hz : |z| < 1)
    (s : KbhState) : (∑' n : ℕ, reachProb α n s * z ^ n) =
      reachProb α 0 s + z * ∑' n : ℕ, reachProb α (n + 1) s * z ^ n := by
  rw [(summable_reachProb_mul_pow hα0 hα1 hz s).tsum_eq_zero_add, pow_zero, mul_one,
    ← tsum_mul_left]
  exact congrArg (reachProb α 0 s + ·) (tsum_congr fun n ↦ by rw [pow_succ]; ring)

private theorem tsum_two_step {α z : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hz : |z| < 1) (c₁ c₂ : ℝ)
    (s₁ s₂ : KbhState) : (∑' n : ℕ, (c₁ * reachProb α n s₁ + c₂ * reachProb α n s₂) * z ^ n) =
      c₁ * (∑' n : ℕ, reachProb α n s₁ * z ^ n) + c₂ * ∑' n : ℕ, reachProb α n s₂ * z ^ n := by
  have h1 := (summable_reachProb_mul_pow hα0 hα1 hz s₁).mul_left c₁
  have h2 := (summable_reachProb_mul_pow hα0 hα1 hz s₂).mul_left c₂
  simp_rw [add_mul, mul_assoc]; rw [Summable.tsum_add h1 h2, tsum_mul_left, tsum_mul_left]

private theorem tsum_three_step {α z : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hz : |z| < 1)
    (c₁ c₂ c₃ : ℝ) (s₁ s₂ s₃ : KbhState) :
    (∑' n : ℕ, (c₁ * reachProb α n s₁ + c₂ * reachProb α n s₂ + c₃ * reachProb α n s₃) * z ^ n) =
      c₁ * (∑' n : ℕ, reachProb α n s₁ * z ^ n) + c₂ * (∑' n : ℕ, reachProb α n s₂ * z ^ n) +
        c₃ * ∑' n : ℕ, reachProb α n s₃ * z ^ n := by
  have h1 := (summable_reachProb_mul_pow hα0 hα1 hz s₁).mul_left c₁
  have h2 := (summable_reachProb_mul_pow hα0 hα1 hz s₂).mul_left c₂
  have h3 := (summable_reachProb_mul_pow hα0 hα1 hz s₃).mul_left c₃
  simp_rw [add_mul, mul_assoc]
  rw [Summable.tsum_add (h1.add h2) h3, Summable.tsum_add h1 h2, tsum_mul_left, tsum_mul_left,
    tsum_mul_left]

/-- Analytic recursion `P(z) = (1 - α) z f_0(z)`. -/
theorem extraPEval_eq {α z : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hz : |z| < 1) :
    extraPEval α z = (1 - α) * z * upperEval α z 0 := by
  rw [extraPEval_def, tsum_reachProb_eq_zero_add hα0 hα1 hz .extraP]
  simp only [reachProb_zero_extraP, zero_add, reachProb_succ_extraP, mul_assoc, tsum_mul_left,
    upperEval_def]; ring
/-- Analytic recursion `Q(z) = α z g_0(z)`. -/
theorem extraQEval_eq {α z : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hz : |z| < 1) :
    extraQEval α z = α * z * lowerEval α z 0 := by
  rw [extraQEval_def, tsum_reachProb_eq_zero_add hα0 hα1 hz .extraQ]
  simp only [reachProb_zero_extraQ, zero_add, reachProb_succ_extraQ, mul_assoc, tsum_mul_left,
    lowerEval_def]; ring
/-- Analytic recursion for even upper-layer generating functions `f_{2k+2}(z)`. -/
theorem upperEval_even_succ {α z : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hz : |z| < 1) (k : ℕ) :
    upperEval α z (2 * k + 2) =
      (1 - α) * z * upperEval α z (2 * k + 1) + α * z * upperEval α z (2 * k + 3) := by
  rw [upperEval_def, tsum_reachProb_eq_zero_add hα0 hα1 hz (.upper (2 * k + 2))]
  simp only [reachProb_zero_upper_succ, zero_add, reachProb_succ_upper_even]
  rw [tsum_two_step hα0 hα1 hz, ← upperEval_def, ← upperEval_def]; ring
/-- Analytic recursion for odd upper-layer generating functions `f_{2k+3}(z)`. -/
theorem upperEval_odd_succ {α z : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hz : |z| < 1) (k : ℕ) :
    upperEval α z (2 * k + 3) =
      α * z * upperEval α z (2 * k + 2) + (1 - α) * z * upperEval α z (2 * k + 4) := by
  rw [upperEval_def, tsum_reachProb_eq_zero_add hα0 hα1 hz (.upper (2 * k + 3))]
  simp only [reachProb_zero_upper_succ, zero_add, reachProb_succ_upper_odd]
  rw [tsum_two_step hα0 hα1 hz, ← upperEval_def, ← upperEval_def]; ring
/-- Analytic recursion `f_1(z) = α z f_0(z) + (1 - α) z f_2(z) + (1 - α) z Q(z)`. -/
theorem upperEval_one_extraQ {α z : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hz : |z| < 1) :
    upperEval α z 1 =
      α * z * upperEval α z 0 + (1 - α) * z * upperEval α z 2 + (1 - α) * z * extraQEval α z := by
  rw [upperEval_def, tsum_reachProb_eq_zero_add hα0 hα1 hz (.upper 1)]
  simp only [reachProb_zero_upper_succ, zero_add, reachProb_succ_upper_one]
  rw [tsum_three_step hα0 hα1 hz, ← upperEval_def, ← upperEval_def, ← extraQEval_def]; ring
/-- Eliminated analytic recursion for `f_1(z)`. -/
theorem upperEval_one {α z : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hz : |z| < 1) : upperEval α z 1 =
    α * z * upperEval α z 0 + (1 - α) * z * upperEval α z 2 +
      (1 - α) * α * z ^ 2 * lowerEval α z 0 := by
  rw [upperEval_one_extraQ hα0 hα1 hz, extraQEval_eq hα0 hα1 hz]; ring
/-- Analytic recursion `f_0(z) = 1 + (1 - α) z P(z) + α z f_1(z)`. -/
theorem upperEval_zero_extraP {α z : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hz : |z| < 1) :
    upperEval α z 0 = 1 + (1 - α) * z * extraPEval α z + α * z * upperEval α z 1 := by
  rw [upperEval_def, tsum_reachProb_eq_zero_add hα0 hα1 hz (.upper 0)]
  simp only [reachProb_zero_upper_zero, reachProb_succ_upper_zero]
  rw [tsum_two_step hα0 hα1 hz, ← extraPEval_def, ← upperEval_def]; ring
/-- Eliminated analytic recursion `f_0(z) = 1 + (1 - α)^2 z^2 f_0(z) + α z f_1(z)`. -/
theorem upperEval_zero {α z : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hz : |z| < 1) :
    upperEval α z 0 = 1 + (1 - α) ^ 2 * z ^ 2 * upperEval α z 0 + α * z * upperEval α z 1 := by
  refine (upperEval_zero_extraP hα0 hα1 hz).trans ?_; rw [extraPEval_eq hα0 hα1 hz]; ring
/-- Analytic recursion for even lower-layer generating functions `g_{2k+2}(z)`. -/
theorem lowerEval_even_succ {α z : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hz : |z| < 1) (k : ℕ) :
    lowerEval α z (2 * k + 2) =
      α * z * lowerEval α z (2 * k + 1) + (1 - α) * z * lowerEval α z (2 * k + 3) := by
  rw [lowerEval_def, tsum_reachProb_eq_zero_add hα0 hα1 hz (.lower (2 * k + 2))]
  simp only [reachProb_zero_lower, zero_add, reachProb_succ_lower_even]
  rw [tsum_two_step hα0 hα1 hz, ← lowerEval_def, ← lowerEval_def]; ring
/-- Analytic recursion for odd lower-layer generating functions `g_{2k+3}(z)`. -/
theorem lowerEval_odd_succ {α z : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hz : |z| < 1) (k : ℕ) :
    lowerEval α z (2 * k + 3) =
      (1 - α) * z * lowerEval α z (2 * k + 2) + α * z * lowerEval α z (2 * k + 4) := by
  rw [lowerEval_def, tsum_reachProb_eq_zero_add hα0 hα1 hz (.lower (2 * k + 3))]
  simp only [reachProb_zero_lower, zero_add, reachProb_succ_lower_odd]
  rw [tsum_two_step hα0 hα1 hz, ← lowerEval_def, ← lowerEval_def]; ring
/-- Analytic recursion `g_1(z) = (1 - α) z g_0(z) + α z g_2(z) + α z P(z)`. -/
theorem lowerEval_one_extraP {α z : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hz : |z| < 1) :
    lowerEval α z 1 =
      (1 - α) * z * lowerEval α z 0 + α * z * lowerEval α z 2 + α * z * extraPEval α z := by
  rw [lowerEval_def, tsum_reachProb_eq_zero_add hα0 hα1 hz (.lower 1)]
  simp only [reachProb_zero_lower, zero_add, reachProb_succ_lower_one]
  rw [tsum_three_step hα0 hα1 hz, ← lowerEval_def, ← lowerEval_def, ← extraPEval_def]; ring
/-- Eliminated analytic recursion for `g_1(z)`. -/
theorem lowerEval_one {α z : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hz : |z| < 1) : lowerEval α z 1 =
    (1 - α) * z * lowerEval α z 0 + α * z * lowerEval α z 2 +
      α * (1 - α) * z ^ 2 * upperEval α z 0 := by
  rw [lowerEval_one_extraP hα0 hα1 hz, extraPEval_eq hα0 hα1 hz]; ring
/-- Analytic recursion `g_0(z) = α z Q(z) + (1 - α) z g_1(z)`. -/
theorem lowerEval_zero_extraQ {α z : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hz : |z| < 1) :
    lowerEval α z 0 = α * z * extraQEval α z + (1 - α) * z * lowerEval α z 1 := by
  rw [lowerEval_def, tsum_reachProb_eq_zero_add hα0 hα1 hz (.lower 0)]
  simp only [reachProb_zero_lower, zero_add, reachProb_succ_lower_zero]
  rw [tsum_two_step hα0 hα1 hz, ← extraQEval_def, ← lowerEval_def]; ring
/-- Eliminated analytic recursion `g_0(z) = α^2 z^2 g_0(z) + (1 - α) z g_1(z)`. -/
theorem lowerEval_zero_eq {α z : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hz : |z| < 1) :
    lowerEval α z 0 = α ^ 2 * z ^ 2 * lowerEval α z 0 + (1 - α) * z * lowerEval α z 1 := by
  refine (lowerEval_zero_extraQ hα0 hα1 hz).trans ?_; rw [extraQEval_eq hα0 hα1 hz]; ring

/-! #### Explicit low-degree polynomial coefficients of `f_0..f_3` and `g_0..g_3` -/

section LowDegree

variable {R : Type*} [CommRing R]

/-- `[X^0] f_0 = 1`. -/
theorem coeff_zero_upperGF_zero (α : R) : PowerSeries.coeff 0 (upperGF α 0) = 1 := by simp
/-- `[X^1] f_1 = α`. -/
theorem coeff_one_upperGF_one (α : R) : PowerSeries.coeff 1 (upperGF α 1) = α := by simp

private theorem reachProb_one_extraP (α : R) : reachProb α 1 .extraP = 1 - α := by simp

/-- `[X^2] f_0 = 2 * α ^ 2 + 1 - 2 * α`. -/
theorem coeff_two_upperGF_zero (α : R) :
    PowerSeries.coeff 2 (upperGF α 0) = 2 * α ^ 2 + 1 - 2 * α := by
  rw [coeff_upperGF, reachProb_succ_upper_zero, reachProb_one_extraP]
  have h1 : reachProb α 1 (.upper 1) = α := by simp
  rw [h1]; ring
/-- `[X^2] f_2 = α * (1 - α)`. -/
theorem coeff_two_upperGF_two (α : R) : PowerSeries.coeff 2 (upperGF α 2) = α * (1 - α) := by
  rw [coeff_upperGF, reachProb_succ_upper_add_two α 1 0, ite_eq_left rfl,
    reachProb_upper_eq_zero_of_lt α (by omega : 1 < 3)]; simp; ring
/-- `[X^2] g_1 = α * (1 - α)`. -/
theorem coeff_two_lowerGF_one (α : R) : PowerSeries.coeff 2 (lowerGF α 1) = α * (1 - α) := by
  rw [coeff_lowerGF, reachProb_succ_lower_one,
    reachProb_lower_eq_zero_of_lt α (by omega : 1 < 2), reachProb_one_extraP]
  have h0 : reachProb α 1 (.lower 0) = 0 := by simp
  rw [h0]; ring

private theorem reachProb_three_extraP (α : R) :
    reachProb α 3 .extraP = (1 - α) * (2 * α ^ 2 + 1 - 2 * α) := by
  rw [reachProb_succ_extraP, ← coeff_upperGF, coeff_two_upperGF_zero]

/-- `[X^3] f_1 = (3 * α ^ 2 - 4 * α + 2) * α`. -/
theorem coeff_three_upperGF_one (α : R) :
    PowerSeries.coeff 3 (upperGF α 1) = (3 * α ^ 2 - 4 * α + 2) * α := by
  have hQ : reachProb α 2 .extraQ = 0 := by rw [reachProb_succ_extraQ]; simp
  rw [coeff_upperGF, reachProb_succ_upper_one, ← coeff_upperGF α 0 2, coeff_two_upperGF_zero,
    ← coeff_upperGF α 2 2, coeff_two_upperGF_two, hQ]; ring
/-- `[X^3] f_3 = (1 - α) * α ^ 2`. -/
theorem coeff_three_upperGF_three (α : R) :
    PowerSeries.coeff 3 (upperGF α 3) = (1 - α) * α ^ 2 := by
  rw [coeff_upperGF, reachProb_succ_upper_add_two α 2 1, ite_eq_right (by decide),
    ← coeff_upperGF α 2 2, coeff_two_upperGF_two,
    reachProb_upper_eq_zero_of_lt α (by omega : 2 < 4)]; ring
/-- `[X^3] g_0 = α * (1 - α) ^ 2`. -/
theorem coeff_three_lowerGF_zero (α : R) : PowerSeries.coeff 3 (lowerGF α 0) = α * (1 - α) ^ 2 := by
  have hQ : reachProb α 2 .extraQ = 0 := by rw [reachProb_succ_extraQ]; simp
  rw [coeff_lowerGF, reachProb_succ_lower_zero, hQ, ← coeff_lowerGF α 1 2, coeff_two_lowerGF_one]
  ring
/-- `[X^3] g_2 = (1 - α) * α ^ 2`. -/
theorem coeff_three_lowerGF_two (α : R) : PowerSeries.coeff 3 (lowerGF α 2) = (1 - α) * α ^ 2 := by
  rw [coeff_lowerGF, reachProb_succ_lower_add_two α 2 0, ite_eq_left rfl,
    ← coeff_lowerGF α 1 2, coeff_two_lowerGF_one,
    reachProb_lower_eq_zero_of_lt α (by omega : 2 < 3)]; ring

private theorem reachProb_four_extraQ (α : R) : reachProb α 4 .extraQ = α ^ 2 * (1 - α) ^ 2 := by
  rw [reachProb_succ_extraQ, ← coeff_lowerGF, coeff_three_lowerGF_zero]; ring
private theorem reachProb_four_upper_four (α : R) :
    reachProb α 4 (.upper 4) = (1 - α) ^ 2 * α ^ 2 := by
  rw [reachProb_succ_upper_add_two α 3 2, ite_eq_left rfl, ← coeff_upperGF α 3 3,
    coeff_three_upperGF_three, reachProb_upper_eq_zero_of_lt α (by omega : 3 < 5)]; ring

/-- `[X^4] f_0 = 5 * α ^ 4 - 10 * α ^ 3 + 9 * α ^ 2 - 4 * α + 1`. -/
theorem coeff_four_upperGF_zero (α : R) :
    PowerSeries.coeff 4 (upperGF α 0) = 5 * α ^ 4 - 10 * α ^ 3 + 9 * α ^ 2 - 4 * α + 1 := by
  rw [coeff_upperGF, reachProb_succ_upper_zero, reachProb_three_extraP, ← coeff_upperGF α 1 3,
    coeff_three_upperGF_one]; ring
/-- `[X^4] f_2 = 2 * (1 - α) * (2 * α ^ 2 + 1 - 2 * α) * α`. -/
theorem coeff_four_upperGF_two (α : R) :
    PowerSeries.coeff 4 (upperGF α 2) = 2 * (1 - α) * (2 * α ^ 2 + 1 - 2 * α) * α := by
  rw [coeff_upperGF, reachProb_succ_upper_add_two α 3 0, ite_eq_left rfl, ← coeff_upperGF α 1 3,
    coeff_three_upperGF_one, ← coeff_upperGF α 3 3, coeff_three_upperGF_three]; ring
/-- `[X^4] g_1 = 2 * (1 - α) * (2 * α ^ 2 + 1 - 2 * α) * α`. -/
theorem coeff_four_lowerGF_one (α : R) :
    PowerSeries.coeff 4 (lowerGF α 1) = 2 * (1 - α) * (2 * α ^ 2 + 1 - 2 * α) * α := by
  rw [coeff_lowerGF, reachProb_succ_lower_one, ← coeff_lowerGF α 0 3, coeff_three_lowerGF_zero,
    ← coeff_lowerGF α 2 3, coeff_three_lowerGF_two, reachProb_three_extraP]; ring
/-- `[X^4] g_3 = α ^ 2 * (1 - α) ^ 2`. -/
theorem coeff_four_lowerGF_three (α : R) :
    PowerSeries.coeff 4 (lowerGF α 3) = α ^ 2 * (1 - α) ^ 2 := by
  rw [coeff_lowerGF, reachProb_succ_lower_add_two α 3 1, ite_eq_right (by decide),
    ← coeff_lowerGF α 2 3, coeff_three_lowerGF_two,
    reachProb_lower_eq_zero_of_lt α (by omega : 3 < 4)]; ring

/-- `[X^5] f_1 = (8 * α ^ 4 - 19 * α ^ 3 + 20 * α ^ 2 - 11 * α + 3) * α`. -/
theorem coeff_five_upperGF_one (α : R) : PowerSeries.coeff 5 (upperGF α 1) =
    (8 * α ^ 4 - 19 * α ^ 3 + 20 * α ^ 2 - 11 * α + 3) * α := by
  rw [coeff_upperGF, reachProb_succ_upper_one, ← coeff_upperGF α 0 4, coeff_four_upperGF_zero,
    ← coeff_upperGF α 2 4, coeff_four_upperGF_two, reachProb_four_extraQ]; ring
/-- `[X^5] f_3 = (1 - α) * (5 * α ^ 2 - 6 * α + 3) * α ^ 2`. -/
theorem coeff_five_upperGF_three (α : R) :
    PowerSeries.coeff 5 (upperGF α 3) = (1 - α) * (5 * α ^ 2 - 6 * α + 3) * α ^ 2 := by
  rw [coeff_upperGF, reachProb_succ_upper_add_two α 4 1, ite_eq_right (by decide),
    ← coeff_upperGF α 2 4, coeff_four_upperGF_two, reachProb_four_upper_four]; ring
/-- `[X^5] g_0 = (5 * α ^ 2 - 4 * α + 2) * (1 - α) ^ 2 * α`. -/
theorem coeff_five_lowerGF_zero (α : R) :
    PowerSeries.coeff 5 (lowerGF α 0) = (5 * α ^ 2 - 4 * α + 2) * (1 - α) ^ 2 * α := by
  rw [coeff_lowerGF, reachProb_succ_lower_zero, reachProb_four_extraQ, ← coeff_lowerGF α 1 4,
    coeff_four_lowerGF_one]; ring
/-- `[X^5] g_2 = (1 - α) * (5 * α ^ 2 - 6 * α + 3) * α ^ 2`. -/
theorem coeff_five_lowerGF_two (α : R) :
    PowerSeries.coeff 5 (lowerGF α 2) = (1 - α) * (5 * α ^ 2 - 6 * α + 3) * α ^ 2 := by
  rw [coeff_lowerGF, reachProb_succ_lower_add_two α 4 0, ite_eq_left rfl,
    ← coeff_lowerGF α 1 4, coeff_four_lowerGF_one, ← coeff_lowerGF α 3 4, coeff_four_lowerGF_three]
  ring

private theorem reachProb_five_lower_four (α : R) :
    reachProb α 5 (.lower 4) = α ^ 3 * (1 - α) ^ 2 := by
  rw [reachProb_succ_lower_add_two α 4 2, ite_eq_left rfl, ← coeff_lowerGF α 3 4,
    coeff_four_lowerGF_three, reachProb_lower_eq_zero_of_lt α (by omega : 4 < 5)]; ring

/-- `[X^6] g_3 = 3 * α ^ 2 * (2 * α ^ 2 + 1 - 2 * α) * (1 - α) ^ 2`. -/
theorem coeff_six_lowerGF_three (α : R) : PowerSeries.coeff 6 (lowerGF α 3) =
    3 * α ^ 2 * (2 * α ^ 2 + 1 - 2 * α) * (1 - α) ^ 2 := by
  rw [coeff_lowerGF, reachProb_succ_lower_add_two α 5 1, ite_eq_right (by decide),
    ← coeff_lowerGF α 2 5, coeff_five_lowerGF_two, reachProb_five_lower_four]; ring

end LowDegree

end Papers.arxiv_2111_02181
