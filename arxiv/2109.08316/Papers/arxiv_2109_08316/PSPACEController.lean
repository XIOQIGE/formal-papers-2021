module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dhananjay Raju, Rüdiger Ehlers, Ufuk Topcu,
   "Adapting to the Behavior of Environments with Bounded Memory", arXiv:2109.08316,
   https://arxiv.org/abs/2109.08316, DOI: https://doi.org/10.4204/EPTCS.346.4. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_08316.TransducerEnum
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolySpace.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListBinaryLookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Size

/-!
# Theorem 3 (Part 2): Polynomial-Space Adaptive Controller (Section 4)

This module proves Theorem 3 (`thm:rep_pspace`, `main.tex:619-641`) of Dhananjay Raju,
Rüdiger Ehlers, and Ufuk Topcu, *Adapting to the Behavior of Environments with Bounded Memory*
(`arXiv:2109.08316`):

1. Every `k`-transducer live parity (or Büchi) game is winning for `P₂`, via an explicit streaming
   adaptive controller (`initController`, `stepController`) that enumerates candidate
   `k`-transducers in mixed-radix lexicographic order, tracks the set of consistent candidate
   transducer states, and executes polynomial-length winning lassos computed on the product graph.
2. The persistent state `ControllerState` has encoded bit-length bounded by a fixed polynomial
   `controllerSpacePoly` in `(encFinGameInstance g).length` independent of the round index `t`,
   and both initialization (`initController`) and per-round update (`stepController`) are
   polynomial-time and polynomial-space computable (`Turing.MultiTapeTM.ComputableInPolySpace`).
3. For `k`-transducer live reachability games (Büchi-colored), the adaptive reachability strategy
   reaches a color-`2` vertex in at most
   `transducerCount g * (2 * g.k + 2) * (g.numV₁ * g.k + 1)` rounds — linear in `|V₁|` and
   exponential in `k` (`Poly(n) · EXP(k)`).

## Main definitions

* `Papers.arxiv_2109_08316.ControllerState`, `Papers.arxiv_2109_08316.encControllerState`:
  persistent state of the adaptive controller and its canonical bit-string encoding.
* `Papers.arxiv_2109_08316.initController`, `Papers.arxiv_2109_08316.stepController`,
  `Papers.arxiv_2109_08316.runController`: streaming adaptive controller for parity and
  reachability games.
* `Papers.arxiv_2109_08316.adaptiveParityStrategy`,
  `Papers.arxiv_2109_08316.adaptiveReachStrategy`: induced `P2Strategy` instances.
* `Papers.arxiv_2109_08316.matchAdaptGame`: non-degenerate `2`-transducer live game witness.

## Main results

* `Papers.arxiv_2109_08316.runController_space_le`: uniform round-independent `Poly(n, k)`
  state-size bound on `ControllerState`.
* `Papers.arxiv_2109_08316.computableInPolySpace_initController`,
  `Papers.arxiv_2109_08316.computableInPolySpace_stepController`: Turing-machine polynomial-space
  certificates for controller initialization and per-round updates.
* `Papers.arxiv_2109_08316.theorem3_liveParity_winning`,
  `Papers.arxiv_2109_08316.theorem3_liveParity_p2Wins`,
  `Papers.arxiv_2109_08316.theorem3_liveBuchi_winning`,
  `Papers.arxiv_2109_08316.theorem3_liveBuchi_p2Wins`: Theorem 3 (`thm:rep_pspace`) for parity
  and Büchi games.
* `Papers.arxiv_2109_08316.theorem3_liveReach_winning_expSteps`,
  `Papers.arxiv_2109_08316.theorem3_liveReach_p2Wins`: Theorem 3 (`thm:rep_pspace`) reachability
  winning and explicit `Poly(n) · EXP(k)` step bound.
* `Papers.arxiv_2109_08316.witness_theorem3_live_game`: non-degenerate intended-domain witness.
-/

public section

namespace Papers.arxiv_2109_08316

open Cslib Cslib.ωSequence Turing Turing.MultiTapeTM

/-! ### Persistent Controller State and Bit-String Encoding -/

/-- Persistent memory state of the polynomial-space adaptive `P₂` controller. -/
@[ext]
structure ControllerState where
  /-- Current `P₁` game vertex `u < g.numV₁`. -/
  u : ℕ
  /-- Mixed-radix digit vector identifying the current candidate `k`-transducer. -/
  digits : List ℕ
  /-- Length-`k` bitmask of candidate transducer states still consistent with play. -/
  candMask : List Bool
  /-- Currently conjectured transducer state `mCur < g.k`. -/
  mCur : ℕ
  /-- Planned stem actions (`List ℕ`, each `< |Γ|`). -/
  stem : List ℕ
  /-- Planned cycle actions (`List ℕ`, each `< |Γ|`, nonempty in parity mode). -/
  cycle : List ℕ
  /-- Whether execution is currently inside `cycle` (parity mode). -/
  inCycle : Bool
  /-- Next action index inside `stem` (or `cycle` when `inCycle = true`). -/
  pos : ℕ
  /-- Whether a validated lasso / reachability plan is currently active. -/
  hasPlan : Bool
  deriving DecidableEq

/-- Tuple representation of `ControllerState` for canonical bit-string encoding. -/
abbrev ControllerTuple :=
  (((ℕ × List ℕ) × (List Bool × ℕ)) × ((List ℕ × List ℕ) × (Bool × (ℕ × Bool))))

/-- Canonical bit-string encoding for `ControllerTuple`. -/
@[expose]
def encControllerTuple : ControllerTuple ↪ List Bool :=
  encPair
    (encPair (encPair encUnary (encList encNat)) (encPair encBits encUnary))
    (encPair (encPair (encList encNat) (encList encNat))
      (encPair encBool (encPair encUnary encBool)))

namespace ControllerState

/-- Convert `ControllerState` to its tuple form. -/
@[expose]
def toTuple (st : ControllerState) : ControllerTuple :=
  (((st.u, st.digits), (st.candMask, st.mCur)),
    ((st.stem, st.cycle), (st.inCycle, (st.pos, st.hasPlan))))

/-- Reconstruct `ControllerState` from its tuple form. -/
@[expose]
def ofTuple (t : ControllerTuple) : ControllerState :=
  { u := t.1.1.1
    digits := t.1.1.2
    candMask := t.1.2.1
    mCur := t.1.2.2
    stem := t.2.1.1
    cycle := t.2.1.2
    inCycle := t.2.2.1
    pos := t.2.2.2.1
    hasPlan := t.2.2.2.2 }

theorem ofTuple_toTuple (st : ControllerState) : ofTuple st.toTuple = st := by
  cases st; rfl

end ControllerState

/-- Canonical bit-string encoding `ControllerState ↪ List Bool`. -/
@[expose]
def encControllerState : ControllerState ↪ List Bool :=
  ⟨fun st => encControllerTuple st.toTuple, fun _ _ h => by
    have ht := encControllerTuple.injective h
    simpa [ControllerState.ofTuple_toTuple] using congrArg ControllerState.ofTuple ht⟩

theorem encControllerState_apply (st : ControllerState) :
    encControllerState st = encControllerTuple st.toTuple := rfl

/-! ### Streaming Adaptive Controller -/

/-- Filter the candidate state bitmask by observed `P₁` action `a` and product-graph winning
(parity or reachability). -/
@[expose]
def filterCandMask (isReach : Bool) (g : FinGameInstance) (tw : TransducerCode)
    (u : ℕ) (candMask : List Bool) (a : ℕ) : List Bool :=
  (List.range g.k).map fun m =>
    candMask.getD m false &&
      decide (tw.labels.getD m 0 = a) &&
      (if isReach then prodCanReachTwo g tw (u * g.k + m)
       else prodIsWinningParity g tw (u * g.k + m))

/-- Entrywise lookup of `filterCandMask` for any valid state index `m < g.k`. -/
theorem filterCandMask_getD (isReach : Bool) (g : FinGameInstance) (tw : TransducerCode)
    (u : ℕ) (candMask : List Bool) (a m : ℕ) (hm : m < g.k) :
    (filterCandMask isReach g tw u candMask a).getD m false =
      (candMask.getD m false && decide (tw.labels.getD m 0 = a) &&
        (if isReach then prodCanReachTwo g tw (u * g.k + m)
         else prodIsWinningParity g tw (u * g.k + m))) := by
  rw [filterCandMask,
    List.getD_eq_getElem _ _ (by simp only [List.length_map, List.length_range]; exact hm),
    List.getElem_map, List.getElem_range]

/-- Push a candidate state bitmask forward by one transducer transition on `P₂` action `b`. -/
@[expose]
def advanceCandMask (g : FinGameInstance) (tw : TransducerCode)
    (cand : List Bool) (b : ℕ) : List Bool :=
  (List.range g.k).map fun m' =>
    (List.range g.k).any fun m =>
      cand.getD m false && decide ((tw.trans.getD m []).getD b 0 = m')

/-- Length of `advanceCandMask` is always `g.k`. -/
theorem advanceCandMask_length (g : FinGameInstance) (tw : TransducerCode)
    (cand : List Bool) (b : ℕ) :
    (advanceCandMask g tw cand b).length = g.k := by
  simp [advanceCandMask]

/-- Plan-execution output tuple `(b, stem, cycle, inCycle, pos, hasPlan)`. -/
abbrev PlanStepOut := (ℕ × (List ℕ × List ℕ)) × (Bool × (ℕ × Bool))

/-- Advance a parity lasso plan by one round, returning `(b, stem, cycle, inCycle', pos', true)`. -/
@[expose]
def stepPlanParity (g : FinGameInstance) (stem cycle : List ℕ) (inCycle : Bool) (pos : ℕ) :
    PlanStepOut :=
  if !inCycle then
    let b := clampUnary g.numGamma (stem.getD pos 0)
    let inC' := !decide (pos + 1 < stem.length)
    let pos' := if pos + 1 < stem.length then pos + 1 else 0
    ((b, (stem, cycle)), (inC', (pos', true)))
  else
    let b := clampUnary g.numGamma (cycle.getD pos 0)
    let pos' := if pos + 1 < cycle.length then pos + 1 else 0
    ((b, (stem, cycle)), (true, (pos', true)))

/-- Equation for `stepPlanParity` while traversing the lasso stem (`inCycle = false`). -/
theorem stepPlanParity_stem_eq (g : FinGameInstance) (stem cycle : List ℕ) (pos : ℕ) :
    stepPlanParity g stem cycle false pos =
      ((clampUnary g.numGamma (stem.getD pos 0), (stem, cycle)),
        (!decide (pos + 1 < stem.length),
          (if pos + 1 < stem.length then pos + 1 else 0, true))) := rfl

/-- Equation for `stepPlanParity` while traversing the lasso cycle (`inCycle = true`). -/
theorem stepPlanParity_cycle_eq (g : FinGameInstance) (stem cycle : List ℕ) (pos : ℕ) :
    stepPlanParity g stem cycle true pos =
      ((clampUnary g.numGamma (cycle.getD pos 0), (stem, cycle)),
        (true, (if pos + 1 < cycle.length then pos + 1 else 0, true))) := rfl

/-- `stepPlanParity` preserves the stored `stem`. -/
theorem stepPlanParity_stem_field (g : FinGameInstance) (stem cycle : List ℕ)
    (inCycle : Bool) (pos : ℕ) :
    (stepPlanParity g stem cycle inCycle pos).1.2.1 = stem := by
  cases inCycle <;> rfl

/-- `stepPlanParity` preserves the stored `cycle`. -/
theorem stepPlanParity_cycle_field (g : FinGameInstance) (stem cycle : List ℕ)
    (inCycle : Bool) (pos : ℕ) :
    (stepPlanParity g stem cycle inCycle pos).1.2.2 = cycle := by
  cases inCycle <;> rfl

/-- `stepPlanParity` always outputs `hasPlan = true`. -/
theorem stepPlanParity_hasPlan_field (g : FinGameInstance) (stem cycle : List ℕ)
    (inCycle : Bool) (pos : ℕ) :
    (stepPlanParity g stem cycle inCycle pos).2.2.2 = true := by
  cases inCycle <;> rfl

/-- Advance a reachability path plan by one round. -/
@[expose]
def stepPlanReach (g : FinGameInstance) (stem : List ℕ) (pos : ℕ) : PlanStepOut :=
  if pos < stem.length then
    let b := clampUnary g.numGamma (stem.getD pos 0)
    ((b, (stem, [])), (false, (pos + 1, true)))
  else
    ((0, ([], [])), (false, (0, false)))

/-- Equation for `stepPlanReach` when `pos < stem.length`. -/
theorem stepPlanReach_lt (g : FinGameInstance) (stem : List ℕ) (pos : ℕ) (h : pos < stem.length) :
    stepPlanReach g stem pos =
      ((clampUnary g.numGamma (stem.getD pos 0), (stem, [])), (false, (pos + 1, true))) := by
  simp only [stepPlanReach, h, ↓reduceIte]

/-- Initial persistent state of the adaptive controller at round `0`. -/
@[expose]
def initController (g : FinGameInstance) : ControllerState where
  u := clampUnary g.numV₁ g.init
  digits := zeroDigits g
  candMask := List.replicate g.k true
  mCur := 0
  stem := []
  cycle := []
  inCycle := false
  pos := 0
  hasPlan := false

/-- Initial candidate bitmask length is `g.k`. -/
theorem initController_candMask_length (g : FinGameInstance) :
    (initController g).candMask.length = g.k := by
  simp [initController]

/-- Initial controller starts with `hasPlan = false`. -/
theorem initController_hasPlan (g : FinGameInstance) :
    (initController g).hasPlan = false := rfl

/-- Single-round transition of the adaptive controller (`isReach = false` for parity/Büchi,
`isReach = true` for reachability). Returns `(nextState, chosenP2Action)`. -/
@[expose]
def stepController (isReach : Bool) (g : FinGameInstance) (st : ControllerState) (a : ℕ) :
    ControllerState × ℕ :=
  let tw := codeOfDigits g st.digits
  let cand₁ := filterCandMask isReach g tw st.u st.candMask a
  let follow := st.hasPlan && cand₁.getD st.mCur false
  let mOpt := (List.range g.k).find? fun m => cand₁.getD m false
  let v := (g.e₁.getD st.u []).getD a 0
  if follow then
    let out := if isReach then stepPlanReach g st.stem st.pos
      else stepPlanParity g st.stem st.cycle st.inCycle st.pos
    let b := out.1.1
    let u' := clampUnary g.numV₁ ((g.e₂.getD v []).getD b 0)
    let m' := clampUnary g.k ((tw.trans.getD st.mCur []).getD b 0)
    let cand' := advanceCandMask g tw cand₁ b
    ({ u := u', digits := st.digits, candMask := cand', mCur := m',
       stem := out.1.2.1, cycle := out.1.2.2,
       inCycle := out.2.1, pos := out.2.2.1, hasPlan := out.2.2.2 }, b)
  else if mOpt.isSome then
    let mNew := mOpt.getD 0
    let out := if isReach then
        stepPlanReach g (findReachPath g tw (st.u * g.k + mNew)) 0
      else
        let lasso := findWinningLasso g tw (st.u * g.k + mNew)
        stepPlanParity g lasso.1 lasso.2 (decide (lasso.1.length = 0)) 0
    let b := out.1.1
    let u' := clampUnary g.numV₁ ((g.e₂.getD v []).getD b 0)
    let m' := clampUnary g.k ((tw.trans.getD mNew []).getD b 0)
    let cand' := advanceCandMask g tw cand₁ b
    ({ u := u', digits := st.digits, candMask := cand', mCur := m',
       stem := out.1.2.1, cycle := out.1.2.2,
       inCycle := out.2.1, pos := out.2.2.1, hasPlan := out.2.2.2 }, b)
  else
    let b := 0
    let u' := clampUnary g.numV₁ ((g.e₂.getD v []).getD b 0)
    ({ u := u', digits := incMixedRadix st.digits (radicesOf g),
       candMask := List.replicate g.k true, mCur := 0,
       stem := [], cycle := [], inCycle := false, pos := 0, hasPlan := false }, b)

/-- Fold the streaming controller across a chronological round history `hist`. -/
@[expose]
def runController (isReach : Bool) (g : FinGameInstance) (hist : List (ℕ × ℕ)) : ControllerState :=
  hist.foldl (fun st ab => (stepController isReach g st ab.1).1) (initController g)

/-- Running the controller on the empty history returns `initController g`. -/
theorem runController_nil (isReach : Bool) (g : FinGameInstance) :
    runController isReach g [] = initController g := rfl

private theorem stepController_act_lt (isReach : Bool) (g : FinGameInstance) (hwf : g.WellFormed)
    (st : ControllerState) (a : ℕ) :
    (stepController isReach g st a).2 < g.numGamma := by
  have hp : ∀ s c i p, (stepPlanParity g s c i p).1.1 < g.numGamma := fun s c i p => by
    dsimp only [stepPlanParity]; split_ifs <;> exact clampUnary_lt hwf.numGamma_pos
  have hr : ∀ s p, (stepPlanReach g s p).1.1 < g.numGamma := fun s p => by
    dsimp only [stepPlanReach]
    split_ifs
    · exact clampUnary_lt hwf.numGamma_pos
    · exact hwf.numGamma_pos
  dsimp only [stepController]
  cases isReach <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> split_ifs
  · exact hp _ _ _ _
  · exact hp _ _ _ _
  · exact hwf.numGamma_pos
  · exact hr _ _
  · exact hr _ _
  · exact hwf.numGamma_pos

/-- Adaptive polynomial-space `P₂` strategy for parity and Büchi games (`thm:rep_pspace`). -/
def adaptiveParityStrategy (g : FinGameInstance) (hwf : g.WellFormed) :
    P2Strategy (Fin g.numSigma) (Fin g.numGamma) :=
  fun w a =>
    let st := runController false g (w.map fun p => (p.1.val, p.2.val))
    ⟨(stepController false g st a.val).2, stepController_act_lt false g hwf st a.val⟩

/-- Adaptive polynomial-space `P₂` strategy for reachability games (`thm:rep_pspace`). -/
def adaptiveReachStrategy (g : FinGameInstance) (hwf : g.WellFormed) :
    P2Strategy (Fin g.numSigma) (Fin g.numGamma) :=
  fun w a =>
    let st := runController true g (w.map fun p => (p.1.val, p.2.val))
    ⟨(stepController true g st a.val).2, stepController_act_lt true g hwf st a.val⟩

/-! ### Uniform Polynomial State-Space Bound (Round-Independent) -/

/-- Structural size invariant preserved by every round of `stepController`, independent of the
round index `t`. -/
structure ControllerSizeInv (g : FinGameInstance) (st : ControllerState) : Prop where
  u_le : st.u ≤ g.numV₁
  digits_valid : DigitsValid st.digits (radicesOf g)
  candMask_len : st.candMask.length = g.k
  mCur_le : st.mCur ≤ g.k
  stem_len : st.stem.length ≤ g.numV₁ * g.k
  stem_mem : ∀ b ∈ st.stem, b ≤ g.numGamma
  cycle_len : st.cycle.length ≤ g.numV₁ * g.k + 1
  cycle_mem : ∀ b ∈ st.cycle, b ≤ g.numGamma
  pos_le : st.pos ≤ g.numV₁ * g.k + 1

theorem initController_sizeInv (g : FinGameInstance) (hwf : g.WellFormed) (hk : 0 < g.k) :
    ControllerSizeInv g (initController g) where
  u_le := clampUnary_le _ _
  digits_valid := zeroDigits_valid g hwf hk
  candMask_len := by simp [initController]
  mCur_le := Nat.zero_le _
  stem_len := Nat.zero_le _
  stem_mem _ h := by simp [initController] at h
  cycle_len := Nat.zero_le _
  cycle_mem _ h := by simp [initController] at h
  pos_le := Nat.zero_le _

theorem stepController_sizeInv (isReach : Bool) (g : FinGameInstance)
    {st : ControllerState} (hinv : ControllerSizeInv g st) (a : ℕ) :
    ControllerSizeInv g (stepController isReach g st a).1 := by
  have hpInv : ∀ (s c : List ℕ) (i : Bool) (p : ℕ),
      s.length ≤ g.numV₁ * g.k → (∀ b ∈ s, b ≤ g.numGamma) →
      c.length ≤ g.numV₁ * g.k + 1 → (∀ b ∈ c, b ≤ g.numGamma) →
      let o := stepPlanParity g s c i p
      o.1.2.1.length ≤ g.numV₁ * g.k ∧ (∀ b ∈ o.1.2.1, b ≤ g.numGamma) ∧
      o.1.2.2.length ≤ g.numV₁ * g.k + 1 ∧ (∀ b ∈ o.1.2.2, b ≤ g.numGamma) ∧
      o.2.2.1 ≤ g.numV₁ * g.k + 1 := by
    intro s c i p hs1 hs2 hc1 hc2
    dsimp only [stepPlanParity]
    split_ifs <;> exact ⟨hs1, hs2, hc1, hc2, by dsimp only; omega⟩
  have hrInv : ∀ (s : List ℕ) (p : ℕ),
      s.length ≤ g.numV₁ * g.k → (∀ b ∈ s, b ≤ g.numGamma) →
      let o := stepPlanReach g s p
      o.1.2.1.length ≤ g.numV₁ * g.k ∧ (∀ b ∈ o.1.2.1, b ≤ g.numGamma) ∧
      o.1.2.2.length ≤ g.numV₁ * g.k + 1 ∧ (∀ b ∈ o.1.2.2, b ≤ g.numGamma) ∧
      o.2.2.1 ≤ g.numV₁ * g.k + 1 := by
    intro s p hs1 hs2
    dsimp only [stepPlanReach]
    split_ifs
    · exact ⟨hs1, hs2, Nat.zero_le _, fun _ h => by simp at h, by dsimp only; omega⟩
    · exact ⟨Nat.zero_le _, fun _ h => by simp at h, Nat.zero_le _, fun _ h => by simp at h,
        Nat.zero_le _⟩
  dsimp only [stepController]
  cases isReach <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> split_ifs
  · have ho := hpInv st.stem st.cycle st.inCycle st.pos hinv.stem_len hinv.stem_mem
      hinv.cycle_len hinv.cycle_mem
    exact ⟨clampUnary_le _ _, hinv.digits_valid, by simp [advanceCandMask], clampUnary_le _ _,
      ho.1, ho.2.1, ho.2.2.1, ho.2.2.2.1, ho.2.2.2.2⟩
  · set lasso := findWinningLasso g (codeOfDigits g st.digits)
      (st.u * g.k + ((List.range g.k).find? fun m =>
        (filterCandMask false g (codeOfDigits g st.digits) st.u st.candMask a).getD m false).getD
          0)
    have hl := findWinningLasso_bounds g (codeOfDigits g st.digits)
      (st.u * g.k + ((List.range g.k).find? fun m =>
        (filterCandMask false g (codeOfDigits g st.digits) st.u st.candMask a).getD m false).getD
          0)
    have ho := hpInv lasso.1 lasso.2 (decide (lasso.1.length = 0)) 0 hl.1 hl.2.1 hl.2.2.2.1
      hl.2.2.2.2
    exact ⟨clampUnary_le _ _, hinv.digits_valid, by simp [advanceCandMask], clampUnary_le _ _,
      ho.1, ho.2.1, ho.2.2.1, ho.2.2.2.1, ho.2.2.2.2⟩
  · exact ⟨clampUnary_le _ _, incMixedRadix_valid_uncond hinv.digits_valid, by simp,
      Nat.zero_le _, Nat.zero_le _, fun _ h => by simp at h, Nat.zero_le _,
      fun _ h => by simp at h, Nat.zero_le _⟩
  · have ho := hrInv st.stem st.pos hinv.stem_len hinv.stem_mem
    exact ⟨clampUnary_le _ _, hinv.digits_valid, by simp [advanceCandMask], clampUnary_le _ _,
      ho.1, ho.2.1, ho.2.2.1, ho.2.2.2.1, ho.2.2.2.2⟩
  · set rp := findReachPath g (codeOfDigits g st.digits)
      (st.u * g.k + ((List.range g.k).find? fun m =>
        (filterCandMask true g (codeOfDigits g st.digits) st.u st.candMask a).getD m false).getD
          0)
    have hr := findReachPath_bounds g (codeOfDigits g st.digits)
      (st.u * g.k + ((List.range g.k).find? fun m =>
        (filterCandMask true g (codeOfDigits g st.digits) st.u st.candMask a).getD m false).getD
          0)
    have ho := hrInv rp 0 hr.1 hr.2
    exact ⟨clampUnary_le _ _, hinv.digits_valid, by simp [advanceCandMask], clampUnary_le _ _,
      ho.1, ho.2.1, ho.2.2.1, ho.2.2.2.1, ho.2.2.2.2⟩
  · exact ⟨clampUnary_le _ _, incMixedRadix_valid_uncond hinv.digits_valid, by simp,
      Nat.zero_le _, Nat.zero_le _, fun _ h => by simp at h, Nat.zero_le _,
      fun _ h => by simp at h, Nat.zero_le _⟩

theorem runController_sizeInv (isReach : Bool) (g : FinGameInstance) (hwf : g.WellFormed)
    (hk : 0 < g.k) (hist : List (ℕ × ℕ)) :
    ControllerSizeInv g (runController isReach g hist) := by
  dsimp only [runController]
  suffices ∀ st, ControllerSizeInv g st →
      ControllerSizeInv g (hist.foldl (fun st ab => (stepController isReach g st ab.1).1) st) from
    this (initController g) (initController_sizeInv g hwf hk)
  induction hist with
  | nil => intro st h; exact h
  | cons ab rest ih =>
    intro st h
    exact ih _ (stepController_sizeInv isReach g h ab.1)

/-- Explicit cubic polynomial bounding the bit-length of `ControllerState` in terms of
`(encFinGameInstance g).length`, independent of round index `t`. -/
noncomputable def controllerSpacePoly : Polynomial ℕ :=
  Polynomial.C 400 * (Polynomial.X + 1) ^ 3

theorem controllerSpacePoly_eval (n : ℕ) :
    controllerSpacePoly.eval n = 400 * (n + 1) ^ 3 := by
  simp [controllerSpacePoly]

/-- Any `ControllerState` satisfying `ControllerSizeInv g` has encoded bit-length bounded by
`controllerSpacePoly.eval (encFinGameInstance g).length` (polynomial in `|g|` and `k`, independent
of the play history length). -/
theorem length_encControllerState_le {g : FinGameInstance} {st : ControllerState}
    (hinv : ControllerSizeInv g st) :
    (encControllerState st).length ≤
      controllerSpacePoly.eval (encFinGameInstance g).length := by
  rw [controllerSpacePoly_eval, encControllerState_apply, encControllerTuple]
  simp only [ControllerState.toTuple, length_encPair, encUnary_apply, List.length_replicate,
    encBits_apply, encBool_apply, List.length_singleton]
  obtain ⟨hV1, _, hS, hG, hk⟩ := dims_le_encLength g
  set L := (encFinGameInstance g).length
  have hdigits : (encList encNat st.digits).length ≤ (1 + L + L * L) * (2 * L + 1) := by
    have h1 := length_encList_digits_le hinv.digits_valid
    have hmul1 : g.k * g.numGamma ≤ L * L := Nat.mul_le_mul hk hG
    have hmax : max g.k g.numSigma ≤ L := max_le hk hS
    exact h1.trans (Nat.mul_le_mul (by omega) (by omega))
  have hnat_sz : ∀ b : ℕ, (encNat b).length ≤ b := fun b => by
    rw [encNat_apply, Nat.size_eq_bits_len]
    exact Nat.size_le.mpr Nat.lt_two_pow_self
  have hstem : (encList encNat st.stem).length ≤ (L * L) * (2 * L + 1) := by
    have h1 := length_encList_le encNat st.stem (fun b hb => (hnat_sz b).trans (hinv.stem_mem b hb))
    have hlen : st.stem.length ≤ L * L := hinv.stem_len.trans (Nat.mul_le_mul hV1 hk)
    exact h1.trans (Nat.mul_le_mul hlen (by omega))
  have hcycle : (encList encNat st.cycle).length ≤ (L * L + 1) * (2 * L + 1) := by
    have h1 := length_encList_le encNat st.cycle
      (fun b hb => (hnat_sz b).trans (hinv.cycle_mem b hb))
    have hlen : st.cycle.length ≤ L * L + 1 :=
      hinv.cycle_len.trans (Nat.add_le_add_right (Nat.mul_le_mul hV1 hk) 1)
    exact h1.trans (Nat.mul_le_mul hlen (by omega))
  have hu : st.u ≤ L := hinv.u_le.trans hV1
  have hm : st.mCur ≤ L := hinv.mCur_le.trans hk
  have hc : st.candMask.length ≤ L := hinv.candMask_len.le.trans hk
  have hp : st.pos ≤ L * L + 1 :=
    hinv.pos_le.trans (Nat.add_le_add_right (Nat.mul_le_mul hV1 hk) 1)
  have hexp1 : (1 + L + L * L) * (2 * L + 1) = 2 * L ^ 3 + 3 * L ^ 2 + 3 * L + 1 := by ring
  have hexp2 : (L * L) * (2 * L + 1) = 2 * L ^ 3 + L ^ 2 := by ring
  have hexp3 : (L * L + 1) * (2 * L + 1) = 2 * L ^ 3 + L ^ 2 + 2 * L + 1 := by ring
  have hexp4 : L * L = L ^ 2 := by ring
  have hexp5 : 400 * (L + 1) ^ 3 = 400 * L ^ 3 + 1200 * L ^ 2 + 1200 * L + 400 := by ring
  omega

/-- **Uniform round-independent `Poly(n, k)` space bound**: after any finite history `hist` of
arbitrary length `t`, the adaptive controller's persistent memory fits in
`controllerSpacePoly.eval (encFinGameInstance g).length` bits. -/
theorem runController_space_le (isReach : Bool) (g : FinGameInstance) (hwf : g.WellFormed)
    (hk : 0 < g.k) (hist : List (ℕ × ℕ)) :
    (encControllerState (runController isReach g hist)).length ≤
      controllerSpacePoly.eval (encFinGameInstance g).length :=
  length_encControllerState_le (runController_sizeInv isReach g hwf hk hist)

/-! ### Turing-Machine Polynomial-Time and Polynomial-Space Certificates -/

section PolyTimeSpace

open ComputableInPolyTime

variable {γ : Type} {encIn : γ ↪ List Bool}

private theorem computableInPolyTime_ctrlToTuple :
    ComputableInPolyTime ControllerState.toTuple encControllerState encControllerTuple :=
  ComputableInPolyTime.of_eq fun _ => rfl

private theorem computableInPolyTime_ctrlOfTuple :
    ComputableInPolyTime ControllerState.ofTuple encControllerTuple encControllerState :=
  ComputableInPolyTime.of_eq fun _ => rfl

private theorem computableInPolyTime_ctrlU {f : γ → ControllerState}
    (hf : ComputableInPolyTime f encIn encControllerState) :
    ComputableInPolyTime (fun x => (f x).u) encIn encUnary :=
  (computableInPolyTime_ctrlToTuple.comp hf).fst'.fst'.fst'

private theorem computableInPolyTime_ctrlDigits {f : γ → ControllerState}
    (hf : ComputableInPolyTime f encIn encControllerState) :
    ComputableInPolyTime (fun x => (f x).digits) encIn (encList encNat) :=
  (computableInPolyTime_ctrlToTuple.comp hf).fst'.fst'.snd'

private theorem computableInPolyTime_ctrlCandMask {f : γ → ControllerState}
    (hf : ComputableInPolyTime f encIn encControllerState) :
    ComputableInPolyTime (fun x => (f x).candMask) encIn encBits :=
  (computableInPolyTime_ctrlToTuple.comp hf).fst'.snd'.fst'

private theorem computableInPolyTime_ctrlMCur {f : γ → ControllerState}
    (hf : ComputableInPolyTime f encIn encControllerState) :
    ComputableInPolyTime (fun x => (f x).mCur) encIn encUnary :=
  (computableInPolyTime_ctrlToTuple.comp hf).fst'.snd'.snd'

private theorem computableInPolyTime_ctrlStem {f : γ → ControllerState}
    (hf : ComputableInPolyTime f encIn encControllerState) :
    ComputableInPolyTime (fun x => (f x).stem) encIn (encList encNat) :=
  (computableInPolyTime_ctrlToTuple.comp hf).snd'.fst'.fst'

private theorem computableInPolyTime_ctrlCycle {f : γ → ControllerState}
    (hf : ComputableInPolyTime f encIn encControllerState) :
    ComputableInPolyTime (fun x => (f x).cycle) encIn (encList encNat) :=
  (computableInPolyTime_ctrlToTuple.comp hf).snd'.fst'.snd'

private theorem computableInPolyTime_ctrlInCycle {f : γ → ControllerState}
    (hf : ComputableInPolyTime f encIn encControllerState) :
    ComputableInPolyTime (fun x => (f x).inCycle) encIn encBool :=
  (computableInPolyTime_ctrlToTuple.comp hf).snd'.snd'.fst'

private theorem computableInPolyTime_ctrlPos {f : γ → ControllerState}
    (hf : ComputableInPolyTime f encIn encControllerState) :
    ComputableInPolyTime (fun x => (f x).pos) encIn encUnary :=
  (computableInPolyTime_ctrlToTuple.comp hf).snd'.snd'.snd'.fst'

private theorem computableInPolyTime_ctrlHasPlan {f : γ → ControllerState}
    (hf : ComputableInPolyTime f encIn encControllerState) :
    ComputableInPolyTime (fun x => (f x).hasPlan) encIn encBool :=
  (computableInPolyTime_ctrlToTuple.comp hf).snd'.snd'.snd'.snd'

private theorem computableInPolyTime_mkCtrl
    {u mCur pos : γ → ℕ} {digits stem cycle : γ → List ℕ} {cand : γ → List Bool}
    {inC hp : γ → Bool}
    (hu : ComputableInPolyTime u encIn encUnary)
    (hd : ComputableInPolyTime digits encIn (encList encNat))
    (hc : ComputableInPolyTime cand encIn encBits)
    (hm : ComputableInPolyTime mCur encIn encUnary)
    (hs : ComputableInPolyTime stem encIn (encList encNat))
    (hcy : ComputableInPolyTime cycle encIn (encList encNat))
    (hi : ComputableInPolyTime inC encIn encBool)
    (hp0 : ComputableInPolyTime pos encIn encUnary)
    (hhp : ComputableInPolyTime hp encIn encBool) :
    ComputableInPolyTime
      (fun x => ControllerState.mk (u x) (digits x) (cand x) (mCur x)
        (stem x) (cycle x) (inC x) (pos x) (hp x))
      encIn encControllerState := by
  have hres := computableInPolyTime_ctrlOfTuple.comp'
    (((hu.prod hd).prod (hc.prod hm)).prod ((hs.prod hcy).prod (hi.prod (hp0.prod hhp))))
  have hfn : (fun x => ControllerState.ofTuple
      (((u x, digits x), (cand x, mCur x)), ((stem x, cycle x), (inC x, (pos x, hp x))))) =
      (fun x => ControllerState.mk (u x) (digits x) (cand x) (mCur x)
        (stem x) (cycle x) (inC x) (pos x) (hp x)) := by funext x; rfl
  rwa [hfn] at hres

private def encPlanStepOut : PlanStepOut ↪ List Bool :=
  encPair (encPair encUnary (encPair (encList encNat) (encList encNat)))
    (encPair encBool (encPair encUnary encBool))

private theorem computableInPolyTime_stepPlanParity {g : γ → FinGameInstance}
    {stem cycle : γ → List ℕ} {inC : γ → Bool} {pos : γ → ℕ}
    (hg : ComputableInPolyTime g encIn encFinGameInstance)
    (hs : ComputableInPolyTime stem encIn (encList encNat))
    (hc : ComputableInPolyTime cycle encIn (encList encNat))
    (hi : ComputableInPolyTime inC encIn encBool)
    (hp : ComputableInPolyTime pos encIn encUnary) :
    ComputableInPolyTime (fun x => stepPlanParity (g x) (stem x) (cycle x) (inC x) (pos x))
      encIn encPlanStepOut := by
  have hG := computableInPolyTime_numGamma hg
  have hp1 := unary_add' hp (const (encOut := encUnary) 1)
  have hSlen := (length_list encNat).comp' hs
  have hClen := (length_list encNat).comp' hc
  have hltS := unary_lt' hp1 hSlen
  have hltC := unary_lt' hp1 hClen
  have hb1 := computableInPolyTime_clampUnary hG (listGetDWithInput hs hp 0)
  have hb2 := computableInPolyTime_clampUnary hG (listGetDWithInput hc hp 0)
  have hpos1 := ite_decide hltS hp1 (const (encOut := encUnary) 0)
  have hpos2 := ite_decide hltC hp1 (const (encOut := encUnary) 0)
  have hbr1 : ComputableInPolyTime
      (fun x => ((clampUnary (g x).numGamma ((stem x).getD (pos x) 0), (stem x, cycle x)),
        (!decide (pos x + 1 < (stem x).length),
          (if pos x + 1 < (stem x).length then pos x + 1 else 0, true))))
      encIn encPlanStepOut :=
    (hb1.prod (hs.prod hc)).prod
      ((bool_not.comp' hltS).prod (hpos1.prod (const (encOut := encBool) true)))
  have hbr2 : ComputableInPolyTime
      (fun x => ((clampUnary (g x).numGamma ((cycle x).getD (pos x) 0), (stem x, cycle x)),
        (true, (if pos x + 1 < (cycle x).length then pos x + 1 else 0, true))))
      encIn encPlanStepOut :=
    (hb2.prod (hs.prod hc)).prod
      ((const (encOut := encBool) true).prod (hpos2.prod (const (encOut := encBool) true)))
  exact ite' (bool_not.comp' hi) hbr1 hbr2

private theorem computableInPolyTime_stepPlanReach {g : γ → FinGameInstance}
    {stem : γ → List ℕ} {pos : γ → ℕ}
    (hg : ComputableInPolyTime g encIn encFinGameInstance)
    (hs : ComputableInPolyTime stem encIn (encList encNat))
    (hp : ComputableInPolyTime pos encIn encUnary) :
    ComputableInPolyTime (fun x => stepPlanReach (g x) (stem x) (pos x))
      encIn encPlanStepOut := by
  have hlt := unary_lt' hp ((length_list encNat).comp' hs)
  have hb := computableInPolyTime_clampUnary (computableInPolyTime_numGamma hg)
    (listGetDWithInput hs hp 0)
  have hp1 := unary_add' hp (const (encOut := encUnary) 1)
  have hbr1 : ComputableInPolyTime
      (fun x => ((clampUnary (g x).numGamma ((stem x).getD (pos x) 0), (stem x, ([] : List ℕ))),
        (false, (pos x + 1, true)))) encIn encPlanStepOut :=
    (hb.prod (hs.prod (const (encOut := encList encNat) []))).prod
      ((const (encOut := encBool) false).prod (hp1.prod (const (encOut := encBool) true)))
  have hbr2 : ComputableInPolyTime
      (fun _ : γ => ((0, (([] : List ℕ), ([] : List ℕ))), (false, (0, false))))
      encIn encPlanStepOut :=
    ((const (encOut := encUnary) 0).prod
      ((const (encOut := encList encNat) []).prod (const (encOut := encList encNat) []))).prod
      ((const (encOut := encBool) false).prod
        ((const (encOut := encUnary) 0).prod (const (encOut := encBool) false)))
  exact ite_decide hlt hbr1 hbr2

private theorem computableInPolyTime_filterCandMask (isReach : Bool)
    {g : γ → FinGameInstance} {tw : γ → TransducerCode}
    {u a : γ → ℕ} {cand : γ → List Bool}
    (hg : ComputableInPolyTime g encIn encFinGameInstance)
    (htw : ComputableInPolyTime tw encIn encTransducerCode)
    (hu : ComputableInPolyTime u encIn encUnary)
    (hcand : ComputableInPolyTime cand encIn encBits)
    (ha : ComputableInPolyTime a encIn encUnary) :
    ComputableInPolyTime
      (fun x => filterCandMask isReach (g x) (tw x) (u x) (cand x) (a x))
      encIn encBits := by
  have hlist : ComputableInPolyTime
      (fun x => filterCandMask isReach (g x) (tw x) (u x) (cand x) (a x))
      encIn (encList encBool) := by
    refine mapWithInput (unary_range' (computableInPolyTime_k hg)) ?_
    have hg1 := hg.comp' (fst encIn encUnary)
    have htw1 := htw.comp' (fst encIn encUnary)
    have hu1 := hu.comp' (fst encIn encUnary)
    have hm := snd encIn encUnary
    have hbit := bitsGetDWithInput (hcand.comp' (fst encIn encUnary)) hm false
    have hlab := decide_eq' (listGetDWithInput (computableInPolyTime_twLabels htw1) hm 0)
      (unary_to_binary.comp' (ha.comp' (fst encIn encUnary)))
    have hidxU := unary_add' (unary_mul.comp' (hu1.prod (computableInPolyTime_k hg1))) hm
    have hwin : ComputableInPolyTime
        (fun p : γ × ℕ =>
          if isReach then prodCanReachTwo (g p.1) (tw p.1) (u p.1 * (g p.1).k + p.2)
          else prodIsWinningParity (g p.1) (tw p.1) (u p.1 * (g p.1).k + p.2))
        (encPair encIn encUnary) encBool := by
      cases isReach
      · exact computableInPolyTime_prodIsWinningParity hg1 htw1 hidxU
      · exact computableInPolyTime_prodCanReachTwo hg1 htw1 (unary_to_binary.comp' hidxU)
    exact bool_and' (bool_and' hbit hlab) hwin
  exact (bits_encList_polyTime encBool).2.comp' hlist

private theorem computableInPolyTime_advanceCandMask
    {g : γ → FinGameInstance} {tw : γ → TransducerCode}
    {cand : γ → List Bool} {b : γ → ℕ}
    (hg : ComputableInPolyTime g encIn encFinGameInstance)
    (htw : ComputableInPolyTime tw encIn encTransducerCode)
    (hcand : ComputableInPolyTime cand encIn encBits)
    (hb : ComputableInPolyTime b encIn encUnary) :
    ComputableInPolyTime (fun x => advanceCandMask (g x) (tw x) (cand x) (b x)) encIn encBits := by
  have hlist : ComputableInPolyTime
      (fun x => advanceCandMask (g x) (tw x) (cand x) (b x)) encIn (encList encBool) := by
    refine mapWithInput (unary_range' (computableInPolyTime_k hg)) ?_
    have hk1 := computableInPolyTime_k (hg.comp' (fst encIn encUnary))
    refine anyWithInput (unary_range' hk1) ?_
    have hfst := (fst encIn encUnary).comp' (fst (encPair encIn encUnary) encUnary)
    have hm' := (snd encIn encUnary).comp' (fst (encPair encIn encUnary) encUnary)
    have hm := snd (encPair encIn encUnary) encUnary
    have hbit := bitsGetDWithInput (hcand.comp' hfst) hm false
    have hrow := listGetDWithInput (computableInPolyTime_twTrans (htw.comp' hfst)) hm []
    have htr := listGetDWithInput hrow (hb.comp' hfst) 0
    exact bool_and' hbit (decide_eq' htr (unary_to_binary.comp' hm'))
  exact (bits_encList_polyTime encBool).2.comp' hlist

/-- `initController` is polynomial-time computable. -/
theorem computableInPolyTime_initController :
    ComputableInPolyTime initController encFinGameInstance encControllerState := by
  have hu := computableInPolyTime_clampUnary (computableInPolyTime_numV₁ id')
    (computableInPolyTime_init id')
  have hdigits := computableInPolyTime_zeroDigits id'
  have hcand : ComputableInPolyTime (fun g : FinGameInstance => List.replicate g.k true)
      encFinGameInstance encBits :=
    (bits_encList_polyTime encBool).2.comp'
      (replicate (encA := encBool) (computableInPolyTime_k id') (const (encOut := encBool) true))
  exact computableInPolyTime_mkCtrl hu hdigits hcand
    (const (encOut := encUnary) 0) (const (encOut := encList encNat) [])
    (const (encOut := encList encNat) []) (const (encOut := encBool) false)
    (const (encOut := encUnary) 0) (const (encOut := encBool) false)

/-- `initController` is polynomial-space computable (`Turing.MultiTapeTM.ComputableInPolySpace`). -/
theorem computableInPolySpace_initController :
    ComputableInPolySpace initController encFinGameInstance encControllerState :=
  ComputableInPolySpace.of_polyTime computableInPolyTime_initController

/-- `stepController isReach` is polynomial-time computable for both parity (`false`) and
reachability (`true`) modes. -/
theorem computableInPolyTime_stepController (isReach : Bool) :
    ComputableInPolyTime
      (fun q : (FinGameInstance × ControllerState) × ℕ =>
        stepController isReach q.1.1 q.1.2 q.2)
      (encPair (encPair encFinGameInstance encControllerState) encUnary)
      (encPair encControllerState encUnary) := by
  let encIn := encPair (encPair encFinGameInstance encControllerState) encUnary
  have hg : ComputableInPolyTime (fun q : (FinGameInstance × ControllerState) × ℕ => q.1.1)
      encIn encFinGameInstance := (fst _ _).comp' (fst _ _)
  have hst : ComputableInPolyTime (fun q : (FinGameInstance × ControllerState) × ℕ => q.1.2)
      encIn encControllerState := (snd _ _).comp' (fst _ _)
  have ha : ComputableInPolyTime (fun q : (FinGameInstance × ControllerState) × ℕ => q.2)
      encIn encUnary := snd _ _
  have hu := computableInPolyTime_ctrlU hst
  have hdigits := computableInPolyTime_ctrlDigits hst
  have hcand := computableInPolyTime_ctrlCandMask hst
  have hmCur := computableInPolyTime_ctrlMCur hst
  have hstem := computableInPolyTime_ctrlStem hst
  have hcycle := computableInPolyTime_ctrlCycle hst
  have hinC := computableInPolyTime_ctrlInCycle hst
  have hpos := computableInPolyTime_ctrlPos hst
  have hhp := computableInPolyTime_ctrlHasPlan hst
  have htw := computableInPolyTime_codeOfDigits hg hdigits
  have hcand1 := computableInPolyTime_filterCandMask isReach hg htw hu hcand ha
  have hfollow := bool_and' hhp (bitsGetDWithInput hcand1 hmCur false)
  have hmOpt : ComputableInPolyTime
      (fun q : (FinGameInstance × ControllerState) × ℕ =>
        (List.range q.1.1.k).find? fun m =>
          (filterCandMask isReach q.1.1 (codeOfDigits q.1.1 q.1.2.digits)
            q.1.2.u q.1.2.candMask q.2).getD m false)
      encIn (encOption encUnary) :=
    findWithInput (unary_range' (computableInPolyTime_k hg))
      (bitsGetDWithInput (hcand1.comp' (fst _ _)) (snd _ _) false)
  have hmNew := optionGetDWithInput hmOpt (const (encOut := encUnary) 0)
  have hv : ComputableInPolyTime
      (fun q : (FinGameInstance × ControllerState) × ℕ =>
        (q.1.1.e₁.getD q.1.2.u []).getD q.2 0) encIn encNat :=
    listGetDWithInput (listGetDWithInput (computableInPolyTime_e₁ hg) hu []) ha 0
  have he2Row := listGetD_binary (encA := encList encNat) [] (computableInPolyTime_e₂ hg) hv
  have houtA : ComputableInPolyTime
      (fun q : (FinGameInstance × ControllerState) × ℕ =>
        if isReach then stepPlanReach q.1.1 q.1.2.stem q.1.2.pos
        else stepPlanParity q.1.1 q.1.2.stem q.1.2.cycle q.1.2.inCycle q.1.2.pos)
      encIn encPlanStepOut := by
    cases isReach
    · exact computableInPolyTime_stepPlanParity hg hstem hcycle hinC hpos
    · exact computableInPolyTime_stepPlanReach hg hstem hpos
  have hstartNew := binary_add'
    (binary_mul.comp' ((unary_to_binary.comp' hu).prod
      (unary_to_binary.comp' (computableInPolyTime_k hg))))
    (unary_to_binary.comp' hmNew)
  have houtB : ComputableInPolyTime
      (fun q : (FinGameInstance × ControllerState) × ℕ =>
        let tw := codeOfDigits q.1.1 q.1.2.digits
        let mNew := ((List.range q.1.1.k).find? fun m =>
          (filterCandMask isReach q.1.1 tw q.1.2.u q.1.2.candMask q.2).getD m false).getD 0
        if isReach then stepPlanReach q.1.1 (findReachPath q.1.1 tw (q.1.2.u * q.1.1.k + mNew)) 0
        else
          let lasso := findWinningLasso q.1.1 tw (q.1.2.u * q.1.1.k + mNew)
          stepPlanParity q.1.1 lasso.1 lasso.2 (decide (lasso.1.length = 0)) 0)
      encIn encPlanStepOut := by
    cases isReach
    · have hlasso := computableInPolyTime_findWinningLasso hg htw hstartNew
      have hlen0 := decide_eq' ((length_list encNat).comp' hlasso.fst')
        (const (encOut := encUnary) 0)
      exact computableInPolyTime_stepPlanParity hg hlasso.fst' hlasso.snd' hlen0
        (const (encOut := encUnary) 0)
    · have hrp := computableInPolyTime_findReachPath hg htw hstartNew
      exact computableInPolyTime_stepPlanReach hg hrp (const (encOut := encUnary) 0)
  have mkBranch : ∀ {out : ((FinGameInstance × ControllerState) × ℕ) → PlanStepOut}
      {mUse : ((FinGameInstance × ControllerState) × ℕ) → ℕ},
      ComputableInPolyTime out encIn encPlanStepOut →
      ComputableInPolyTime mUse encIn encUnary →
      ComputableInPolyTime
        (fun q : (FinGameInstance × ControllerState) × ℕ =>
          let tw := codeOfDigits q.1.1 q.1.2.digits
          let cand₁ := filterCandMask isReach q.1.1 tw q.1.2.u q.1.2.candMask q.2
          let v := (q.1.1.e₁.getD q.1.2.u []).getD q.2 0
          let o := out q
          let b := o.1.1
          let u' := clampUnary q.1.1.numV₁ ((q.1.1.e₂.getD v []).getD b 0)
          let m' := clampUnary q.1.1.k ((tw.trans.getD (mUse q) []).getD b 0)
          let cand' := advanceCandMask q.1.1 tw cand₁ b
          ({ u := u', digits := q.1.2.digits, candMask := cand', mCur := m',
             stem := o.1.2.1, cycle := o.1.2.2,
             inCycle := o.2.1, pos := o.2.2.1, hasPlan := o.2.2.2 }, b))
        encIn (encPair encControllerState encUnary) := by
    intro out mUse hout hmUse
    have hb := hout.fst'.fst'
    have hu' := computableInPolyTime_clampUnary (computableInPolyTime_numV₁ hg)
      (listGetDWithInput he2Row hb 0)
    have htrRow := listGetDWithInput (computableInPolyTime_twTrans htw) hmUse []
    have hm' := computableInPolyTime_clampUnary (computableInPolyTime_k hg)
      (listGetDWithInput htrRow hb 0)
    have hcand' := computableInPolyTime_advanceCandMask hg htw hcand1 hb
    have hctrl := computableInPolyTime_mkCtrl hu' hdigits hcand' hm'
      hout.fst'.snd'.fst' hout.fst'.snd'.snd' hout.snd'.fst' hout.snd'.snd'.fst'
      hout.snd'.snd'.snd'
    exact hctrl.prod hb
  have hbrA := mkBranch houtA hmCur
  have hbrB := mkBranch houtB hmNew
  have hbrC : ComputableInPolyTime
      (fun q : (FinGameInstance × ControllerState) × ℕ =>
        let v := (q.1.1.e₁.getD q.1.2.u []).getD q.2 0
        let u' := clampUnary q.1.1.numV₁ ((q.1.1.e₂.getD v []).getD 0 0)
        ({ u := u', digits := incMixedRadix q.1.2.digits (radicesOf q.1.1),
           candMask := List.replicate q.1.1.k true, mCur := 0,
           stem := [], cycle := [], inCycle := false, pos := 0, hasPlan := false }, 0))
      encIn (encPair encControllerState encUnary) := by
    have hu' := computableInPolyTime_clampUnary (computableInPolyTime_numV₁ hg)
      (listGetDWithInput he2Row (const (encOut := encUnary) 0) 0)
    have hd' := computableInPolyTime_incMixedRadix hdigits (computableInPolyTime_radicesOf hg)
    have hcand' : ComputableInPolyTime
        (fun q : (FinGameInstance × ControllerState) × ℕ => List.replicate q.1.1.k true)
        encIn encBits :=
      (bits_encList_polyTime encBool).2.comp'
        (replicate (encA := encBool) (computableInPolyTime_k hg) (const (encOut := encBool) true))
    have hctrl := computableInPolyTime_mkCtrl hu' hd' hcand'
      (const (encOut := encUnary) 0) (const (encOut := encList encNat) [])
      (const (encOut := encList encNat) []) (const (encOut := encBool) false)
      (const (encOut := encUnary) 0) (const (encOut := encBool) false)
    exact hctrl.prod (const (encOut := encUnary) 0)
  exact ite' hfollow hbrA (ite' (optionIsSome hmOpt) hbrB hbrC)

/-- `stepController isReach` is polynomial-space computable
(`Turing.MultiTapeTM.ComputableInPolySpace`). -/
theorem computableInPolySpace_stepController (isReach : Bool) :
    ComputableInPolySpace
      (fun q : (FinGameInstance × ControllerState) × ℕ =>
        stepController isReach q.1.1 q.1.2 q.2)
      (encPair (encPair encFinGameInstance encControllerState) encUnary)
      (encPair encControllerState encUnary) :=
  ComputableInPolySpace.of_polyTime (computableInPolyTime_stepController isReach)

end PolyTimeSpace

/-! ### Candidate-Mask Counting and Potential Function -/

/-- Count of `true` entries in `mask` at indices `< k`. -/
@[expose]
def maskCount (k : ℕ) (mask : List Bool) : ℕ :=
  ((Finset.univ : Finset (Fin k)).filter fun m => mask.getD m.val false = true).card

theorem maskCount_le (k : ℕ) (mask : List Bool) : maskCount k mask ≤ k := by
  simpa [maskCount] using
    Finset.card_filter_le (Finset.univ : Finset (Fin k)) (fun m => mask.getD m.val false = true)

theorem maskCount_filter_le (isReach : Bool) (g : FinGameInstance) (tw : TransducerCode)
    (u : ℕ) (candMask : List Bool) (a : ℕ) :
    maskCount g.k (filterCandMask isReach g tw u candMask a) ≤ maskCount g.k candMask := by
  apply Finset.card_le_card
  intro m hm
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm ⊢
  rw [filterCandMask, List.getD_eq_getElem _ _ (by simp), List.getElem_map,
    List.getElem_range] at hm
  simp only [Bool.and_eq_true] at hm
  exact hm.1.1

theorem maskCount_filter_lt (isReach : Bool) (g : FinGameInstance) (tw : TransducerCode)
    (u : ℕ) (candMask : List Bool) (a : ℕ) {m₀ : Fin g.k}
    (hwas : candMask.getD m₀.val false = true)
    (hnow : (filterCandMask isReach g tw u candMask a).getD m₀.val false = false) :
    maskCount g.k (filterCandMask isReach g tw u candMask a) < maskCount g.k candMask := by
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨m₀, by simp only [Finset.mem_filter, Finset.mem_univ, true_and, hwas], ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hnow]
    exact Bool.noConfusion
  · intro m hm
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm ⊢
    rw [filterCandMask, List.getD_eq_getElem _ _ (by simp), List.getElem_map,
      List.getElem_range] at hm
    simp only [Bool.and_eq_true] at hm
    exact hm.1.1

theorem maskCount_advance_le (g : FinGameInstance) (tw : TransducerCode)
    (htw : tw.ValidFor g.numSigma g.numGamma g.k) (cand : List Bool) (b : Fin g.numGamma) :
    maskCount g.k (advanceCandMask g tw cand b.val) ≤ maskCount g.k cand := by
  let f : Fin g.k → Fin g.k := fun m => (tw.toKTransducer htw).tr m b
  have hsub :
      ((Finset.univ : Finset (Fin g.k)).filter fun m' =>
        (advanceCandMask g tw cand b.val).getD m'.val false = true) ⊆
      (((Finset.univ : Finset (Fin g.k)).filter fun m =>
        cand.getD m.val false = true).image f) := by
    intro m' hm'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm'
    rw [advanceCandMask, List.getD_eq_getElem _ _ (by simp), List.getElem_map,
      List.getElem_range] at hm'
    simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at hm'
    obtain ⟨m, hm_lt, hcm, htr⟩ := hm'
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨⟨m, hm_lt⟩, hcm, Fin.ext ?_⟩
    simpa [f, TransducerCode.toKTransducer_tr_val] using htr
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

theorem advanceCandMask_getD_true (g : FinGameInstance) (tw : TransducerCode)
    (htw : tw.ValidFor g.numSigma g.numGamma g.k) (cand : List Bool) (m : Fin g.k)
    (b : Fin g.numGamma) (hm : cand.getD m.val false = true) :
    (advanceCandMask g tw cand b.val).getD ((tw.toKTransducer htw).tr m b).val false = true := by
  rw [advanceCandMask,
    List.getD_eq_getElem _ _ (by
      simp only [List.length_map, List.length_range]
      exact ((tw.toKTransducer htw).tr m b).isLt),
    List.getElem_map, List.getElem_range]
  simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨m.val, m.isLt, hm, by rw [TransducerCode.toKTransducer_tr_val]⟩

/-- Ranking potential measuring remaining transducer/state/plan eliminations before
stabilization. -/
@[expose]
def ctrlPot (g : FinGameInstance) (st : ControllerState) : ℕ :=
  (transducerCount g - 1 - mixedRadixRank st.digits (radicesOf g)) * (2 * g.k + 2) +
    2 * maskCount g.k st.candMask + (if st.hasPlan then 0 else 1)

/-- Explicit arithmetic formula for `ctrlPot`. -/
theorem ctrlPot_eq (g : FinGameInstance) (st : ControllerState) :
    ctrlPot g st =
      (transducerCount g - 1 - mixedRadixRank st.digits (radicesOf g)) * (2 * g.k + 2) +
        2 * maskCount g.k st.candMask + (if st.hasPlan then 0 else 1) := rfl

theorem ctrlPot_init_le (g : FinGameInstance) (hwf : g.WellFormed) (hk : 0 < g.k) :
    ctrlPot g (initController g) ≤ transducerCount g * (2 * g.k + 2) := by
  have hpos : 0 < transducerCount g := transducerCount_pos g hwf hk
  dsimp only [ctrlPot]
  rw [initController, mixedRadixRank_zeroDigits]
  have hm := maskCount_le g.k (List.replicate g.k true)
  have h1 : (transducerCount g - 1) * (2 * g.k + 2) + (2 * g.k + 2) =
      transducerCount g * (2 * g.k + 2) := by
    cases htc : transducerCount g with
    | zero => omega
    | succ n => simp only [Nat.succ_sub_one]; ring
  simp only [Nat.sub_zero, Bool.false_eq_true, ↓reduceIte]
  omega

/-! ### Shared Round-State Alignment Helpers -/

/-- Two equal digit vectors decode to identical `k`-transducers. -/
theorem toKTransducer_codeOfDigits_eq {g : FinGameInstance} {d₁ d₂ : List ℕ}
    (h₁ : (codeOfDigits g d₁).ValidFor g.numSigma g.numGamma g.k)
    (h₂ : (codeOfDigits g d₂).ValidFor g.numSigma g.numGamma g.k)
    (heq : d₁ = d₂) :
    (codeOfDigits g d₁).toKTransducer h₁ = (codeOfDigits g d₂).toKTransducer h₂ := by
  subst heq
  rfl

/-- If a valid digit vector has the same mixed-radix rank as `Tstar`, it decodes to `Tstar`. -/
theorem toKTransducer_eq_of_rank_eq {g : FinGameInstance}
    {Tstar : KTransducer (Fin g.numSigma) (Fin g.numGamma) g.k} {digits : List ℕ}
    (hv : DigitsValid digits (radicesOf g))
    (htw : (codeOfDigits g digits).ValidFor g.numSigma g.numGamma g.k)
    (hreq : mixedRadixRank digits (radicesOf g) =
      mixedRadixRank (digitsOfCode g (TransducerCode.ofKTransducer Tstar)) (radicesOf g)) :
    (codeOfDigits g digits).toKTransducer htw = Tstar := by
  have hdig : digits = digitsOfCode g (TransducerCode.ofKTransducer Tstar) :=
    digits_eq_of_mixedRadixRank_eq hv
      (digitsOfCode_valid g (TransducerCode.validFor_ofKTransducer Tstar)) hreq
  have htw_eq : codeOfDigits g digits = TransducerCode.ofKTransducer Tstar := by
    rw [hdig]
    exact codeOfDigits_digitsOfCode g (TransducerCode.validFor_ofKTransducer Tstar)
  have hcast : (codeOfDigits g digits).toKTransducer htw =
      (TransducerCode.ofKTransducer Tstar).toKTransducer
        (TransducerCode.validFor_ofKTransducer Tstar) := by
    ext m b
    · rw [TransducerCode.toKTransducer_tr_val, TransducerCode.toKTransducer_tr_val, htw_eq]
    · rw [TransducerCode.toKTransducer_start_val, TransducerCode.toKTransducer_start_val, htw_eq]
    · rw [TransducerCode.toKTransducer_label_val, TransducerCode.toKTransducer_label_val, htw_eq]
  rw [hcast, TransducerCode.toKTransducer_ofKTransducer]

/-- Round-by-round alignment of `runController false` with `adaptiveParityStrategy`. -/
theorem outcomePrefix_runController_parity_step (g : FinGameInstance)
    (hwf : g.WellFormed) (T : KTransducer (Fin g.numSigma) (Fin g.numGamma) g.k) (t : ℕ) :
    let w := outcome T.toStrategy (adaptiveParityStrategy g hwf)
    runController false g ((w.take (t + 1)).map fun p => (p.1.val, p.2.val)) =
      (stepController false g
        (runController false g ((w.take t).map fun p => (p.1.val, p.2.val))) (w t).1.val).1 ∧
    (w t).2.val =
      (stepController false g
        (runController false g ((w.take t).map fun p => (p.1.val, p.2.val))) (w t).1.val).2 := by
  intro w
  have htake_t : w.take t = outcomePrefix T.toStrategy (adaptiveParityStrategy g hwf) t :=
    take_outcome T.toStrategy (adaptiveParityStrategy g hwf) t
  have hwt : w t = (T.toStrategy (w.take t),
      adaptiveParityStrategy g hwf (w.take t) (T.toStrategy (w.take t))) := by
    rw [htake_t]
    exact outcome_apply T.toStrategy (adaptiveParityStrategy g hwf) t
  refine ⟨?_, ?_⟩
  · rw [ωSequence.take_succ', List.map_append, List.map_singleton, runController,
      List.foldl_append, List.foldl_cons, List.foldl_nil]
    rfl
  · rw [hwt]; rfl

/-- Round-by-round alignment of `runController true` with `adaptiveReachStrategy`. -/
theorem outcomePrefix_runController_reach_step (g : FinGameInstance)
    (hwf : g.WellFormed) (T : KTransducer (Fin g.numSigma) (Fin g.numGamma) g.k) (t : ℕ) :
    let w := outcome T.toStrategy (adaptiveReachStrategy g hwf)
    runController true g ((w.take (t + 1)).map fun p => (p.1.val, p.2.val)) =
      (stepController true g
        (runController true g ((w.take t).map fun p => (p.1.val, p.2.val))) (w t).1.val).1 ∧
    (w t).2.val =
      (stepController true g
        (runController true g ((w.take t).map fun p => (p.1.val, p.2.val))) (w t).1.val).2 := by
  intro w
  have htake_t : w.take t = outcomePrefix T.toStrategy (adaptiveReachStrategy g hwf) t :=
    take_outcome T.toStrategy (adaptiveReachStrategy g hwf) t
  have hwt : w t = (T.toStrategy (w.take t),
      adaptiveReachStrategy g hwf (w.take t) (T.toStrategy (w.take t))) := by
    rw [htake_t]
    exact outcome_apply T.toStrategy (adaptiveReachStrategy g hwf) t
  refine ⟨?_, ?_⟩
  · rw [ωSequence.take_succ', List.map_append, List.map_singleton, runController,
      List.foldl_append, List.foldl_cons, List.foldl_nil]
    rfl
  · rw [hwt]; rfl

/-- Reduction of `stepController false` in the follow branch. -/
theorem stepController_parity_follow (g : FinGameInstance) (st : ControllerState) (a : ℕ)
    (hfol : (st.hasPlan && (filterCandMask false g (codeOfDigits g st.digits) st.u st.candMask
      a).getD st.mCur false) = true) :
    let tw := codeOfDigits g st.digits
    let cand₁ := filterCandMask false g tw st.u st.candMask a
    let out := stepPlanParity g st.stem st.cycle st.inCycle st.pos
    let b := out.1.1
    let v := (g.e₁.getD st.u []).getD a 0
    let u' := clampUnary g.numV₁ ((g.e₂.getD v []).getD b 0)
    let m' := clampUnary g.k ((tw.trans.getD st.mCur []).getD b 0)
    let cand' := advanceCandMask g tw cand₁ b
    stepController false g st a =
      ({ u := u', digits := st.digits, candMask := cand', mCur := m',
         stem := out.1.2.1, cycle := out.1.2.2,
         inCycle := out.2.1, pos := out.2.2.1, hasPlan := out.2.2.2 }, b) := by
  dsimp only [stepController]
  rw [hfol]
  simp only [Bool.false_eq_true, ↓reduceIte]

/-- Reduction of `stepController false` in the replan branch. -/
theorem stepController_parity_replan (g : FinGameInstance) (st : ControllerState) (a mNew : ℕ)
    (hfol : (st.hasPlan && (filterCandMask false g (codeOfDigits g st.digits) st.u st.candMask
      a).getD st.mCur false) = false)
    (hopt : ((List.range g.k).find? fun m =>
      (filterCandMask false g (codeOfDigits g st.digits) st.u st.candMask a).getD m false) =
      some mNew) :
    let tw := codeOfDigits g st.digits
    let cand₁ := filterCandMask false g tw st.u st.candMask a
    let lasso := findWinningLasso g tw (st.u * g.k + mNew)
    let out := stepPlanParity g lasso.1 lasso.2 (decide (lasso.1.length = 0)) 0
    let b := out.1.1
    let v := (g.e₁.getD st.u []).getD a 0
    let u' := clampUnary g.numV₁ ((g.e₂.getD v []).getD b 0)
    let m' := clampUnary g.k ((tw.trans.getD mNew []).getD b 0)
    let cand' := advanceCandMask g tw cand₁ b
    stepController false g st a =
      ({ u := u', digits := st.digits, candMask := cand', mCur := m',
         stem := out.1.2.1, cycle := out.1.2.2,
         inCycle := out.2.1, pos := out.2.2.1, hasPlan := out.2.2.2 }, b) := by
  dsimp only [stepController]
  rw [hfol, hopt]
  simp only [Bool.false_eq_true, ↓reduceIte, Option.isSome_some, Option.getD_some]

/-- Reduction of `stepController false` in the transducer-advance branch. -/
theorem stepController_parity_advance (g : FinGameInstance) (st : ControllerState) (a : ℕ)
    (hfol : (st.hasPlan && (filterCandMask false g (codeOfDigits g st.digits) st.u st.candMask
      a).getD st.mCur false) = false)
    (hopt : ((List.range g.k).find? fun m =>
      (filterCandMask false g (codeOfDigits g st.digits) st.u st.candMask a).getD m false) =
      none) :
    let v := (g.e₁.getD st.u []).getD a 0
    let u' := clampUnary g.numV₁ ((g.e₂.getD v []).getD 0 0)
    stepController false g st a =
      ({ u := u', digits := incMixedRadix st.digits (radicesOf g),
         candMask := List.replicate g.k true, mCur := 0,
         stem := [], cycle := [], inCycle := false, pos := 0, hasPlan := false }, 0) := by
  dsimp only [stepController]
  rw [hfol, hopt]
  simp only [Bool.false_eq_true, ↓reduceIte, Option.isSome_none]

/-- Reduction of `stepController true` in the follow branch. -/
theorem stepController_reach_follow (g : FinGameInstance) (st : ControllerState) (a : ℕ)
    (hfol : (st.hasPlan && (filterCandMask true g (codeOfDigits g st.digits) st.u st.candMask
      a).getD st.mCur false) = true) :
    let tw := codeOfDigits g st.digits
    let cand₁ := filterCandMask true g tw st.u st.candMask a
    let out := stepPlanReach g st.stem st.pos
    let b := out.1.1
    let v := (g.e₁.getD st.u []).getD a 0
    let u' := clampUnary g.numV₁ ((g.e₂.getD v []).getD b 0)
    let m' := clampUnary g.k ((tw.trans.getD st.mCur []).getD b 0)
    let cand' := advanceCandMask g tw cand₁ b
    stepController true g st a =
      ({ u := u', digits := st.digits, candMask := cand', mCur := m',
         stem := out.1.2.1, cycle := out.1.2.2,
         inCycle := out.2.1, pos := out.2.2.1, hasPlan := out.2.2.2 }, b) := by
  dsimp only [stepController]
  rw [hfol]
  simp only [↓reduceIte]

/-- Reduction of `stepController true` in the replan branch. -/
theorem stepController_reach_replan (g : FinGameInstance) (st : ControllerState) (a mNew : ℕ)
    (hfol : (st.hasPlan && (filterCandMask true g (codeOfDigits g st.digits) st.u st.candMask
      a).getD st.mCur false) = false)
    (hopt : ((List.range g.k).find? fun m =>
      (filterCandMask true g (codeOfDigits g st.digits) st.u st.candMask a).getD m false) =
      some mNew) :
    let tw := codeOfDigits g st.digits
    let cand₁ := filterCandMask true g tw st.u st.candMask a
    let rpath := findReachPath g tw (st.u * g.k + mNew)
    let out := stepPlanReach g rpath 0
    let b := out.1.1
    let v := (g.e₁.getD st.u []).getD a 0
    let u' := clampUnary g.numV₁ ((g.e₂.getD v []).getD b 0)
    let m' := clampUnary g.k ((tw.trans.getD mNew []).getD b 0)
    let cand' := advanceCandMask g tw cand₁ b
    stepController true g st a =
      ({ u := u', digits := st.digits, candMask := cand', mCur := m',
         stem := out.1.2.1, cycle := out.1.2.2,
         inCycle := out.2.1, pos := out.2.2.1, hasPlan := out.2.2.2 }, b) := by
  dsimp only [stepController]
  rw [hfol, hopt]
  simp only [Bool.false_eq_true, ↓reduceIte, Option.isSome_some, Option.getD_some]

/-- Reduction of `stepController true` in the transducer-advance branch. -/
theorem stepController_reach_advance (g : FinGameInstance) (st : ControllerState) (a : ℕ)
    (hfol : (st.hasPlan && (filterCandMask true g (codeOfDigits g st.digits) st.u st.candMask
      a).getD st.mCur false) = false)
    (hopt : ((List.range g.k).find? fun m =>
      (filterCandMask true g (codeOfDigits g st.digits) st.u st.candMask a).getD m false) =
      none) :
    let v := (g.e₁.getD st.u []).getD a 0
    let u' := clampUnary g.numV₁ ((g.e₂.getD v []).getD 0 0)
    stepController true g st a =
      ({ u := u', digits := incMixedRadix st.digits (radicesOf g),
         candMask := List.replicate g.k true, mCur := 0,
         stem := [], cycle := [], inCycle := false, pos := 0, hasPlan := false }, 0) := by
  dsimp only [stepController]
  rw [hfol, hopt]
  simp only [Bool.false_eq_true, ↓reduceIte, Option.isSome_none]

end Papers.arxiv_2109_08316
