module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sugyani Mahapatra, Manikandan Narayanan, N
   S Narayanaswamy, "Parameterized Algorithms for the Steiner Arborescence Problem on a
   Hypercube", arXiv:2110.02830, https://arxiv.org/abs/2110.02830. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2110_02830.PenaltyDecomp
public import Papers.arxiv_2110_02830.FptTerminals
public import Papers.arxiv_2110_02830.Complexity
import CslibFrontier.Foundations.Data.List.EraseDupsBy
import Mathlib.Tactic.Linarith

/-!
# Single-Trial Randomized Worklist Algorithm for Penalty-Parameterized MSA

This module defines the executable single-trial randomized algorithm `runTrialPad` for
`MSAPenaltyDecision` (`thm:q:fpt`, `main.tex:234-240`) and proves:

1. **Zero false positives (`runTrialPad_sound`)**: whenever `runTrialPad x w P = true` (for
   `P ≥ 2 ^ (5 * qCap x + 1)`), `x ∈ MSAPenaltyDecision`.
2. **Single-trial acceptance probability (`runTrialPad_count_ge`)**: for every
   `x ∈ MSAPenaltyDecision`, at least a `2 ^ (-qCap x)` fraction of random tapes
   `w : Fin (qCap x * x.dim) → Bool` are accepted (strictly `> 4 ^ (-q)` whenever `q ≥ 1`,
   matching `main.tex:240`).

## Main definitions

* `qCap`: capped penalty parameter `min x.budget (x.terminals.length * x.dim)`.
* `bitsMod`: Horner evaluation of a bitstring modulo `m`.
* `subHasConflict`, `subConflictDeg`, `subActiveCoords`, `subSplit`: executable character-split
  operations on bitstring subproblems.
* `solveLeafPad`: exact Dreyfus–Wagner leaf solver for reduced subproblems of dimension `≤ 4 q`.
* `trialStep`, `runTrialPad`: worklist-based single randomized trial.

## Main results

* `runTrialPad_sound`: one-sided soundness (zero false positives).
* `runTrialPad_count_ge`: at least `2 ^ (qCap x * x.dim) / 2 ^ qCap x` random tapes accept on
  every YES-instance.
* `runTrialPad_prob_gt_four_pow`: for every YES-instance with `1 ≤ x.budget`, the single-trial
  success probability is strictly greater than `4 ^ (-(x.budget : ℝ))` (`main.tex:240`).
-/

public section

namespace Papers.arxiv_2110_02830

/-! ### Executable Bitstring Subproblem Operations -/

/-- A concrete subproblem `(m, ts)` consisting of hypercube dimension `m` and terminal bitstrings
`ts`. -/
abbrev SubProb := ℕ × List (List Bool)

/-- Worklist state `(ok, qRem, chunkIdx, worklist)` for a single randomized penalty trial. -/
abbrev TrialState := Bool × ℕ × ℕ × List SubProb

/-- Capped penalty budget `min x.budget (x.terminals.length * x.dim)`. Whenever
`x.terminals.length * x.dim ≤ x.dim + x.budget`, the trivial star expansion already witnesses
`optCost ≤ m + q`, so only `q < |R| * m` needs randomized search. -/
@[expose] def qCap (x : MSAInstance) : ℕ :=
  min x.budget (x.terminals.length * x.dim)

/-- Horner evaluation of a bitstring `chunk` modulo `m` (returns `0` when `m = 0`). -/
@[expose] def bitsMod (chunk : List Bool) (m : ℕ) : ℕ :=
  chunk.foldl (fun acc b ↦ (2 * acc + if b then 1 else 0) % m) 0

/-- Exact integer value of a bitstring in big-endian Horner order. -/
@[expose] def bitsVal (chunk : List Bool) : ℕ :=
  chunk.foldl (fun acc b ↦ 2 * acc + if b then 1 else 0) 0

theorem bitsMod_eq_bitsVal_mod (chunk : List Bool) (m : ℕ) :
    bitsMod chunk m = bitsVal chunk % m := by
  have hgen : ∀ (l : List Bool) (acc : ℕ),
      l.foldl (fun a b ↦ (2 * a + if b then 1 else 0) % m) (acc % m) =
        (l.foldl (fun a b ↦ 2 * a + if b then 1 else 0) acc) % m := by
    intro l
    induction l with
    | nil => intro acc; rfl
    | cons b bs ih =>
      intro acc
      simp only [List.foldl_cons]
      have hmod : (2 * (acc % m) + if b then 1 else 0) % m =
          (2 * acc + if b then 1 else 0) % m := by
        rw [Nat.add_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
      rw [hmod]
      exact ih (2 * acc + if b then 1 else 0)
  have h0 := hgen chunk 0
  simpa [bitsMod, bitsVal] using h0

theorem bitsVal_lt_two_pow (chunk : List Bool) : bitsVal chunk < 2 ^ chunk.length := by
  have hgen : ∀ (l : List Bool) (acc : ℕ),
      l.foldl (fun a b ↦ 2 * a + if b then 1 else 0) acc < (acc + 1) * 2 ^ l.length := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons b bs ih =>
      intro acc
      simp only [List.foldl_cons, List.length_cons, pow_succ]
      have h1 := ih (2 * acc + if b then 1 else 0)
      have h2 : (2 * acc + (if b then 1 else 0) + 1) ≤ 2 * (acc + 1) := by
        cases b
        · simp
        · simp; omega
      calc bs.foldl (fun a b ↦ 2 * a + if b then 1 else 0) (2 * acc + if b then 1 else 0)
          < (2 * acc + (if b then 1 else 0) + 1) * 2 ^ bs.length := h1
        _ ≤ (2 * (acc + 1)) * 2 ^ bs.length := Nat.mul_le_mul_right _ h2
        _ = (acc + 1) * (2 ^ bs.length * 2) := by ring
  simpa [bitsVal] using hgen chunk 0

/-- `bitsVal` on length-`k` bitstrings is a bijection onto `Finset.range (2 ^ k)`. -/
theorem card_bitsVal_filter_eq (k : ℕ) (P : ℕ → Bool) :
    (Finset.univ.filter fun f : Fin k → Bool ↦ P (bitsVal (List.ofFn f)) = true).card =
      ((Finset.range (2 ^ k)).filter fun r ↦ P r = true).card := by
  -- Bijection `f ↦ bitsVal (List.ofFn f)` from `(Fin k → Bool)` to `Finset.range (2 ^ k)`.
  have hstep : ∀ (k : ℕ) (f : Fin (k + 1) → Bool),
      bitsVal (List.ofFn f) =
        2 * bitsVal (List.ofFn (fun i : Fin k ↦ f i.castSucc)) +
          if f (Fin.last k) then 1 else 0 := by
    intro k f
    rw [bitsVal, List.ofFn_succ', List.concat_eq_append, List.foldl_append, List.foldl_cons,
      List.foldl_nil, bitsVal]
  have hinj : ∀ k : ℕ, Function.Injective (fun f : Fin k → Bool ↦ bitsVal (List.ofFn f)) := by
    intro k
    induction k with
    | zero => intro f g _; funext i; exact Fin.elim0 i
    | succ k ih =>
      intro f g heq
      dsimp only at heq
      rw [hstep, hstep] at heq
      have hlast : f (Fin.last k) = g (Fin.last k) := by
        cases hf : f (Fin.last k) <;> cases hg : g (Fin.last k) <;> simp_all <;> omega
      have hprev : bitsVal (List.ofFn (fun i : Fin k ↦ f i.castSucc)) =
          bitsVal (List.ofFn (fun i : Fin k ↦ g i.castSucc)) := by
        rw [hlast] at heq; omega
      have hcast := ih hprev
      funext i
      rcases Fin.lastCases (motive := fun j ↦ f j = g j) hlast
        (fun j ↦ congrFun hcast j) i with h
      exact h
  have hsurj : ∀ k : ℕ, ∀ r < 2 ^ k, ∃ f : Fin k → Bool, bitsVal (List.ofFn f) = r := by
    intro k
    induction k with
    | zero => intro r hr; exact ⟨Fin.elim0, by simp [bitsVal]; omega⟩
    | succ k ih =>
      intro r hr
      have hdiv : r / 2 < 2 ^ k := by rw [pow_succ] at hr; omega
      obtain ⟨f₀, hf₀⟩ := ih (r / 2) hdiv
      let f : Fin (k + 1) → Bool := Fin.snoc f₀ (decide (r % 2 = 1))
      refine ⟨f, ?_⟩
      rw [hstep]
      have hcast : (fun i : Fin k ↦ f i.castSucc) = f₀ := by
        funext i; simp [f, Fin.snoc_castSucc]
      rw [hcast, hf₀]
      have hlast : f (Fin.last k) = decide (r % 2 = 1) := Fin.snoc_last _ _
      rw [hlast]
      rcases Nat.mod_two_eq_zero_or_one r with h0 | h1
      · simp [h0]; omega
      · simp [h1]; omega
  refine Finset.card_bij (fun f _ ↦ bitsVal (List.ofFn f)) ?_ ?_ ?_
  · intro f hf
    rw [Finset.mem_filter] at hf ⊢
    refine ⟨Finset.mem_range.mpr ?_, hf.2⟩
    simpa [List.length_ofFn] using bitsVal_lt_two_pow (List.ofFn f)
  · intro f₁ _ f₂ _ heq
    exact hinj k heq
  · intro r hr
    obtain ⟨hr_lt, hrP⟩ := Finset.mem_filter.mp hr
    obtain ⟨f, rfl⟩ := hsurj k r (Finset.mem_range.mp hr_lt)
    exact ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ f, hrP⟩, rfl⟩

/-- Executable 3-gamete conflict test between coordinates `c` and `w` on bitstring list `ts`. -/
@[expose] def subHasConflict (ts : List (List Bool)) (c w : ℕ) : Bool :=
  decide (c ≠ w) &&
    ts.any (fun t ↦ !t.getD c false && t.getD w false) &&
    ts.any (fun t ↦ t.getD c false && !t.getD w false) &&
    ts.any (fun t ↦ t.getD c false && t.getD w false)

/-- Executable conflict degree of coordinate `c` in `(m, ts)`. -/
@[expose] def subConflictDeg (m : ℕ) (ts : List (List Bool)) (c : ℕ) : ℕ :=
  ((List.range m).filter fun w ↦ subHasConflict ts c w).length

/-- Executable active coordinate list (strictly increasing) of `(m, ts)`. -/
@[expose] def subActiveCoords (m : ℕ) (ts : List (List Bool)) : List ℕ :=
  (List.range m).filter fun w ↦
    ts.any (fun t ↦ !t.getD w false) && ts.any (fun t ↦ t.getD w false)

/-- Executable restriction of a bitstring `t` to a list of coordinates `A`. -/
@[expose] def subRestrictBitList (A : List ℕ) (t : List Bool) : List Bool :=
  A.map fun j ↦ t.getD j false

/-- Executable split of subproblem `(m, ts)` on coordinate `c`, producing the two Assumption-1
reduced child subproblems `(sp0, sp1)`. -/
@[expose] def subSplit (m : ℕ) (ts : List (List Bool)) (c : ℕ) : SubProb × SubProb :=
  let ts0 := ts.filter fun t ↦ !t.getD c false
  let ts1 := ts.filter fun t ↦ t.getD c false
  let yStar := (List.range m).map fun j ↦ ts1.all fun t ↦ t.getD j false
  let xStar := (List.range m).map fun j ↦ if decide (j = c) then false else yStar.getD j false
  let raw0 := xStar :: ts0
  let raw1 := ts1.map fun t ↦ (List.range m).map fun j ↦ t.getD j false && !yStar.getD j false
  let A0 := subActiveCoords m raw0
  let A1 := subActiveCoords m raw1
  ((A0.length, raw0.map (subRestrictBitList A0)), (A1.length, raw1.map (subRestrictBitList A1)))

/-- Executable leaf exact solver for small-dimension subproblems `(m, ts)` using the padded
Dreyfus–Wagner table `dwTable` (with unary padding `P`). Returns `(true, optPenalty)` when
`optPenalty ≤ qRem` and `|dedup ts| ≤ m + qRem + 1`, and `(false, 0)` otherwise. -/
@[expose] def solveLeafPad (m : ℕ) (ts : List (List Bool)) (qRem P : ℕ) : Bool × ℕ :=
  if m == 0 then
    (true, 0)
  else
    let dedup := ts.eraseDupsBy fun a b ↦ decide (a = b)
    if decide (dedup.length ≤ m + qRem + 1) then
      if dedup.isEmpty then
        (false, 0)
      else
        let nSub := min P (2 ^ dedup.length)
        let inst : MSAInstance := ⟨m, dedup, 0⟩
        let fullMask := nSub - 1
        let cost := bitListLevel (maskLCA inst fullMask) + (dwTable inst nSub).getD fullMask 0
        if decide (m ≤ cost) && decide (cost - m ≤ qRem) then
          (true, cost - m)
        else
          (false, 0)
    else
      (false, 0)

/-- One step of the worklist randomized penalty trial. The length/bounds guards ensure
unconditional `O(x.dim)` per-step encoding growth even on arbitrary states. -/
@[expose] def trialStep (x : MSAInstance) (w : List Bool) (P : ℕ) (st : TrialState) : TrialState :=
  let ok := st.1
  let qRem := st.2.1
  let idx := st.2.2.1
  let work := st.2.2.2
  if !ok then
    (false, 0, 0, [])
  else
    match work with
    | [] => st
    | sp :: rest =>
      let mi := sp.1
      let tsi := sp.2
      let qc := qCap x
      if !(decide (mi ≤ x.dim) && tsi.all (fun t ↦ decide (t.length = mi)) &&
          decide (qRem ≤ qc) && decide (idx ≤ qc)) then
        (false, 0, 0, [])
      else if decide (mi ≤ 4 * qc) then
        let res := solveLeafPad mi tsi qRem P
        if res.1 then
          (true, qRem - res.2, idx, rest)
        else
          (false, 0, 0, [])
      else
        let isos := (List.range mi).filter fun c ↦ subConflictDeg mi tsi c == 0
        if !isos.isEmpty then
          let c := isos.headD 0
          let pair := subSplit mi tsi c
          (true, qRem, idx, pair.1 :: pair.2 :: rest)
        else
          let chunk := (w.drop (idx * x.dim)).take x.dim
          let c := bitsMod chunk mi
          let d := subConflictDeg mi tsi c
          if decide (1 ≤ d) && decide (d ≤ qRem) then
            let pair := subSplit mi tsi c
            (true, qRem - d, idx + 1, pair.1 :: pair.2 :: rest)
          else
            (false, 0, 0, [])

/-- Single randomized trial for `MSAPenaltyDecision`, using random tape `w` (of length
`qCap x * x.dim`) and unary DP padding `P` (intended `P ≥ 2 ^ (5 * qCap x + 1)`). -/
@[expose] def runTrialPad (x : MSAInstance) (w : List Bool) (P : ℕ) : Bool :=
  if !(msaWellFormedBool x && hasAssumption1Bool x) then
    false
  else if decide (x.terminals.length * x.dim ≤ x.dim + x.budget) then
    true
  else
    let qc := qCap x
    let steps := 2 * x.dim + 2 * qc + 1
    let init : TrialState := (true, qc, 0, [(x.dim, x.terminals)])
    let final := (List.range steps).foldl (fun st _ ↦ trialStep x w P st) init
    final.1 && final.2.2.2.isEmpty

/-! ### Exact Correspondence Between Executable Subproblem Ops and `PenaltyDecomp` -/

/-- Terminal finset represented by a concrete subproblem of dimension `m` and terminals `ts`. -/
def subFinset (m : ℕ) (ts : List (List Bool)) : Finset (QVertex m) :=
  (ts.map (toQVertex m)).toFinset

theorem mem_subFinset_iff {m : ℕ} {ts : List (List Bool)} {v : QVertex m} :
    v ∈ subFinset m ts ↔ ∃ t ∈ ts, toQVertex m t = v := by
  simp [subFinset]

theorem subFinset_eq_toTerminalFinset (x : MSAInstance) :
    subFinset x.dim x.terminals = toTerminalFinset x := by
  ext v; simp [mem_subFinset_iff, mem_toTerminalFinset_iff]

/-- Characterizes `subHasConflict ts c w = true` via the 3-gamete condition on `subFinset m ts`. -/
theorem subHasConflict_eq_true_iff {m : ℕ} {ts : List (List Bool)} {c w : Fin m} :
    subHasConflict ts c.val w.val = true ↔ w ≠ c ∧ HasThreeGametes (subFinset m ts) c w := by
  simp only [subHasConflict, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true,
    Bool.not_eq_true']
  constructor
  · rintro ⟨⟨⟨hne, ⟨t01, ht01, h01c, h01w⟩⟩, ⟨t10, ht10, h10c, h10w⟩⟩, ⟨t11, ht11, h11c, h11w⟩⟩
    exact ⟨fun h ↦ hne (congrArg Fin.val h).symm,
      ⟨toQVertex m t01, mem_subFinset_iff.mpr ⟨t01, ht01, rfl⟩, h01c, h01w⟩,
      ⟨toQVertex m t10, mem_subFinset_iff.mpr ⟨t10, ht10, rfl⟩, h10c, h10w⟩,
      ⟨toQVertex m t11, mem_subFinset_iff.mpr ⟨t11, ht11, rfl⟩, h11c, h11w⟩⟩
  · rintro ⟨hne, ⟨_, ht01, h01c, h01w⟩, ⟨_, ht10, h10c, h10w⟩, ⟨_, ht11, h11c, h11w⟩⟩
    obtain ⟨t01, ht01', rfl⟩ := mem_subFinset_iff.mp ht01
    obtain ⟨t10, ht10', rfl⟩ := mem_subFinset_iff.mp ht10
    obtain ⟨t11, ht11', rfl⟩ := mem_subFinset_iff.mp ht11
    exact ⟨⟨⟨fun h ↦ hne (Fin.ext h.symm), ⟨t01, ht01', h01c, h01w⟩⟩,
      ⟨t10, ht10', h10c, h10w⟩⟩, ⟨t11, ht11', h11c, h11w⟩⟩

/-- Length upper bound on `subActiveCoords m ts`. -/
theorem length_subActiveCoords_le (m : ℕ) (ts : List (List Bool)) :
    (subActiveCoords m ts).length ≤ m := by
  simpa [subActiveCoords] using List.length_filter_le _ (List.range m)

/-- `subRestrictBitList A t` has length `A.length`. -/
theorem length_subRestrictBitList (A : List ℕ) (t : List Bool) :
    (subRestrictBitList A t).length = A.length := by
  simp [subRestrictBitList]

/-- Size and well-formedness invariants for the two child subproblems produced by `subSplit`. -/
theorem subSplit_size_bounds (mi c : ℕ) (tsi : List (List Bool)) :
    (subSplit mi tsi c).1.1 ≤ mi ∧
    (subSplit mi tsi c).2.1 ≤ mi ∧
    (subSplit mi tsi c).1.2.length + (subSplit mi tsi c).2.2.length = tsi.length + 1 ∧
    (∀ t ∈ (subSplit mi tsi c).1.2, t.length = (subSplit mi tsi c).1.1) ∧
    (∀ t ∈ (subSplit mi tsi c).2.2, t.length = (subSplit mi tsi c).2.1) := by
  dsimp only [subSplit]
  set ts0 := tsi.filter fun t ↦ !t.getD c false
  set ts1 := tsi.filter fun t ↦ t.getD c false
  have hlen_part : ts0.length + ts1.length = tsi.length := by
    have hgen : ∀ (l : List (List Bool)),
        (l.filter fun t ↦ !t.getD c false).length + (l.filter fun t ↦ t.getD c false).length =
          l.length := by
      intro l
      induction l with
      | nil => rfl
      | cons a as ih =>
        rw [List.filter_cons, List.filter_cons]
        cases a.getD c false <;>
          simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
            List.length_cons] <;> omega
    exact hgen tsi
  refine ⟨length_subActiveCoords_le mi _, length_subActiveCoords_le mi _, ?_, ?_, ?_⟩
  · simp only [List.length_map, List.length_cons]; omega
  · intro t ht; obtain ⟨u, _, rfl⟩ := List.mem_map.mp ht; exact length_subRestrictBitList _ u
  · intro t ht; obtain ⟨u, _, rfl⟩ := List.mem_map.mp ht; exact length_subRestrictBitList _ u

/-- Structural case split of one `trialStep` transition for bounding state encoding growth. -/
theorem trialStep_cases (x : MSAInstance) (w : List Bool) (P : ℕ) (st : TrialState) :
    trialStep x w P st = (false, 0, 0, []) ∨
    trialStep x w P st = st ∨
    (∃ (qRem' : ℕ) (sp : SubProb) (rest : List SubProb),
      st.2.2.2 = sp :: rest ∧ qRem' ≤ st.2.1 ∧
        trialStep x w P st = (true, qRem', st.2.2.1, rest)) ∨
    (∃ (qRem' idx' c : ℕ) (mi : ℕ) (tsi : List (List Bool)) (rest : List SubProb),
      st.2.2.2 = (mi, tsi) :: rest ∧ mi ≤ x.dim ∧ (∀ t ∈ tsi, t.length = mi) ∧
        qRem' ≤ st.2.1 ∧ idx' ≤ st.2.2.1 + 1 ∧
        trialStep x w P st =
          (true, qRem', idx', (subSplit mi tsi c).1 :: (subSplit mi tsi c).2 :: rest)) := by
  obtain ⟨ok, qRem, idx, W⟩ := st
  cases ok
  · left; simp [trialStep]
  · cases W with
    | nil => right; left; simp [trialStep]
    | cons sp rest =>
      obtain ⟨mi, tsi⟩ := sp
      unfold trialStep
      dsimp only
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      split_ifs with hguard hsmall hleaf hiso hdeg
      · left; rfl
      · right; right; left; exact ⟨_, (mi, tsi), rest, rfl, Nat.sub_le _ _, rfl⟩
      · left; rfl
      · simp only [Bool.not_eq_true', Bool.eq_false_iff, not_not, Bool.and_eq_true,
          decide_eq_true_eq, List.all_eq_true] at hguard
        right; right; right
        exact ⟨qRem, idx, _, mi, tsi, rest, rfl, hguard.1.1.1, hguard.1.1.2,
          le_refl _, Nat.le_succ _, rfl⟩
      · simp only [Bool.not_eq_true', Bool.eq_false_iff, not_not, Bool.and_eq_true,
          decide_eq_true_eq, List.all_eq_true] at hguard
        right; right; right
        exact ⟨_, idx + 1, _, mi, tsi, rest, rfl, hguard.1.1.1, hguard.1.1.2,
          Nat.sub_le _ _, le_refl _, rfl⟩
      · left; rfl

theorem subConflictDeg_eq {m : ℕ} (ts : List (List Bool)) (c : Fin m) :
    subConflictDeg m ts c.val = conflictDeg (subFinset m ts) c := by
  rw [subConflictDeg, conflictDeg_eq_card_threeGametes]
  have hmap : List.range m = (List.finRange m).map Fin.val := by
    refine List.ext_getElem (by simp) fun i hi _ ↦ by simp
  rw [hmap, List.filter_map, List.length_map]
  have hnd := (List.nodup_finRange m).filter ((fun w ↦ subHasConflict ts c.val w) ∘ Fin.val)
  rw [← List.toFinset_card_of_nodup hnd]
  congr 1
  ext w
  simp [subHasConflict_eq_true_iff]

/-- Two strictly increasing lists of naturals with the same elements are equal. -/
private theorem eq_of_pairwise_lt_of_mem_iff :
    ∀ {l₁ l₂ : List ℕ}, l₁.Pairwise (· < ·) → l₂.Pairwise (· < ·) →
      (∀ x, x ∈ l₁ ↔ x ∈ l₂) → l₁ = l₂
  | [], [], _, _, _ => rfl
  | [], b :: _, _, _, h => by
    have := (h b).mpr List.mem_cons_self
    simp at this
  | a :: _, [], _, _, h => by
    have := (h a).mp List.mem_cons_self
    simp at this
  | a :: as, b :: bs, h1, h2, h => by
    obtain ⟨ha, has⟩ := List.pairwise_cons.mp h1
    obtain ⟨hb, hbs⟩ := List.pairwise_cons.mp h2
    have hab : a = b := by
      have ha_in : a ∈ b :: bs := (h a).mp List.mem_cons_self
      have hb_in : b ∈ a :: as := (h b).mpr List.mem_cons_self
      rcases List.mem_cons.mp ha_in with rfl | ha_bs
      · rfl
      · rcases List.mem_cons.mp hb_in with rfl | hb_as
        · rfl
        · exact absurd (lt_trans (hb a ha_bs) (ha b hb_as)) (lt_irrefl b)
    subst hab
    congr 1
    refine eq_of_pairwise_lt_of_mem_iff has hbs fun x ↦ ?_
    have hmem := h x
    simp only [List.mem_cons] at hmem
    constructor
    · intro hx
      rcases hmem.mp (Or.inr hx) with rfl | hx'
      · exact absurd (ha x hx) (lt_irrefl x)
      · exact hx'
    · intro hx
      rcases hmem.mpr (Or.inr hx) with rfl | hx'
      · exact absurd (hb x hx) (lt_irrefl x)
      · exact hx'

/-- Helper: `subActiveCoords m ts` is the exact sorted list of `Fin.val` of
`activeChars (subFinset m ts)`. -/
private theorem subActiveCoords_spec {m : ℕ} (ts : List (List Bool)) :
    ∃ hlen : (subActiveCoords m ts).length = (activeChars (subFinset m ts)).card,
      ∀ (i : Fin (subActiveCoords m ts).length),
        (subActiveCoords m ts)[i.val] =
          ((activeChars (subFinset m ts)).orderEmbOfFin rfl (Fin.cast hlen i)).val := by
  set A := activeChars (subFinset m ts)
  set L := subActiveCoords m ts
  have hmem : ∀ w : Fin m, w.val ∈ L ↔ w ∈ A := by
    intro w
    simp only [L, subActiveCoords, A, mem_activeChars_iff, List.mem_filter, List.mem_range, w.isLt,
      true_and, Bool.and_eq_true, List.any_eq_true, Bool.not_eq_true', mem_subFinset_iff]
    constructor
    · rintro ⟨⟨t0, ht0, h0⟩, ⟨t1, ht1, h1⟩⟩
      exact ⟨⟨toQVertex m t0, ⟨t0, ht0, rfl⟩, h0⟩, ⟨toQVertex m t1, ⟨t1, ht1, rfl⟩, h1⟩⟩
    · rintro ⟨⟨_, ⟨t0, ht0, rfl⟩, h0⟩, ⟨_, ⟨t1, ht1, rfl⟩, h1⟩⟩
      exact ⟨⟨t0, ht0, h0⟩, ⟨t1, ht1, h1⟩⟩
  have hlen : L.length = A.card := by
    have hmap : List.range m = (List.finRange m).map Fin.val := by
      refine List.ext_getElem (by simp) fun j hj _ ↦ by simp
    dsimp only [L]
    rw [subActiveCoords, hmap, List.filter_map, List.length_map]
    have hnd := (List.nodup_finRange m).filter
      ((fun w ↦ ts.any (fun t ↦ !t.getD w false) && ts.any (fun t ↦ t.getD w false)) ∘ Fin.val)
    rw [← List.toFinset_card_of_nodup hnd]
    congr 1
    ext w
    have := hmem w
    simpa [L, subActiveCoords, w.isLt] using this
  refine ⟨hlen, fun i ↦ ?_⟩
  let L2 : List ℕ := (List.finRange A.card).map fun j ↦ (A.orderEmbOfFin rfl j).val
  have hpair1 : L.Pairwise (· < ·) := List.pairwise_lt_range.filter _
  have hpair2 : L2.Pairwise (· < ·) := by
    rw [List.pairwise_map]
    refine List.Pairwise.imp (fun {a b} hab ↦ ?_) (List.pairwise_lt_finRange A.card)
    exact (A.orderEmbOfFin rfl).strictMono hab
  have hset : ∀ x : ℕ, x ∈ L ↔ x ∈ L2 := by
    intro x
    constructor
    · intro hx
      have hx_lt : x < m := List.mem_range.mp (List.mem_filter.mp hx).1
      have hxA : ⟨x, hx_lt⟩ ∈ A := (hmem ⟨x, hx_lt⟩).mp hx
      let j := (A.orderIsoOfFin rfl).symm ⟨⟨x, hx_lt⟩, hxA⟩
      have hj_eq : (A.orderEmbOfFin rfl j).val = x := by
        have := (A.orderIsoOfFin rfl).apply_symm_apply ⟨⟨x, hx_lt⟩, hxA⟩
        exact congrArg (fun p ↦ p.1.val) this
      exact List.mem_map.mpr ⟨j, List.mem_finRange j, hj_eq⟩
    · intro hx
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hx
      exact (hmem (A.orderEmbOfFin rfl j)).mpr (Finset.orderEmbOfFin_mem A rfl j)
  have hEq : L = L2 := eq_of_pairwise_lt_of_mem_iff hpair1 hpair2 hset
  have hget := congrArg (fun l ↦ l[i.val]?) hEq
  rw [List.getElem?_eq_getElem i.isLt,
    List.getElem?_eq_getElem (by rw [← hEq]; exact i.isLt)] at hget
  have hval := Option.some.inj hget
  simpa [L2, Fin.cast] using hval

/-- Exact equivalence between `subSplit m ts c` and `(splitZeroActive R c, splitOneActive R c)` up
to dimension equality `hlen : sp.1 = A.card`. -/
theorem subSplit_spec {m : ℕ} {ts : List (List Bool)} {c : Fin m} :
    let sp0 := (subSplit m ts c.val).1
    let sp1 := (subSplit m ts c.val).2
    let R := subFinset m ts
    (∀ t ∈ sp0.2, t.length = sp0.1) ∧
    (∀ t ∈ sp1.2, t.length = sp1.1) ∧
    (∃ h0 : sp0.1 = (activeChars (splitZeroRaw R c)).card,
      (subFinset sp0.1 sp0.2).image (fun v i ↦ v (Fin.cast h0.symm i)) = splitZeroActive R c) ∧
    (∃ h1 : sp1.1 = (activeChars (splitOneRaw R c)).card,
      (subFinset sp1.1 sp1.2).image (fun v i ↦ v (Fin.cast h1.symm i)) = splitOneActive R c) := by
  dsimp only [subSplit]
  set R := subFinset m ts
  let ts0 := ts.filter fun t ↦ !t.getD c.val false
  let ts1 := ts.filter fun t ↦ t.getD c.val false
  let yStar := (List.range m).map fun j ↦ ts1.all fun t ↦ t.getD j false
  let xStar := (List.range m).map fun j ↦ if decide (j = c.val) then false else yStar.getD j false
  let raw0 := xStar :: ts0
  let raw1 := ts1.map fun t ↦ (List.range m).map fun j ↦ t.getD j false && !yStar.getD j false
  let A0 := subActiveCoords m raw0
  let A1 := subActiveCoords m raw1
  have hyStar_eq : toQVertex m yStar = lca (R.filter fun t ↦ t c = true) := by
    funext j
    simp only [toQVertex_apply, yStar, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range j.isLt, Option.map_some, Option.getD_some]
    apply Bool.eq_iff_iff.mpr
    rw [lca_apply_eq_true]
    simp only [List.all_eq_true, ts1, List.mem_filter, Finset.mem_filter]
    constructor
    · intro h v ⟨hvR, htc⟩
      obtain ⟨t, ht, rfl⟩ := mem_subFinset_iff.mp hvR
      exact h t ⟨ht, htc⟩
    · intro h t ⟨ht, htc⟩
      exact h (toQVertex m t) ⟨mem_subFinset_iff.mpr ⟨t, ht, rfl⟩, htc⟩
  have hxStar_eq : toQVertex m xStar =
      Function.update (lca (R.filter fun t ↦ t c = true)) c false := by
    funext j
    by_cases hjc : j = c
    · subst hjc
      simp [toQVertex_apply, xStar, List.getD_eq_getElem?_getD, j.isLt]
    · have hne : j.val ≠ c.val := fun h ↦ hjc (Fin.ext h)
      have hy := congrFun hyStar_eq j
      simp only [toQVertex_apply, xStar, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range j.isLt, Option.map_some, Option.getD_some, decide_eq_true_eq, hne,
        ↓reduceIte, Function.update_of_ne hjc]
      simpa [toQVertex_apply, List.getD_eq_getElem?_getD] using hy
  have hraw0_set : subFinset m raw0 = splitZeroRaw R c := by
    ext v
    rw [mem_subFinset_iff, mem_splitZeroRaw_iff, mem_subFinset_iff]
    constructor
    · rintro ⟨t, ht, rfl⟩
      rcases List.mem_cons.mp ht with rfl | ht0
      · exact Or.inl hxStar_eq
      · obtain ⟨ht_ts, htc⟩ := List.mem_filter.mp ht0
        exact Or.inr ⟨⟨t, ht_ts, rfl⟩, by simpa [toQVertex_apply] using htc⟩
    · rintro (rfl | ⟨⟨t, ht, rfl⟩, htc⟩)
      · exact ⟨xStar, List.mem_cons_self, hxStar_eq⟩
      · exact ⟨t,
          List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨ht, by simpa [toQVertex_apply] using htc⟩),
          rfl⟩
  have hraw1_set : subFinset m raw1 = splitOneRaw R c := by
    ext v
    rw [mem_subFinset_iff, mem_splitOneRaw_iff]
    constructor
    · rintro ⟨u, hu, rfl⟩
      obtain ⟨t, ht1, rfl⟩ := List.mem_map.mp hu
      obtain ⟨ht_ts, htc⟩ := List.mem_filter.mp ht1
      refine ⟨toQVertex m t, mem_subFinset_iff.mpr ⟨t, ht_ts, rfl⟩, htc, ?_⟩
      funext j
      have hy := congrFun hyStar_eq j
      simp only [toQVertex_apply, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range j.isLt, Option.map_some, Option.getD_some]
      rw [← hy]
      simp [toQVertex_apply, List.getD_eq_getElem?_getD]
    · rintro ⟨u, huR, huc, rfl⟩
      obtain ⟨t, ht, rfl⟩ := mem_subFinset_iff.mp huR
      refine ⟨(List.range m).map (fun j ↦ t.getD j false && !yStar.getD j false),
        List.mem_map_of_mem (List.mem_filter.mpr ⟨ht, huc⟩), ?_⟩
      funext j
      have hy := congrFun hyStar_eq j
      simp only [toQVertex_apply, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range j.isLt, Option.map_some, Option.getD_some]
      rw [← hy]
      simp [toQVertex_apply, List.getD_eq_getElem?_getD]
  have hwf0 : ∀ t ∈ raw0.map (subRestrictBitList A0), t.length = A0.length := by
    intro t ht; obtain ⟨u, _, rfl⟩ := List.mem_map.mp ht; simp [subRestrictBitList]
  have hwf1 : ∀ t ∈ raw1.map (subRestrictBitList A1), t.length = A1.length := by
    intro t ht; obtain ⟨u, _, rfl⟩ := List.mem_map.mp ht; simp [subRestrictBitList]
  have hres_eq : ∀ (raw : List (List Bool)) (S : Finset (QVertex m))
      (hS : subFinset m raw = S),
      ∃ hlen : (subActiveCoords m raw).length = (activeChars S).card,
        (subFinset (subActiveCoords m raw).length
            (raw.map (subRestrictBitList (subActiveCoords m raw)))).image
          (fun v i ↦ v (Fin.cast hlen.symm i)) = S.image (restrictVertex (activeChars S)) := by
    intro raw S hS
    subst hS
    obtain ⟨hlen, hord⟩ := subActiveCoords_spec raw
    refine ⟨hlen, ?_⟩
    ext v
    simp only [Finset.mem_image, mem_subFinset_iff, List.mem_map]
    constructor
    · rintro ⟨_, ⟨_, ⟨t, ht, rfl⟩, rfl⟩, rfl⟩
      refine ⟨toQVertex m t, ⟨t, ht, rfl⟩, funext fun i ↦ ?_⟩
      have hi_lt : i.val < (subActiveCoords m raw).length := by rw [hlen]; exact i.isLt
      have hi := hord ⟨i.val, hi_lt⟩
      simp only [restrictVertex_apply, toQVertex_apply, subRestrictBitList,
        List.getD_eq_getElem?_getD, List.getElem?_map, Fin.val_cast]
      rw [List.getElem?_eq_getElem hi_lt, Option.map_some, Option.getD_some, hi]
      rfl
    · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
      refine ⟨toQVertex (subActiveCoords m raw).length
          (subRestrictBitList (subActiveCoords m raw) t),
        ⟨subRestrictBitList (subActiveCoords m raw) t, ⟨t, ht, rfl⟩, rfl⟩, funext fun i ↦ ?_⟩
      have hi_lt : i.val < (subActiveCoords m raw).length := by rw [hlen]; exact i.isLt
      have hi := hord ⟨i.val, hi_lt⟩
      simp only [restrictVertex_apply, toQVertex_apply, subRestrictBitList,
        List.getD_eq_getElem?_getD, List.getElem?_map, Fin.val_cast]
      rw [List.getElem?_eq_getElem hi_lt, Option.map_some, Option.getD_some, hi]
      rfl
  obtain ⟨h0, heq0⟩ := hres_eq raw0 (splitZeroRaw R c) hraw0_set
  obtain ⟨h1, heq1⟩ := hres_eq raw1 (splitOneRaw R c) hraw1_set
  refine ⟨hwf0, hwf1, ⟨h0, ?_⟩, ⟨h1, ?_⟩⟩
  · rw [heq0]; ext v; simp [mem_splitZeroActive_iff]
  · rw [heq1]; ext v; simp [mem_splitOneActive_iff]

/-- Transporting `optCost`, `HasAssumption1`, and `optPenalty` across an equality of dimensions
`h : m₁ = m₂`. -/
private theorem optPenalty_cast_eq {m₁ m₂ : ℕ} (h : m₁ = m₂) (R₁ : Finset (QVertex m₁)) :
    let R₂ : Finset (QVertex m₂) := R₁.image fun v i ↦ v (Fin.cast h.symm i)
    (HasAssumption1 R₁ ↔ HasAssumption1 R₂) ∧ optCost m₁ R₁ = optCost m₂ R₂ ∧
      optPenalty m₁ R₁ = optPenalty m₂ R₂ := by
  subst h
  simp

/-- Exact specification of `solveLeafPad`: under Assumption 1, well-formedness, and sufficient
padding `2 ^ (m + qRem + 1) ≤ P`, `solveLeafPad m ts qRem P` returns `(true, optPenalty)` if and
only if `optPenalty ≤ qRem` (and never returns `(true, pen)` with `pen < optPenalty`). -/
theorem solveLeafPad_spec {m qRem P : ℕ} {ts : List (List Bool)}
    (hwf : ∀ t ∈ ts, t.length = m)
    (hA : HasAssumption1 (subFinset m ts))
    (hP : 2 ^ (m + qRem + 1) ≤ P) :
    (∀ pen, solveLeafPad m ts qRem P = (true, pen) →
      pen = optPenalty m (subFinset m ts) ∧ pen ≤ qRem) ∧
    (optPenalty m (subFinset m ts) ≤ qRem →
      solveLeafPad m ts qRem P = (true, optPenalty m (subFinset m ts))) := by
  set R := subFinset m ts
  unfold solveLeafPad
  by_cases hm0 : m = 0
  · subst hm0
    have hcost0 : optCost 0 R = 0 := by
      obtain ⟨T, hsub, _⟩ := exists_arborescence_of_arcs (m := 0) (r := zeroVertex 0) (R := R)
        (∅ : Finset (QVertex 0 × QVertex 0)) (by intro e he; simp at he)
        (by intro t _; have heq : t = zeroVertex 0 := funext fun i ↦ Fin.elim0 i; rw [heq])
      have hle : optCost 0 R ≤ T.cost := optCost_le T
      have h0 : T.cost ≤ 0 := Finset.card_le_card hsub
      omega
    have hpen0 : optPenalty 0 R = 0 := by rw [optPenalty_eq_sub, hcost0]
    simp [hpen0]
  · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
    simp only [beq_iff_eq, hm0, ↓reduceIte]
    set dedup := ts.eraseDupsBy fun a b ↦ decide (a = b)
    have hdedup_wf : ∀ t ∈ dedup, t.length = m := fun t ht ↦ hwf t (List.mem_eraseDupsBy_eq.mp ht)
    have hdedup_set : ∀ b : ℕ, toTerminalFinset ⟨m, dedup, b⟩ = R := by
      intro b
      rw [← subFinset_eq_toTerminalFinset ⟨m, dedup, b⟩]
      ext v
      simp only [R, mem_subFinset_iff, dedup, List.mem_eraseDupsBy_eq]
    have hdedup_card : dedup.length = R.card := by
      have hnd : (dedup.map (toQVertex m)).Nodup := by
        refine (List.nodup_eraseDupsBy_eq ts).map_on ?_
        intro a ha b hb heq
        rw [← toBitList_toQVertex (hdedup_wf a ha), ← toBitList_toQVertex (hdedup_wf b hb), heq]
      have hset : R = (dedup.map (toQVertex m)).toFinset := by
        rw [← hdedup_set 0, ← subFinset_eq_toTerminalFinset ⟨m, dedup, 0⟩]
        rfl
      rw [hset, List.toFinset_card_of_nodup hnd, List.length_map]
    have hRne : R.Nonempty := by
      obtain ⟨⟨t₀, ht₀, _⟩, _⟩ := (hasAssumption1_iff.mp hA) ⟨0, hm_pos⟩
      exact ⟨t₀, ht₀⟩
    have hdedup_ne : dedup.isEmpty = false := by
      rw [List.isEmpty_eq_false_iff]
      intro hnil
      have hc0 : R.card = 0 := by rw [← hdedup_card, hnil]; rfl
      exact (Finset.card_pos.mpr hRne).ne' hc0
    have hge_m : m ≤ optCost m R := (le_max_right _ _).trans (lemma_optCost hA)
    have hge_R : R.card - 1 ≤ optCost m R := (le_max_left _ _).trans (lemma_optCost hA)
    by_cases hlen : dedup.length ≤ m + qRem + 1
    · simp only [decide_eq_true hlen, ↓reduceIte, hdedup_ne, Bool.false_eq_true]
      have hpow_le : 2 ^ dedup.length ≤ P :=
        (Nat.pow_le_pow_right (by norm_num) hlen).trans hP
      have hmin_eq : min P (2 ^ dedup.length) = 2 ^ dedup.length := Nat.min_eq_right hpow_le
      have hinst_cost :
          bitListLevel (maskLCA ⟨m, dedup, 0⟩ (min P (2 ^ dedup.length) - 1)) +
            (dwTable ⟨m, dedup, 0⟩ (min P (2 ^ dedup.length))).getD
              (min P (2 ^ dedup.length) - 1) 0 = optCost m R := by
        rw [hmin_eq]
        have h := dwTable_optCost_eq (x := ⟨m, dedup, 0⟩) hdedup_wf
          (List.isEmpty_eq_false_iff.mp hdedup_ne)
        simpa only [hdedup_set 0] using h
      rw [hinst_cost, ← optPenalty_eq_sub]
      simp only [decide_eq_true hge_m, Bool.true_and]
      constructor
      · intro pen hres
        split_ifs at hres with hle
        · have hpen : pen = optPenalty m R := (Prod.mk.inj hres).2.symm
          exact ⟨hpen, hpen ▸ decide_eq_true_eq.mp hle⟩
        · exact absurd (Prod.mk.inj hres).1 (by decide)
      · intro hle
        simp [hle]
    · simp only [decide_eq_false hlen, Bool.false_eq_true, ↓reduceIte]
      constructor
      · intro pen hres; exact absurd (Prod.mk.inj hres).1 (by decide)
      · intro hle
        rw [optPenalty_eq_sub] at hle
        omega

/-! ### Worklist Invariants, Soundness, and `2 ^ (-q)` Acceptance Probability -/

/-- Well-formedness and Assumption 1 predicate for every subproblem in a worklist. -/
private def WorklistValid (x : MSAInstance) (W : List SubProb) : Prop :=
  ∀ sp ∈ W, sp.1 ≤ x.dim ∧ (∀ t ∈ sp.2, t.length = sp.1) ∧ HasAssumption1 (subFinset sp.1 sp.2)

/-- Sum of optimal penalties across a worklist of subproblems. -/
private noncomputable def worklistPenalty (W : List SubProb) : ℕ :=
  (W.map fun sp ↦ optPenalty sp.1 (subFinset sp.1 sp.2)).sum

/-- Potential function `∑ (2 * m_i + 1) + 2 * qRem` strictly decreasing by `≥ 1` at every step. -/
private def worklistPot (qRem : ℕ) (W : List SubProb) : ℕ :=
  (W.map fun sp ↦ 2 * sp.1 + 1).sum + 2 * qRem

/-- Soundness invariant preserved by `trialStep`: if `st.ok = true`, then `st` remains valid and
`optPenalty m R ≤ (qCap x - st.qRem) + worklistPenalty st.worklist`. -/
private theorem trialStep_sound_invariant {x : MSAInstance} {w : List Bool} {P : ℕ}
    (hP : 2 ^ (5 * qCap x + 1) ≤ P)
    {st : TrialState}
    (hok : st.1 = true)
    (hq : st.2.1 ≤ qCap x)
    (hval : WorklistValid x st.2.2.2)
    (hinv : optPenalty x.dim (toTerminalFinset x) ≤
      (qCap x - st.2.1) + worklistPenalty st.2.2.2) :
    let st' := trialStep x w P st
    st'.1 = true →
      st'.2.1 ≤ qCap x ∧ WorklistValid x st'.2.2.2 ∧
        optPenalty x.dim (toTerminalFinset x) ≤ (qCap x - st'.2.1) + worklistPenalty st'.2.2.2 := by
  obtain ⟨ok, qRem, idx, W⟩ := st
  dsimp only at hok hq hval hinv ⊢
  subst hok
  intro hok'
  cases W with
  | nil =>
    unfold trialStep
    dsimp only
    exact ⟨hq, hval, hinv⟩
  | cons sp rest =>
    obtain ⟨mi, tsi⟩ := sp
    have hsp_val := hval (mi, tsi) List.mem_cons_self
    have hrest_val : WorklistValid x rest := fun s hs ↦ hval s (List.mem_cons_of_mem _ hs)
    have hmi_le : mi ≤ x.dim := hsp_val.1
    have htsi_wf : ∀ t ∈ tsi, t.length = mi := hsp_val.2.1
    have htsi_A : HasAssumption1 (subFinset mi tsi) := hsp_val.2.2
    unfold trialStep at hok' ⊢
    dsimp only at hok' ⊢
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok' ⊢
    by_cases hguard : (decide (mi ≤ x.dim) && tsi.all (fun t ↦ decide (t.length = mi)) &&
        decide (qRem ≤ qCap x) && decide (idx ≤ qCap x)) = true
    · simp only [hguard, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok' ⊢
      by_cases hsmall : mi ≤ 4 * qCap x
      · simp only [decide_eq_true hsmall, ↓reduceIte] at hok' ⊢
        have hP' : 2 ^ (mi + qRem + 1) ≤ P :=
          (Nat.pow_le_pow_right (by norm_num) (by omega)).trans hP
        cases hres : solveLeafPad mi tsi qRem P with
        | mk okL pen =>
          rw [hres] at hok'
          cases okL
          · simp at hok'
          · simp only [↓reduceIte]
            obtain ⟨hpen_eq, hpen_le⟩ := (solveLeafPad_spec htsi_wf htsi_A hP').1 pen hres
            refine ⟨by omega, hrest_val, ?_⟩
            simp only [worklistPenalty, List.map_cons, List.sum_cons] at hinv ⊢
            omega
      · simp only [decide_eq_false hsmall, Bool.false_eq_true, ↓reduceIte] at hok' ⊢
        let isos := (List.range mi).filter fun c ↦ subConflictDeg mi tsi c == 0
        by_cases hisos : isos.isEmpty = false
        · simp only [show ((List.range mi).filter fun c ↦ subConflictDeg mi tsi c == 0).isEmpty =
            false from hisos, Bool.not_false, ↓reduceIte] at hok' ⊢
          have hisos_ne : isos ≠ [] := List.isEmpty_eq_false_iff.mp hisos
          set c := isos.headD 0
          have hc_mem : c ∈ isos := by
            cases hl : isos with
            | nil => exact absurd hl hisos_ne
            | cons a as => simp [c, hl]
          have hc_lt : c < mi := List.mem_range.mp (List.mem_filter.mp hc_mem).1
          have hc_deg0 : conflictDeg (subFinset mi tsi) ⟨c, hc_lt⟩ = 0 := by
            rw [← subConflictDeg_eq]
            exact beq_iff_eq.mp (List.mem_filter.mp hc_mem).2
          obtain ⟨hwf0, hwf1, ⟨h0, hset0⟩, ⟨h1, hset1⟩⟩ :=
            subSplit_spec (ts := tsi) (c := ⟨c, hc_lt⟩)
          dsimp only at hwf0 hwf1 h0 hset0 h1 hset1
          obtain ⟨hA0_iff, hcost0_eq, hpen0_eq⟩ :=
            optPenalty_cast_eq h0 (subFinset (subSplit mi tsi c).1.1 (subSplit mi tsi c).1.2)
          obtain ⟨hA1_iff, hcost1_eq, hpen1_eq⟩ :=
            optPenalty_cast_eq h1 (subFinset (subSplit mi tsi c).2.1 (subSplit mi tsi c).2.2)
          rw [hset0] at hA0_iff hcost0_eq hpen0_eq
          rw [hset1] at hA1_iff hcost1_eq hpen1_eq
          have hA0 : HasAssumption1 (subFinset (subSplit mi tsi c).1.1 (subSplit mi tsi c).1.2) :=
            hA0_iff.mpr (hasAssumption1_splitZeroActive _ _)
          have hA1 : HasAssumption1 (subFinset (subSplit mi tsi c).2.1 (subSplit mi tsi c).2.2) :=
            hA1_iff.mpr (hasAssumption1_splitOneActive _ _)
          have hdim_split := activeChars_split_card_add htsi_A ⟨c, hc_lt⟩
          have hle_pen : optPenalty mi (subFinset mi tsi) ≤
              optPenalty (subSplit mi tsi c).1.1
                (subFinset (subSplit mi tsi c).1.1 (subSplit mi tsi c).1.2) +
              optPenalty (subSplit mi tsi c).2.1
                (subFinset (subSplit mi tsi c).2.1 (subSplit mi tsi c).2.2) := by
            rw [hpen0_eq, hpen1_eq]
            exact (optCost_eq_split_of_isolated htsi_A hc_deg0).2.ge
          refine ⟨hq, ?_, ?_⟩
          · intro s hs
            rcases List.mem_cons.mp hs with rfl | hs'
            · exact ⟨by omega, hwf0, hA0⟩
            · rcases List.mem_cons.mp hs' with rfl | hs''
              · exact ⟨by omega, hwf1, hA1⟩
              · exact hrest_val s hs''
          · simp only [worklistPenalty, List.map_cons, List.sum_cons] at hinv ⊢
            omega
        · have hisos_t : ((List.range mi).filter fun c ↦ subConflictDeg mi tsi c == 0).isEmpty =
              true := by
            cases h : isos.isEmpty <;> simp_all [isos]
          simp only [hisos_t, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok' ⊢
          have hmi_pos : 0 < mi := by omega
          set c := bitsMod ((w.drop (idx * x.dim)).take x.dim) mi
          by_cases hdeg : 1 ≤ subConflictDeg mi tsi c ∧ subConflictDeg mi tsi c ≤ qRem
          · obtain ⟨hd1, hd_le⟩ := hdeg
            simp only [decide_eq_true hd1, decide_eq_true hd_le, Bool.and_self, ↓reduceIte]
              at hok' ⊢
            have hc_lt : c < mi := by
              dsimp only [c]; rw [bitsMod_eq_bitsVal_mod]; exact Nat.mod_lt _ hmi_pos
            have hd_eq : subConflictDeg mi tsi c = conflictDeg (subFinset mi tsi) ⟨c, hc_lt⟩ :=
              subConflictDeg_eq tsi ⟨c, hc_lt⟩
            obtain ⟨hwf0, hwf1, ⟨h0, hset0⟩, ⟨h1, hset1⟩⟩ :=
              subSplit_spec (ts := tsi) (c := ⟨c, hc_lt⟩)
            dsimp only at hwf0 hwf1 h0 hset0 h1 hset1
            obtain ⟨hA0_iff, hcost0_eq, hpen0_eq⟩ :=
              optPenalty_cast_eq h0 (subFinset (subSplit mi tsi c).1.1 (subSplit mi tsi c).1.2)
            obtain ⟨hA1_iff, hcost1_eq, hpen1_eq⟩ :=
              optPenalty_cast_eq h1 (subFinset (subSplit mi tsi c).2.1 (subSplit mi tsi c).2.2)
            rw [hset0] at hA0_iff hcost0_eq hpen0_eq
            rw [hset1] at hA1_iff hcost1_eq hpen1_eq
            have hA0 : HasAssumption1
                (subFinset (subSplit mi tsi c).1.1 (subSplit mi tsi c).1.2) :=
              hA0_iff.mpr (hasAssumption1_splitZeroActive _ _)
            have hA1 : HasAssumption1
                (subFinset (subSplit mi tsi c).2.1 (subSplit mi tsi c).2.2) :=
              hA1_iff.mpr (hasAssumption1_splitOneActive _ _)
            have hdim_split := activeChars_split_card_add htsi_A ⟨c, hc_lt⟩
            have hle_cost := optCost_le_split htsi_A ⟨c, hc_lt⟩
            have hgeR : mi ≤ optCost mi (subFinset mi tsi) :=
              (le_max_right _ _).trans (lemma_optCost htsi_A)
            have hge0 : (activeChars (splitZeroRaw (subFinset mi tsi) ⟨c, hc_lt⟩)).card ≤
                optCost _ (splitZeroActive (subFinset mi tsi) ⟨c, hc_lt⟩) :=
              (le_max_right _ _).trans (lemma_optCost (hasAssumption1_splitZeroActive _ _))
            have hge1 : (activeChars (splitOneRaw (subFinset mi tsi) ⟨c, hc_lt⟩)).card ≤
                optCost _ (splitOneActive (subFinset mi tsi) ⟨c, hc_lt⟩) :=
              (le_max_right _ _).trans (lemma_optCost (hasAssumption1_splitOneActive _ _))
            have hle_pen : optPenalty mi (subFinset mi tsi) ≤
                subConflictDeg mi tsi c +
                  optPenalty (subSplit mi tsi c).1.1
                    (subFinset (subSplit mi tsi c).1.1 (subSplit mi tsi c).1.2) +
                  optPenalty (subSplit mi tsi c).2.1
                    (subFinset (subSplit mi tsi c).2.1 (subSplit mi tsi c).2.2) := by
              rw [hpen0_eq, hpen1_eq, hd_eq, optPenalty_eq_sub, optPenalty_eq_sub,
                optPenalty_eq_sub]
              omega
            refine ⟨by omega, ?_, ?_⟩
            · intro s hs
              rcases List.mem_cons.mp hs with rfl | hs'
              · exact ⟨by omega, hwf0, hA0⟩
              · rcases List.mem_cons.mp hs' with rfl | hs''
                · exact ⟨by omega, hwf1, hA1⟩
                · exact hrest_val s hs''
            · simp only [worklistPenalty, List.map_cons, List.sum_cons] at hinv ⊢
              omega
          · have hdeg_f : (decide (1 ≤ subConflictDeg mi tsi c) &&
                decide (subConflictDeg mi tsi c ≤ qRem)) = false := by
              rw [Bool.and_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not]
              exact not_and_or.mp hdeg
            simp [hdeg_f] at hok'
    · have hguard_f : (decide (mi ≤ x.dim) && tsi.all (fun t ↦ decide (t.length = mi)) &&
          decide (qRem ≤ qCap x) && decide (idx ≤ qCap x)) = false := by
        cases h : decide (mi ≤ x.dim) && tsi.all (fun t ↦ decide (t.length = mi)) &&
          decide (qRem ≤ qCap x) && decide (idx ≤ qCap x) <;> simp_all
      simp [hguard_f] at hok'

/-- **One-Sided Soundness (Zero False Positives)**: for any random tape `w` and padding
`P ≥ 2 ^ (5 * qCap x + 1)`, if `runTrialPad x w P = true` then `x ∈ MSAPenaltyDecision`. -/
theorem runTrialPad_sound {x : MSAInstance} {w : List Bool} {P : ℕ}
    (hP : 2 ^ (5 * qCap x + 1) ≤ P) (hacc : runTrialPad x w P = true) :
    x ∈ MSAPenaltyDecision := by
  rw [mem_MSAPenaltyDecision_iff]
  unfold runTrialPad at hacc
  by_cases hpre : (msaWellFormedBool x && hasAssumption1Bool x) = true
  · obtain ⟨hwf_b, hA_b⟩ := Bool.and_eq_true_iff.mp hpre
    have hwf : ∀ t ∈ x.terminals, t.length = x.dim := (msaWellFormedBool_eq_true_iff x).mp hwf_b
    have hA : HasAssumption1 (toTerminalFinset x) := (hasAssumption1Bool_eq_true_iff x).mp hA_b
    simp only [hpre, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hacc
    by_cases htriv : x.terminals.length * x.dim ≤ x.dim + x.budget
    · obtain ⟨T, hT⟩ := exists_steinerArborescence_zero x.dim (toTerminalFinset x)
      have hcard : (toTerminalFinset x).card ≤ x.terminals.length :=
        (List.toFinset_card_le _).trans (by simp)
      have hcost : optCost x.dim (toTerminalFinset x) ≤ x.terminals.length * x.dim :=
        (optCost_le T).trans (hT.trans (Nat.mul_le_mul_right x.dim hcard))
      exact ⟨hwf, hA, hcost.trans htriv⟩
    · simp only [decide_eq_false htriv, Bool.false_eq_true, ↓reduceIte] at hacc
      have hfold : ∀ (n : ℕ) (st : TrialState),
          (st.1 = true → st.2.1 ≤ qCap x ∧ WorklistValid x st.2.2.2 ∧
            optPenalty x.dim (toTerminalFinset x) ≤ (qCap x - st.2.1) + worklistPenalty st.2.2.2) →
          ((List.range n).foldl (fun s _ ↦ trialStep x w P s) st).1 = true →
            ((List.range n).foldl (fun s _ ↦ trialStep x w P s) st).2.1 ≤ qCap x ∧
            WorklistValid x ((List.range n).foldl (fun s _ ↦ trialStep x w P s) st).2.2.2 ∧
            optPenalty x.dim (toTerminalFinset x) ≤
              (qCap x - ((List.range n).foldl (fun s _ ↦ trialStep x w P s) st).2.1) +
                worklistPenalty ((List.range n).foldl (fun s _ ↦ trialStep x w P s) st).2.2.2 := by
        intro n
        induction n with
        | zero => intro st h hok; simpa using h hok
        | succ n ih =>
          intro st h hok
          simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil] at hok ⊢
          set mid := (List.range n).foldl (fun s _ ↦ trialStep x w P s) st
          have hmid_ok : mid.1 = true := by
            cases h1 : mid.1
            · simp [trialStep, h1] at hok
            · rfl
          obtain ⟨hq, hval, hinv⟩ := ih st h hmid_ok
          exact trialStep_sound_invariant hP hmid_ok hq hval hinv hok
      have hinit :
          ((true, qCap x, 0, [(x.dim, x.terminals)]).1 = true →
            qCap x ≤ qCap x ∧ WorklistValid x [(x.dim, x.terminals)] ∧
              optPenalty x.dim (toTerminalFinset x) ≤
                (qCap x - qCap x) + worklistPenalty [(x.dim, x.terminals)]) := by
        intro _
        refine ⟨le_refl _, ?_, ?_⟩
        · intro sp hsp
          rw [List.mem_singleton.mp hsp]
          exact ⟨le_refl _, hwf, hA⟩
        · simp [worklistPenalty, subFinset_eq_toTerminalFinset]
      simp only [Bool.and_eq_true, List.isEmpty_iff] at hacc
      obtain ⟨hq, _, hinv⟩ := hfold (2 * x.dim + 2 * qCap x + 1) _ hinit hacc.1
      rw [hacc.2] at hinv
      simp only [worklistPenalty, List.map_nil, List.sum_nil, add_zero] at hinv
      have hge_m : x.dim ≤ optCost x.dim (toTerminalFinset x) :=
        (le_max_right _ _).trans (lemma_optCost hA)
      rw [optPenalty_eq_sub] at hinv
      have hqc_le : qCap x ≤ x.budget := Nat.min_le_left _ _
      exact ⟨hwf, hA, by omega⟩
  · have hpre_f : (msaWellFormedBool x && hasAssumption1Bool x) = false := by
      cases h : msaWellFormedBool x && hasAssumption1Bool x <;> simp_all
    simp [hpre_f] at hacc

/-- Helper: counting suffixes of length `(qc - idx) * m` accepted by `k` steps of `trialStep`
from a valid state `st` with `worklistPenalty W ≤ qRem` and `worklistPot qRem W ≤ k`. -/
private theorem trialFold_count_ge {x : MSAInstance} {P : ℕ}
    (hP : 2 ^ (5 * qCap x + 1) ≤ P) :
    ∀ (k : ℕ) (qRem idx : ℕ) (W : List SubProb),
      qRem ≤ qCap x →
      idx + qRem ≤ qCap x →
      WorklistValid x W →
      worklistPenalty W ≤ qRem →
      worklistPot qRem W ≤ k →
      ∀ (pref : List Bool), pref.length = idx * x.dim →
      2 ^ qRem *
        (Finset.univ.filter fun suf : Fin ((qCap x - idx) * x.dim) → Bool ↦
          let fin := (List.range k).foldl
            (fun s _ ↦ trialStep x (pref ++ List.ofFn suf) P s) (true, qRem, idx, W)
          fin.1 && fin.2.2.2.isEmpty).card ≥
        2 ^ ((qCap x - idx) * x.dim) := by
  intro k
  induction k with
  | zero =>
    intro qRem idx W _ _ _ _ hpot pref _
    have hW : W = [] := by
      cases W with
      | nil => rfl
      | cons sp rest => simp [worklistPot] at hpot
    subst hW
    have hall : (Finset.univ.filter fun suf : Fin ((qCap x - idx) * x.dim) → Bool ↦
        let fin := (List.range 0).foldl
          (fun s _ ↦ trialStep x (pref ++ List.ofFn suf) P s) (true, qRem, idx, [])
        fin.1 && fin.2.2.2.isEmpty) = Finset.univ := by
      ext suf; simp
    rw [hall, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    exact Nat.le_mul_of_pos_left _ (Nat.two_pow_pos qRem)
  | succ k ih =>
    intro qRem idx W hq hidx hval hpen hpot pref hpref_len
    have hstep_fold : ∀ (w : List Bool) (st : TrialState),
        (List.range (k + 1)).foldl (fun s _ ↦ trialStep x w P s) st =
          (List.range k).foldl (fun s _ ↦ trialStep x w P s) (trialStep x w P st) := by
      intro w st
      rw [List.range_succ_eq_map, List.foldl_cons, List.foldl_map]
    cases W with
    | nil =>
      have hst_fix : ∀ (w : List Bool),
          trialStep x w P (true, qRem, idx, []) = (true, qRem, idx, []) := by
        intro w; simp [trialStep]
      have hall : (Finset.univ.filter fun suf : Fin ((qCap x - idx) * x.dim) → Bool ↦
          let fin := (List.range (k + 1)).foldl
            (fun s _ ↦ trialStep x (pref ++ List.ofFn suf) P s) (true, qRem, idx, [])
          fin.1 && fin.2.2.2.isEmpty) = Finset.univ := by
        ext suf
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hfix : ∀ n, (List.range n).foldl
            (fun s _ ↦ trialStep x (pref ++ List.ofFn suf) P s) (true, qRem, idx, []) =
            (true, qRem, idx, []) := by
          intro n
          induction n with
          | zero => rfl
          | succ n ihn =>
            rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ihn, hst_fix]
        simp [hfix]
      rw [hall, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      exact Nat.le_mul_of_pos_left _ (Nat.two_pow_pos qRem)
    | cons sp rest =>
      obtain ⟨mi, tsi⟩ := sp
      have hsp_val := hval (mi, tsi) List.mem_cons_self
      have hrest_val : WorklistValid x rest := fun s hs ↦ hval s (List.mem_cons_of_mem _ hs)
      have hmi_le : mi ≤ x.dim := hsp_val.1
      have htsi_wf : ∀ t ∈ tsi, t.length = mi := hsp_val.2.1
      have htsi_A : HasAssumption1 (subFinset mi tsi) := hsp_val.2.2
      have hguard : (decide (mi ≤ x.dim) && tsi.all (fun t ↦ decide (t.length = mi)) &&
          decide (qRem ≤ qCap x) && decide (idx ≤ qCap x)) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
        exact ⟨⟨⟨hmi_le, htsi_wf⟩, hq⟩, by omega⟩
      by_cases hsmall : mi ≤ 4 * qCap x
      · -- Case 1: small-dimension leaf solved deterministically by `solveLeafPad`.
        have hpen_sp : optPenalty mi (subFinset mi tsi) ≤ qRem := by
          simp only [worklistPenalty, List.map_cons, List.sum_cons] at hpen; omega
        have hP' : 2 ^ (mi + qRem + 1) ≤ P :=
          (Nat.pow_le_pow_right (by norm_num) (by omega)).trans hP
        have hleaf := (solveLeafPad_spec htsi_wf htsi_A hP').2 hpen_sp
        have hstep_eq : ∀ w, trialStep x w P (true, qRem, idx, (mi, tsi) :: rest) =
            (true, qRem - optPenalty mi (subFinset mi tsi), idx, rest) := by
          intro w
          simp [trialStep, hguard, hsmall, hleaf]
        simp only [hstep_fold, hstep_eq]
        have hih := ih (qRem - optPenalty mi (subFinset mi tsi)) idx rest
          (by omega) (by omega) hrest_val
          (by simp only [worklistPenalty, List.map_cons, List.sum_cons] at hpen ⊢; omega)
          (by simp only [worklistPot, List.map_cons, List.sum_cons] at hpot ⊢; omega)
          pref hpref_len
        have hpow_le : 2 ^ (qRem - optPenalty mi (subFinset mi tsi)) ≤ 2 ^ qRem :=
          Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _)
        exact hih.trans (Nat.mul_le_mul_right _ hpow_le)
      · -- `mi > 4 * qCap x`: check for isolated character first.
        let isos := (List.range mi).filter fun c ↦ subConflictDeg mi tsi c == 0
        by_cases hisos : isos.isEmpty = false
        · -- Case 2: deterministic isolated split on `c = isos.headD 0`.
          have hisos_ne : isos ≠ [] := List.isEmpty_eq_false_iff.mp hisos
          set c := isos.headD 0
          have hc_mem : c ∈ isos := by
            cases hl : isos with
            | nil => exact absurd hl hisos_ne
            | cons a as => simp [c, hl]
          have hc_lt : c < mi := List.mem_range.mp (List.mem_filter.mp hc_mem).1
          have hc_deg0 : conflictDeg (subFinset mi tsi) ⟨c, hc_lt⟩ = 0 := by
            rw [← subConflictDeg_eq]
            exact beq_iff_eq.mp (List.mem_filter.mp hc_mem).2
          obtain ⟨hwf0, hwf1, ⟨h0, hset0⟩, ⟨h1, hset1⟩⟩ :=
            subSplit_spec (ts := tsi) (c := ⟨c, hc_lt⟩)
          dsimp only at hwf0 hwf1 h0 hset0 h1 hset1
          obtain ⟨hA0_iff, _, hpen0_eq⟩ :=
            optPenalty_cast_eq h0 (subFinset (subSplit mi tsi c).1.1 (subSplit mi tsi c).1.2)
          obtain ⟨hA1_iff, _, hpen1_eq⟩ :=
            optPenalty_cast_eq h1 (subFinset (subSplit mi tsi c).2.1 (subSplit mi tsi c).2.2)
          rw [hset0] at hA0_iff hpen0_eq
          rw [hset1] at hA1_iff hpen1_eq
          have hdim_split := activeChars_split_card_add htsi_A ⟨c, hc_lt⟩
          rw [hc_deg0, add_zero] at hdim_split
          have hpen_eq := (optCost_eq_split_of_isolated htsi_A hc_deg0).2
          have hstep_eq : ∀ w, trialStep x w P (true, qRem, idx, (mi, tsi) :: rest) =
              (true, qRem, idx, (subSplit mi tsi c).1 :: (subSplit mi tsi c).2 :: rest) := by
            intro w
            simp [trialStep, hguard, hsmall, isos, hisos, c]
          simp only [hstep_fold, hstep_eq]
          refine ih qRem idx ((subSplit mi tsi c).1 :: (subSplit mi tsi c).2 :: rest) hq hidx
            ?_ ?_ ?_ pref hpref_len
          · intro s hs
            rcases List.mem_cons.mp hs with rfl | hs'
            · exact ⟨by omega, hwf0, hA0_iff.mpr (hasAssumption1_splitZeroActive _ _)⟩
            · rcases List.mem_cons.mp hs' with rfl | hs''
              · exact ⟨by omega, hwf1, hA1_iff.mpr (hasAssumption1_splitOneActive _ _)⟩
              · exact hrest_val s hs''
          · simp only [worklistPenalty, List.map_cons, List.sum_cons] at hpen ⊢
            rw [hpen0_eq, hpen1_eq, ← add_assoc, hpen_eq]; exact hpen
          · simp only [worklistPot, List.map_cons, List.sum_cons] at hpot ⊢
            omega
        · -- Case 3: no isolated characters and `mi > 4 * qCap x` — random split!
          have hisos_true : isos.isEmpty = true := by
            cases h : isos.isEmpty <;> simp_all
          have hno_iso : ∀ c : Fin mi, 1 ≤ conflictDeg (subFinset mi tsi) c := by
            intro c
            by_contra h0
            have hd0 : subConflictDeg mi tsi c.val = 0 := by
              rw [subConflictDeg_eq]; omega
            have hmem : c.val ∈ isos := List.mem_filter.mpr
              ⟨List.mem_range.mpr c.isLt, beq_iff_eq.mpr hd0⟩
            have hnil := List.isEmpty_iff.mp hisos_true
            rw [hnil] at hmem; simp at hmem
          have hmi_pos : 0 < mi := by omega
          -- Since `mi > 4 * qCap x ≥ 0` and every character conflicts, `optPenalty ≥ MVC ≥ 1`,
          -- hence `1 ≤ qRem` and `idx < qCap x`!
          obtain ⟨T, hT⟩ := exists_opt_arborescence mi (subFinset mi tsi)
          have hpen_sp : optPenalty mi (subFinset mi tsi) ≤ qRem := by
            simp only [worklistPenalty, List.map_cons, List.sum_cons] at hpen; omega
          have hbad_card : T.badChars.card ≤ qCap x := by
            have h1 := obs_param_char_penalty htsi_A T
            have hge := (le_max_right _ _).trans (lemma_optCost htsi_A)
            rw [hT, ← optPenalty_eq_sub] at h1
            omega
          -- More than half of `Fin x.dim → Bool` map via `bitsMod · mi` into `T.goodChars`.
          have hmi_le_pow : mi ≤ 2 ^ x.dim := hmi_le.trans (Nat.le_of_lt Nat.lt_two_pow_self)
          have hbad_lt := two_mul_bad_mod_lt (N := 2 ^ x.dim) (m := mi) (q := qCap x)
            (by omega) hmi_le_pow T.badChars hbad_card
          let goodChunk : (Fin x.dim → Bool) → Bool := fun ch ↦
            decide ((⟨bitsMod (List.ofFn ch) mi,
              by rw [bitsMod_eq_bitsVal_mod]; exact Nat.mod_lt _ hmi_pos⟩ : Fin mi) ∉ T.badChars)
          have hgood_chunks_gt :
              2 ^ x.dim < 2 * (Finset.univ.filter
                fun ch : Fin x.dim → Bool ↦ goodChunk ch = true).card := by
            let P_bad : ℕ → Bool := fun r ↦
              decide ((⟨r % mi, Nat.mod_lt _ hmi_pos⟩ : Fin mi) ∈ T.badChars)
            have hcnt_bad :
                (Finset.univ.filter fun ch : Fin x.dim → Bool ↦ goodChunk ch = false).card =
                  ((Finset.range (2 ^ x.dim)).filter fun r ↦ P_bad r = true).card := by
              rw [← card_bitsVal_filter_eq x.dim P_bad]
              congr 1
              ext ch
              simp [goodChunk, P_bad, bitsMod_eq_bitsVal_mod]
            have htot :
                (Finset.univ.filter fun ch : Fin x.dim → Bool ↦ goodChunk ch = true).card +
                  (Finset.univ.filter fun ch : Fin x.dim → Bool ↦ goodChunk ch = false).card =
                  2 ^ x.dim := by
              have hdisj : Disjoint
                  (Finset.univ.filter fun ch : Fin x.dim → Bool ↦ goodChunk ch = true)
                  (Finset.univ.filter fun ch : Fin x.dim → Bool ↦ goodChunk ch = false) := by
                rw [Finset.disjoint_left]; intro ch h1 h2
                exact Bool.noConfusion
                  ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
              rw [← Finset.card_union_of_disjoint hdisj]
              have hun : (Finset.univ.filter fun ch : Fin x.dim → Bool ↦ goodChunk ch = true) ∪
                  (Finset.univ.filter fun ch : Fin x.dim → Bool ↦ goodChunk ch = false) =
                  Finset.univ := by
                ext ch; cases h : goodChunk ch <;> simp [h]
              rw [hun, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
            have hbad_eq : ((Finset.range (2 ^ x.dim)).filter fun r ↦ P_bad r = true).card =
                ((Finset.range (2 ^ x.dim)).filter fun r ↦
                  (⟨r % mi, Nat.mod_lt r hmi_pos⟩ : Fin mi) ∈ T.badChars).card := by
              congr 1
            omega
          -- Since `goodChunk` is nonempty, picking any good `c` gives `1 ≤ deg c ≤ qRem`.
          have hgood_ne : (Finset.univ.filter
              fun ch : Fin x.dim → Bool ↦ goodChunk ch = true).Nonempty := by
            by_contra hmt
            rw [Finset.not_nonempty_iff_eq_empty] at hmt
            rw [hmt] at hgood_chunks_gt; simp at hgood_chunks_gt
          have hqRem_pos : 1 ≤ qRem := by
            obtain ⟨ch₀, hch₀⟩ := hgood_ne
            have hcnot : (⟨bitsMod (List.ofFn ch₀) mi, by
                rw [bitsMod_eq_bitsVal_mod]; exact Nat.mod_lt _ hmi_pos⟩ : Fin mi) ∉
                T.badChars :=
              decide_eq_true_eq.mp (Finset.mem_filter.mp hch₀).2
            set c₀ : Fin mi := ⟨bitsMod (List.ofFn ch₀) mi,
              by rw [bitsMod_eq_bitsVal_mod]; exact Nat.mod_lt _ hmi_pos⟩
            have hc₀_good : c₀ ∈ T.goodChars := by
              have hmut_pos : 1 ≤ T.mutationCount c₀ := by
                obtain ⟨_, t₁, ht₁, ht₁c⟩ := (hasAssumption1_iff.mp htsi_A) c₀
                obtain ⟨e, he, _, _⟩ := T.exists_mutationEdge_along_path
                  (T.reachable_of_mem_verts (T.terminals_subset ht₁)) (zeroVertex_apply c₀) ht₁c
                exact Finset.card_pos.mpr ⟨e, he⟩
              have hle1 : T.mutationCount c₀ ≤ 1 := by
                by_contra hgt
                exact hcnot (T.mem_badChars_iff.mpr (by omega))
              exact T.mem_goodChars_iff.mpr (by omega)
            have hd_le := (optCost_eq_split_of_good htsi_A hT hc₀_good).2.1
            have hd1 := hno_iso c₀
            omega
          -- Split `Fin ((qCap x - idx) * x.dim) → Bool` into `(chunk, restSuf)` of lengths
          -- `x.dim` and `(qCap x - (idx + 1)) * x.dim`.
          have hlen_eq : x.dim + (qCap x - (idx + 1)) * x.dim = (qCap x - idx) * x.dim := by
            have h1 : qCap x - idx = (qCap x - (idx + 1)) + 1 := by omega
            rw [h1, Nat.add_mul, one_mul, add_comm]
          let glue : (Fin x.dim → Bool) × (Fin ((qCap x - (idx + 1)) * x.dim) → Bool) →
              (Fin ((qCap x - idx) * x.dim) → Bool) := fun p i ↦
            if h : i.val < x.dim then p.1 ⟨i.val, h⟩
            else p.2 ⟨i.val - x.dim, by have := i.isLt; omega⟩
          have hglue_inj : Function.Injective glue := by
            intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ heq
            apply Prod.ext
            · funext j
              have h := congrFun heq ⟨j.val, by have := j.isLt; omega⟩
              simpa [glue, j.isLt] using h
            · funext j
              have h := congrFun heq ⟨x.dim + j.val, by have := j.isLt; omega⟩
              have hnot : ¬ (x.dim + j.val < x.dim) := by omega
              simpa [glue, hnot] using h
          have hglue_ofFn : ∀ ch rs,
              List.ofFn (glue (ch, rs)) = List.ofFn ch ++ List.ofFn rs := by
            intro ch rs
            refine List.ext_getElem (by simp [hlen_eq]) fun i hi _ ↦ ?_
            simp only [List.getElem_ofFn, glue]
            by_cases hlt : i < x.dim
            · rw [dite_eq_left hlt, List.getElem_append_left (by simpa using hlt)]
              simp
            · rw [dite_eq_right hlt, List.getElem_append_right (by simp; omega)]
              simp
          -- For every good `ch`, `trialStep` splits on good `c`, decreasing `qRem` by `d ≥ 1`,
          -- and `ih` gives `2 ^ (qRem - d) * #{good rs} ≥ 2 ^ ((qCap x - (idx + 1)) * x.dim)`.
          let goodPairs : Finset
              ((Fin x.dim → Bool) × (Fin ((qCap x - (idx + 1)) * x.dim) → Bool)) :=
            (Finset.univ.filter fun ch : Fin x.dim → Bool ↦ goodChunk ch = true).biUnion fun ch ↦
              (Finset.univ.filter fun rs : Fin ((qCap x - (idx + 1)) * x.dim) → Bool ↦
                let fin := (List.range (k + 1)).foldl
                  (fun s _ ↦ trialStep x (pref ++ List.ofFn (glue (ch, rs))) P s)
                  (true, qRem, idx, (mi, tsi) :: rest)
                fin.1 && fin.2.2.2.isEmpty).image fun rs ↦ (ch, rs)
          have hsub_acc : goodPairs.card ≤
              (Finset.univ.filter fun suf : Fin ((qCap x - idx) * x.dim) → Bool ↦
                let fin := (List.range (k + 1)).foldl
                  (fun s _ ↦ trialStep x (pref ++ List.ofFn suf) P s)
                  (true, qRem, idx, (mi, tsi) :: rest)
                fin.1 && fin.2.2.2.isEmpty).card := by
            refine Finset.card_le_card_of_injOn glue ?_ (fun _ _ _ _ h ↦ hglue_inj h)
            intro p hp
            obtain ⟨ch, _, hp'⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp hp)
            obtain ⟨rs, hrs, rfl⟩ := Finset.mem_image.mp hp'
            exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, (Finset.mem_filter.mp hrs).2⟩)
          have hgoodPairs_card :
              goodPairs.card =
                ∑ ch ∈ Finset.univ.filter (fun ch : Fin x.dim → Bool ↦ goodChunk ch = true),
                  (Finset.univ.filter fun rs : Fin ((qCap x - (idx + 1)) * x.dim) → Bool ↦
                    let fin := (List.range (k + 1)).foldl
                      (fun s _ ↦ trialStep x (pref ++ List.ofFn (glue (ch, rs))) P s)
                      (true, qRem, idx, (mi, tsi) :: rest)
                    fin.1 && fin.2.2.2.isEmpty).card := by
            rw [Finset.card_biUnion]
            · refine Finset.sum_congr rfl fun ch _ ↦ ?_
              rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2)]
            · intro ch₁ _ ch₂ _ hne
              change Disjoint _ _
              rw [Finset.disjoint_left]; intro p hp₁ hp₂
              obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hp₁
              obtain ⟨_, _, heq⟩ := Finset.mem_image.mp hp₂
              exact hne (Prod.mk.inj heq).1.symm
          have hterm_ge : ∀ ch ∈ Finset.univ.filter
              (fun ch : Fin x.dim → Bool ↦ goodChunk ch = true),
              2 * 2 ^ ((qCap x - (idx + 1)) * x.dim) ≤
                2 ^ qRem *
                  (Finset.univ.filter fun rs : Fin ((qCap x - (idx + 1)) * x.dim) → Bool ↦
                    let fin := (List.range (k + 1)).foldl
                      (fun s _ ↦ trialStep x (pref ++ List.ofFn (glue (ch, rs))) P s)
                      (true, qRem, idx, (mi, tsi) :: rest)
                    fin.1 && fin.2.2.2.isEmpty).card := by
            intro ch hch
            have hcnot : (⟨bitsMod (List.ofFn ch) mi, by
                rw [bitsMod_eq_bitsVal_mod]; exact Nat.mod_lt _ hmi_pos⟩ : Fin mi) ∉
                T.badChars :=
              decide_eq_true_eq.mp (Finset.mem_filter.mp hch).2
            set c : Fin mi := ⟨bitsMod (List.ofFn ch) mi,
              by rw [bitsMod_eq_bitsVal_mod]; exact Nat.mod_lt _ hmi_pos⟩
            have hc_good : c ∈ T.goodChars := by
              have hmut_pos : 1 ≤ T.mutationCount c := by
                obtain ⟨_, t₁, ht₁, ht₁c⟩ := (hasAssumption1_iff.mp htsi_A) c
                obtain ⟨e, he, _, _⟩ := T.exists_mutationEdge_along_path
                  (T.reachable_of_mem_verts (T.terminals_subset ht₁)) (zeroVertex_apply c) ht₁c
                exact Finset.card_pos.mpr ⟨e, he⟩
              have hle1 : T.mutationCount c ≤ 1 := by
                by_contra hgt; exact hcnot (T.mem_badChars_iff.mpr (by omega))
              exact T.mem_goodChars_iff.mpr (by omega)
            obtain ⟨_, hd_le_pen, hpen_split⟩ := optCost_eq_split_of_good htsi_A hT hc_good
            have hd1 : 1 ≤ conflictDeg (subFinset mi tsi) c := hno_iso c
            have hd_eq : subConflictDeg mi tsi c.val = conflictDeg (subFinset mi tsi) c :=
              subConflictDeg_eq tsi c
            have hd_le_qRem : subConflictDeg mi tsi c.val ≤ qRem := by omega
            obtain ⟨hwf0, hwf1, ⟨h0, hset0⟩, ⟨h1, hset1⟩⟩ := subSplit_spec (ts := tsi) (c := c)
            obtain ⟨hA0_iff, _, hpen0_eq⟩ :=
              optPenalty_cast_eq h0
                (subFinset (subSplit mi tsi c.val).1.1 (subSplit mi tsi c.val).1.2)
            obtain ⟨hA1_iff, _, hpen1_eq⟩ :=
              optPenalty_cast_eq h1
                (subFinset (subSplit mi tsi c.val).2.1 (subSplit mi tsi c.val).2.2)
            rw [hset0] at hA0_iff hpen0_eq
            rw [hset1] at hA1_iff hpen1_eq
            have hdim_split := activeChars_split_card_add htsi_A c
            have hstep_ch : ∀ rs,
                trialStep x (pref ++ List.ofFn (glue (ch, rs))) P
                    (true, qRem, idx, (mi, tsi) :: rest) =
                  (true, qRem - subConflictDeg mi tsi c.val, idx + 1,
                    (subSplit mi tsi c.val).1 :: (subSplit mi tsi c.val).2 :: rest) := by
              intro rs
              have hslice : ((pref ++ List.ofFn (glue (ch, rs))).drop (idx * x.dim)).take x.dim =
                  List.ofFn ch := by
                rw [hglue_ofFn, List.drop_left' hpref_len, List.take_left' List.length_ofFn]
              have hd1' : 1 ≤ subConflictDeg mi tsi c.val := by omega
              simp [trialStep, hguard, hsmall, isos, hisos_true, hslice, c, hd1', hd_le_qRem]
            have hpref_ch : (pref ++ List.ofFn ch).length = (idx + 1) * x.dim := by
              simp [hpref_len, Nat.add_mul]
            have hih := ih (qRem - subConflictDeg mi tsi c.val) (idx + 1)
              ((subSplit mi tsi c.val).1 :: (subSplit mi tsi c.val).2 :: rest)
              (by omega) (by omega)
              (by
                intro s hs
                rcases List.mem_cons.mp hs with rfl | hs'
                · exact ⟨by omega, hwf0, hA0_iff.mpr (hasAssumption1_splitZeroActive _ _)⟩
                · rcases List.mem_cons.mp hs' with rfl | hs''
                  · exact ⟨by omega, hwf1, hA1_iff.mpr (hasAssumption1_splitOneActive _ _)⟩
                  · exact hrest_val s hs'')
              (by
                simp only [worklistPenalty, List.map_cons, List.sum_cons] at hpen ⊢
                rw [hpen0_eq, hpen1_eq, ← add_assoc, hpen_split, hd_eq]
                omega)
              (by
                simp only [worklistPot, List.map_cons, List.sum_cons] at hpot ⊢
                rw [hd_eq]
                omega)
              (pref ++ List.ofFn ch) hpref_ch
            have heq_cnt :
                (Finset.univ.filter fun rs : Fin ((qCap x - (idx + 1)) * x.dim) → Bool ↦
                  let fin := (List.range (k + 1)).foldl
                    (fun s _ ↦ trialStep x (pref ++ List.ofFn (glue (ch, rs))) P s)
                    (true, qRem, idx, (mi, tsi) :: rest)
                  fin.1 && fin.2.2.2.isEmpty).card =
                (Finset.univ.filter fun rs : Fin ((qCap x - (idx + 1)) * x.dim) → Bool ↦
                  let fin := (List.range k).foldl
                    (fun s _ ↦ trialStep x ((pref ++ List.ofFn ch) ++ List.ofFn rs) P s)
                    (true, qRem - subConflictDeg mi tsi c.val, idx + 1,
                      (subSplit mi tsi c.val).1 :: (subSplit mi tsi c.val).2 :: rest)
                  fin.1 && fin.2.2.2.isEmpty).card := by
              congr 1; ext rs
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              rw [hstep_fold, hstep_ch, hglue_ofFn, ← List.append_assoc]
            rw [heq_cnt]
            have h2d : 2 ≤ 2 ^ subConflictDeg mi tsi c.val := by
              have hge1 : 1 ≤ subConflictDeg mi tsi c.val := by omega
              calc 2 = 2 ^ 1 := by norm_num
                _ ≤ 2 ^ subConflictDeg mi tsi c.val := Nat.pow_le_pow_right (by norm_num) hge1
            have hpow_split : 2 ^ qRem =
                2 ^ subConflictDeg mi tsi c.val * 2 ^ (qRem - subConflictDeg mi tsi c.val) := by
              rw [← pow_add, Nat.add_sub_of_le hd_le_qRem]
            rw [hpow_split, mul_assoc]
            exact (Nat.mul_le_mul_right _ h2d).trans (Nat.mul_le_mul_left _ hih)
          -- Sum over all good chunks!
          calc 2 ^ ((qCap x - idx) * x.dim)
              = 2 ^ x.dim * 2 ^ ((qCap x - (idx + 1)) * x.dim) := by
                rw [← hlen_eq, pow_add]
            _ ≤ (2 * (Finset.univ.filter fun ch : Fin x.dim → Bool ↦ goodChunk ch = true).card) *
                  2 ^ ((qCap x - (idx + 1)) * x.dim) :=
                Nat.mul_le_mul_right _ hgood_chunks_gt.le
            _ = ∑ _ch ∈ Finset.univ.filter (fun ch : Fin x.dim → Bool ↦ goodChunk ch = true),
                  (2 * 2 ^ ((qCap x - (idx + 1)) * x.dim)) := by
                rw [Finset.sum_const, smul_eq_mul]; ring
            _ ≤ ∑ ch ∈ Finset.univ.filter (fun ch : Fin x.dim → Bool ↦ goodChunk ch = true),
                  (2 ^ qRem *
                    (Finset.univ.filter fun rs : Fin ((qCap x - (idx + 1)) * x.dim) → Bool ↦
                      let fin := (List.range (k + 1)).foldl
                        (fun s _ ↦ trialStep x (pref ++ List.ofFn (glue (ch, rs))) P s)
                        (true, qRem, idx, (mi, tsi) :: rest)
                      fin.1 && fin.2.2.2.isEmpty).card) :=
                Finset.sum_le_sum hterm_ge
            _ = 2 ^ qRem * goodPairs.card := by
                rw [hgoodPairs_card, Finset.mul_sum]
            _ ≤ 2 ^ qRem *
                  (Finset.univ.filter fun suf : Fin ((qCap x - idx) * x.dim) → Bool ↦
                    let fin := (List.range (k + 1)).foldl
                      (fun s _ ↦ trialStep x (pref ++ List.ofFn suf) P s)
                      (true, qRem, idx, (mi, tsi) :: rest)
                    fin.1 && fin.2.2.2.isEmpty).card :=
                Nat.mul_le_mul_left _ hsub_acc

/-- **Single-Trial Acceptance Count Bound**: for every `x ∈ MSAPenaltyDecision` and padding
`P ≥ 2 ^ (5 * qCap x + 1)`, at least a `2 ^ (-qCap x)` fraction of random tapes
`w : Fin (qCap x * x.dim) → Bool` satisfy `runTrialPad x (List.ofFn w) P = true`. -/
theorem runTrialPad_count_ge {x : MSAInstance} {P : ℕ}
    (hP : 2 ^ (5 * qCap x + 1) ≤ P) (hx : x ∈ MSAPenaltyDecision) :
    2 ^ qCap x *
      (Finset.univ.filter fun w : Fin (qCap x * x.dim) → Bool ↦
        runTrialPad x (List.ofFn w) P = true).card ≥
      2 ^ (qCap x * x.dim) := by
  obtain ⟨hwf, hA, hcost⟩ := mem_MSAPenaltyDecision_iff.mp hx
  have hpre : (msaWellFormedBool x && hasAssumption1Bool x) = true := by
    rw [Bool.and_eq_true]
    exact ⟨(msaWellFormedBool_eq_true_iff x).mpr hwf, (hasAssumption1Bool_eq_true_iff x).mpr hA⟩
  by_cases htriv : x.terminals.length * x.dim ≤ x.dim + x.budget
  · have hall : (Finset.univ.filter fun w : Fin (qCap x * x.dim) → Bool ↦
        runTrialPad x (List.ofFn w) P = true) = Finset.univ := by
      ext w
      simp [runTrialPad, hpre, htriv]
    rw [hall, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    exact Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
  · have hqc_eq : qCap x = x.budget := Nat.min_eq_left (by omega)
    have hpen : optPenalty x.dim (toTerminalFinset x) ≤ qCap x := by
      rw [optPenalty_eq_sub, hqc_eq]; omega
    have hcnt := trialFold_count_ge hP (2 * x.dim + 2 * qCap x + 1) (qCap x) 0
      [(x.dim, x.terminals)] (le_refl _) (by simp)
      (by intro sp hsp; rw [List.mem_singleton.mp hsp]; exact ⟨le_refl _, hwf, hA⟩)
      (by simpa [worklistPenalty, subFinset_eq_toTerminalFinset] using hpen)
      (by simp [worklistPot]; omega)
      [] (by simp)
    simpa [runTrialPad, hpre, htriv] using hcnt

/-- **Strict `> 4 ^ (-q)` Single-Trial Probability Bound (`main.tex:240`)**: for every
YES-instance `x ∈ MSAPenaltyDecision` with `1 ≤ x.budget` and padding `P ≥ 2 ^ (5 * qCap x + 1)`,
the single-trial acceptance probability is strictly greater than `4 ^ (-(x.budget : ℝ))`. -/
theorem runTrialPad_prob_gt_four_pow {x : MSAInstance} {P : ℕ}
    (hP : 2 ^ (5 * qCap x + 1) ≤ P) (hx : x ∈ MSAPenaltyDecision) (hq : 1 ≤ x.budget) :
    (4 : ℝ) ^ (-(x.budget : ℝ)) <
      ((Finset.univ.filter fun w : Fin (qCap x * x.dim) → Bool ↦
          runTrialPad x (List.ofFn w) P = true).card : ℝ) /
        (2 : ℝ) ^ (qCap x * x.dim) := by
  have hcnt := runTrialPad_count_ge hP hx
  have hcntR : (2 : ℝ) ^ (qCap x * x.dim) ≤
      (2 : ℝ) ^ qCap x *
        ((Finset.univ.filter fun w : Fin (qCap x * x.dim) → Bool ↦
          runTrialPad x (List.ofFn w) P = true).card : ℝ) := by
    exact_mod_cast hcnt
  have hdiv : (1 : ℝ) / (2 : ℝ) ^ qCap x ≤
      ((Finset.univ.filter fun w : Fin (qCap x * x.dim) → Bool ↦
          runTrialPad x (List.ofFn w) P = true).card : ℝ) /
        (2 : ℝ) ^ (qCap x * x.dim) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have hlt : (4 : ℝ) ^ (-(x.budget : ℝ)) < (1 : ℝ) / (2 : ℝ) ^ qCap x := by
    have h4 : (4 : ℝ) ^ (-(x.budget : ℝ)) = 1 / (4 : ℝ) ^ x.budget := by
      rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div]
    rw [h4]
    refine one_div_lt_one_div_of_lt (by positivity) ?_
    have hq_le : qCap x ≤ x.budget := Nat.min_le_left _ _
    calc (2 : ℝ) ^ qCap x ≤ (2 : ℝ) ^ x.budget :=
          pow_le_pow_right₀ (by norm_num) hq_le
      _ < (4 : ℝ) ^ x.budget := by
          exact pow_lt_pow_left₀ (by norm_num) (by norm_num) (by omega)
  exact lt_of_lt_of_le hlt hdiv

end Papers.arxiv_2110_02830
