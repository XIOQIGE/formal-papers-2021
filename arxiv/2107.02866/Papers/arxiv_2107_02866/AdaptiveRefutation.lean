module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David J. Lee, Samuel McCauley, Shikha
   Singh, Max Stein, "Telescoping Filter: A Practical Adaptive Filter", arXiv:2107.02866,
   https://arxiv.org/abs/2107.02866. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_02866.UniformHash
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Unconditional Fixed-Step Adaptive Refutation of Theorem 1 (`thm:fprate`)

This module proves an **unconditional, fixed-step (`t = 4`) refutation** of Theorem 1
(`thm:fprate`, `main.tex:526-559`) of Lee, McCauley, Singh, and Stein, *Telescoping Filter:
A Practical Adaptive Filter* (`arXiv:2107.02866`).

## Counterexample construction

Take `n = 2 = 2^1`, stored set `S = {0, 1} ⊆ Fin 6` (of size `n = 2`), and the deterministic
4-step adaptive adversary `firstFPAdversary` which:
* queries fresh non-members `2, 3, 4` at steps `0, 1, 2`, and
* at step `3`, re-queries the **first** false positive among `{2, 3, 4}` if one occurred, or
  otherwise queries a fresh non-member `5`.

Every query lies strictly outside `S = {0, 1}`. By exact backward value iteration on the
Markovian state `(v(0), v(1), [r_{v(0)}(0) = r_{v(1)}(1)])` when `q(0) = q(1)` together with an
exact single-coordinate resampling invariance argument when `q(0) ≠ q(1)`, we compute the exact
step-4 false-positive probability for every `m ≥ 1` (`ε = 1 / m`):

* At `m = 4` (`ε = 1 / 4 = 2⁻² < 1 / 2`, satisfying every standing assumption of `main.tex:344`):
  `Pr[FP₃] = 265031 / 1048576 ≈ 0.252753 > 1 / 4 = ε`.
* At `m = 2` (`ε = 1 / 2`):
  `Pr[FP₃] = 2141 / 4096 ≈ 0.522705 > 1 / 2 = ε`.

## Main definitions

* `Papers.arxiv_2107_02866.firstFPAdversary`: the 4-step adaptive adversary on `Fin 6`.
* `Papers.arxiv_2107_02866.firstFPExactProb`: closed-form rational DP for `Pr[FP₃]` as a
  function of `ε = 1 / m`.

## Main results

* `Papers.arxiv_2107_02866.firstFPAdversary_choose_notMem_pair`: every query of
  `firstFPAdversary` is strictly outside `{0, 1}`.
* `Papers.arxiv_2107_02866.firstFPAdversary_prob_eq`: exact step-4 false-positive probability
  for every `m ≥ 1`.
* `Papers.arxiv_2107_02866.thm_fprate_refuted_unconditional_eps_quarter`: unconditional
  refutation at `n = 2`, `ε = 1 / 4 < 1 / 2` (`265031 / 1048576 > 1 / 4`).
* `Papers.arxiv_2107_02866.thm_fprate_refuted_unconditional_eps_half`: unconditional
  refutation at `n = 2`, `ε = 1 / 2` (`2141 / 4096 > 1 / 2`).
-/

public section

namespace Papers.arxiv_2107_02866

open Finset

/-! ### Adversary Definition and Exact Rational DP -/

/-- The 4-step adaptive adversary on `Fin 6` against `S = {0, 1}`: queries `2, 3, 4` at steps
`0, 1, 2`, then at step `3` re-queries the first false positive among `{2, 3, 4}` (or fresh `5`
if none occurred). -/
public def firstFPAdversary : AdaptiveAdversary (Fin 6) where
  choose
    | [] => 2
    | [_] => 3
    | [_, _] => 4
    | [b0, b1, b2] => if b0 then 2 else if b1 then 3 else if b2 then 4 else 5
    | _ => 5

/-- Every query issued by `firstFPAdversary` is strictly outside the stored set `{0, 1}`. -/
public theorem firstFPAdversary_choose_notMem_pair (hist : List Bool) :
    firstFPAdversary.choose hist ∉ ({0, 1} : Finset (Fin 6)) := by
  match hist with
  | [] => change (2 : Fin 6) ∉ ({0, 1} : Finset (Fin 6)); decide
  | [_] => change (3 : Fin 6) ∉ ({0, 1} : Finset (Fin 6)); decide
  | [_, _] => change (4 : Fin 6) ∉ ({0, 1} : Finset (Fin 6)); decide
  | [b0, b1, b2] =>
    cases b0 <;> cases b1 <;> cases b2 <;>
      (dsimp only [firstFPAdversary, ↓reduceIte, Bool.false_eq_true]; decide)
  | _ :: _ :: _ :: _ :: _ => change (5 : Fin 6) ∉ ({0, 1} : Finset (Fin 6)); decide

/-- Step-3 conditional false-positive probability given `q(0) = q(1)` and end-of-step-2 state
`(v0, v1, eq)`. -/
private def dpStep3Hit (e : ℚ) (v0 v1 : ℕ) (eq : Bool) : ℚ :=
  if v0 = 0 ∧ v1 = 0 then (1 / 2) * (if eq then e else 2 * e)
  else if v0 = 0 ∨ v1 = 0 then e
  else if v0 = v1 then (if eq then e else 2 * e)
  else 2 * e - e * e

/-- Backward value function `dpVal e r v0 v1 eq`: conditional probability of `FP₃` given
`q(0) = q(1)` and state `(v0, v1, eq)` with `r` fresh probes remaining before step `3`. -/
private def dpVal (e : ℚ) : ℕ → ℕ → ℕ → Bool → ℚ
  | 0, v0, v1, eq => dpStep3Hit e v0 v1 eq
  | r + 1, v0, v1, eq =>
    let stay := dpVal e r v0 v1 eq
    let toState := fun a b ↦
      if a = b then e * dpVal e r a b true + (1 - e) * dpVal e r a b false
      else dpVal e r a b false
    let coll :=
      if v0 = v1 then
        if eq then e * toState (v0 + 1) (v1 + 1) + (1 - e) * stay
        else e * dpVal e r (v0 + 1) v1 false + e * dpVal e r v0 (v1 + 1) false +
          (1 - 2 * e) * stay
      else
        e * e * toState (v0 + 1) (v1 + 1) +
        e * (1 - e) * toState (v0 + 1) v1 +
        (1 - e) * e * toState v0 (v1 + 1) +
        (1 - e) * (1 - e) * stay
    (1 / 2) * stay + (1 / 2) * coll

/-- Exact closed-form rational step-4 false-positive probability of `firstFPAdversary` against
`S = {0, 1}` with `n = 2` and target false-positive rate `e = 1 / m`. -/
public def firstFPExactProb (e : ℚ) : ℚ :=
  (1 / 2) * e + (1 / 2) * (e * dpVal e 3 0 0 true + (1 - e) * dpVal e 3 0 0 false)

/-! ### Helper Probability Additivity & Step Unrolling -/

private theorem hashProb_union_of_disjoint {U : Type*} [Fintype U] [DecidableEq U]
    {n m K : ℕ} [NeZero n] [NeZero m] {A B : Set (HashFn U n m K)} (hd : Disjoint A B) :
    hashProb (A ∪ B) = hashProb A + hashProb B := by
  have hbi := hashProb_biUnion_of_pairwiseDisjoint (U := U) (n := n) (m := m) (K := K)
    (Finset.univ : Finset Bool) (B := fun b ↦ if b then B else A) (by
      intro a _ b _ hab; cases a <;> cases b
      · exact absurd rfl hab
      · simpa [Function.onFun] using hd
      · simpa [Function.onFun] using hd.symm
      · exact absurd rfl hab)
  have hunion : (⋃ b ∈ (Finset.univ : Finset Bool), if b then B else A) = A ∪ B := by
    ext h; simp only [Set.mem_iUnion, Finset.mem_univ, Set.mem_union]
    exact ⟨fun ⟨b, hb⟩ ↦ by cases b <;> simp_all,
      fun h' ↦ h'.elim (fun hA ↦ ⟨false, by simpa using hA⟩)
        (fun hB ↦ ⟨true, by simpa using hB⟩)⟩
  rw [hunion] at hbi; simpa [add_comm] using hbi

private theorem hashProb_split {U : Type*} [Fintype U] [DecidableEq U]
    {n m K : ℕ} [NeZero n] [NeZero m] (E Q : HashFn U n m K → Prop) :
    hashProb {h | E h} = hashProb {h | E h ∧ Q h} + hashProb {h | E h ∧ ¬ Q h} := by
  have hd : Disjoint {h : HashFn U n m K | E h ∧ Q h} {h : HashFn U n m K | E h ∧ ¬ Q h} :=
    Set.disjoint_left.2 fun _ h1 h2 ↦ h2.2 h1.2
  have hu : {h : HashFn U n m K | E h ∧ Q h} ∪ {h : HashFn U n m K | E h ∧ ¬ Q h} =
      {h : HashFn U n m K | E h} := by ext h; simp only [Set.mem_union, Set.mem_ofPred_eq]; tauto
  rw [← hu]; exact hashProb_union_of_disjoint hd

private theorem hashProb_split_swap {U : Type*} [Fintype U] [DecidableEq U]
    {n m K : ℕ} [NeZero n] [NeZero m] (E F Q : HashFn U n m K → Prop) :
    hashProb {h | E h ∧ F h} =
      hashProb {h | (E h ∧ Q h) ∧ F h} + hashProb {h | (E h ∧ ¬ Q h) ∧ F h} := by
  rw [hashProb_split (fun h ↦ E h ∧ F h) Q]
  have h1 : {h : HashFn U n m K | (E h ∧ F h) ∧ Q h} = {h | (E h ∧ Q h) ∧ F h} := by
    ext h; simp only [Set.mem_ofPred_eq]; tauto
  have h2 : {h : HashFn U n m K | (E h ∧ F h) ∧ ¬ Q h} = {h | (E h ∧ ¬ Q h) ∧ F h} := by
    ext h; simp only [Set.mem_ofPred_eq]; tauto
  rw [h1, h2]

private theorem hashProb_split_three_swap {U : Type*} [Fintype U] [DecidableEq U]
    {n m K : ℕ} [NeZero n] [NeZero m] (E F A B C : HashFn U n m K → Prop)
    (hcover : ∀ h, E h → A h ∨ B h ∨ C h)
    (hAB : ∀ h, E h → A h → ¬ B h) (hAC : ∀ h, E h → A h → ¬ C h)
    (hBC : ∀ h, E h → B h → ¬ C h) :
    hashProb {h | E h ∧ F h} =
      hashProb {h | (E h ∧ A h) ∧ F h} + hashProb {h | (E h ∧ B h) ∧ F h} +
      hashProb {h | (E h ∧ C h) ∧ F h} := by
  have hdAB : Disjoint {h : HashFn U n m K | (E h ∧ A h) ∧ F h}
      {h : HashFn U n m K | (E h ∧ B h) ∧ F h} :=
    Set.disjoint_left.2 fun h h1 h2 ↦ hAB h h1.1.1 h1.1.2 h2.1.2
  have hdABC : Disjoint ({h : HashFn U n m K | (E h ∧ A h) ∧ F h} ∪
      {h : HashFn U n m K | (E h ∧ B h) ∧ F h}) {h : HashFn U n m K | (E h ∧ C h) ∧ F h} :=
    Set.disjoint_left.2 fun h h12 h3 ↦ h12.elim
      (fun h1 ↦ hAC h h1.1.1 h1.1.2 h3.1.2) (fun h2 ↦ hBC h h2.1.1 h2.1.2 h3.1.2)
  have hu : ({h : HashFn U n m K | (E h ∧ A h) ∧ F h} ∪
      {h : HashFn U n m K | (E h ∧ B h) ∧ F h}) ∪
      {h : HashFn U n m K | (E h ∧ C h) ∧ F h} = {h : HashFn U n m K | E h ∧ F h} := by
    ext h; simp only [Set.mem_union, Set.mem_ofPred_eq]
    constructor
    · rintro ((⟨⟨hE, _⟩, hF⟩ | ⟨⟨hE, _⟩, hF⟩) | ⟨⟨hE, _⟩, hF⟩) <;> exact ⟨hE, hF⟩
    · rintro ⟨hE, hF⟩
      rcases hcover h hE with hA | hB | hC
      · exact Or.inl (Or.inl ⟨⟨hE, hA⟩, hF⟩)
      · exact Or.inl (Or.inr ⟨⟨hE, hB⟩, hF⟩)
      · exact Or.inr ⟨⟨hE, hC⟩, hF⟩
  rw [← hu, hashProb_union_of_disjoint hdABC, hashProb_union_of_disjoint hdAB]

private theorem hashProb_split_four_swap {U : Type*} [Fintype U] [DecidableEq U]
    {n m K : ℕ} [NeZero n] [NeZero m] (E F A B : HashFn U n m K → Prop) :
    hashProb {h | E h ∧ F h} =
      (hashProb {h | (E h ∧ A h ∧ B h) ∧ F h} + hashProb {h | (E h ∧ A h ∧ ¬ B h) ∧ F h}) +
      (hashProb {h | (E h ∧ ¬ A h ∧ B h) ∧ F h} + hashProb {h | (E h ∧ ¬ A h ∧ ¬ B h) ∧ F h}) := by
  rw [hashProb_split_swap E F A, hashProb_split_swap (fun h ↦ E h ∧ A h) F B,
    hashProb_split_swap (fun h ↦ E h ∧ ¬ A h) F B]
  simp only [and_assoc]

private def st0 : FilterState (Fin 6) := FilterState.ofSet ({0, 1} : Finset (Fin 6))

private def probeElem : ℕ → Fin 6
  | 0 => 2
  | 1 => 3
  | 2 => 4
  | _ => 5

private theorem probeElem_0 : probeElem 0 = 2 := rfl
private theorem probeElem_1 : probeElem 1 = 3 := rfl
private theorem probeElem_2 : probeElem 2 = 4 := rfl
private theorem probeElem_3 : probeElem 3 = 5 := rfl

private theorem probeElem_ne_zero (i : ℕ) : probeElem i ≠ 0 := by
  match i with | 0 | 1 | 2 => decide | _ + 3 => change (5 : Fin 6) ≠ 0; decide

private theorem probeElem_ne_one (i : ℕ) : probeElem i ≠ 1 := by
  match i with | 0 | 1 | 2 => decide | _ + 3 => change (5 : Fin 6) ≠ 1; decide

private theorem probeElem_notMem_pair (i : ℕ) : probeElem i ∉ ({0, 1} : Finset (Fin 6)) := by
  match i with
  | 0 | 1 | 2 => decide
  | _ + 3 => change (5 : Fin 6) ∉ ({0, 1} : Finset (Fin 6)); decide

private theorem probeElem_ne_of_lt {i j : ℕ} (hij : i < j) (hj : j ≤ 3) :
    probeElem i ≠ probeElem j := by
  have : (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 0 ∧ j = 3) ∨
      (i = 1 ∧ j = 2) ∨ (i = 1 ∧ j = 3) ∨ (i = 2 ∧ j = 3) := by omega
  rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

private def stAt {m : ℕ} (h : HashFn (Fin 6) 2 m 4) : ℕ → FilterState (Fin 6)
  | 0 => st0
  | t + 1 => adapt h (stAt h t) (probeElem t)

private theorem active_stAt {m : ℕ} (h : HashFn (Fin 6) 2 m 4) (t : ℕ) :
    (stAt h t).active = ({0, 1} : Finset (Fin 6)) := by
  induction t with
  | zero => exact FilterState.active_ofSet _
  | succ t ih => simp only [stAt, active_adapt, ih]

private theorem selector_stAt_le {m : ℕ} (h : HashFn (Fin 6) 2 m 4) (t : ℕ) (y : Fin 6) :
    (stAt h t).selector y ≤ t := by
  induction t with
  | zero => simp [stAt, st0]
  | succ t ih =>
    have hstep := selector_adapt_le_succ h (stAt h t) (probeElem t) y
    simp only [stAt]; omega

private theorem selector_stAt_mono {m : ℕ} (h : HashFn (Fin 6) 2 m 4) {s t : ℕ} (hst : s ≤ t)
    (y : Fin 6) :
    (stAt h s).selector y ≤ (stAt h t).selector y := by
  induction hst with
  | refl => exact le_rfl
  | @step k _ ih => exact ih.trans (selector_le_selector_adapt h (stAt h k) (probeElem k) y)

private def firstFPBefore {m : ℕ} (h : HashFn (Fin 6) 2 m 4) : ℕ → Option (Fin 6)
  | 0 => none
  | t + 1 =>
    match firstFPBefore h t with
    | some x => some x
    | none => if queryBool h (stAt h t) (probeElem t) then some (probeElem t) else none

private def step3Query {m : ℕ} (h : HashFn (Fin 6) 2 m 4) : Fin 6 :=
  (firstFPBefore h 3).getD 5

private theorem step3Query_eq {m : ℕ} (h : HashFn (Fin 6) 2 m 4) :
    step3Query h =
      if queryBool h (stAt h 0) 2 then 2
      else if queryBool h (stAt h 1) 3 then 3
      else if queryBool h (stAt h 2) 4 then 4
      else 5 := by
  have h1 : firstFPBefore h 1 = if queryBool h (stAt h 0) 2 then some 2 else none := rfl
  have h2 : firstFPBefore h 2 =
      match firstFPBefore h 1 with
      | some x => some x
      | none => if queryBool h (stAt h 1) 3 then some 3 else none := rfl
  have h3 : firstFPBefore h 3 =
      match firstFPBefore h 2 with
      | some x => some x
      | none => if queryBool h (stAt h 2) 4 then some 4 else none := rfl
  rw [step3Query, h3, h2, h1]
  cases queryBool h (stAt h 0) 2 <;> cases queryBool h (stAt h 1) 3 <;>
    cases queryBool h (stAt h 2) 4 <;> rfl

private theorem runAdaptive_firstFP_3 {m : ℕ} (h : HashFn (Fin 6) 2 m 4) :
    (runAdaptive h st0 firstFPAdversary 3).1 = stAt h 3 ∧
    firstFPAdversary.choose (runAdaptive h st0 firstFPAdversary 3).2 = step3Query h := by
  have h1 : runAdaptive h st0 firstFPAdversary 1 =
      (stAt h 1, [queryBool h (stAt h 0) 2]) := by
    simp [runAdaptive_succ, firstFPAdversary, stAt, probeElem_0]
  have h2 : runAdaptive h st0 firstFPAdversary 2 =
      (stAt h 2, [queryBool h (stAt h 0) 2, queryBool h (stAt h 1) 3]) := by
    rw [runAdaptive_succ, h1]; simp [firstFPAdversary, stAt, probeElem_1]
  have h3 : runAdaptive h st0 firstFPAdversary 3 =
      (stAt h 3, [queryBool h (stAt h 0) 2, queryBool h (stAt h 1) 3,
        queryBool h (stAt h 2) 4]) := by
    rw [runAdaptive_succ, h2]; simp [firstFPAdversary, stAt, probeElem_2]
  rw [h3, step3Query_eq]; exact ⟨rfl, rfl⟩

private theorem adaptiveAnswerAt_firstFP_3 {m : ℕ} (h : HashFn (Fin 6) 2 m 4) :
    adaptiveAnswerAt h st0 firstFPAdversary 3 = queryBool h (stAt h 3) (step3Query h) := by
  rw [adaptiveAnswerAt_eq, (runAdaptive_firstFP_3 h).1, (runAdaptive_firstFP_3 h).2]

private theorem queryBool_pair_iff {m : ℕ} (h : HashFn (Fin 6) 2 m 4) {st : FilterState (Fin 6)}
    (hact : st.active = ({0, 1} : Finset (Fin 6))) (x : Fin 6) :
    queryBool h st x = true ↔ HardCollision h st x 0 ∨ HardCollision h st x 1 := by
  rw [queryBool_eq_true_iff, hact]
  simp only [Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left]

private theorem hardCollision_of_stAt_iff {m : ℕ} (h : HashFn (Fin 6) 2 m 4)
    {t : ℕ} (ht : t ≤ 3) (x : Fin 6) {y : Fin 6} (hy : y ∈ ({0, 1} : Finset (Fin 6))) :
    HardCollision h (stAt h t) x y ↔
      h.quot x = h.quot y ∧
      h.rem x ⟨(stAt h t).selector y, lt_of_le_of_lt (selector_stAt_le h t y) (by omega)⟩ =
      h.rem y ⟨(stAt h t).selector y, lt_of_le_of_lt (selector_stAt_le h t y) (by omega)⟩ := by
  rw [hardCollision_iff, active_stAt]
  have hlt : (stAt h t).selector y < 4 := lt_of_le_of_lt (selector_stAt_le h t y) (by omega)
  exact ⟨fun ⟨_, hq, _, hr⟩ ↦ ⟨hq, hr⟩, fun ⟨hq, hr⟩ ↦ ⟨hy, hq, hlt, hr⟩⟩

/-! ### Half 1: Distinct Quotients (`h.quot 0 ≠ h.quot 1`) -/

private def targetA {m : ℕ} (h : HashFn (Fin 6) 2 m 4) (x : Fin 6) : Fin 6 :=
  if h.quot x = h.quot 0 then 0 else 1

private theorem targetA_mem_pair {m : ℕ} (h : HashFn (Fin 6) 2 m 4) (x : Fin 6) :
    targetA h x ∈ ({0, 1} : Finset (Fin 6)) := by unfold targetA; split_ifs <;> decide

private theorem targetA_quot_eq {m : ℕ} (h : HashFn (Fin 6) 2 m 4)
    (hne : h.quot 0 ≠ h.quot 1) (x : Fin 6) :
    h.quot (targetA h x) = h.quot x := by
  unfold targetA; split_ifs with hx
  · exact hx.symm
  · have h0 := (h.quot 0).isLt; have h1 := (h.quot 1).isLt; have hxv := (h.quot x).isLt
    have hne' : (h.quot 0).val ≠ (h.quot 1).val := fun hv ↦ hne (Fin.ext hv)
    have hx' : (h.quot x).val ≠ (h.quot 0).val := fun hv ↦ hx (Fin.ext hv)
    exact Fin.ext (by omega)

private theorem other_quot_ne_of_ne_targetA {m : ℕ} (h : HashFn (Fin 6) 2 m 4)
    (hne : h.quot 0 ≠ h.quot 1) (x y : Fin 6)
    (hy : y ∈ ({0, 1} : Finset (Fin 6))) (hyne : y ≠ targetA h x) :
    h.quot x ≠ h.quot y := by
  unfold targetA at hyne; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
  split_ifs at hyne with hx
  · rcases hy with rfl | rfl
    · exact absurd rfl hyne
    · rw [hx]; exact hne
  · rcases hy with rfl | rfl
    · exact hx
    · exact absurd rfl hyne

private theorem queryBool_targetA_iff {m : ℕ} (h : HashFn (Fin 6) 2 m 4)
    (hne : h.quot 0 ≠ h.quot 1) (t : ℕ) (x : Fin 6) :
    queryBool h (stAt h t) x = true ↔ HardCollision h (stAt h t) x (targetA h x) := by
  rw [queryBool_pair_iff h (active_stAt h t) x]
  constructor
  · rintro (h0 | h1)
    · by_cases htgt : targetA h x = 0; · rwa [htgt]
      exact absurd ((hardCollision_iff _ _ _ _).1 h0).2.1
        (other_quot_ne_of_ne_targetA h hne x 0 (by decide) (Ne.symm htgt))
    · by_cases htgt : targetA h x = 1; · rwa [htgt]
      exact absurd ((hardCollision_iff _ _ _ _).1 h1).2.1
        (other_quot_ne_of_ne_targetA h hne x 1 (by decide) (Ne.symm htgt))
  · intro hc
    have hmem := targetA_mem_pair h x
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h0 | h1
    · exact Or.inl (h0 ▸ hc)
    · exact Or.inr (h1 ▸ hc)

private def eventA {m : ℕ} (x : Fin 6) (v : Fin 4) (h : HashFn (Fin 6) 2 m 4) : Prop :=
  h.quot 0 ≠ h.quot 1 ∧ step3Query h = x ∧ (stAt h 3).selector (targetA h x) = v.val

private theorem eventA_imp_updateRem {m : ℕ} {x : Fin 6}
    (hx : x ∈ ({2, 3, 4, 5} : Finset (Fin 6))) (v : Fin 4) (r : Fin m)
    {h : HashFn (Fin 6) 2 m 4} (hA : eventA x v h) :
    eventA x v (h.updateRem x v r) := by
  rcases hA with ⟨hne, hq3, hsel3⟩
  set h' := h.updateRem x v r
  have hne' : h'.quot 0 ≠ h'.quot 1 := by simpa [h'] using hne
  have hx0 : (0 : Fin 6) ≠ x := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> decide
  have hx1 : (1 : Fin 6) ≠ x := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> decide
  have hlt_at : ∀ t < 3, probeElem t = x → (stAt h t).selector (targetA h x) < v.val := by
    intro t ht hpt
    have hqb : queryBool h (stAt h t) x = true := by
      rw [step3Query_eq] at hq3
      cases h0 : queryBool h (stAt h 0) 2 <;> cases h1 : queryBool h (stAt h 1) 3 <;>
        cases h2 : queryBool h (stAt h 2) 4 <;>
        simp only [h0, h1, h2, ↓reduceIte, Bool.false_eq_true] at hq3 <;>
        (have : t = 0 ∨ t = 1 ∨ t = 2 := by omega
         rcases this with rfl | rfl | rfl <;>
           (try rw [probeElem_0] at hpt) <;> (try rw [probeElem_1] at hpt) <;>
           (try rw [probeElem_2] at hpt) <;> subst hpt <;> simp_all)
    have hcoll_tgt : HardCollision h (stAt h t) x (targetA h x) :=
      (queryBool_targetA_iff h hne t x).1 hqb
    have hinc : (stAt h (t + 1)).selector (targetA h x) =
        (stAt h t).selector (targetA h x) + 1 := by
      simp only [stAt, hpt]
      rw [selector_adapt_of_notMem h (stAt h t)
        (by rw [active_stAt, ← hpt]; exact probeElem_notMem_pair t)]
      simp only [hcoll_tgt, ↓reduceIte]
    have hmono := selector_stAt_mono h (show t + 1 ≤ 3 by omega) (targetA h x); omega
  have hst_eq : ∀ t ≤ 3, stAt h' t = stAt h t ∧ firstFPBefore h' t = firstFPBefore h t := by
    intro t ht
    induction t with
    | zero => exact ⟨rfl, rfl⟩
    | succ t ih =>
      obtain ⟨hst_t, hfp_t⟩ := ih (by omega)
      have hcoll_eq : ∀ y ∈ ({0, 1} : Finset (Fin 6)),
          HardCollision h' (stAt h' t) (probeElem t) y ↔
          HardCollision h (stAt h t) (probeElem t) y := by
        intro y hy
        rw [hardCollision_of_stAt_iff h' (by omega) _ hy,
          hardCollision_of_stAt_iff h (by omega) _ hy]
        have hfin : (⟨(stAt h' t).selector y,
            lt_of_le_of_lt (selector_stAt_le h' t y) (by omega)⟩ : Fin 4) =
            ⟨(stAt h t).selector y,
            lt_of_le_of_lt (selector_stAt_le h t y) (by omega)⟩ :=
          Fin.ext (congrArg (fun st ↦ st.selector y) hst_t)
        rw [hfin]
        have hy_ne_x : y ≠ x := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with rfl | rfl <;> assumption
        have hrem_y : h'.rem y = h.rem y := HashFn.rem_updateRem_of_ne_elem h hy_ne_x v r
        by_cases hpt : probeElem t = x
        · by_cases hyt : y = targetA h x
          · have hlt := hlt_at t (by omega) hpt
            have hlev_ne : (⟨(stAt h t).selector y,
                lt_of_le_of_lt (selector_stAt_le h t y) (by omega)⟩ : Fin 4) ≠ v := by
              intro heq; have hv := congrArg Fin.val heq; dsimp only at hv; rw [hyt] at hv; omega
            rw [hpt, hrem_y, HashFn.rem_updateRem_of_ne_level h x hlev_ne r]
            simp only [h', HashFn.quot_updateRem]
          · have hqne : h.quot (probeElem t) ≠ h.quot y := by
              rw [hpt]; exact other_quot_ne_of_ne_targetA h hne x y hy hyt
            simp only [h', HashFn.quot_updateRem, hqne, false_and]
        · have hrem_p : h'.rem (probeElem t) = h.rem (probeElem t) :=
            HashFn.rem_updateRem_of_ne_elem h hpt v r
          simp only [h', HashFn.quot_updateRem, hrem_p, hrem_y]
      have hqb_eq : queryBool h' (stAt h' t) (probeElem t) =
          queryBool h (stAt h t) (probeElem t) := by
        rw [Bool.eq_iff_iff, queryBool_pair_iff h' (active_stAt h' t),
          queryBool_pair_iff h (active_stAt h t), hcoll_eq 0 (by decide), hcoll_eq 1 (by decide)]
      have hadapt_eq : stAt h' (t + 1) = stAt h (t + 1) := by
        ext y
        · simp only [active_stAt]
        · simp only [stAt]
          rw [selector_adapt_of_notMem h' (stAt h' t)
              (by rw [active_stAt]; exact probeElem_notMem_pair t),
            selector_adapt_of_notMem h (stAt h t)
              (by rw [active_stAt]; exact probeElem_notMem_pair t)]
          by_cases hy : y ∈ ({0, 1} : Finset (Fin 6))
          · simp only [hcoll_eq y hy]; rw [hst_t]
          · have hn1 : ¬ HardCollision h' (stAt h' t) (probeElem t) y := fun hc ↦
              hy (active_stAt h' t ▸ ((hardCollision_iff _ _ _ _).1 hc).1)
            have hn2 : ¬ HardCollision h (stAt h t) (probeElem t) y := fun hc ↦
              hy (active_stAt h t ▸ ((hardCollision_iff _ _ _ _).1 hc).1)
            simp only [hn1, hn2, ↓reduceIte]; rw [hst_t]
      exact ⟨hadapt_eq, by simp only [firstFPBefore, hfp_t, hqb_eq]⟩
  obtain ⟨hst3, hfp3⟩ := hst_eq 3 le_rfl
  have htgt : targetA h' x = targetA h x := by simp only [targetA, h', HashFn.quot_updateRem]
  exact ⟨hne', by simp only [step3Query, hfp3]; exact hq3, by rw [htgt, hst3]; exact hsel3⟩

private theorem eventA_updateRem_iff {m : ℕ} {x : Fin 6}
    (hx : x ∈ ({2, 3, 4, 5} : Finset (Fin 6))) (v : Fin 4) (r : Fin m)
    (h : HashFn (Fin 6) 2 m 4) :
    eventA x v (h.updateRem x v r) ↔ eventA x v h :=
  ⟨fun hA' ↦ by simpa [HashFn.updateRem_updateRem, HashFn.updateRem_self] using
      eventA_imp_updateRem hx v (h.rem x v) hA',
   eventA_imp_updateRem hx v r⟩

private theorem firstFP_caseA_prob (m : ℕ) [NeZero m] :
    hashProb {h : HashFn (Fin 6) 2 m 4 |
      h.quot 0 ≠ h.quot 1 ∧ adaptiveAnswerAt h st0 firstFPAdversary 3 = true} =
    (1 / 2 : ℝ) * (1 / (m : ℝ)) := by
  let Qset : Finset (Fin 6) := {2, 3, 4, 5}
  let idx : Finset (Fin 6 × Fin 4) := Qset ×ˢ Finset.univ
  have hstep3_mem : ∀ h : HashFn (Fin 6) 2 m 4, step3Query h ∈ Qset := by
    intro h; rw [step3Query_eq]
    cases queryBool h (stAt h 0) 2 <;> cases queryBool h (stAt h 1) 3 <;>
      cases queryBool h (stAt h 2) 4 <;>
      (dsimp only [Qset, ↓reduceIte, Bool.false_eq_true]; decide)
  have hpart_base : (⋃ p ∈ idx, {h : HashFn (Fin 6) 2 m 4 | eventA p.1 p.2 h}) =
      {h : HashFn (Fin 6) 2 m 4 | h.quot 0 ≠ h.quot 1} := by
    ext h; simp only [Set.mem_iUnion, Finset.mem_product, Finset.mem_univ, and_true,
      Set.mem_ofPred_eq, idx]
    exact ⟨fun ⟨_, _, hne, _, _⟩ ↦ hne, fun hne ↦ ⟨(step3Query h,
      ⟨(stAt h 3).selector (targetA h (step3Query h)),
        lt_of_le_of_lt (selector_stAt_le h 3 _) (by omega)⟩), hstep3_mem h, hne, rfl, rfl⟩⟩
  have hpart_fp : (⋃ p ∈ idx, {h : HashFn (Fin 6) 2 m 4 |
        eventA p.1 p.2 h ∧ adaptiveAnswerAt h st0 firstFPAdversary 3 = true}) =
      {h : HashFn (Fin 6) 2 m 4 |
        h.quot 0 ≠ h.quot 1 ∧ adaptiveAnswerAt h st0 firstFPAdversary 3 = true} := by
    ext h; simp only [Set.mem_iUnion, Finset.mem_product, Finset.mem_univ, and_true,
      Set.mem_ofPred_eq, idx]
    exact ⟨fun ⟨_, _, ⟨hne, _, _⟩, hfp⟩ ↦ ⟨hne, hfp⟩, fun ⟨hne, hfp⟩ ↦ ⟨(step3Query h,
      ⟨(stAt h 3).selector (targetA h (step3Query h)),
        lt_of_le_of_lt (selector_stAt_le h 3 _) (by omega)⟩), hstep3_mem h, ⟨hne, rfl, rfl⟩, hfp⟩⟩
  have hdisj_base : (idx : Set (Fin 6 × Fin 4)).PairwiseDisjoint
      (fun p ↦ {h : HashFn (Fin 6) 2 m 4 | eventA p.1 p.2 h}) := by
    intro p₁ _ p₂ _ hne; rw [Function.onFun, Set.disjoint_left]; intro h h1 h2
    simp only [Set.mem_ofPred_eq, eventA] at h1 h2
    have hx : p₁.1 = p₂.1 := h1.2.1.symm.trans h2.2.1
    exact hne (Prod.ext hx (Fin.ext (by rw [hx] at h1; exact h1.2.2.symm.trans h2.2.2)))
  have hdisj_fp : (idx : Set (Fin 6 × Fin 4)).PairwiseDisjoint
      (fun p ↦ {h : HashFn (Fin 6) 2 m 4 |
        eventA p.1 p.2 h ∧ adaptiveAnswerAt h st0 firstFPAdversary 3 = true}) :=
    fun _ hp₁ _ hp₂ hne ↦ (hdisj_base hp₁ hp₂ hne).mono (fun _ h ↦ h.1) (fun _ h ↦ h.1)
  have hcell : ∀ p ∈ idx,
      hashProb {h : HashFn (Fin 6) 2 m 4 |
        eventA p.1 p.2 h ∧ adaptiveAnswerAt h st0 firstFPAdversary 3 = true} =
      (1 / (m : ℝ)) * hashProb {h : HashFn (Fin 6) 2 m 4 | eventA p.1 p.2 h} := by
    intro p hp
    have hxQ : p.1 ∈ Qset := (Finset.mem_product.1 hp).1
    have hxnot : p.1 ∉ ({0, 1} : Finset (Fin 6)) := by
      simp only [Qset, Finset.mem_insert, Finset.mem_singleton] at hxQ
      rcases hxQ with h' | h' | h' | h' <;> (rw [h']; decide)
    have hset : {h : HashFn (Fin 6) 2 m 4 |
          eventA p.1 p.2 h ∧ adaptiveAnswerAt h st0 firstFPAdversary 3 = true} =
        {h : HashFn (Fin 6) 2 m 4 |
          eventA p.1 p.2 h ∧ h.rem p.1 p.2 = h.rem (targetA h p.1) p.2} := by
      ext h; simp only [Set.mem_ofPred_eq]
      refine and_congr_right fun ⟨hne, hq3, hsel3⟩ ↦ ?_
      rw [adaptiveAnswerAt_firstFP_3, hq3, queryBool_targetA_iff h hne 3 p.1,
        hardCollision_of_stAt_iff h le_rfl p.1 (targetA_mem_pair h p.1)]
      have hfin : (⟨(stAt h 3).selector (targetA h p.1),
          lt_of_le_of_lt (selector_stAt_le h 3 _) (by omega)⟩ : Fin 4) = p.2 := Fin.ext hsel3
      simp only [(targetA_quot_eq h hne p.1).symm, true_and, hfin]
    rw [hset]
    refine hashProb_and_rem_eq p.1 p.2 (eventA p.1 p.2) (fun h ↦ h.rem (targetA h p.1) p.2)
      (fun h r ↦ eventA_updateRem_iff hxQ p.2 r h) (fun h r ↦ ?_)
    have hne_tgt : targetA h p.1 ≠ p.1 := fun heq ↦ hxnot (heq ▸ targetA_mem_pair h p.1)
    have htgt_eq : targetA (h.updateRem p.1 p.2 r) p.1 = targetA h p.1 := by
      simp only [targetA, HashFn.quot_updateRem]
    rw [htgt_eq, HashFn.rem_updateRem_of_ne_elem h hne_tgt p.2 r]
  have hsum_fp := hashProb_biUnion_of_pairwiseDisjoint (U := Fin 6) (n := 2) (m := m) (K := 4)
    idx hdisj_fp
  have hsum_base := hashProb_biUnion_of_pairwiseDisjoint (U := Fin 6) (n := 2) (m := m) (K := 4)
    idx hdisj_base
  rw [hpart_fp] at hsum_fp; rw [hpart_base] at hsum_base
  have hq_ne : hashProb {h : HashFn (Fin 6) 2 m 4 | h.quot 0 ≠ h.quot 1} = 1 / 2 := by
    have hcompl : {h : HashFn (Fin 6) 2 m 4 | h.quot 0 ≠ h.quot 1} =
        ({h : HashFn (Fin 6) 2 m 4 | h.quot 0 = h.quot 1})ᶜ := by ext h; simp
    rw [hcompl, hashProb_compl, hashProb_quot_eq (by decide : (0 : Fin 6) ≠ 1)]; norm_num
  rw [hsum_fp, Finset.sum_congr rfl hcell, ← Finset.mul_sum, ← hsum_base, hq_ne]; ring

/-! ### Half 2: Same Quotient (`h.quot 0 = h.quot 1`) via Backward Value Iteration -/

private theorem firstFPBefore_eq_none_iff {m : ℕ} (h : HashFn (Fin 6) 2 m 4) {t : ℕ} (ht : t ≤ 3) :
    firstFPBefore h t = none ↔ (stAt h t).selector 0 = 0 ∧ (stAt h t).selector 1 = 0 := by
  induction t with
  | zero => simp [firstFPBefore, stAt, st0]
  | succ t ih =>
    have iht := ih (by omega)
    dsimp only [firstFPBefore]
    cases hfp : firstFPBefore h t with
    | some x =>
      simp only [reduceCtorEq, false_iff, not_and]
      intro h0 h1
      have h0' : (stAt h t).selector 0 = 0 := by
        have := selector_stAt_mono h (show t ≤ t + 1 by omega) 0; omega
      have h1' : (stAt h t).selector 1 = 0 := by
        have := selector_stAt_mono h (show t ≤ t + 1 by omega) 1; omega
      exact absurd (hfp.symm.trans (iht.2 ⟨h0', h1'⟩)) (by simp)
    | none =>
      obtain ⟨h0, h1⟩ := iht.1 hfp
      have hqb_iff := queryBool_pair_iff h (active_stAt h t) (probeElem t)
      have hs0 : (stAt h (t + 1)).selector 0 =
          if HardCollision h (stAt h t) (probeElem t) 0 then 1 else 0 := by
        simp only [stAt]; rw [selector_adapt_of_notMem h (stAt h t)
          (by rw [active_stAt]; exact probeElem_notMem_pair t), h0]
      have hs1 : (stAt h (t + 1)).selector 1 =
          if HardCollision h (stAt h t) (probeElem t) 1 then 1 else 0 := by
        simp only [stAt]; rw [selector_adapt_of_notMem h (stAt h t)
          (by rw [active_stAt]; exact probeElem_notMem_pair t), h1]
      cases hqb : queryBool h (stAt h t) (probeElem t)
      · have hnc : ¬ HardCollision h (stAt h t) (probeElem t) 0 ∧
            ¬ HardCollision h (stAt h t) (probeElem t) 1 := by
          have : ¬ (queryBool h (stAt h t) (probeElem t) = true) := by simp [hqb]
          rwa [hqb_iff, not_or] at this
        simp [hs0, hs1, hnc.1, hnc.2]
      · simp only [↓reduceIte, reduceCtorEq, false_iff, not_and]
        intro h0' h1'
        rcases hqb_iff.1 hqb with hc0 | hc1
        · simp [hc0] at hs0; omega
        · simp [hc1] at hs1; omega

private theorem firstFPBefore_some_props {m : ℕ} (h : HashFn (Fin 6) 2 m 4)
    (hq01 : h.quot 0 = h.quot 1) {t : ℕ} (ht : t ≤ 3) {x : Fin 6}
    (hfp : firstFPBefore h t = some x) :
    h.quot x = h.quot 0 ∧
    ((stAt h t).selector 1 = 0 → h.rem x 0 ≠ h.rem 1 0) ∧
    ((stAt h t).selector 0 = 0 → h.rem x 0 ≠ h.rem 0 0) := by
  induction t with
  | zero => simp [firstFPBefore] at hfp
  | succ t ih =>
    dsimp only [firstFPBefore] at hfp
    cases hfpt : firstFPBefore h t with
    | some y =>
      rw [hfpt] at hfp; have hxy : y = x := Option.some.inj hfp; subst hxy
      obtain ⟨hq, hr1, hr0⟩ := ih (by omega) hfpt
      exact ⟨hq, fun h1 ↦ hr1 (by have := selector_stAt_mono h (show t ≤ t + 1 by omega) 1; omega),
        fun h0 ↦ hr0 (by have := selector_stAt_mono h (show t ≤ t + 1 by omega) 0; omega)⟩
    | none =>
      rw [hfpt] at hfp
      cases hqb : queryBool h (stAt h t) (probeElem t)
      · simp [hqb] at hfp
      · simp only [hqb, ↓reduceIte, Option.some.injEq] at hfp; subst hfp
        obtain ⟨h0, h1⟩ := (firstFPBefore_eq_none_iff h (by omega)).1 hfpt
        have hqx : h.quot (probeElem t) = h.quot 0 := by
          rcases (queryBool_pair_iff h (active_stAt h t) (probeElem t)).1 hqb with hc0 | hc1
          · exact ((hardCollision_iff _ _ _ _).1 hc0).2.1
          · exact ((hardCollision_iff _ _ _ _).1 hc1).2.1.trans hq01.symm
        refine ⟨hqx, fun h1' heq ↦ ?_, fun h0' heq ↦ ?_⟩
        · have hcoll1 : HardCollision h (stAt h t) (probeElem t) 1 := by
            rw [hardCollision_of_stAt_iff h (by omega) _ (by decide)]
            have hfin : (⟨(stAt h t).selector 1,
                lt_of_le_of_lt (selector_stAt_le h t 1) (by omega)⟩ : Fin 4) = 0 := Fin.ext h1
            exact ⟨hqx.trans hq01, by simpa [hfin] using heq⟩
          have hs1 : (stAt h (t + 1)).selector 1 = 1 := by
            simp only [stAt]; rw [selector_adapt_of_notMem h (stAt h t)
              (by rw [active_stAt]; exact probeElem_notMem_pair t), h1]; simp [hcoll1]
          omega
        · have hcoll0 : HardCollision h (stAt h t) (probeElem t) 0 := by
            rw [hardCollision_of_stAt_iff h (by omega) _ (by decide)]
            have hfin : (⟨(stAt h t).selector 0,
                lt_of_le_of_lt (selector_stAt_le h t 0) (by omega)⟩ : Fin 4) = 0 := Fin.ext h0
            exact ⟨hqx, by simpa [hfin] using heq⟩
          have hs0 : (stAt h (t + 1)).selector 0 = 1 := by
            simp only [stAt]; rw [selector_adapt_of_notMem h (stAt h t)
              (by rw [active_stAt]; exact probeElem_notMem_pair t), h0]; simp [hcoll0]
          omega

/-- Measurability and freshness invariant of a prefix event `P` at step `t ≤ 3` under
`q(0) = q(1)`. -/
private structure ValidPrefix {m : ℕ} (t : ℕ) (v0 v1 : Fin 4) (eq : Bool)
    (fp : Option (Fin 6)) (P : HashFn (Fin 6) 2 m 4 → Prop) : Prop where
  ht : t ≤ 3
  hv0 : v0.val ≤ t
  hv1 : v1.val ≤ t
  hfp_none : fp = none ↔ v0.val = 0 ∧ v1.val = 0
  hquot01 : ∀ h, P h → h.quot 0 = h.quot 1
  hsel0 : ∀ h, P h → (stAt h t).selector 0 = v0.val
  hsel1 : ∀ h, P h → (stAt h t).selector 1 = v1.val
  heq : ∀ h, P h → v0 = v1 → decide (h.rem 0 v0 = h.rem 1 v1) = eq
  hfp : ∀ h, P h → firstFPBefore h t = fp
  hfp_mem : ∀ x, fp = some x → ∃ i < t, x = probeElem i
  hfut_q : ∀ j, t ≤ j → j ≤ 3 → ∀ h q, P (h.updateQuot (probeElem j) q) ↔ P h
  hfut_r : ∀ j, t ≤ j → j ≤ 3 → ∀ k h r, P (h.updateRem (probeElem j) k r) ↔ P h
  hfp_r : ∀ x, fp = some x → ∀ k : Fin 4, 1 ≤ k.val → ∀ h r, P (h.updateRem x k r) ↔ P h
  h0_r : ∀ k : Fin 4, v0.val < k.val → ∀ h r, P (h.updateRem 0 k r) ↔ P h
  h1_r : ∀ k : Fin 4, v1.val < k.val → ∀ h r, P (h.updateRem 1 k r) ↔ P h

private theorem dpStep3_base {m : ℕ} [NeZero m] (v0 v1 : Fin 4) (eq : Bool)
    (fp : Option (Fin 6)) (P : HashFn (Fin 6) 2 m 4 → Prop)
    (hP : ValidPrefix 3 v0 v1 eq fp P) :
    hashProb {h | P h ∧ adaptiveAnswerAt h st0 firstFPAdversary 3 = true} =
      hashProb {h | P h} * (dpStep3Hit (1 / (m : ℚ)) v0.val v1.val eq : ℝ) := by
  have hfp3_of : ∀ h, P h → ∀ x, step3Query h = x →
      (adaptiveAnswerAt h st0 firstFPAdversary 3 = true ↔
        h.quot x = h.quot 0 ∧
        (h.rem x v0 = h.rem 0 v0 ∨ h.rem x v1 = h.rem 1 v1)) := by
    intro h hh x hxq
    rw [adaptiveAnswerAt_firstFP_3, hxq, queryBool_pair_iff h (active_stAt h 3),
      hardCollision_of_stAt_iff h le_rfl x (by decide),
      hardCollision_of_stAt_iff h le_rfl x (by decide)]
    have hf0 : (⟨(stAt h 3).selector 0,
        lt_of_le_of_lt (selector_stAt_le h 3 0) (by omega)⟩ : Fin 4) = v0 :=
      Fin.ext (hP.hsel0 h hh)
    have hf1 : (⟨(stAt h 3).selector 1,
        lt_of_le_of_lt (selector_stAt_le h 3 1) (by omega)⟩ : Fin 4) = v1 :=
      Fin.ext (hP.hsel1 h hh)
    simp only [hf0, hf1, ← hP.hquot01 h hh]; tauto
  by_cases hz01 : v0.val = 0 ∧ v1.val = 0
  · have hv0_eq : v0 = 0 := Fin.ext hz01.1
    have hv1_eq : v1 = 0 := Fin.ext hz01.2
    have hstep5 : ∀ h, P h → step3Query h = 5 := fun h hh ↦ by
      have hnone : firstFPBefore h 3 = none :=
        (firstFPBefore_eq_none_iff h le_rfl).2 ⟨by rw [hP.hsel0 h hh]; exact hz01.1,
          by rw [hP.hsel1 h hh]; exact hz01.2⟩
      simp [step3Query, hnone]
    have hq5_eq : hashProb {h | P h ∧ h.quot 5 = h.quot 0} = (1 / 2 : ℝ) * hashProb {h | P h} := by
      have h := hashProb_and_quot_eq (U := Fin 6) (n := 2) (m := m) (K := 4)
        (probeElem 3) P (fun h ↦ h.quot 0) (hP.hfut_q 3 le_rfl le_rfl)
        (fun h q ↦ HashFn.quot_updateQuot_of_ne h (by decide) q)
      simpa [probeElem_3] using h
    cases eq
    · have hne01 : ∀ h, P h → h.rem 0 0 ≠ h.rem 1 0 := fun h hh ↦ by
        have heq := hP.heq h hh (hv0_eq.trans hv1_eq.symm)
        rw [hv0_eq, hv1_eq] at heq; simpa using heq
      have hset : {h | P h ∧ adaptiveAnswerAt h st0 firstFPAdversary 3 = true} =
          {h | (P h ∧ h.quot 5 = h.quot 0) ∧
            ¬ (h.rem 5 0 ≠ h.rem 0 0 ∧ h.rem 5 0 ≠ h.rem 1 0)} := by
        ext h; simp only [Set.mem_ofPred_eq]; constructor
        · rintro ⟨hh, hfp⟩; have := (hfp3_of h hh 5 (hstep5 h hh)).1 hfp
          rw [hv0_eq, hv1_eq] at this; exact ⟨⟨hh, this.1⟩, by tauto⟩
        · rintro ⟨⟨hh, hq⟩, hrem⟩; refine ⟨hh, (hfp3_of h hh 5 (hstep5 h hh)).2 ?_⟩
          rw [hv0_eq, hv1_eq]; exact ⟨hq, by tauto⟩
      have hsplit := hashProb_split (fun h ↦ P h ∧ h.quot 5 = h.quot 0)
        (fun h ↦ h.rem 5 0 ≠ h.rem 0 0 ∧ h.rem 5 0 ≠ h.rem 1 0)
      have havoid := hashProb_and_rem_ne_two (U := Fin 6) (n := 2) (m := m) (K := 4)
        (probeElem 3) 0 (fun h ↦ P h ∧ h.quot 5 = h.quot 0) (fun h ↦ h.rem 0 0) (fun h ↦ h.rem 1 0)
        (fun h r ↦ by simp only [HashFn.quot_updateRem, hP.hfut_r 3 le_rfl le_rfl 0 h r])
        (fun h r ↦ by rw [HashFn.rem_updateRem_of_ne_elem h (by decide)])
        (fun h r ↦ by rw [HashFn.rem_updateRem_of_ne_elem h (by decide)]) (fun h hh ↦ hne01 h hh.1)
      rw [probeElem_3] at havoid; rw [havoid, hq5_eq] at hsplit
      have hdp : (dpStep3Hit (1 / (m : ℚ)) v0.val v1.val false : ℝ) =
          (1 / 2 : ℝ) * (2 * (1 / (m : ℝ))) := by
        simp only [dpStep3Hit, hz01.1, hz01.2, and_self, ↓reduceIte, Bool.false_eq_true]
        push_cast; ring
      have hsub : hashProb {h | (P h ∧ h.quot 5 = h.quot 0) ∧
          ¬ (h.rem 5 0 ≠ h.rem 0 0 ∧ h.rem 5 0 ≠ h.rem 1 0)} =
          (1 / 2 : ℝ) * hashProb {h | P h} -
            (1 - 2 / (m : ℝ)) * ((1 / 2 : ℝ) * hashProb {h | P h}) := by linarith
      rw [hset, hdp, hsub]; ring
    · have heq01 : ∀ h, P h → h.rem 0 0 = h.rem 1 0 := fun h hh ↦ by
        have heq := hP.heq h hh (hv0_eq.trans hv1_eq.symm)
        rw [hv0_eq, hv1_eq] at heq; simpa using heq
      have hset : {h | P h ∧ adaptiveAnswerAt h st0 firstFPAdversary 3 = true} =
          {h | (P h ∧ h.quot 5 = h.quot 0) ∧ h.rem 5 0 = h.rem 0 0} := by
        ext h; simp only [Set.mem_ofPred_eq]; constructor
        · rintro ⟨hh, hfp⟩; have := (hfp3_of h hh 5 (hstep5 h hh)).1 hfp
          rw [hv0_eq, hv1_eq, ← heq01 h hh] at this; exact ⟨⟨hh, this.1⟩, by tauto⟩
        · rintro ⟨⟨hh, hq⟩, hrem⟩; refine ⟨hh, (hfp3_of h hh 5 (hstep5 h hh)).2 ?_⟩
          rw [hv0_eq, hv1_eq]; exact ⟨hq, Or.inl hrem⟩
      have hhit := hashProb_and_rem_eq (U := Fin 6) (n := 2) (m := m) (K := 4)
        (probeElem 3) 0 (fun h ↦ P h ∧ h.quot 5 = h.quot 0) (fun h ↦ h.rem 0 0)
        (fun h r ↦ by simp only [HashFn.quot_updateRem, hP.hfut_r 3 le_rfl le_rfl 0 h r])
        (fun h r ↦ by rw [HashFn.rem_updateRem_of_ne_elem h (by decide)])
      rw [probeElem_3] at hhit
      have hdp : (dpStep3Hit (1 / (m : ℚ)) v0.val v1.val true : ℝ) =
          (1 / 2 : ℝ) * (1 / (m : ℝ)) := by
        simp only [dpStep3Hit, hz01.1, hz01.2, and_self, ↓reduceIte]; push_cast; ring
      rw [hset, hhit, hq5_eq, hdp]; ring
  · have hfp_ne_none : fp ≠ none := fun hn ↦ hz01 (hP.hfp_none.1 hn)
    obtain ⟨x, rfl⟩ := Option.ne_none_iff_exists'.1 hfp_ne_none
    obtain ⟨ix, _, hx_eq⟩ := hP.hfp_mem x rfl
    have hx0 : (0 : Fin 6) ≠ x := (hx_eq ▸ probeElem_ne_zero ix).symm
    have hx1 : (1 : Fin 6) ≠ x := (hx_eq ▸ probeElem_ne_one ix).symm
    have hstep_x : ∀ h, P h → step3Query h = x := fun h hh ↦ by simp [step3Query, hP.hfp h hh]
    have hprops : ∀ h, P h → h.quot x = h.quot 0 ∧
        (v1.val = 0 → h.rem x 0 ≠ h.rem 1 0) ∧ (v0.val = 0 → h.rem x 0 ≠ h.rem 0 0) := fun h hh ↦ by
      have hp := firstFPBefore_some_props h (hP.hquot01 h hh) le_rfl (hP.hfp h hh)
      rwa [hP.hsel0 h hh, hP.hsel1 h hh] at hp
    by_cases hz_one : v0.val = 0 ∨ v1.val = 0
    · have hdp : (dpStep3Hit (1 / (m : ℚ)) v0.val v1.val eq : ℝ) = 1 / (m : ℝ) := by
        simp only [dpStep3Hit, hz01, hz_one, ↓reduceIte]; push_cast; ring
      rw [hdp]
      rcases hz_one with hv0z | hv1z
      · have hv1pos : 1 ≤ v1.val := by omega
        have hv0_eq : v0 = 0 := Fin.ext hv0z
        have hset : {h | P h ∧ adaptiveAnswerAt h st0 firstFPAdversary 3 = true} =
            {h | P h ∧ h.rem x v1 = h.rem 1 v1} := by
          ext h; simp only [Set.mem_ofPred_eq]; constructor
          · rintro ⟨hh, hfp⟩; have := (hfp3_of h hh x (hstep_x h hh)).1 hfp
            rw [hv0_eq] at this; exact ⟨hh, this.2.resolve_left ((hprops h hh).2.2 hv0z)⟩
          · rintro ⟨hh, hr⟩
            exact ⟨hh, (hfp3_of h hh x (hstep_x h hh)).2 ⟨(hprops h hh).1, Or.inr hr⟩⟩
        rw [hset, hashProb_and_rem_eq x v1 P (fun h ↦ h.rem 1 v1) (hP.hfp_r x rfl v1 hv1pos)
          (fun h r ↦ by rw [HashFn.rem_updateRem_of_ne_elem h hx1])]; ring
      · have hv0pos : 1 ≤ v0.val := by omega
        have hv1_eq : v1 = 0 := Fin.ext hv1z
        have hset : {h | P h ∧ adaptiveAnswerAt h st0 firstFPAdversary 3 = true} =
            {h | P h ∧ h.rem x v0 = h.rem 0 v0} := by
          ext h; simp only [Set.mem_ofPred_eq]; constructor
          · rintro ⟨hh, hfp⟩; have := (hfp3_of h hh x (hstep_x h hh)).1 hfp
            rw [hv1_eq] at this; exact ⟨hh, this.2.resolve_right ((hprops h hh).2.1 hv1z)⟩
          · rintro ⟨hh, hr⟩
            exact ⟨hh, (hfp3_of h hh x (hstep_x h hh)).2 ⟨(hprops h hh).1, Or.inl hr⟩⟩
        rw [hset, hashProb_and_rem_eq x v0 P (fun h ↦ h.rem 0 v0) (hP.hfp_r x rfl v0 hv0pos)
          (fun h r ↦ by rw [HashFn.rem_updateRem_of_ne_elem h hx0])]; ring
    · have hv0pos : 1 ≤ v0.val := by omega
      have hv1pos : 1 ≤ v1.val := by omega
      by_cases hv_eq : v0 = v1
      · subst hv_eq; cases eq
        · have hne01 : ∀ h, P h → h.rem 0 v0 ≠ h.rem 1 v0 := fun h hh ↦ by
            simpa using hP.heq h hh rfl
          have hset : {h | P h ∧ adaptiveAnswerAt h st0 firstFPAdversary 3 = true} =
              {h | P h ∧ ¬ (h.rem x v0 ≠ h.rem 0 v0 ∧ h.rem x v0 ≠ h.rem 1 v0)} := by
            ext h; simp only [Set.mem_ofPred_eq]; constructor
            · rintro ⟨hh, hfp⟩; have := (hfp3_of h hh x (hstep_x h hh)).1 hfp; exact ⟨hh, by tauto⟩
            · rintro ⟨hh, hrem⟩
              exact ⟨hh, (hfp3_of h hh x (hstep_x h hh)).2 ⟨(hprops h hh).1, by tauto⟩⟩
          have hsplit := hashProb_split P
            (fun h ↦ h.rem x v0 ≠ h.rem 0 v0 ∧ h.rem x v0 ≠ h.rem 1 v0)
          have havoid := hashProb_and_rem_ne_two x v0 P (fun h ↦ h.rem 0 v0) (fun h ↦ h.rem 1 v0)
            (hP.hfp_r x rfl v0 hv0pos) (fun h r ↦ by rw [HashFn.rem_updateRem_of_ne_elem h hx0])
            (fun h r ↦ by rw [HashFn.rem_updateRem_of_ne_elem h hx1]) hne01
          rw [havoid] at hsplit
          have hdp : (dpStep3Hit (1 / (m : ℚ)) v0.val v0.val false : ℝ) = 2 * (1 / (m : ℝ)) := by
            simp only [dpStep3Hit, hz01, hz_one, ↓reduceIte, Bool.false_eq_true]; push_cast; ring
          have hsub : hashProb {h | P h ∧ ¬ (h.rem x v0 ≠ h.rem 0 v0 ∧ h.rem x v0 ≠ h.rem 1 v0)} =
              hashProb {h | P h} - (1 - 2 / (m : ℝ)) * hashProb {h | P h} := by linarith
          rw [hset, hdp, hsub]; ring
        · have heq01 : ∀ h, P h → h.rem 0 v0 = h.rem 1 v0 := fun h hh ↦ by
            simpa using hP.heq h hh rfl
          have hset : {h | P h ∧ adaptiveAnswerAt h st0 firstFPAdversary 3 = true} =
              {h | P h ∧ h.rem x v0 = h.rem 0 v0} := by
            ext h; simp only [Set.mem_ofPred_eq]; constructor
            · rintro ⟨hh, hfp⟩; have := (hfp3_of h hh x (hstep_x h hh)).1 hfp
              rw [← heq01 h hh] at this; exact ⟨hh, by tauto⟩
            · rintro ⟨hh, hr⟩
              exact ⟨hh, (hfp3_of h hh x (hstep_x h hh)).2 ⟨(hprops h hh).1, Or.inl hr⟩⟩
          have hdp : (dpStep3Hit (1 / (m : ℚ)) v0.val v0.val true : ℝ) = 1 / (m : ℝ) := by
            simp only [dpStep3Hit, hz01, hz_one, ↓reduceIte]; push_cast; ring
          rw [hset, hdp, hashProb_and_rem_eq x v0 P (fun h ↦ h.rem 0 v0) (hP.hfp_r x rfl v0 hv0pos)
            (fun h r ↦ by rw [HashFn.rem_updateRem_of_ne_elem h hx0])]; ring
      · have hv_val_ne : v0.val ≠ v1.val := fun hv ↦ hv_eq (Fin.ext hv)
        have hset : {h | P h ∧ adaptiveAnswerAt h st0 firstFPAdversary 3 = true} =
            {h | P h ∧ ¬ (h.rem x v0 ≠ h.rem 0 v0 ∧ h.rem x v1 ≠ h.rem 1 v1)} := by
          ext h; simp only [Set.mem_ofPred_eq]; constructor
          · rintro ⟨hh, hfp⟩; have := (hfp3_of h hh x (hstep_x h hh)).1 hfp; exact ⟨hh, by tauto⟩
          · rintro ⟨hh, hrem⟩
            exact ⟨hh, (hfp3_of h hh x (hstep_x h hh)).2 ⟨(hprops h hh).1, by tauto⟩⟩
        have hsplit := hashProb_split P (fun h ↦ h.rem x v0 ≠ h.rem 0 v0 ∧ h.rem x v1 ≠ h.rem 1 v1)
        have havoid2 : hashProb {h | P h ∧ h.rem x v0 ≠ h.rem 0 v0 ∧ h.rem x v1 ≠ h.rem 1 v1} =
            (1 - 1 / (m : ℝ)) * hashProb {h | P h ∧ h.rem x v0 ≠ h.rem 0 v0} := by
          have h := hashProb_and_rem_ne x v1 (fun h ↦ P h ∧ h.rem x v0 ≠ h.rem 0 v0)
            (fun h ↦ h.rem 1 v1)
            (fun h r ↦ by simp only [hP.hfp_r x rfl v1 hv1pos,
              HashFn.rem_updateRem_of_ne_level h x hv_eq, HashFn.rem_updateRem_of_ne_elem h hx0])
            (fun h r ↦ by rw [HashFn.rem_updateRem_of_ne_elem h hx1])
          simpa [and_assoc] using h
        have havoid1 : hashProb {h | P h ∧ h.rem x v0 ≠ h.rem 0 v0} =
            (1 - 1 / (m : ℝ)) * hashProb {h | P h} :=
          hashProb_and_rem_ne x v0 P (fun h ↦ h.rem 0 v0) (hP.hfp_r x rfl v0 hv0pos)
            (fun h r ↦ by rw [HashFn.rem_updateRem_of_ne_elem h hx0])
        rw [havoid2, havoid1] at hsplit
        have hdp : (dpStep3Hit (1 / (m : ℚ)) v0.val v1.val eq : ℝ) =
            2 * (1 / (m : ℝ)) - (1 / (m : ℝ)) * (1 / (m : ℝ)) := by
          simp only [dpStep3Hit, hz01, hz_one, hv_val_ne, ↓reduceIte]; push_cast; ring
        have hsub : hashProb {h | P h ∧ ¬ (h.rem x v0 ≠ h.rem 0 v0 ∧ h.rem x v1 ≠ h.rem 1 v1)} =
            hashProb {h | P h} - (1 - 1 / (m : ℝ)) * ((1 - 1 / (m : ℝ)) * hashProb {h | P h}) := by
          linarith
        rw [hset, hdp, hsub]; ring

/-- Unified invariance bundler for any step-`t` branch `Q h := P h ∧ h.quot x = h.quot 0 ∧ C (...)`
depending only on `h.rem x v0`, `h.rem 0 v0`, `h.rem x v1`, `h.rem 1 v1`. -/
private structure StepInvariance {m : ℕ} (t : ℕ) (v0 v1 : Fin 4) (fp : Option (Fin 6))
    (Q : HashFn (Fin 6) 2 m 4 → Prop) : Prop where
  hfq : ∀ j, t + 1 ≤ j → j ≤ 3 → ∀ h q, Q (h.updateQuot (probeElem j) q) ↔ Q h
  hfr : ∀ j, t + 1 ≤ j → j ≤ 3 → ∀ k h v, Q (h.updateRem (probeElem j) k v) ↔ Q h
  hfp_same : ∀ y, fp = some y → ∀ k : Fin 4, 1 ≤ k.val → ∀ h v, Q (h.updateRem y k v) ↔ Q h
  hfp_hit : ∀ y, fp.or (some (probeElem t)) = some y →
    ∀ k : Fin 4, 1 ≤ k.val → ∀ h v, Q (h.updateRem y k v) ↔ Q h
  h0r : ∀ k : Fin 4, v0.val < k.val → ∀ h v, Q (h.updateRem 0 k v) ↔ Q h
  h1r : ∀ k : Fin 4, v1.val < k.val → ∀ h v, Q (h.updateRem 1 k v) ↔ Q h

private theorem stepInvariance_of_rem {m : ℕ} {t : ℕ} (ht : t < 3) {v0 v1 : Fin 4} {eq : Bool}
    {fp : Option (Fin 6)} {P : HashFn (Fin 6) 2 m 4 → Prop} (hP : ValidPrefix t v0 v1 eq fp P)
    (C : Fin m → Fin m → Fin m → Fin m → Prop) :
    StepInvariance t v0 v1 fp (fun h ↦ (P h ∧ h.quot (probeElem t) = h.quot 0) ∧
      C (h.rem (probeElem t) v0) (h.rem 0 v0) (h.rem (probeElem t) v1) (h.rem 1 v1)) := by
  have hx0 : (0 : Fin 6) ≠ probeElem t := (probeElem_ne_zero t).symm
  have hx1 : (1 : Fin 6) ≠ probeElem t := (probeElem_ne_one t).symm
  have hqne : ∀ j, t + 1 ≤ j → j ≤ 3 → probeElem j ≠ probeElem t := fun j hj1 hj2 ↦
    (probeElem_ne_of_lt (by omega) hj2).symm
  have hfp_same : ∀ y, fp = some y → ∀ k : Fin 4, 1 ≤ k.val → ∀ h v,
      ((P (h.updateRem y k v) ∧
        (h.updateRem y k v).quot (probeElem t) = (h.updateRem y k v).quot 0) ∧
        C ((h.updateRem y k v).rem (probeElem t) v0) ((h.updateRem y k v).rem 0 v0)
          ((h.updateRem y k v).rem (probeElem t) v1) ((h.updateRem y k v).rem 1 v1)) ↔
      ((P h ∧ h.quot (probeElem t) = h.quot 0) ∧
        C (h.rem (probeElem t) v0) (h.rem 0 v0) (h.rem (probeElem t) v1) (h.rem 1 v1)) := by
    intro y hfy k hk h v
    obtain ⟨i, hi, rfl⟩ := hP.hfp_mem y hfy
    have hix : probeElem i ≠ probeElem t := probeElem_ne_of_lt hi (by omega)
    simp only [hP.hfp_r _ hfy k hk h v, HashFn.quot_updateRem,
      HashFn.rem_updateRem_of_ne_elem h hix.symm,
      HashFn.rem_updateRem_of_ne_elem h (probeElem_ne_zero i).symm,
      HashFn.rem_updateRem_of_ne_elem h (probeElem_ne_one i).symm]
  refine ⟨?_, ?_, hfp_same, ?_, ?_, ?_⟩
  · intro j hj1 hj2 h q
    simp only [hP.hfut_q j (by omega) hj2 h q, HashFn.rem_updateQuot,
      HashFn.quot_updateQuot_of_ne h (hqne j hj1 hj2).symm,
      HashFn.quot_updateQuot_of_ne h (probeElem_ne_zero j).symm]
  · intro j hj1 hj2 k h v
    simp only [hP.hfut_r j (by omega) hj2 k h v, HashFn.quot_updateRem,
      HashFn.rem_updateRem_of_ne_elem h (hqne j hj1 hj2).symm,
      HashFn.rem_updateRem_of_ne_elem h (probeElem_ne_zero j).symm,
      HashFn.rem_updateRem_of_ne_elem h (probeElem_ne_one j).symm]
  · intro y hfy k hk h v
    cases hfp_c : fp with
    | some z =>
      simp only [hfp_c, Option.some_or, Option.some.injEq] at hfy; subst hfy
      exact hfp_same z hfp_c k hk h v
    | none =>
      simp only [hfp_c, Option.none_or, Option.some.injEq] at hfy; subst hfy
      have hv01 := hP.hfp_none.1 hfp_c
      have hk0 : v0 ≠ k := fun heq ↦ by subst heq; omega
      have hk1 : v1 ≠ k := fun heq ↦ by subst heq; omega
      simp only [hP.hfut_r t le_rfl (by omega) k h v, HashFn.quot_updateRem,
        HashFn.rem_updateRem_of_ne_level h (probeElem t) hk0,
        HashFn.rem_updateRem_of_ne_level h (probeElem t) hk1,
        HashFn.rem_updateRem_of_ne_elem h hx0, HashFn.rem_updateRem_of_ne_elem h hx1]
  · intro k hk h v
    have hkv0 : v0 ≠ k := fun heq ↦ by subst heq; omega
    simp only [hP.h0_r k hk h v, HashFn.quot_updateRem,
      HashFn.rem_updateRem_of_ne_level h 0 hkv0, HashFn.rem_updateRem_of_ne_elem h hx0.symm,
      HashFn.rem_updateRem_of_ne_elem h (by decide : (1 : Fin 6) ≠ 0)]
  · intro k hk h v
    have hkv1 : v1 ≠ k := fun heq ↦ by subst heq; omega
    simp only [hP.h1_r k hk h v, HashFn.quot_updateRem,
      HashFn.rem_updateRem_of_ne_level h 1 hkv1, HashFn.rem_updateRem_of_ne_elem h hx1.symm,
      HashFn.rem_updateRem_of_ne_elem h (by decide : (0 : Fin 6) ≠ 1)]

private theorem apply_toState {m : ℕ} [NeZero m] {r t : ℕ}
    (ih : ∀ (v0 v1 : Fin 4) (eq : Bool) (fp : Option (Fin 6)) (Q : HashFn (Fin 6) 2 m 4 → Prop),
      ValidPrefix (t + 1) v0 v1 eq fp Q →
      hashProb {h | Q h ∧ adaptiveAnswerAt h st0 firstFPAdversary 3 = true} =
        hashProb {h | Q h} * (dpVal (1 / (m : ℚ)) r v0.val v1.val eq : ℝ))
    (a b : Fin 4) (fp : Option (Fin 6)) (Q : HashFn (Fin 6) 2 m 4 → Prop)
    (ht : t + 1 ≤ 3) (ha : a.val ≤ t + 1) (hb : b.val ≤ t + 1)
    (hfpn : fp = none ↔ a.val = 0 ∧ b.val = 0)
    (hq01 : ∀ h, Q h → h.quot 0 = h.quot 1)
    (hs0 : ∀ h, Q h → (stAt h (t + 1)).selector 0 = a.val)
    (hs1 : ∀ h, Q h → (stAt h (t + 1)).selector 1 = b.val)
    (hfp : ∀ h, Q h → firstFPBefore h (t + 1) = fp)
    (hfpm : ∀ x, fp = some x → ∃ i < t + 1, x = probeElem i)
    (hfq : ∀ j, t + 1 ≤ j → j ≤ 3 → ∀ h q, Q (h.updateQuot (probeElem j) q) ↔ Q h)
    (hfr : ∀ j, t + 1 ≤ j → j ≤ 3 → ∀ k h v, Q (h.updateRem (probeElem j) k v) ↔ Q h)
    (hfpr : ∀ x, fp = some x → ∀ k : Fin 4, 1 ≤ k.val → ∀ h v, Q (h.updateRem x k v) ↔ Q h)
    (h0r : ∀ k : Fin 4, a.val < k.val → ∀ h v, Q (h.updateRem 0 k v) ↔ Q h)
    (h1r : ∀ k : Fin 4, b.val < k.val → ∀ h v, Q (h.updateRem 1 k v) ↔ Q h)
    (hfresheq : a = b →
      (∀ h v, Q (h.updateRem 0 a v) ↔ Q h) ∨ (∀ h v, Q (h.updateRem 1 b v) ↔ Q h)) :
    hashProb {h | Q h ∧ adaptiveAnswerAt h st0 firstFPAdversary 3 = true} =
      hashProb {h | Q h} *
        (if a.val = b.val then
          ((1 / (m : ℚ) : ℚ) : ℝ) * (dpVal (1 / (m : ℚ)) r a.val b.val true : ℝ) +
          (1 - ((1 / (m : ℚ) : ℚ) : ℝ)) * (dpVal (1 / (m : ℚ)) r a.val b.val false : ℝ)
        else (dpVal (1 / (m : ℚ)) r a.val b.val false : ℝ)) := by
  by_cases hab : a = b
  · subst hab
    have hmk : ∀ (bval : Bool) (R : HashFn (Fin 6) 2 m 4 → Prop),
        (∀ h, R h ↔ Q h ∧ decide (h.rem 0 a = h.rem 1 a) = bval) →
        ValidPrefix (t + 1) a a bval fp R := by
      intro bval R hR
      refine ⟨ht, ha, hb, hfpn, fun h hh ↦ hq01 h ((hR h).1 hh).1,
        fun h hh ↦ hs0 h ((hR h).1 hh).1, fun h hh ↦ hs1 h ((hR h).1 hh).1,
        fun h hh _ ↦ ((hR h).1 hh).2, fun h hh ↦ hfp h ((hR h).1 hh).1, hfpm,
        ?_, ?_, ?_, ?_, ?_⟩
      · intro j hj1 hj2 h q; simp only [hR, HashFn.rem_updateQuot, hfq j hj1 hj2 h q]
      · intro j hj1 hj2 k h v
        simp only [hR, hfr j hj1 hj2 k h v,
          HashFn.rem_updateRem_of_ne_elem h (probeElem_ne_zero j).symm,
          HashFn.rem_updateRem_of_ne_elem h (probeElem_ne_one j).symm]
      · intro x hfx k hk h v
        obtain ⟨i, _, rfl⟩ := hfpm x hfx
        simp only [hR, hfpr _ hfx k hk h v,
          HashFn.rem_updateRem_of_ne_elem h (probeElem_ne_zero i).symm,
          HashFn.rem_updateRem_of_ne_elem h (probeElem_ne_one i).symm]
      · intro k hk h v
        have hka : a ≠ k := fun h' ↦ by subst h'; omega
        simp only [hR, h0r k hk h v, HashFn.rem_updateRem_of_ne_level h 0 hka,
          HashFn.rem_updateRem_of_ne_elem h (by decide : (1 : Fin 6) ≠ 0)]
      · intro k hk h v
        have hka : a ≠ k := fun h' ↦ by subst h'; omega
        simp only [hR, h1r k hk h v, HashFn.rem_updateRem_of_ne_level h 1 hka,
          HashFn.rem_updateRem_of_ne_elem h (by decide : (0 : Fin 6) ≠ 1)]
    have hT := ih a a true fp (fun h ↦ Q h ∧ h.rem 0 a = h.rem 1 a) (hmk true _ fun _ ↦ by simp)
    have hF := ih a a false fp (fun h ↦ Q h ∧ h.rem 0 a ≠ h.rem 1 a) (hmk false _ fun _ ↦ by simp)
    have hpT : hashProb {h | Q h ∧ h.rem 0 a = h.rem 1 a} = (1 / (m : ℝ)) * hashProb {h | Q h} := by
      rcases hfresheq rfl with hf0 | hf1
      · exact hashProb_and_rem_eq 0 a Q (fun h ↦ h.rem 1 a) hf0
          (fun h v ↦ by rw [HashFn.rem_updateRem_of_ne_elem h (by decide)])
      · have h := hashProb_and_rem_eq 1 a Q (fun h ↦ h.rem 0 a) hf1
          (fun h v ↦ by rw [HashFn.rem_updateRem_of_ne_elem h (by decide)])
        have hs : {h : HashFn (Fin 6) 2 m 4 | Q h ∧ h.rem 0 a = h.rem 1 a} =
            {h : HashFn (Fin 6) 2 m 4 | Q h ∧ h.rem 1 a = h.rem 0 a} := by
          ext h; simp only [Set.mem_ofPred_eq, eq_comm]
        rw [hs, h]
    have hpF : hashProb {h | Q h ∧ ¬ h.rem 0 a = h.rem 1 a} =
        (1 - 1 / (m : ℝ)) * hashProb {h | Q h} := by
      have hsp := hashProb_split Q (fun h ↦ h.rem 0 a = h.rem 1 a)
      have hsub : hashProb {h | Q h ∧ ¬ h.rem 0 a = h.rem 1 a} =
          hashProb {h | Q h} - (1 / (m : ℝ)) * hashProb {h | Q h} := by linarith
      rw [hsub]; ring
    rw [hashProb_split_swap Q (fun h ↦ adaptiveAnswerAt h st0 firstFPAdversary 3 = true)
      (fun h ↦ h.rem 0 a = h.rem 1 a), hT]
    have hF' : hashProb {h | (Q h ∧ ¬ h.rem 0 a = h.rem 1 a) ∧
        adaptiveAnswerAt h st0 firstFPAdversary 3 = true} =
        hashProb {h | Q h ∧ ¬ h.rem 0 a = h.rem 1 a} *
          (dpVal (1 / (m : ℚ)) r a.val a.val false : ℝ) := hF
    rw [hF', hpT, hpF]; simp only [↓reduceIte]; push_cast; ring
  · have hne : a.val ≠ b.val := fun hv ↦ hab (Fin.ext hv)
    simpa [hne] using ih a b false fp Q ⟨ht, ha, hb, hfpn, hq01, hs0, hs1,
      fun _ _ h ↦ absurd h hab, hfp, hfpm, hfq, hfr, hfpr, h0r, h1r⟩

/-! ### Three Clean Step Lemmas for `dpVal_backward` -/

private theorem step_next_selectors {m : ℕ} {t : ℕ} (ht : t < 3) {v0 v1 : Fin 4} {eq : Bool}
    {fp : Option (Fin 6)} {P : HashFn (Fin 6) 2 m 4 → Prop} (hP : ValidPrefix t v0 v1 eq fp P)
    {h : HashFn (Fin 6) 2 m 4} (hh : P h) :
    ((stAt h (t + 1)).selector 0 =
      if h.quot (probeElem t) = h.quot 0 ∧ h.rem (probeElem t) v0 = h.rem 0 v0
      then v0.val + 1 else v0.val) ∧
    ((stAt h (t + 1)).selector 1 =
      if h.quot (probeElem t) = h.quot 0 ∧ h.rem (probeElem t) v1 = h.rem 1 v1
      then v1.val + 1 else v1.val) ∧
    (queryBool h (stAt h t) (probeElem t) = true ↔
      h.quot (probeElem t) = h.quot 0 ∧
      (h.rem (probeElem t) v0 = h.rem 0 v0 ∨ h.rem (probeElem t) v1 = h.rem 1 v1)) := by
  have hc0 : HardCollision h (stAt h t) (probeElem t) 0 ↔
      h.quot (probeElem t) = h.quot 0 ∧ h.rem (probeElem t) v0 = h.rem 0 v0 := by
    rw [hardCollision_of_stAt_iff h (by omega) _ (by decide)]
    have hf : (⟨(stAt h t).selector 0,
        lt_of_le_of_lt (selector_stAt_le h t 0) (by omega)⟩ : Fin 4) = v0 := Fin.ext (hP.hsel0 h hh)
    simp only [hf]
  have hc1 : HardCollision h (stAt h t) (probeElem t) 1 ↔
      h.quot (probeElem t) = h.quot 0 ∧ h.rem (probeElem t) v1 = h.rem 1 v1 := by
    rw [hardCollision_of_stAt_iff h (by omega) _ (by decide)]
    have hf : (⟨(stAt h t).selector 1,
        lt_of_le_of_lt (selector_stAt_le h t 1) (by omega)⟩ : Fin 4) = v1 := Fin.ext (hP.hsel1 h hh)
    rw [hP.hquot01 h hh]; simp only [hf]
  refine ⟨?_, ?_, ?_⟩
  · simp only [stAt]
    rw [selector_adapt_of_notMem h (stAt h t) (by rw [active_stAt]; exact probeElem_notMem_pair t),
      hP.hsel0 h hh]
    by_cases h' : HardCollision h (stAt h t) (probeElem t) 0
    · simp [h', hc0.1 h']
    · simp [h', mt hc0.2 h']
  · simp only [stAt]
    rw [selector_adapt_of_notMem h (stAt h t) (by rw [active_stAt]; exact probeElem_notMem_pair t),
      hP.hsel1 h hh]
    by_cases h' : HardCollision h (stAt h t) (probeElem t) 1
    · simp [h', hc1.1 h']
    · simp [h', mt hc1.2 h']
  · rw [queryBool_pair_iff h (active_stAt h t), hc0, hc1]; tauto

private theorem fpHit_mem_of {t : ℕ} {fp : Option (Fin 6)}
    (hm : ∀ x, fp = some x → ∃ i < t, x = probeElem i) {y : Fin 6}
    (hfy : fp.or (some (probeElem t)) = some y) : ∃ i < t + 1, y = probeElem i := by
  cases hfp_c : fp with
  | some z =>
    simp only [hfp_c, Option.some_or, Option.some.injEq] at hfy; subst hfy
    obtain ⟨i, hi, rfl⟩ := hm z hfp_c; exact ⟨i, by omega, rfl⟩
  | none =>
    simp only [hfp_c, Option.none_or, Option.some.injEq] at hfy; subst hfy; exact ⟨t, by omega, rfl⟩

private theorem firstFPBefore_succ_hit {m : ℕ} {t : ℕ} (ht : t < 3) {v0 v1 : Fin 4} {eq : Bool}
    {fp : Option (Fin 6)} {P : HashFn (Fin 6) 2 m 4 → Prop} (hP : ValidPrefix t v0 v1 eq fp P)
    {h : HashFn (Fin 6) 2 m 4} (hh : P h) (hq : h.quot (probeElem t) = h.quot 0)
    (hr : h.rem (probeElem t) v0 = h.rem 0 v0 ∨ h.rem (probeElem t) v1 = h.rem 1 v1) :
    firstFPBefore h (t + 1) = fp.or (some (probeElem t)) := by
  simp only [firstFPBefore, hP.hfp h hh]
  cases fp with | some _ => rfl | none =>
    simp [(step_next_selectors ht hP hh).2.2.2 ⟨hq, hr⟩]

private theorem firstFPBefore_succ_miss {m : ℕ} {t : ℕ} (ht : t < 3) {v0 v1 : Fin 4} {eq : Bool}
    {fp : Option (Fin 6)} {P : HashFn (Fin 6) 2 m 4 → Prop} (hP : ValidPrefix t v0 v1 eq fp P)
    {h : HashFn (Fin 6) 2 m 4} (hh : P h)
    (hno : ¬ (h.quot (probeElem t) = h.quot 0 ∧
      (h.rem (probeElem t) v0 = h.rem 0 v0 ∨ h.rem (probeElem t) v1 = h.rem 1 v1))) :
    firstFPBefore h (t + 1) = fp := by
  simp only [firstFPBefore, hP.hfp h hh]
  cases fp with | some _ => rfl | none =>
    have hqb : queryBool h (stAt h t) (probeElem t) = false :=
      Bool.eq_false_iff.2 fun ht' ↦ hno ((step_next_selectors ht hP hh).2.2.1 ht')
    simp [hqb]

private theorem dpVal_step_eq_false {m : ℕ} [NeZero m] {r t : ℕ} (ht : t < 3)
    (ih : ∀ (v0 v1 : Fin 4) (eq : Bool) (fp : Option (Fin 6)) (Q : HashFn (Fin 6) 2 m 4 → Prop),
      ValidPrefix (t + 1) v0 v1 eq fp Q →
      hashProb {h | Q h ∧ adaptiveAnswerAt h st0 firstFPAdversary 3 = true} =
        hashProb {h | Q h} * (dpVal (1 / (m : ℚ)) r v0.val v1.val eq : ℝ))
    (v0 : Fin 4) (fp : Option (Fin 6)) (P : HashFn (Fin 6) 2 m 4 → Prop)
    (hP : ValidPrefix t v0 v0 false fp P) :
    let Pq := fun h : HashFn (Fin 6) 2 m 4 ↦ P h ∧ h.quot (probeElem t) = h.quot 0
    hashProb {h | Pq h ∧ adaptiveAnswerAt h st0 firstFPAdversary 3 = true} =
      hashProb {h | Pq h} *
        ((1 / (m : ℝ)) * (dpVal (1 / (m : ℚ)) r (v0.val + 1) v0.val false : ℝ) +
         (1 / (m : ℝ)) * (dpVal (1 / (m : ℚ)) r v0.val (v0.val + 1) false : ℝ) +
         (1 - 2 * (1 / (m : ℝ))) * (dpVal (1 / (m : ℚ)) r v0.val v0.val false : ℝ)) := by
  intro Pq
  have hx0 : (0 : Fin 6) ≠ probeElem t := (probeElem_ne_zero t).symm
  have hx1 : (1 : Fin 6) ≠ probeElem t := (probeElem_ne_one t).symm
  have hv0_le : v0.val ≤ t := hP.hv0
  let v0' : Fin 4 := ⟨v0.val + 1, by omega⟩
  let fpHit : Option (Fin 6) := fp.or (some (probeElem t))
  have hfpHit_ne : fpHit ≠ none := by cases fp <;> simp [fpHit]
  have hne01 : ∀ h, Pq h → h.rem 0 v0 ≠ h.rem 1 v0 := fun h hh ↦ by simpa using hP.heq h hh.1 rfl
  have hPq_xr : ∀ h v, Pq (h.updateRem (probeElem t) v0 v) ↔ Pq h := fun h v ↦ by
    simp only [Pq, HashFn.quot_updateRem, hP.hfut_r t le_rfl (by omega) v0 h v]
  let Q0 := fun h ↦ Pq h ∧ h.rem (probeElem t) v0 = h.rem 0 v0
  let Q1 := fun h ↦ Pq h ∧ h.rem (probeElem t) v0 = h.rem 1 v0
  let Qn := fun h ↦ Pq h ∧ h.rem (probeElem t) v0 ≠ h.rem 0 v0 ∧ h.rem (probeElem t) v0 ≠ h.rem 1 v0
  have hI0 := stepInvariance_of_rem ht hP (fun a b _ _ ↦ a = b)
  have hI1 := stepInvariance_of_rem ht hP (fun _ _ c d ↦ c = d)
  have hIn := stepInvariance_of_rem ht hP (fun a b c d ↦ a ≠ b ∧ c ≠ d)
  have hQ0_v : ValidPrefix (t + 1) v0' v0 false fpHit Q0 :=
    ⟨by omega, by dsimp [v0']; omega, by omega, by simp [hfpHit_ne, v0'],
      fun h hh ↦ hP.hquot01 h hh.1.1,
      fun h hh ↦ by rw [(step_next_selectors ht hP hh.1.1).1]; simp [hh.1.2, hh.2, v0'],
      fun h hh ↦ by
        rw [(step_next_selectors ht hP hh.1.1).2.1]
        have hne : h.rem (probeElem t) v0 ≠ h.rem 1 v0 := hh.2 ▸ hne01 h hh.1; simp [hh.1.2, hne],
      fun _ _ h ↦ absurd (congrArg Fin.val h) (by dsimp [v0']; omega),
      fun h hh ↦ firstFPBefore_succ_hit ht hP hh.1.1 hh.1.2 (Or.inl hh.2),
      fun _ ↦ fpHit_mem_of hP.hfp_mem, hI0.hfq, hI0.hfr, hI0.hfp_hit,
      fun k hk ↦ hI0.h0r k (by dsimp [v0'] at hk; omega), hI0.h1r⟩
  have hQ1_v : ValidPrefix (t + 1) v0 v0' false fpHit Q1 :=
    ⟨by omega, by omega, by dsimp [v0']; omega, by simp [hfpHit_ne, v0'],
      fun h hh ↦ hP.hquot01 h hh.1.1,
      fun h hh ↦ by
        rw [(step_next_selectors ht hP hh.1.1).1]
        have hne : h.rem (probeElem t) v0 ≠ h.rem 0 v0 := hh.2 ▸ (hne01 h hh.1).symm
        simp [hh.1.2, hne],
      fun h hh ↦ by rw [(step_next_selectors ht hP hh.1.1).2.1]; simp [hh.1.2, hh.2, v0'],
      fun _ _ h ↦ absurd (congrArg Fin.val h) (by dsimp [v0']; omega),
      fun h hh ↦ firstFPBefore_succ_hit ht hP hh.1.1 hh.1.2 (Or.inr hh.2),
      fun _ ↦ fpHit_mem_of hP.hfp_mem, hI1.hfq, hI1.hfr, hI1.hfp_hit, hI1.h0r,
      fun k hk ↦ hI1.h1r k (by dsimp [v0'] at hk; omega)⟩
  have hQn_v : ValidPrefix (t + 1) v0 v0 false fp Qn :=
    ⟨by omega, by omega, by omega, hP.hfp_none, fun h hh ↦ hP.hquot01 h hh.1.1,
      fun h hh ↦ by rw [(step_next_selectors ht hP hh.1.1).1]; simp [hh.2.1],
      fun h hh ↦ by rw [(step_next_selectors ht hP hh.1.1).2.1]; simp [hh.2.2],
      fun h hh _ ↦ hP.heq h hh.1.1 rfl,
      fun h hh ↦ firstFPBefore_succ_miss ht hP hh.1.1 (by tauto),
      fun y hy ↦ by obtain ⟨i, hi, rfl⟩ := hP.hfp_mem y hy; exact ⟨i, by omega, rfl⟩,
      hIn.hfq, hIn.hfr, hIn.hfp_same, hIn.h0r, hIn.h1r⟩
  have h0_p := hashProb_and_rem_eq (probeElem t) v0 Pq (fun h ↦ h.rem 0 v0) hPq_xr
    (fun h v ↦ by rw [HashFn.rem_updateRem_of_ne_elem h hx0])
  have h1_p := hashProb_and_rem_eq (probeElem t) v0 Pq (fun h ↦ h.rem 1 v0) hPq_xr
    (fun h v ↦ by rw [HashFn.rem_updateRem_of_ne_elem h hx1])
  have hn_p := hashProb_and_rem_ne_two (probeElem t) v0 Pq (fun h ↦ h.rem 0 v0) (fun h ↦ h.rem 1 v0)
    hPq_xr (fun h v ↦ by rw [HashFn.rem_updateRem_of_ne_elem h hx0])
    (fun h v ↦ by rw [HashFn.rem_updateRem_of_ne_elem h hx1]) hne01
  rw [hashProb_split_three_swap Pq (fun h ↦ adaptiveAnswerAt h st0 firstFPAdversary 3 = true)
    (fun h ↦ h.rem (probeElem t) v0 = h.rem 0 v0) (fun h ↦ h.rem (probeElem t) v0 = h.rem 1 v0)
    (fun h ↦ h.rem (probeElem t) v0 ≠ h.rem 0 v0 ∧ h.rem (probeElem t) v0 ≠ h.rem 1 v0)
    (fun _ _ ↦ by tauto) (fun h hh h0 h1 ↦ hne01 h hh (h0.symm.trans h1))
    (fun _ _ h0 hn ↦ hn.1 h0) (fun _ _ h1 hn ↦ hn.2 h1),
    ih v0' v0 false fpHit Q0 hQ0_v, ih v0 v0' false fpHit Q1 hQ1_v,
    ih v0 v0 false fp Qn hQn_v, h0_p, h1_p, hn_p]
  dsimp only [v0']; ring

private theorem dpVal_step_eq_true {m : ℕ} [NeZero m] {r t : ℕ} (ht : t < 3)
    (ih : ∀ (v0 v1 : Fin 4) (eq : Bool) (fp : Option (Fin 6)) (Q : HashFn (Fin 6) 2 m 4 → Prop),
      ValidPrefix (t + 1) v0 v1 eq fp Q →
      hashProb {h | Q h ∧ adaptiveAnswerAt h st0 firstFPAdversary 3 = true} =
        hashProb {h | Q h} * (dpVal (1 / (m : ℚ)) r v0.val v1.val eq : ℝ))
    (v0 : Fin 4) (fp : Option (Fin 6)) (P : HashFn (Fin 6) 2 m 4 → Prop)
    (hP : ValidPrefix t v0 v0 true fp P) :
    let Pq := fun h : HashFn (Fin 6) 2 m 4 ↦ P h ∧ h.quot (probeElem t) = h.quot 0
    hashProb {h | Pq h ∧ adaptiveAnswerAt h st0 firstFPAdversary 3 = true} =
      hashProb {h | Pq h} *
        ((1 / (m : ℝ)) *
          ((1 / (m : ℝ)) * (dpVal (1 / (m : ℚ)) r (v0.val + 1) (v0.val + 1) true : ℝ) +
           (1 - 1 / (m : ℝ)) * (dpVal (1 / (m : ℚ)) r (v0.val + 1) (v0.val + 1) false : ℝ)) +
         (1 - 1 / (m : ℝ)) * (dpVal (1 / (m : ℚ)) r v0.val v0.val true : ℝ)) := by
  intro Pq
  have hx0 : (0 : Fin 6) ≠ probeElem t := (probeElem_ne_zero t).symm
  have hv0_le : v0.val ≤ t := hP.hv0
  let v0' : Fin 4 := ⟨v0.val + 1, by omega⟩
  let fpHit : Option (Fin 6) := fp.or (some (probeElem t))
  have hfpHit_ne : fpHit ≠ none := by cases fp <;> simp [fpHit]
  have heq01 : ∀ h, Pq h → h.rem 0 v0 = h.rem 1 v0 := fun h hh ↦ by simpa using hP.heq h hh.1 rfl
  have hPq_xr : ∀ h v, Pq (h.updateRem (probeElem t) v0 v) ↔ Pq h := fun h v ↦ by
    simp only [Pq, HashFn.quot_updateRem, hP.hfut_r t le_rfl (by omega) v0 h v]
  let Qhit := fun h ↦ Pq h ∧ h.rem (probeElem t) v0 = h.rem 0 v0
  let Qmiss := fun h ↦ Pq h ∧ h.rem (probeElem t) v0 ≠ h.rem 0 v0
  have hIh := stepInvariance_of_rem ht hP (fun a b _ _ ↦ a = b)
  have hIm := stepInvariance_of_rem ht hP (fun a b _ _ ↦ a ≠ b)
  have hhit_fp := apply_toState ih v0' v0' fpHit Qhit
    (by omega) (by dsimp [v0']; omega) (by dsimp [v0']; omega) (by simp [hfpHit_ne, v0'])
    (fun h hh ↦ hP.hquot01 h hh.1.1)
    (fun h hh ↦ by rw [(step_next_selectors ht hP hh.1.1).1]; simp [hh.1.2, hh.2, v0'])
    (fun h hh ↦ by
      rw [(step_next_selectors ht hP hh.1.1).2.1, ← heq01 h hh.1]; simp [hh.1.2, hh.2, v0'])
    (fun h hh ↦ firstFPBefore_succ_hit ht hP hh.1.1 hh.1.2 (Or.inl hh.2))
    (fun _ ↦ fpHit_mem_of hP.hfp_mem) hIh.hfq hIh.hfr hIh.hfp_hit
    (fun k hk ↦ hIh.h0r k (by dsimp [v0'] at hk; omega))
    (fun k hk ↦ hIh.h1r k (by dsimp [v0'] at hk; omega))
    (fun _ ↦ Or.inl (hIh.h0r v0' (by dsimp [v0']; omega)))
  have hmiss_v : ValidPrefix (t + 1) v0 v0 true fp Qmiss :=
    ⟨by omega, by omega, by omega, hP.hfp_none, fun h hh ↦ hP.hquot01 h hh.1.1,
      fun h hh ↦ by rw [(step_next_selectors ht hP hh.1.1).1]; simp [hh.2],
      fun h hh ↦ by rw [(step_next_selectors ht hP hh.1.1).2.1, ← heq01 h hh.1]; simp [hh.2],
      fun h hh _ ↦ hP.heq h hh.1.1 rfl,
      fun h hh ↦ firstFPBefore_succ_miss ht hP hh.1.1 (fun ⟨_, hor⟩ ↦
        hor.elim hh.2 (fun h1 ↦ hh.2 (h1.trans (heq01 h hh.1).symm))),
      fun y hy ↦ by obtain ⟨i, hi, rfl⟩ := hP.hfp_mem y hy; exact ⟨i, by omega, rfl⟩,
      hIm.hfq, hIm.hfr, hIm.hfp_same, hIm.h0r, hIm.h1r⟩
  have hhit_p := hashProb_and_rem_eq (probeElem t) v0 Pq (fun h ↦ h.rem 0 v0) hPq_xr
    (fun h v ↦ by rw [HashFn.rem_updateRem_of_ne_elem h hx0])
  have hmiss_p := hashProb_and_rem_ne (probeElem t) v0 Pq (fun h ↦ h.rem 0 v0) hPq_xr
    (fun h v ↦ by rw [HashFn.rem_updateRem_of_ne_elem h hx0])
  rw [hashProb_split_swap Pq (fun h ↦ adaptiveAnswerAt h st0 firstFPAdversary 3 = true)
    (fun h ↦ h.rem (probeElem t) v0 = h.rem 0 v0), hhit_fp]
  have hmiss_fp : hashProb {h | (Pq h ∧ ¬ h.rem (probeElem t) v0 = h.rem 0 v0) ∧
      adaptiveAnswerAt h st0 firstFPAdversary 3 = true} =
      hashProb {h | Qmiss h} * (dpVal (1 / (m : ℚ)) r v0.val v0.val true : ℝ) :=
    ih v0 v0 true fp Qmiss hmiss_v
  rw [hmiss_fp, hhit_p, hmiss_p]; simp only [↓reduceIte, v0']; push_cast; ring

private theorem dpVal_step_ne {m : ℕ} [NeZero m] {r t : ℕ} (ht : t < 3)
    (ih : ∀ (v0 v1 : Fin 4) (eq : Bool) (fp : Option (Fin 6)) (Q : HashFn (Fin 6) 2 m 4 → Prop),
      ValidPrefix (t + 1) v0 v1 eq fp Q →
      hashProb {h | Q h ∧ adaptiveAnswerAt h st0 firstFPAdversary 3 = true} =
        hashProb {h | Q h} * (dpVal (1 / (m : ℚ)) r v0.val v1.val eq : ℝ))
    (v0 v1 : Fin 4) (hveq : v0 ≠ v1) (eq : Bool) (fp : Option (Fin 6))
    (P : HashFn (Fin 6) 2 m 4 → Prop) (hP : ValidPrefix t v0 v1 eq fp P) :
    let Pq := fun h : HashFn (Fin 6) 2 m 4 ↦ P h ∧ h.quot (probeElem t) = h.quot 0
    let e : ℝ := 1 / (m : ℝ)
    let toS := fun a b : ℕ ↦
      if a = b then e * (dpVal (1 / (m : ℚ)) r a b true : ℝ) +
        (1 - e) * (dpVal (1 / (m : ℚ)) r a b false : ℝ)
      else (dpVal (1 / (m : ℚ)) r a b false : ℝ)
    hashProb {h | Pq h ∧ adaptiveAnswerAt h st0 firstFPAdversary 3 = true} =
      hashProb {h | Pq h} *
        (e * e * toS (v0.val + 1) (v1.val + 1) + e * (1 - e) * toS (v0.val + 1) v1.val +
         (1 - e) * e * toS v0.val (v1.val + 1) +
         (1 - e) * (1 - e) * (dpVal (1 / (m : ℚ)) r v0.val v1.val eq : ℝ)) := by
  intro Pq e toS
  have hx0 : (0 : Fin 6) ≠ probeElem t := (probeElem_ne_zero t).symm
  have hx1 : (1 : Fin 6) ≠ probeElem t := (probeElem_ne_one t).symm
  have hv0_le : v0.val ≤ t := hP.hv0; have hv1_le : v1.val ≤ t := hP.hv1
  have hv_ne : v0.val ≠ v1.val := fun hv ↦ hveq (Fin.ext hv)
  have hfp_ne : fp ≠ none := fun hn ↦ hv_ne (by have := hP.hfp_none.1 hn; omega)
  obtain ⟨z, rfl⟩ := Option.ne_none_iff_exists'.1 hfp_ne
  let v0' : Fin 4 := ⟨v0.val + 1, by omega⟩
  let v1' : Fin 4 := ⟨v1.val + 1, by omega⟩
  have hPq_xr : ∀ k h v, Pq (h.updateRem (probeElem t) k v) ↔ Pq h := fun k h v ↦ by
    simp only [Pq, HashFn.quot_updateRem, hP.hfut_r t le_rfl (by omega) k h v]
  let Q11 := fun h ↦ Pq h ∧ h.rem (probeElem t) v0 = h.rem 0 v0 ∧
    h.rem (probeElem t) v1 = h.rem 1 v1
  let Q10 := fun h ↦ Pq h ∧ h.rem (probeElem t) v0 = h.rem 0 v0 ∧
    h.rem (probeElem t) v1 ≠ h.rem 1 v1
  let Q01 := fun h ↦ Pq h ∧ h.rem (probeElem t) v0 ≠ h.rem 0 v0 ∧
    h.rem (probeElem t) v1 = h.rem 1 v1
  let Q00 := fun h ↦ Pq h ∧ h.rem (probeElem t) v0 ≠ h.rem 0 v0 ∧
    h.rem (probeElem t) v1 ≠ h.rem 1 v1
  have hI11 := stepInvariance_of_rem ht hP (fun a b c d ↦ a = b ∧ c = d)
  have hI10 := stepInvariance_of_rem ht hP (fun a b c d ↦ a = b ∧ c ≠ d)
  have hI01 := stepInvariance_of_rem ht hP (fun a b c d ↦ a ≠ b ∧ c = d)
  have hI00 := stepInvariance_of_rem ht hP (fun a b c d ↦ a ≠ b ∧ c ≠ d)
  have hfpm : ∀ y, some z = some y → ∃ i < t + 1, y = probeElem i := fun y hy ↦ by
    obtain ⟨i, hi, rfl⟩ := hP.hfp_mem y hy; exact ⟨i, by omega, rfl⟩
  have hfp_same : ∀ h, Pq h → firstFPBefore h (t + 1) = some z := fun h hh ↦ by
    simp only [firstFPBefore, hP.hfp h hh.1]
  have hQ11_fp := apply_toState ih v0' v1' (some z) Q11
    (by omega) (by dsimp [v0']; omega) (by dsimp [v1']; omega) (by simp [v0'])
    (fun h hh ↦ hP.hquot01 h hh.1.1)
    (fun h hh ↦ by rw [(step_next_selectors ht hP hh.1.1).1]; simp [hh.1.2, hh.2.1, v0'])
    (fun h hh ↦ by rw [(step_next_selectors ht hP hh.1.1).2.1]; simp [hh.1.2, hh.2.2, v1'])
    (fun h hh ↦ hfp_same h hh.1) hfpm hI11.hfq hI11.hfr hI11.hfp_same
    (fun k hk ↦ hI11.h0r k (by dsimp [v0'] at hk; omega))
    (fun k hk ↦ hI11.h1r k (by dsimp [v1'] at hk; omega))
    (fun heq ↦ absurd (by have := congrArg Fin.val heq; dsimp [v0', v1'] at this; omega) hv_ne)
  have hQ10_fp := apply_toState ih v0' v1 (some z) Q10
    (by omega) (by dsimp [v0']; omega) (by omega) (by simp [v0'])
    (fun h hh ↦ hP.hquot01 h hh.1.1)
    (fun h hh ↦ by rw [(step_next_selectors ht hP hh.1.1).1]; simp [hh.1.2, hh.2.1, v0'])
    (fun h hh ↦ by rw [(step_next_selectors ht hP hh.1.1).2.1]; simp [hh.2.2])
    (fun h hh ↦ hfp_same h hh.1) hfpm hI10.hfq hI10.hfr hI10.hfp_same
    (fun k hk ↦ hI10.h0r k (by dsimp [v0'] at hk; omega)) hI10.h1r
    (fun _ ↦ Or.inl (hI10.h0r v0' (by dsimp [v0']; omega)))
  have hQ01_fp := apply_toState ih v0 v1' (some z) Q01
    (by omega) (by omega) (by dsimp [v1']; omega) (by simp [v1'])
    (fun h hh ↦ hP.hquot01 h hh.1.1)
    (fun h hh ↦ by rw [(step_next_selectors ht hP hh.1.1).1]; simp [hh.2.1])
    (fun h hh ↦ by rw [(step_next_selectors ht hP hh.1.1).2.1]; simp [hh.1.2, hh.2.2, v1'])
    (fun h hh ↦ hfp_same h hh.1) hfpm hI01.hfq hI01.hfr hI01.hfp_same
    hI01.h0r (fun k hk ↦ hI01.h1r k (by dsimp [v1'] at hk; omega))
    (fun _ ↦ Or.inr (hI01.h1r v1' (by dsimp [v1']; omega)))
  have hQ00_v : ValidPrefix (t + 1) v0 v1 eq (some z) Q00 :=
    ⟨by omega, by omega, by omega, hP.hfp_none, fun h hh ↦ hP.hquot01 h hh.1.1,
      fun h hh ↦ by rw [(step_next_selectors ht hP hh.1.1).1]; simp [hh.2.1],
      fun h hh ↦ by rw [(step_next_selectors ht hP hh.1.1).2.1]; simp [hh.2.2],
      fun _ _ h ↦ absurd h hveq, fun h hh ↦ hfp_same h hh.1, hfpm,
      hI00.hfq, hI00.hfr, hI00.hfp_same, hI00.h0r, hI00.h1r⟩
  have h1_p := hashProb_and_rem_eq (probeElem t) v0 Pq (fun h ↦ h.rem 0 v0) (hPq_xr v0)
    (fun h v ↦ by rw [HashFn.rem_updateRem_of_ne_elem h hx0])
  have h0_p := hashProb_and_rem_ne (probeElem t) v0 Pq (fun h ↦ h.rem 0 v0) (hPq_xr v0)
    (fun h v ↦ by rw [HashFn.rem_updateRem_of_ne_elem h hx0])
  have hinv1 : ∀ (R : HashFn (Fin 6) 2 m 4 → Prop),
      (∀ h v, R (h.updateRem (probeElem t) v1 v) ↔ R h) →
      hashProb {h | R h ∧ h.rem (probeElem t) v1 = h.rem 1 v1} = e * hashProb {h | R h} ∧
      hashProb {h | R h ∧ h.rem (probeElem t) v1 ≠ h.rem 1 v1} = (1 - e) * hashProb {h | R h} :=
    fun R hR ↦ ⟨hashProb_and_rem_eq (probeElem t) v1 R (fun h ↦ h.rem 1 v1) hR
        (fun h v ↦ by rw [HashFn.rem_updateRem_of_ne_elem h hx1]),
      hashProb_and_rem_ne (probeElem t) v1 R (fun h ↦ h.rem 1 v1) hR
        (fun h v ↦ by rw [HashFn.rem_updateRem_of_ne_elem h hx1])⟩
  have hR1 := hinv1 (fun h ↦ Pq h ∧ h.rem (probeElem t) v0 = h.rem 0 v0) fun h v ↦ by
    simp only [hPq_xr v1, HashFn.rem_updateRem_of_ne_level h (probeElem t) hveq,
      HashFn.rem_updateRem_of_ne_elem h hx0]
  have hR0 := hinv1 (fun h ↦ Pq h ∧ h.rem (probeElem t) v0 ≠ h.rem 0 v0) fun h v ↦ by
    simp only [hPq_xr v1, HashFn.rem_updateRem_of_ne_level h (probeElem t) hveq,
      HashFn.rem_updateRem_of_ne_elem h hx0]
  have hQ11_p : hashProb {h | Q11 h} = e * (e * hashProb {h | Pq h}) := by
    rw [← h1_p]; simpa [Q11, and_assoc] using hR1.1
  have hQ10_p : hashProb {h | Q10 h} = (1 - e) * (e * hashProb {h | Pq h}) := by
    rw [← h1_p]; simpa [Q10, and_assoc] using hR1.2
  have hQ01_p : hashProb {h | Q01 h} = e * ((1 - e) * hashProb {h | Pq h}) := by
    rw [← h0_p]; simpa [Q01, and_assoc] using hR0.1
  have hQ00_p : hashProb {h | Q00 h} = (1 - e) * ((1 - e) * hashProb {h | Pq h}) := by
    rw [← h0_p]; simpa [Q00, and_assoc] using hR0.2
  rw [hashProb_split_four_swap Pq (fun h ↦ adaptiveAnswerAt h st0 firstFPAdversary 3 = true)
    (fun h ↦ h.rem (probeElem t) v0 = h.rem 0 v0) (fun h ↦ h.rem (probeElem t) v1 = h.rem 1 v1)]
  change (hashProb {h | Q11 h ∧ adaptiveAnswerAt h st0 firstFPAdversary 3 = true} +
      hashProb {h | Q10 h ∧ adaptiveAnswerAt h st0 firstFPAdversary 3 = true}) +
      (hashProb {h | Q01 h ∧ adaptiveAnswerAt h st0 firstFPAdversary 3 = true} +
      hashProb {h | Q00 h ∧ adaptiveAnswerAt h st0 firstFPAdversary 3 = true}) = _
  rw [hQ11_fp, hQ10_fp, hQ01_fp, ih v0 v1 eq (some z) Q00 hQ00_v, hQ11_p, hQ10_p, hQ01_p, hQ00_p]
  have hcast : ((1 / (m : ℚ) : ℚ) : ℝ) = e := by simp only [e]; push_cast; rfl
  simp only [hcast, toS, v0', v1']; ring

/-- Main backward value-iteration induction for Case B (`q(0) = q(1)`): for every `r ≤ 3` and
every valid prefix `P` at step `t = 3 - r`, the exact conditional probability of `FP₃` given `P`
is `dpVal (1 / m) r v0 v1 eq`. -/
private theorem dpVal_backward {m : ℕ} [NeZero m] (r : ℕ) (hr : r ≤ 3) :
    ∀ (v0 v1 : Fin 4) (eq : Bool) (fp : Option (Fin 6)) (P : HashFn (Fin 6) 2 m 4 → Prop),
      ValidPrefix (3 - r) v0 v1 eq fp P →
      hashProb {h | P h ∧ adaptiveAnswerAt h st0 firstFPAdversary 3 = true} =
        hashProb {h | P h} * (dpVal (1 / (m : ℚ)) r v0.val v1.val eq : ℝ) := by
  induction r with
  | zero => intro v0 v1 eq fp P hP; simpa [dpVal] using dpStep3_base v0 v1 eq fp P hP
  | succ r ih =>
    intro v0 v1 eq fp P hP
    set t : ℕ := 3 - (r + 1)
    have ht_lt : t < 3 := by omega
    have ht_succ : t + 1 = 3 - r := by omega
    have ih' : ∀ (a b : Fin 4) (eq' : Bool) (fp' : Option (Fin 6))
        (Q : HashFn (Fin 6) 2 m 4 → Prop),
        ValidPrefix (t + 1) a b eq' fp' Q →
        hashProb {h | Q h ∧ adaptiveAnswerAt h st0 firstFPAdversary 3 = true} =
          hashProb {h | Q h} * (dpVal (1 / (m : ℚ)) r a.val b.val eq' : ℝ) := by
      rw [ht_succ]; exact ih (by omega)
    have hx0 : (0 : Fin 6) ≠ probeElem t := (probeElem_ne_zero t).symm
    have hqne : ∀ j, t + 1 ≤ j → j ≤ 3 → probeElem j ≠ probeElem t := fun j hj1 hj2 ↦
      (probeElem_ne_of_lt (by omega) hj2).symm
    have hmiss_v : ValidPrefix (t + 1) v0 v1 eq fp
        (fun h ↦ P h ∧ h.quot (probeElem t) ≠ h.quot 0) :=
      ⟨by omega, by have := hP.hv0; omega, by have := hP.hv1; omega, hP.hfp_none,
        fun h hh ↦ hP.hquot01 h hh.1,
        fun h hh ↦ by rw [(step_next_selectors ht_lt hP hh.1).1]; simp [hh.2],
        fun h hh ↦ by rw [(step_next_selectors ht_lt hP hh.1).2.1]; simp [hh.2],
        fun h hh hv ↦ hP.heq h hh.1 hv,
        fun h hh ↦ firstFPBefore_succ_miss ht_lt hP hh.1 (fun hc ↦ hh.2 hc.1),
        fun y hy ↦ by obtain ⟨i, hi, rfl⟩ := hP.hfp_mem y hy; exact ⟨i, by omega, rfl⟩,
        fun j hj1 hj2 h q ↦ by
          simp only [hP.hfut_q j (by omega) hj2 h q,
            HashFn.quot_updateQuot_of_ne h (hqne j hj1 hj2).symm,
            HashFn.quot_updateQuot_of_ne h (probeElem_ne_zero j).symm],
        fun j hj1 hj2 k h v ↦ by
          simp only [HashFn.quot_updateRem, hP.hfut_r j (by omega) hj2 k h v],
        fun y hfy k hk h v ↦ by simp only [HashFn.quot_updateRem, hP.hfp_r y hfy k hk h v],
        fun k hk h v ↦ by simp only [HashFn.quot_updateRem, hP.h0_r k hk h v],
        fun k hk h v ↦ by simp only [HashFn.quot_updateRem, hP.h1_r k hk h v]⟩
    have hmiss_p : hashProb {h | P h ∧ h.quot (probeElem t) ≠ h.quot 0} =
        (1 / 2 : ℝ) * hashProb {h | P h} := by
      have h := hashProb_and_quot_ne (probeElem t) P (fun h ↦ h.quot 0)
        (hP.hfut_q t le_rfl (by omega)) (fun h q ↦ HashFn.quot_updateQuot_of_ne h hx0 q)
      norm_num at h; exact h
    have hPq_p : hashProb {h | P h ∧ h.quot (probeElem t) = h.quot 0} =
        (1 / 2 : ℝ) * hashProb {h | P h} := by
      have h := hashProb_and_quot_eq (probeElem t) P (fun h ↦ h.quot 0)
        (hP.hfut_q t le_rfl (by omega)) (fun h q ↦ HashFn.quot_updateQuot_of_ne h hx0 q)
      norm_num at h; exact h
    rw [hashProb_split_swap P (fun h ↦ adaptiveAnswerAt h st0 firstFPAdversary 3 = true)
      (fun h ↦ h.quot (probeElem t) = h.quot 0)]
    have hmiss_fp : hashProb {h | (P h ∧ ¬ h.quot (probeElem t) = h.quot 0) ∧
        adaptiveAnswerAt h st0 firstFPAdversary 3 = true} =
        (1 / 2 : ℝ) * hashProb {h | P h} * (dpVal (1 / (m : ℚ)) r v0.val v1.val eq : ℝ) := by
      rw [← hmiss_p]; exact ih' v0 v1 eq fp _ hmiss_v
    rw [hmiss_fp]
    by_cases hveq : v0 = v1
    · subst hveq; cases eq
      · rw [dpVal_step_eq_false ht_lt ih' v0 fp P hP, hPq_p]
        simp only [dpVal, ↓reduceIte, Bool.false_eq_true]; push_cast; ring
      · rw [dpVal_step_eq_true ht_lt ih' v0 fp P hP, hPq_p]
        simp only [dpVal, ↓reduceIte]; push_cast; ring
    · have hv_ne : v0.val ≠ v1.val := fun hv ↦ hveq (Fin.ext hv)
      have hvv' : v0.val + 1 ≠ v1.val + 1 := by omega
      rw [dpVal_step_ne ht_lt ih' v0 v1 hveq eq fp P hP, hPq_p]
      simp only [dpVal, hv_ne, hvv', ↓reduceIte]; split_ifs <;> (push_cast; ring)

private theorem firstFP_caseB_prob (m : ℕ) [NeZero m] :
    hashProb {h : HashFn (Fin 6) 2 m 4 |
      h.quot 0 = h.quot 1 ∧ adaptiveAnswerAt h st0 firstFPAdversary 3 = true} =
    (1 / 2 : ℝ) *
      ((1 / (m : ℝ)) * (dpVal (1 / (m : ℚ)) 3 0 0 true : ℝ) +
       (1 - 1 / (m : ℝ)) * (dpVal (1 / (m : ℚ)) 3 0 0 false : ℝ)) := by
  let P0T : HashFn (Fin 6) 2 m 4 → Prop := fun h ↦ h.quot 0 = h.quot 1 ∧ h.rem 0 0 = h.rem 1 0
  let P0F : HashFn (Fin 6) 2 m 4 → Prop := fun h ↦ h.quot 0 = h.quot 1 ∧ h.rem 0 0 ≠ h.rem 1 0
  have hmk0 : ∀ (bval : Bool) (R : HashFn (Fin 6) 2 m 4 → Prop),
      (∀ h, R h ↔ h.quot 0 = h.quot 1 ∧ decide (h.rem 0 0 = h.rem 1 0) = bval) →
      ValidPrefix (3 - 3) 0 0 bval none R := fun bval R hR ↦
    ⟨by omega, by omega, by omega, by simp, fun h hh ↦ ((hR h).1 hh).1,
      fun _ _ ↦ by simp [stAt, st0], fun _ _ ↦ by simp [stAt, st0],
      fun h hh _ ↦ ((hR h).1 hh).2, fun _ _ ↦ rfl, fun _ h ↦ absurd h (by simp),
      fun j _ _ h q ↦ by
        simp only [hR, HashFn.rem_updateQuot,
          HashFn.quot_updateQuot_of_ne h (probeElem_ne_zero j).symm,
          HashFn.quot_updateQuot_of_ne h (probeElem_ne_one j).symm],
      fun j _ _ k h v ↦ by
        simp only [hR, HashFn.quot_updateRem,
          HashFn.rem_updateRem_of_ne_elem h (probeElem_ne_zero j).symm,
          HashFn.rem_updateRem_of_ne_elem h (probeElem_ne_one j).symm],
      fun _ h ↦ absurd h (by simp),
      fun k hk h v ↦ by
        have hk0 : (0 : Fin 4) ≠ k := fun h' ↦ by subst h'; simp at hk
        simp only [hR, HashFn.quot_updateRem, HashFn.rem_updateRem_of_ne_level h 0 hk0,
          HashFn.rem_updateRem_of_ne_elem h (by decide : (1 : Fin 6) ≠ 0)],
      fun k hk h v ↦ by
        have hk0 : (0 : Fin 4) ≠ k := fun h' ↦ by subst h'; simp at hk
        simp only [hR, HashFn.quot_updateRem, HashFn.rem_updateRem_of_ne_level h 1 hk0,
          HashFn.rem_updateRem_of_ne_elem h (by decide : (0 : Fin 6) ≠ 1)]⟩
  have hT_fp := dpVal_backward 3 le_rfl 0 0 true none P0T (hmk0 true P0T fun _ ↦ by simp [P0T])
  have hF_fp := dpVal_backward 3 le_rfl 0 0 false none P0F (hmk0 false P0F fun _ ↦ by simp [P0F])
  have hT_prob : hashProb {h : HashFn (Fin 6) 2 m 4 | P0T h} = (1 / 2 : ℝ) * (1 / (m : ℝ)) :=
    (hashProb_quot_and_rem_eq (by decide : (0 : Fin 6) ≠ 1) 0).trans (by push_cast; ring)
  have hF_prob : hashProb {h : HashFn (Fin 6) 2 m 4 | P0F h} =
      (1 / 2 : ℝ) * (1 - 1 / (m : ℝ)) := by
    have hq :=
      hashProb_quot_eq (U := Fin 6) (n := 2) (m := m) (K := 4) (by decide : (0 : Fin 6) ≠ 1)
    have hsp := hashProb_split (fun h : HashFn (Fin 6) 2 m 4 ↦ h.quot 0 = h.quot 1)
      (fun h ↦ h.rem 0 0 = h.rem 1 0)
    have hT_eq : hashProb {h : HashFn (Fin 6) 2 m 4 | h.quot 0 = h.quot 1 ∧ h.rem 0 0 = h.rem 1 0} =
        (1 / 2 : ℝ) * (1 / (m : ℝ)) := hT_prob
    rw [hq, show (1 : ℝ) / (2 : ℕ) = 1 / 2 by norm_num, hT_eq] at hsp
    have hsub : hashProb {h : HashFn (Fin 6) 2 m 4 | P0F h} =
        (1 / 2 : ℝ) - (1 / 2 : ℝ) * (1 / (m : ℝ)) := by dsimp only [P0F, ne_eq]; linarith
    rw [hsub]; ring
  rw [hashProb_split_swap (fun h : HashFn (Fin 6) 2 m 4 ↦ h.quot 0 = h.quot 1)
    (fun h ↦ adaptiveAnswerAt h st0 firstFPAdversary 3 = true) (fun h ↦ h.rem 0 0 = h.rem 1 0)]
  change hashProb {h | P0T h ∧ adaptiveAnswerAt h st0 firstFPAdversary 3 = true} +
    hashProb {h | P0F h ∧ adaptiveAnswerAt h st0 firstFPAdversary 3 = true} = _
  rw [hT_fp, hF_fp, hT_prob, hF_prob]; dsimp only [Fin.val_zero]; ring

/-! ### Exact Closed Form and Unconditional Refutations of Theorem 1 (`thm:fprate`) -/

/-- Exact step-4 false-positive probability of `firstFPAdversary` against `S = {0, 1}` with
`n = 2` and `ε = 1 / m` for every `m ≥ 1`. -/
public theorem firstFPAdversary_prob_eq (m : ℕ) [NeZero m] :
    hashProb {h : HashFn (Fin 6) 2 m 4 |
      adaptiveAnswerAt h (FilterState.ofSet ({0, 1} : Finset (Fin 6)))
        firstFPAdversary 3 = true} =
      (firstFPExactProb (1 / (m : ℚ)) : ℝ) := by
  have hsp := hashProb_split
    (fun h : HashFn (Fin 6) 2 m 4 ↦ adaptiveAnswerAt h st0 firstFPAdversary 3 = true)
    (fun h ↦ h.quot 0 = h.quot 1)
  have heqB : {h : HashFn (Fin 6) 2 m 4 | adaptiveAnswerAt h st0 firstFPAdversary 3 = true ∧
      h.quot 0 = h.quot 1} = {h | h.quot 0 = h.quot 1 ∧
      adaptiveAnswerAt h st0 firstFPAdversary 3 = true} := by
    ext h; simp only [Set.mem_ofPred_eq, and_comm]
  have heqA : {h : HashFn (Fin 6) 2 m 4 | adaptiveAnswerAt h st0 firstFPAdversary 3 = true ∧
      ¬ h.quot 0 = h.quot 1} = {h | h.quot 0 ≠ h.quot 1 ∧
      adaptiveAnswerAt h st0 firstFPAdversary 3 = true} := by
    ext h; simp only [Set.mem_ofPred_eq, ne_eq, and_comm]
  change hashProb {h : HashFn (Fin 6) 2 m 4 | adaptiveAnswerAt h st0 firstFPAdversary 3 = true} = _
  rw [hsp, heqB, heqA, firstFP_caseB_prob m, firstFP_caseA_prob m]
  unfold firstFPExactProb; push_cast; ring

private theorem firstFPExactProb_quarter : firstFPExactProb (1 / 4) = 265031 / 1048576 := by
  norm_num [firstFPExactProb, dpVal, dpStep3Hit]

private theorem firstFPExactProb_half : firstFPExactProb (1 / 2) = 2141 / 4096 := by
  norm_num [firstFPExactProb, dpVal, dpStep3Hit]

/-- **Unconditional fixed-step refutation of Theorem 1 (`thm:fprate`, `main.tex:526-530`) at
`n = 2 = 2^1`, `ε = 1 / 4 = 2⁻² < 1 / 2`:**
Against `S = {0, 1}` (of size `n = 2`), the deterministic 4-step adaptive adversary
`firstFPAdversary` (which queries only elements strictly outside `S`) achieves an exact
step-4 false-positive probability of `265031 / 1048576 ≈ 0.252753 > 1 / 4 = ε`. -/
public theorem thm_fprate_refuted_unconditional_eps_quarter :
    let st := FilterState.ofSet ({0, 1} : Finset (Fin 6))
    hashProb {h : HashFn (Fin 6) 2 4 4 | adaptiveAnswerAt h st firstFPAdversary 3 = true} =
      265031 / 1048576 ∧
    (1 / 4 : ℝ) <
      hashProb {h : HashFn (Fin 6) 2 4 4 | adaptiveAnswerAt h st firstFPAdversary 3 = true} := by
  intro st
  have heq := firstFPAdversary_prob_eq 4
  rw [show (1 / ((4 : ℕ) : ℚ)) = (1 / 4 : ℚ) by norm_num, firstFPExactProb_quarter] at heq
  norm_num at heq; exact ⟨heq, by rw [heq]; norm_num⟩

/-- **Unconditional fixed-step refutation of Theorem 1 (`thm:fprate`, `main.tex:526-530`) at
`n = 2 = 2^1`, `ε = 1 / 2 = 2⁻¹`:**
Against `S = {0, 1}` (of size `n = 2`), `firstFPAdversary` achieves an exact step-4
false-positive probability of `2141 / 4096 ≈ 0.522705 > 1 / 2 = ε`. -/
public theorem thm_fprate_refuted_unconditional_eps_half :
    let st := FilterState.ofSet ({0, 1} : Finset (Fin 6))
    hashProb {h : HashFn (Fin 6) 2 2 4 | adaptiveAnswerAt h st firstFPAdversary 3 = true} =
      2141 / 4096 ∧
    (1 / 2 : ℝ) <
      hashProb {h : HashFn (Fin 6) 2 2 4 | adaptiveAnswerAt h st firstFPAdversary 3 = true} := by
  intro st
  have heq := firstFPAdversary_prob_eq 2
  rw [show (1 / ((2 : ℕ) : ℚ)) = (1 / 2 : ℚ) by norm_num, firstFPExactProb_half] at heq
  norm_num at heq; exact ⟨heq, by rw [heq]; norm_num⟩

end Papers.arxiv_2107_02866
