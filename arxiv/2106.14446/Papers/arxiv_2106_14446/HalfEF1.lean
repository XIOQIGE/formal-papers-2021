module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiarui Gan, Bo Li, Xiaowei Wu,
   "Approximately Envy-Free Budget-Feasible Allocation", arXiv:2106.14446,
   https://arxiv.org/abs/2106.14446. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_14446.TryFit
public import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Computing a 1/2-EF1 and Large-Budget (1 - 1/κ)-EF1 Allocation

This module formalizes Algorithm 1, Section 4.2
(Approximation Ratio Analysis), and Section 6.1 (Large Budget Setting: Computation of Almost EF1
Allocation) of Jiarui Gan, Bo Li, and Xiaowei Wu, *"Approximately Envy-Free Budget-Feasible
Allocation"* (`arXiv:2106.14446`).

## Main definitions

* `Papers.arxiv_2106_14446.Alg1State`: loop state `(alloc, level, activeStart)` of Algorithm 1.
* `Papers.arxiv_2106_14446.BudgetInstance.tryBestItemLoopWith`, `.alg1LoopWith`: inner and outer
  loops of Algorithm 1 parameterized by arbitrary valid tie-breakers with `TimeM ℕ` cost tracking.
* `Papers.arxiv_2106_14446.BudgetInstance.computeHalfEF1TimedWith`, `.computeHalfEF1With`,
  `.computeHalfEF1GeneralTimedWith`, `.computeHalfEF1GeneralWith`: Algorithm 1 with arbitrary
  tie-breaking on sorted and general unsorted budgets.
* `Papers.arxiv_2106_14446.BudgetInstance.computeHalfEF1Timed`, `.computeHalfEF1`,
  `.computeHalfEF1GeneralTimed`, `.computeHalfEF1General`: canonical smallest-index tie-broken
  specializations.

## Main results

* `Papers.arxiv_2106_14446.BudgetInstance.alg1_active_ef1_with`, `.alg1_active_ef1`:
  Claim 4.1: active bundles are `1`-EF1 among active agents.
* `Papers.arxiv_2106_14446.BudgetInstance.alg1_active_finalize_bound_with`,
  `.alg1_active_finalize_bound`: Lemma 4.5.
* `Papers.arxiv_2106_14446.BudgetInstance.computeHalfEF1With_agents_halfEF1`,
  `.computeHalfEF1_agents_halfEF1`: Lemma 4.6.
* `Papers.arxiv_2106_14446.BudgetInstance.computeHalfEF1With_charity_ef1`,
  `.computeHalfEF1_charity_ef1`: Lemma 4.8.
* `Papers.arxiv_2106_14446.BudgetInstance.computeHalfEF1With_isHalfEF1`,
  `.computeHalfEF1GeneralWith_isHalfEF1`, `.computeHalfEF1_isHalfEF1`,
  `.computeHalfEF1General_isHalfEF1`:
  Theorem 4.4: budget-feasible `1/2`-EF1 in polynomial time for any valid tie-breakers.
* `Papers.arxiv_2106_14446.BudgetInstance.computeHalfEF1With_isAlmostEF1`,
  `.computeHalfEF1GeneralWith_isAlmostEF1`, `.computeHalfEF1_isAlmostEF1`,
  `.computeHalfEF1General_isAlmostEF1`:
  Theorem 6.1: budget-feasible `(1 - 1/κ)`-EF1 in polynomial time for any valid tie-breakers.
-/

public section

namespace Papers.arxiv_2106_14446

open Cslib.Algorithms.Lean Cslib.GameTheory.FairDivision.Indivisible

/-- State of Algorithm 1 between outer-loop iterations: the current allocation, virtual-budget
level map, and the start index `activeStart` of the active suffix `{k | activeStart ≤ k}`. -/
structure Alg1State (n m : ℕ) where
  /-- Current partial allocation. -/
  alloc : BundleAllocation n m
  /-- Current virtual-budget level map `l : Fin n → Fin n`. -/
  level : Fin n → Fin n
  /-- Start index of active agents `𝒜 = {k : Fin n | activeStart ≤ k.val}`. -/
  activeStart : ℕ

namespace BudgetInstance

variable {n m : ℕ} {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-! ### Algorithm 1 and Runtime Bounds -/

/-- Inner loop of Algorithm 1 (Lines 332–344) parameterized by an arbitrary item tie-breaker
`pickItem`: scan remaining candidates `U ⊆ charity alloc` in descending density order until
`TryFit(X_i, g)` succeeds or `U` is exhausted. -/
@[nolint defsWithUnderscore] def tryBestItemLoopWith (I : BudgetInstance n m R)
    (pickItem : (alloc : BundleAllocation n m) → Fin n → (U : Finset (Fin m)) →
      U.Nonempty → Fin m) :
    ℕ → (alloc : BundleAllocation n m) → (Fin n → Fin n) → Fin n → (U : Finset (Fin m)) →
    (U ⊆ charity alloc) → TimeM ℕ (Option (Fin m × BundleAllocation n m × (Fin n → Fin n)))
  | 0, _, _, _, _, _ => pure none
  | fuel + 1, alloc, level, i, U, hU =>
    TimeM.tick 1 >>= fun _ =>
      if hne : U.Nonempty then
        TimeM.tick (m + 1) >>= fun _ =>
          let g := pickItem alloc i U hne
          if hgU : g ∈ U then
            have hg : g ∉ alloc.allocatedGoods := mem_charity_iff.1 (hU hgU)
            I.tryFitTimed alloc level i g hg >>= fun res =>
              match res with
              | some (alloc', level') => pure (some (g, alloc', level'))
              | none =>
                I.tryBestItemLoopWith pickItem fuel alloc level i (U.erase g)
                  ((Finset.erase_subset g U).trans hU)
          else
            pure none
      else
        pure none

/-- Canonical inner loop of Algorithm 1 breaking density ties by smallest item index. -/
abbrev tryBestItemLoop (I : BudgetInstance n m R) :=
  I.tryBestItemLoopWith (fun _ _ U hU => I.densestItem U hU)

theorem tryBestItemLoopWith_time_le (I : BudgetInstance n m R)
    (pickItem : (alloc : BundleAllocation n m) → Fin n → (U : Finset (Fin m)) →
      U.Nonempty → Fin m) :
    ∀ (fuel : ℕ) (alloc : BundleAllocation n m) (level : Fin n → Fin n) (i : Fin n)
      (U : Finset (Fin m)) (hU : U ⊆ charity alloc),
      (I.tryBestItemLoopWith pickItem fuel alloc level i U hU).time ≤
        fuel * (m + 2 + (2 * n + 1) * (m + n + 2))
  | 0, _, _, _, _, _ => by simp [tryBestItemLoopWith]
  | fuel + 1, alloc, level, i, U, hU => by
    simp only [tryBestItemLoopWith, TimeM.time_bind, TimeM.time_tick]
    have hmul : (fuel + 1) * (m + 2 + (2 * n + 1) * (m + n + 2)) =
        fuel * (m + 2 + (2 * n + 1) * (m + n + 2)) + (m + 2 + (2 * n + 1) * (m + n + 2)) :=
      Nat.succ_mul _ _
    have hfz : 0 ≤ fuel * (m + 2 + (2 * n + 1) * (m + n + 2)) := Nat.zero_le _
    by_cases hne : U.Nonempty
    · rw [dite_eq_left hne]; simp only [TimeM.time_bind, TimeM.time_tick]
      by_cases hgU : pickItem alloc i U hne ∈ U
      · rw [dite_eq_left hgU]; simp only [TimeM.time_bind]
        have htf := I.tryFitTimed_time_le alloc level i _ (mem_charity_iff.1 (hU hgU))
        cases hres : (I.tryFitTimed alloc level i (pickItem alloc i U hne)
            (mem_charity_iff.1 (hU hgU))).ret with
        | some p => simp only [TimeM.time_pure]; omega
        | none =>
          have ih := I.tryBestItemLoopWith_time_le pickItem fuel alloc level i
            (U.erase (pickItem alloc i U hne)) ((Finset.erase_subset _ U).trans hU)
          dsimp only; omega
      · rw [dite_eq_right hgU, TimeM.time_pure]; omega
    · rw [dite_eq_right hne, TimeM.time_pure]; omega

theorem tryBestItemLoop_time_le (I : BudgetInstance n m R) :
    ∀ (fuel : ℕ) (alloc : BundleAllocation n m) (level : Fin n → Fin n) (i : Fin n)
      (U : Finset (Fin m)) (hU : U ⊆ charity alloc),
      (I.tryBestItemLoop fuel alloc level i U hU).time ≤
        fuel * (m + 2 + (2 * n + 1) * (m + n + 2)) :=
  I.tryBestItemLoopWith_time_le _

private theorem tryBestItemLoopWith_spec (I : BudgetInstance n m R)
    {pickItem : (alloc : BundleAllocation n m) → Fin n → (U : Finset (Fin m)) →
      U.Nonempty → Fin m} (hpI : I.IsDensestItemSelector pickItem) :
    ∀ (fuel : ℕ) (alloc : BundleAllocation n m) (level : Fin n → Fin n) (i : Fin n)
      (U : Finset (Fin m)) (hU : U ⊆ charity alloc), U.card ≤ fuel →
      match (I.tryBestItemLoopWith pickItem fuel alloc level i U hU).ret with
      | some (g, alloc', level') =>
        ∃ hgU : g ∈ U,
          I.tryFit alloc level i g (mem_charity_iff.1 (hU hgU)) = some (alloc', level') ∧
          ∀ (e : Fin m) (heU : e ∈ U), I.density g < I.density e →
            I.tryFit alloc level i e (mem_charity_iff.1 (hU heU)) = none
      | none =>
        ∀ (e : Fin m) (heU : e ∈ U),
          I.tryFit alloc level i e (mem_charity_iff.1 (hU heU)) = none
  | 0, alloc, level, i, U, hU, hcard => by
    simp only [tryBestItemLoopWith, TimeM.ret_pure]
    have hemp : U = ∅ := Finset.card_eq_zero.1 (Nat.eq_zero_of_le_zero hcard)
    exact fun e he => absurd (hemp ▸ he) (Finset.notMem_empty e)
  | fuel + 1, alloc, level, i, U, hU, hcard => by
    simp only [tryBestItemLoopWith, TimeM.ret_bind]
    by_cases hne : U.Nonempty
    · rw [dite_eq_left hne]; simp only [TimeM.ret_bind]
      obtain ⟨hgU, hgmax⟩ := hpI alloc i U hne
      rw [dite_eq_left hgU]; simp only [TimeM.ret_bind]
      set g := pickItem alloc i U hne
      have hg : g ∉ alloc.allocatedGoods := mem_charity_iff.1 (hU hgU)
      cases htf : I.tryFit alloc level i g hg with
      | some p =>
        rcases p with ⟨alloc', level'⟩
        have hret : ∀ hp, (I.tryFitTimed alloc level i (pickItem alloc i U hne) hp).ret =
            some (alloc', level') := fun _ => htf
        rw [hret]; simp only [TimeM.ret_pure]
        exact ⟨hgU, htf, fun e heU hgt => absurd hgt (not_lt_of_ge (hgmax e heU))⟩
      | none =>
        have hret : ∀ hp, (I.tryFitTimed alloc level i (pickItem alloc i U hne) hp).ret = none :=
          fun _ => htf
        rw [hret]
        have hcard' : (U.erase g).card ≤ fuel := by
          have := Finset.card_erase_of_mem hgU; have := Finset.card_pos.2 hne; omega
        have hsub := I.tryBestItemLoopWith_spec hpI fuel alloc level i (U.erase g)
          ((Finset.erase_subset g U).trans hU) hcard'
        cases hEq : (I.tryBestItemLoopWith pickItem fuel alloc level i (U.erase g)
            ((Finset.erase_subset g U).trans hU)).ret with
        | none =>
          rw [hEq] at hsub
          exact fun e heU => (eq_or_ne e g).elim (fun h => h ▸ htf) fun h =>
            hsub e (Finset.mem_erase.2 ⟨h, heU⟩)
        | some res =>
          rcases res with ⟨g', alloc', level'⟩
          rw [hEq] at hsub; obtain ⟨hg'U, htf', hfail'⟩ := hsub
          exact ⟨Finset.mem_of_mem_erase hg'U, htf', fun e heU hgt =>
            (eq_or_ne e g).elim (fun h => h ▸ htf) fun h =>
              hfail' e (Finset.mem_erase.2 ⟨h, heU⟩) hgt⟩
    · rw [dite_eq_right hne, TimeM.ret_pure]; exact fun e heU => absurd ⟨e, heU⟩ hne

/-- Outer loop of Algorithm 1 parameterized by arbitrary valid tie-breakers `pickAgent` and
`pickItem`, with structural fuel and `TimeM ℕ` cost tracking. -/
@[nolint defsWithUnderscore] def alg1LoopWith (I : BudgetInstance n m R)
    (pickAgent : (alloc : BundleAllocation n m) → (S : Finset (Fin n)) → S.Nonempty → Fin n)
    (pickItem : (alloc : BundleAllocation n m) → Fin n → (U : Finset (Fin m)) →
      U.Nonempty → Fin m) :
    ℕ → Alg1State n m → TimeM ℕ (Alg1State n m)
  | 0, st => pure st
  | fuel + 1, st =>
    TimeM.tick 1 >>= fun _ =>
      if hact : st.activeStart < n then
        TimeM.tick (n * (m + 1)) >>= fun _ =>
          let activeSet : Finset (Fin n) :=
            Finset.univ.filter fun k : Fin n => st.activeStart ≤ k.val
          have hne : activeSet.Nonempty :=
            ⟨⟨st.activeStart, hact⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, le_rfl⟩⟩
          let i := pickAgent st.alloc activeSet hne
          I.tryBestItemLoopWith pickItem (charity st.alloc).card st.alloc st.level i
            (charity st.alloc) Finset.Subset.rfl >>= fun res =>
            match res with
            | some (_, alloc', level') =>
              I.alg1LoopWith pickAgent pickItem fuel ⟨alloc', level', st.activeStart⟩
            | none =>
              TimeM.tick (n + 1) >>= fun _ =>
                let j := largestAtLevel st.level i
                let alloc' := st.alloc.relabel (Equiv.swap i j)
                I.alg1LoopWith pickAgent pickItem fuel ⟨alloc', st.level, j.val + 1⟩
      else
        pure st

/-- Canonical outer loop of Algorithm 1 breaking ties by smallest index. -/
abbrev alg1Loop (I : BudgetInstance n m R) :=
  I.alg1LoopWith I.minValAgent (fun _ _ U hU => I.densestItem U hU)

/-- Timed Algorithm 1 on sorted budgets with arbitrary valid tie-breakers. -/
@[nolint defsWithUnderscore] def computeHalfEF1TimedWith (I : BudgetInstance n m R)
    (pickAgent : (alloc : BundleAllocation n m) → (S : Finset (Fin n)) → S.Nonempty → Fin n)
    (pickItem : (alloc : BundleAllocation n m) → Fin n → (U : Finset (Fin m)) →
      U.Nonempty → Fin m) :
    TimeM ℕ (BundleAllocation n m) :=
  if hn : 0 < n then
    let init : Alg1State n m := ⟨BundleAllocation.empty, fun _ => ⟨0, hn⟩, 0⟩
    Alg1State.alloc <$> I.alg1LoopWith pickAgent pickItem (m + n) init
  else
    pure BundleAllocation.empty

/-- Output allocation of Algorithm 1 on sorted budgets with arbitrary valid tie-breakers. -/
@[nolint defsWithUnderscore] def computeHalfEF1With (I : BudgetInstance n m R)
    (pickAgent : (alloc : BundleAllocation n m) → (S : Finset (Fin n)) → S.Nonempty → Fin n)
    (pickItem : (alloc : BundleAllocation n m) → Fin n → (U : Finset (Fin m)) →
      U.Nonempty → Fin m) :
    BundleAllocation n m :=
  (I.computeHalfEF1TimedWith pickAgent pickItem).ret

/-- Canonical timed Algorithm 1 on an instance with sorted budgets. -/
abbrev computeHalfEF1Timed (I : BudgetInstance n m R) :=
  I.computeHalfEF1TimedWith I.minValAgent (fun _ _ U hU => I.densestItem U hU)

/-- Canonical output allocation of Algorithm 1 on an instance with sorted budgets. -/
abbrev computeHalfEF1 (I : BudgetInstance n m R) : BundleAllocation n m :=
  I.computeHalfEF1With I.minValAgent (fun _ _ U hU => I.densestItem U hU)

theorem tryBestItemLoop_zero (I : BudgetInstance n m R) (alloc : BundleAllocation n m)
    (level : Fin n → Fin n) (i : Fin n) (U : Finset (Fin m)) (hU : U ⊆ charity alloc) :
    (I.tryBestItemLoop 0 alloc level i U hU).ret = none := by
  rw [show I.tryBestItemLoop 0 alloc level i U hU =
    I.tryBestItemLoopWith _ 0 alloc level i U hU from rfl]; simp [tryBestItemLoopWith]

theorem tryBestItemLoop_empty (I : BudgetInstance n m R) (fuel : ℕ) (alloc : BundleAllocation n m)
    (level : Fin n → Fin n) (i : Fin n) (U : Finset (Fin m)) (hU : U ⊆ charity alloc)
    (hemp : U = ∅) : (I.tryBestItemLoop (fuel + 1) alloc level i U hU).ret = none := by
  change (I.tryBestItemLoopWith (fun _ _ U hU => I.densestItem U hU)
    (fuel + 1) alloc level i U hU).ret = none
  subst hemp; simp [tryBestItemLoopWith]

theorem tryBestItemLoop_step_some (I : BudgetInstance n m R) (fuel : ℕ)
    (alloc alloc' : BundleAllocation n m) (level level' : Fin n → Fin n) (i : Fin n)
    (U : Finset (Fin m)) (hU : U ⊆ charity alloc) (hUne : U.Nonempty) (g : Fin m)
    (hg : I.densestItem U hUne = g) (hgAlloc : g ∉ alloc.allocatedGoods)
    (htf : I.tryFit alloc level i g hgAlloc = some (alloc', level')) :
    (I.tryBestItemLoop (fuel + 1) alloc level i U hU).ret = some (g, alloc', level') := by
  simp only [tryBestItemLoop, tryBestItemLoopWith, TimeM.ret_bind, dite_eq_left hUne]
  rw [dite_eq_left (I.densestItem_mem U hUne)]; simp only [TimeM.ret_bind]; subst hg
  have hret : ∀ hp, (I.tryFitTimed alloc level i (I.densestItem U hUne) hp).ret =
      some (alloc', level') := fun _ => htf
  rw [hret]; simp only [TimeM.ret_pure]

theorem tryBestItemLoop_step_none (I : BudgetInstance n m R) (fuel : ℕ)
    (alloc : BundleAllocation n m) (level : Fin n → Fin n) (i : Fin n)
    (U : Finset (Fin m)) (hU : U ⊆ charity alloc) (hUne : U.Nonempty) (g : Fin m)
    (hg : I.densestItem U hUne = g) (hgAlloc : g ∉ alloc.allocatedGoods)
    (htf : I.tryFit alloc level i g hgAlloc = none) :
    (I.tryBestItemLoop (fuel + 1) alloc level i U hU).ret =
      (I.tryBestItemLoop fuel alloc level i (U.erase g)
        ((Finset.erase_subset g U).trans hU)).ret := by
  simp only [tryBestItemLoop, tryBestItemLoopWith, TimeM.ret_bind, dite_eq_left hUne]
  rw [dite_eq_left (I.densestItem_mem U hUne)]; simp only [TimeM.ret_bind]; subst hg
  have hret : ∀ hp, (I.tryFitTimed alloc level i (I.densestItem U hUne) hp).ret = none :=
    fun _ => htf
  rw [hret]

theorem alg1Loop_zero (I : BudgetInstance n m R) (st : Alg1State n m) :
    (I.alg1Loop 0 st).ret = st := by
  rw [show I.alg1Loop 0 st = I.alg1LoopWith I.minValAgent _ 0 st from rfl]; simp [alg1LoopWith]

theorem alg1Loop_done (I : BudgetInstance n m R) (fuel : ℕ) (st : Alg1State n m)
    (hact : ¬ st.activeStart < n) : (I.alg1Loop (fuel + 1) st).ret = st := by
  rcases st with ⟨alloc, level, activeStart⟩
  change (I.alg1LoopWith I.minValAgent (fun _ _ U hU => I.densestItem U hU) (fuel + 1)
    ⟨alloc, level, activeStart⟩).ret = ⟨alloc, level, activeStart⟩
  simp [alg1LoopWith, dite_eq_right hact]

theorem alg1Loop_step_some (I : BudgetInstance n m R) (fuel : ℕ) (st : Alg1State n m)
    (hact : st.activeStart < n) (i : Fin n) (g : Fin m)
    (alloc' : BundleAllocation n m) (level' : Fin n → Fin n)
    (hi : I.minValAgent st.alloc (Finset.univ.filter fun k : Fin n => st.activeStart ≤ k.val)
      ⟨⟨st.activeStart, hact⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, le_rfl⟩⟩ = i)
    (hres : (I.tryBestItemLoop (charity st.alloc).card st.alloc st.level i (charity st.alloc)
      Finset.Subset.rfl).ret = some (g, alloc', level')) :
    (I.alg1Loop (fuel + 1) st).ret = (I.alg1Loop fuel ⟨alloc', level', st.activeStart⟩).ret := by
  rcases st with ⟨alloc, level, activeStart⟩
  change (I.alg1LoopWith I.minValAgent (fun _ _ U hU => I.densestItem U hU) (fuel + 1)
    ⟨alloc, level, activeStart⟩).ret = _
  simp only [alg1Loop, alg1LoopWith, TimeM.ret_bind, dite_eq_left hact]; subst hi; rw [hres]

theorem alg1Loop_step_none (I : BudgetInstance n m R) (fuel : ℕ) (st : Alg1State n m)
    (hact : st.activeStart < n) (i : Fin n)
    (hi : I.minValAgent st.alloc (Finset.univ.filter fun k : Fin n => st.activeStart ≤ k.val)
      ⟨⟨st.activeStart, hact⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, le_rfl⟩⟩ = i)
    (hres : (I.tryBestItemLoop (charity st.alloc).card st.alloc st.level i (charity st.alloc)
      Finset.Subset.rfl).ret = none) :
    (I.alg1Loop (fuel + 1) st).ret =
      (I.alg1Loop fuel
        ⟨st.alloc.relabel (Equiv.swap i (largestAtLevel st.level i)),
          st.level, (largestAtLevel st.level i).val + 1⟩).ret := by
  rcases st with ⟨alloc, level, activeStart⟩
  change (I.alg1LoopWith I.minValAgent (fun _ _ U hU => I.densestItem U hU) (fuel + 1)
    ⟨alloc, level, activeStart⟩).ret = _
  simp only [alg1Loop, alg1LoopWith, TimeM.ret_bind, dite_eq_left hact]
  subst hi; rw [hres]; simp only [TimeM.ret_bind]

theorem computeHalfEF1_eq_of_pos (I : BudgetInstance n m R) (hn : 0 < n) :
    I.computeHalfEF1 =
      (I.alg1Loop (m + n) ⟨BundleAllocation.empty, fun _ => ⟨0, hn⟩, 0⟩).ret.alloc := by
  change I.computeHalfEF1With I.minValAgent (fun _ _ U hU => I.densestItem U hU) = _
  simp only [computeHalfEF1With, computeHalfEF1TimedWith, dite_eq_left hn, TimeM.ret_map]

theorem alg1LoopWith_time_le (I : BudgetInstance n m R)
    (pickAgent : (alloc : BundleAllocation n m) → (S : Finset (Fin n)) → S.Nonempty → Fin n)
    (pickItem : (alloc : BundleAllocation n m) → Fin n → (U : Finset (Fin m)) →
      U.Nonempty → Fin m) :
    ∀ (fuel : ℕ) (st : Alg1State n m),
      (I.alg1LoopWith pickAgent pickItem fuel st).time ≤
        fuel * (1 + n * (m + 1) + m * (m + 2 + (2 * n + 1) * (m + n + 2)) + (n + 1))
  | 0, _ => by simp [alg1LoopWith]
  | fuel + 1, st => by
    simp only [alg1LoopWith, TimeM.time_bind, TimeM.time_tick]
    set stepC := 1 + n * (m + 1) + m * (m + 2 + (2 * n + 1) * (m + n + 2)) + (n + 1)
    have hmul : (fuel + 1) * stepC = fuel * stepC + stepC := by rw [Nat.add_mul, Nat.one_mul]
    by_cases hact : st.activeStart < n
    · rw [dite_eq_left hact]; simp only [TimeM.time_bind, TimeM.time_tick]
      set activeSet : Finset (Fin n) := Finset.univ.filter fun k : Fin n => st.activeStart ≤ k.val
      have hne : activeSet.Nonempty :=
        ⟨⟨st.activeStart, hact⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, le_rfl⟩⟩
      set i := pickAgent st.alloc activeSet hne
      have htb_m : (I.tryBestItemLoopWith pickItem (charity st.alloc).card st.alloc st.level i
          (charity st.alloc) Finset.Subset.rfl).time ≤ m * (m + 2 + (2 * n + 1) * (m + n + 2)) :=
        (I.tryBestItemLoopWith_time_le pickItem _ _ _ _ _ _).trans (Nat.mul_le_mul_right _
          ((Finset.card_le_univ _).trans_eq (Fintype.card_fin m)))
      cases hres : (I.tryBestItemLoopWith pickItem (charity st.alloc).card st.alloc st.level i
          (charity st.alloc) Finset.Subset.rfl).ret with
      | some p =>
        rcases p with ⟨g, alloc', level'⟩; dsimp only
        have ih := I.alg1LoopWith_time_le pickAgent pickItem fuel ⟨alloc', level', st.activeStart⟩
        change _ ≤ fuel * stepC at ih; omega
      | none =>
        dsimp only; simp only [TimeM.time_bind, TimeM.time_tick]
        have ih := I.alg1LoopWith_time_le pickAgent pickItem fuel
          ⟨st.alloc.relabel (Equiv.swap i (largestAtLevel st.level i)),
            st.level, (largestAtLevel st.level i).val + 1⟩
        change _ ≤ fuel * stepC at ih; omega
    · rw [dite_eq_right hact, TimeM.time_pure]; have : 0 ≤ fuel * stepC := Nat.zero_le _; omega

/-- Explicit polynomial runtime bound for canonical `alg1Loop`. -/
theorem alg1Loop_time_le (I : BudgetInstance n m R) :
    ∀ (fuel : ℕ) (st : Alg1State n m),
      (I.alg1Loop fuel st).time ≤
        fuel * (1 + n * (m + 1) + m * (m + 2 + (2 * n + 1) * (m + n + 2)) + (n + 1)) :=
  fun fuel st => I.alg1LoopWith_time_le _ _ fuel st

/-- Explicit polynomial runtime bound for Algorithm 1 with arbitrary tie-breakers. -/
theorem computeHalfEF1TimedWith_time_le (I : BudgetInstance n m R)
    (pickAgent : (alloc : BundleAllocation n m) → (S : Finset (Fin n)) → S.Nonempty → Fin n)
    (pickItem : (alloc : BundleAllocation n m) → Fin n → (U : Finset (Fin m)) →
      U.Nonempty → Fin m) :
    (I.computeHalfEF1TimedWith pickAgent pickItem).time ≤
      (m + n) * (1 + n * (m + 1) + m * (m + 2 + (2 * n + 1) * (m + n + 2)) + (n + 1)) := by
  simp only [computeHalfEF1TimedWith]; split_ifs with hn
  · simpa only [TimeM.time_map] using I.alg1LoopWith_time_le pickAgent pickItem (m + n)
      ⟨BundleAllocation.empty, fun _ => ⟨0, hn⟩, 0⟩
  · simp only [TimeM.time_pure]; exact Nat.zero_le _

/-- Explicit polynomial runtime bound for canonical Algorithm 1. -/
theorem computeHalfEF1Timed_time_le (I : BudgetInstance n m R) :
    I.computeHalfEF1Timed.time ≤
      (m + n) * (1 + n * (m + 1) + m * (m + 2 + (2 * n + 1) * (m + n + 2)) + (n + 1)) :=
  I.computeHalfEF1TimedWith_time_le _ _

/-! ### Full Inductive Invariant of Algorithm 1 -/

/-- Pairwise EF1 guarantee (`1/2`-EF1 and large-budget `(1 - 1/κ)`-EF1) for agent `r` against
agent `j`. -/
private def PairGuarantee (I : BudgetInstance n m R) (alloc : BundleAllocation n m)
    (r j : Fin n) : Prop :=
  ∀ T : Finset (Fin m), T ⊆ alloc.bundle j → I.bundleSize T ≤ I.budget r → T.Nonempty →
    (∃ e ∈ T, (1 / 2 : R) * I.bundleVal (T.erase e) ≤ I.bundleVal (alloc.bundle r)) ∧
    ∀ κ : R, 0 < κ → (∀ p : Fin n, ∀ q : Fin m, I.size q ≤ I.budget p / κ) →
      ∃ e ∈ T, (1 - 1 / κ) * I.bundleVal (T.erase e) ≤ I.bundleVal (alloc.bundle r)

/-- Snapshot relation between a finalized agent `r` and a still-active agent `a` during
Algorithm 1. -/
private def FinalizedActiveRel (I : BudgetInstance n m R) (st : Alg1State n m)
    (r a : Fin n) : Prop :=
  ∃ (i : Fin n) (P : Finset (Fin m)),
    r ≤ i ∧ i.val < st.activeStart ∧
    I.bundleVal (st.alloc.bundle i) ≤ I.bundleVal (st.alloc.bundle r) ∧
    (∀ e ∈ charity st.alloc,
      ¬ I.IsFeasibleSizes (Function.update (fun k => I.bundleSize (st.alloc.bundle k)) i
          (I.bundleSize (st.alloc.bundle i) + I.size e))) ∧
    (∀ e ∈ charity st.alloc,
      I.budget i < I.bundleSize ((st.alloc.bundle i).filter fun x => I.density e ≤ I.density x) +
        I.size e) ∧
    P ⊆ st.alloc.bundle a ∧
    (∀ x ∈ P, ∀ y ∈ st.alloc.bundle a \ P, I.density y ≤ I.density x) ∧
    (P.Nonempty → ∃ g ∈ P,
      (∀ x ∈ P, I.density g ≤ I.density x) ∧
      I.bundleVal (P.erase g) ≤ I.bundleVal (st.alloc.bundle i)) ∧
    (∀ e ∈ st.alloc.bundle a \ P,
      I.budget i < I.bundleSize ((st.alloc.bundle i).filter fun x => I.density e ≤ I.density x) +
        I.size e) ∧
    I.budget ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) r.isLt⟩ < I.bundleSize P ∧
    ((st.alloc.bundle a \ P).Nonempty → I.budget i < I.bundleSize P) ∧
    ((st.alloc.bundle r).Nonempty →
      ∃ g ∈ st.alloc.bundle r, I.bundleVal ((st.alloc.bundle r).erase g) ≤
        I.bundleVal (st.alloc.bundle a))

/-- Master loop invariant of Algorithm 1. -/
private structure Alg1Inv (I : BudgetInstance n m R) (st : Alg1State n m) : Prop where
  levelInv : LevelInvariant st.level
  sizeInv : I.SizeInvariant st.alloc st.level
  activeLe : st.activeStart ≤ n
  sep : ∀ r a : Fin n, r.val < st.activeStart → st.activeStart ≤ a.val → st.level r < st.level a
  activeEF1 : ∀ a : Fin n, st.activeStart ≤ a.val → (st.alloc.bundle a).Nonempty →
    ∃ g ∈ st.alloc.bundle a,
      (∀ x ∈ st.alloc.bundle a, I.density g ≤ I.density x) ∧
      ∀ b : Fin n, st.activeStart ≤ b.val →
        I.bundleVal ((st.alloc.bundle a).erase g) ≤ I.bundleVal (st.alloc.bundle b)
  denserInfeas : ∀ (k : Fin n) (e : Fin m), e ∈ charity st.alloc →
    (∃ c ∈ st.alloc.bundle k, I.density c < I.density e) →
    ¬ I.IsFeasibleSizes (Function.update (fun r => I.bundleSize (st.alloc.bundle r)) k
      (I.bundleSize ((st.alloc.bundle k).filter fun x => I.density e ≤ I.density x) + I.size e))
  finCharity : ∀ r : Fin n, r.val < st.activeStart →
    ∃ i : Fin n, r ≤ i ∧ i.val < st.activeStart ∧
      I.bundleVal (st.alloc.bundle i) ≤ I.bundleVal (st.alloc.bundle r) ∧
      ∀ e ∈ charity st.alloc,
        I.budget i < I.bundleSize ((st.alloc.bundle i).filter fun x => I.density e ≤ I.density x) +
          I.size e
  finPair : ∀ r j : Fin n, r.val < st.activeStart → j.val < st.activeStart →
    I.PairGuarantee st.alloc r j
  finAct : ∀ r a : Fin n, r.val < st.activeStart → st.activeStart ≤ a.val →
    I.FinalizedActiveRel st r a

private theorem alg1Inv_init (I : BudgetInstance n m R) (hn : 0 < n) :
    I.Alg1Inv ⟨BundleAllocation.empty, fun _ => ⟨0, hn⟩, 0⟩ :=
  { levelInv := ⟨fun _ _ _ => le_rfl, fun _ => Nat.zero_le _⟩
    sizeInv := fun _ => ⟨by simp [(I.budget_pos _).le], fun h => by simp at h⟩
    activeLe := Nat.zero_le n
    sep := fun _ _ hr => absurd hr (Nat.not_lt_zero _)
    activeEF1 := fun _ _ hne => by simp at hne
    denserInfeas := fun _ _ _ ⟨_, hc, _⟩ => by simp at hc
    finCharity := fun _ hr => absurd hr (Nat.not_lt_zero _)
    finPair := fun _ _ hr => absurd hr (Nat.not_lt_zero _)
    finAct := fun _ _ hr => absurd hr (Nat.not_lt_zero _) }

private theorem pairGuarantee_of_ef1 (I : BudgetInstance n m R) {alloc : BundleAllocation n m}
    {r j : Fin n}
    (hef1 : (alloc.bundle j).Nonempty →
      ∃ g ∈ alloc.bundle j, I.bundleVal ((alloc.bundle j).erase g) ≤ I.bundleVal (alloc.bundle r)) :
    I.PairGuarantee alloc r j := by
  intro T hT _ hTne
  have hjne : (alloc.bundle j).Nonempty := hTne.mono hT
  obtain ⟨g, _, hgle⟩ := hef1 hjne
  have hex : ∃ e ∈ T, I.bundleVal (T.erase e) ≤ I.bundleVal (alloc.bundle r) := by
    by_cases hgT : g ∈ T
    · exact ⟨g, hgT, (I.bundleVal_mono (Finset.erase_subset_erase g hT)).trans hgle⟩
    · obtain ⟨e, heT⟩ := hTne
      have hsub : T.erase e ⊆ (alloc.bundle j).erase g := by
        intro x hx
        have hxT : x ∈ T := Finset.mem_of_mem_erase hx
        exact Finset.mem_erase.2 ⟨fun hEq => hgT (hEq ▸ hxT), hT hxT⟩
      exact ⟨e, heT, (I.bundleVal_mono hsub).trans hgle⟩
  obtain ⟨e, heT, hle⟩ := hex
  refine ⟨⟨e, heT, ?_⟩, fun κ hκ _ => ⟨e, heT, ?_⟩⟩
  · have hhalf : (1 / 2 : R) ≤ 1 := by norm_num
    exact (mul_le_mul_of_nonneg_right hhalf (I.bundleVal_nonneg _)).trans (by simpa using hle)
  · have hle1 : (1 - 1 / κ : R) ≤ 1 := by
      have : 0 ≤ (1 / κ : R) := div_nonneg zero_le_one hκ.le
      linarith
    exact (mul_le_mul_of_nonneg_right hle1 (I.bundleVal_nonneg _)).trans (by simpa using hle)

private theorem pairGuarantee_of_finAct (I : BudgetInstance n m R) (hmono : Monotone I.budget)
    {st : Alg1State n m} {r a : Fin n} (hrel : I.FinalizedActiveRel st r a)
    (hact_a : st.activeStart ≤ a.val) :
    I.PairGuarantee st.alloc r a := by
  obtain ⟨i, P, hri, hi_fin, hvi_le, _, _, hPsub, hPdense, hPef1, hPsuf, hPzero, hPgrow, _⟩ := hrel
  have hBi_ge : I.budget r ≤ I.budget i := hmono hri
  have hia : i ≠ a := fun hEq => by omega
  have hPne : P.Nonempty := by
    rcases P.eq_empty_or_nonempty with rfl | hne
    · rw [bundleSize_empty] at hPzero
      exact absurd hPzero (not_lt_of_ge (I.budget_pos _).le)
    · exact hne
  obtain ⟨g, hgP, hgdense, hgval⟩ := hPef1 hPne
  intro T hT hsT hTne
  have hsT_Bi : I.bundleSize T ≤ I.budget i := hsT.trans hBi_ge
  have hvT_le_P : I.bundleVal T ≤ I.bundleVal P := by
    rcases (st.alloc.bundle a \ P).eq_empty_or_nonempty with hemp | hne_diff
    · have hTP : T ⊆ P := fun x hx => by
        by_contra hxP
        have : x ∈ st.alloc.bundle a \ P := Finset.mem_sdiff.2 ⟨hT hx, hxP⟩
        exact absurd (hemp ▸ this) (Finset.notMem_empty x)
      exact I.bundleVal_mono hTP
    · have hsP_gt : I.budget i < I.bundleSize P := hPgrow hne_diff
      refine I.bundleVal_le_of_density_ge_of_size_le (hsT_Bi.trans hsP_gt.le) ?_
      intro x hx y hy
      exact hPdense x (Finset.mem_sdiff.1 hx).1 y
        (Finset.mem_sdiff.2 ⟨hT (Finset.mem_sdiff.1 hy).1, (Finset.mem_sdiff.1 hy).2⟩)
  constructor
  · by_cases hgT : g ∈ T
    · refine ⟨g, hgT, ?_⟩
      have hTe_le : I.bundleVal (T.erase g) ≤ I.bundleVal (P.erase g) := by
        rw [I.bundleVal_erase hgT, I.bundleVal_erase hgP]
        linarith
      have hle : I.bundleVal (T.erase g) ≤ I.bundleVal (st.alloc.bundle r) :=
        hTe_le.trans (hgval.trans hvi_le)
      have hhalf : (1 / 2 : R) ≤ 1 := by norm_num
      exact (mul_le_mul_of_nonneg_right hhalf (I.bundleVal_nonneg _)).trans (by simpa using hle)
    · let T₁ := T ∩ P
      let T₂ := T \ P
      have hT₁_sub : T₁ ⊆ P.erase g := fun x hx =>
        Finset.mem_erase.2 ⟨fun hEq => hgT (hEq ▸ (Finset.mem_inter.1 hx).1),
          (Finset.mem_inter.1 hx).2⟩
      have hvT₁ : I.bundleVal T₁ ≤ I.bundleVal (st.alloc.bundle r) :=
        (I.bundleVal_mono hT₁_sub).trans (hgval.trans hvi_le)
      rcases T₂.eq_empty_or_nonempty with hemp₂ | hne₂
      · obtain ⟨e, heT⟩ := hTne
        refine ⟨e, heT, ?_⟩
        have hTsub : T ⊆ T₁ := fun x hx => by
          by_contra hx1
          have hxP : x ∉ P := fun h => hx1 (Finset.mem_inter.2 ⟨hx, h⟩)
          exact absurd (hemp₂ ▸ Finset.mem_sdiff.2 ⟨hx, hxP⟩) (Finset.notMem_empty x)
        have hle : I.bundleVal (T.erase e) ≤ I.bundleVal (st.alloc.bundle r) :=
          ((I.bundleVal_erase_le e T).trans (I.bundleVal_mono hTsub)).trans hvT₁
        have hhalf : (1 / 2 : R) ≤ 1 := by norm_num
        exact (mul_le_mul_of_nonneg_right hhalf (I.bundleVal_nonneg _)).trans (by simpa using hle)
      · have hsT₂ : I.bundleSize T₂ ≤ I.budget i :=
          (I.bundleSize_mono Finset.sdiff_subset).trans hsT_Bi
        have hW : ∀ e ∈ T₂, I.budget i < I.bundleSize
            (insert e ((st.alloc.bundle i).filter fun x => I.density e ≤ I.density x)) := by
          intro e he
          have hea : e ∈ st.alloc.bundle a \ P :=
            Finset.mem_sdiff.2 ⟨hT (Finset.mem_sdiff.1 he).1, (Finset.mem_sdiff.1 he).2⟩
          have henot : e ∉ (st.alloc.bundle i).filter fun x => I.density e ≤ I.density x :=
            fun hmem =>
              Finset.disjoint_left.1 (st.alloc.pairwiseDisjoint hia)
                (Finset.mem_filter.1 hmem).1 (Finset.mem_sdiff.1 hea).1
          rw [I.bundleSize_insert henot]
          exact hPsuf e hea
        obtain ⟨e, heT₂, hvT₂⟩ := I.exists_erase_val_le_of_dense_prefix_gt hsT₂ hne₂ hW
        have heT : e ∈ T := (Finset.mem_sdiff.1 heT₂).1
        refine ⟨e, heT, ?_⟩
        have hdisj : Disjoint T₁ (T₂.erase e) :=
          Finset.disjoint_left.2 fun x hx1 hx2 =>
            (Finset.mem_sdiff.1 (Finset.mem_of_mem_erase hx2)).2 (Finset.mem_inter.1 hx1).2
        have hunion : T.erase e = T₁ ∪ T₂.erase e := by
          ext x
          simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff,
            T₁, T₂]
          by_cases hxP : x ∈ P
          · have hxe : x ≠ e := fun hEq => (Finset.mem_sdiff.1 heT₂).2 (hEq ▸ hxP)
            tauto
          · tauto
        rw [hunion, I.bundleVal_union hdisj]
        linarith [hvT₂.trans hvi_le]
  · intro κ hκ hκ_bound
    obtain ⟨e, heT⟩ := hTne
    refine ⟨e, heT, ?_⟩
    by_cases hκ1 : 1 ≤ κ
    · have hcoeff_nonneg : 0 ≤ (1 - 1 / κ : R) := by
        have : (1 / κ : R) ≤ 1 := (div_le_one hκ).2 hκ1
        linarith
      have hPpos : 0 < I.bundleSize P := I.bundleSize_pos hPne
      have hsg_le : I.size g / I.bundleSize P ≤ 1 / κ := by
        rw [div_le_div_iff₀ hPpos hκ, one_mul]
        have h1 : I.size g ≤ I.budget ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) r.isLt⟩ / κ :=
          hκ_bound _ g
        have h2 : I.size g * κ ≤ I.budget ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) r.isLt⟩ :=
          (le_div_iff₀ hκ).1 h1
        linarith
      have h1 : (1 - 1 / κ) * I.bundleVal (T.erase e) ≤ (1 - 1 / κ) * I.bundleVal P :=
        mul_le_mul_of_nonneg_left ((I.bundleVal_erase_le e T).trans hvT_le_P) hcoeff_nonneg
      have h2 : (1 - 1 / κ) * I.bundleVal P ≤
          (1 - I.size g / I.bundleSize P) * I.bundleVal P :=
        mul_le_mul_of_nonneg_right (by linarith) (I.bundleVal_nonneg P)
      have h3 : (1 - I.size g / I.bundleSize P) * I.bundleVal P ≤ I.bundleVal (P.erase g) :=
        I.bundleVal_erase_minDensity_ge hgP hgdense
      exact h1.trans (h2.trans (h3.trans (hgval.trans hvi_le)))
    · push Not at hκ1
      have hcoeff_nonpos : (1 - 1 / κ : R) ≤ 0 := by
        have : (1 : R) ≤ 1 / κ := (one_le_div hκ).2 hκ1.le
        linarith
      exact (mul_nonpos_of_nonpos_of_nonneg hcoeff_nonpos (I.bundleVal_nonneg _)).trans
        (I.bundleVal_nonneg _)

/-- **Lemma 4.5** of `arXiv:2106.14446` (arbitrary agent tie-breaking):
When an active agent `i` (chosen by any valid `pickAgent` with minimum active bundle value) is
actively finalized by swapping with the largest index `j` at level `l(i)` and deactivating all
agents `k ≤ j`, every newly finalized agent `k` satisfies `B_k ≤ B_j` and
`v(X'_k) ≥ v(X'_j)`. -/
theorem alg1_active_finalize_bound_with (I : BudgetInstance n m R) (hmono : Monotone I.budget)
    {pickAgent : (alloc : BundleAllocation n m) → (S : Finset (Fin n)) → S.Nonempty → Fin n}
    (hpA : I.IsMinValAgentSelector pickAgent)
    {alloc : BundleAllocation n m} {level : Fin n → Fin n} {activeStart : ℕ}
    (hact : activeStart < n) {k : Fin n} (hk_act : activeStart ≤ k.val)
    (hk_le : k ≤ largestAtLevel level
      (pickAgent alloc (Finset.univ.filter fun r : Fin n => activeStart ≤ r.val)
        ⟨⟨activeStart, hact⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, le_rfl⟩⟩)) :
    let activeSet := Finset.univ.filter fun r : Fin n => activeStart ≤ r.val
    let hAne : activeSet.Nonempty :=
      ⟨⟨activeStart, hact⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, le_rfl⟩⟩
    let i := pickAgent alloc activeSet hAne
    let j := largestAtLevel level i
    let alloc' := alloc.relabel (Equiv.swap i j)
    I.budget k ≤ I.budget j ∧ I.bundleVal (alloc'.bundle j) ≤ I.bundleVal (alloc'.bundle k) := by
  dsimp only
  set activeSet := Finset.univ.filter fun r : Fin n => activeStart ≤ r.val
  have hAne : activeSet.Nonempty :=
    ⟨⟨activeStart, hact⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, le_rfl⟩⟩
  set i := pickAgent alloc activeSet hAne
  set j := largestAtLevel level i
  refine ⟨hmono hk_le, ?_⟩
  rw [BundleAllocation.relabel_bundle, BundleAllocation.relabel_bundle, Equiv.swap_apply_right]
  have hsw_act : Equiv.swap i j k ∈ activeSet := by
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    by_cases hki : k = i
    · rw [hki, Equiv.swap_apply_left]
      exact (Finset.mem_filter.1 (hpA alloc activeSet hAne).1).2.trans
        (le_largestAtLevel level i)
    · by_cases hkj : k = j
      · rw [hkj, Equiv.swap_apply_right]
        exact (Finset.mem_filter.1 (hpA alloc activeSet hAne).1).2
      · rw [Equiv.swap_apply_of_ne_of_ne hki hkj]
        exact hk_act
  exact (hpA alloc activeSet hAne).2 _ hsw_act

/-- **Lemma 4.5** of `arXiv:2106.14446` (canonical smallest-index tie-breaker). -/
theorem alg1_active_finalize_bound (I : BudgetInstance n m R) (hmono : Monotone I.budget)
    {alloc : BundleAllocation n m} {level : Fin n → Fin n} {activeStart : ℕ}
    (hact : activeStart < n) {k : Fin n} (hk_act : activeStart ≤ k.val)
    (hk_le : k ≤ largestAtLevel level
      (I.minValAgent alloc (Finset.univ.filter fun r : Fin n => activeStart ≤ r.val)
        ⟨⟨activeStart, hact⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, le_rfl⟩⟩)) :
    let activeSet := Finset.univ.filter fun r : Fin n => activeStart ≤ r.val
    let hAne : activeSet.Nonempty :=
      ⟨⟨activeStart, hact⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, le_rfl⟩⟩
    let i := I.minValAgent alloc activeSet hAne
    let j := largestAtLevel level i
    let alloc' := alloc.relabel (Equiv.swap i j)
    I.budget k ≤ I.budget j ∧ I.bundleVal (alloc'.bundle j) ≤ I.bundleVal (alloc'.bundle k) :=
  I.alg1_active_finalize_bound_with hmono I.isMinValAgentSelector_minValAgent hact hk_act hk_le

private theorem alg1_step_commit (I : BudgetInstance n m R) (hmono : Monotone I.budget)
    {pickAgent : (alloc : BundleAllocation n m) → (S : Finset (Fin n)) → S.Nonempty → Fin n}
    {pickItem : (alloc : BundleAllocation n m) → Fin n → (U : Finset (Fin m)) →
      U.Nonempty → Fin m}
    (hpA : I.IsMinValAgentSelector pickAgent) (hpI : I.IsDensestItemSelector pickItem)
    {st : Alg1State n m} (hInv : I.Alg1Inv st) (hact : st.activeStart < n)
    {g : Fin m} {alloc' : BundleAllocation n m} {level' : Fin n → Fin n}
    (hres : (I.tryBestItemLoopWith pickItem (charity st.alloc).card st.alloc st.level
      (pickAgent st.alloc (Finset.univ.filter fun k : Fin n => st.activeStart ≤ k.val)
        ⟨⟨st.activeStart, hact⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, le_rfl⟩⟩)
      (charity st.alloc) Finset.Subset.rfl).ret = some (g, alloc', level')) :
    I.Alg1Inv ⟨alloc', level', st.activeStart⟩ ∧
      (charity alloc').card < (charity st.alloc).card := by
  let activeSet : Finset (Fin n) := Finset.univ.filter fun k : Fin n => st.activeStart ≤ k.val
  have hAne : activeSet.Nonempty :=
    ⟨⟨st.activeStart, hact⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, le_rfl⟩⟩
  let i := pickAgent st.alloc activeSet hAne
  have hi_act : st.activeStart ≤ i.val := (Finset.mem_filter.1 (hpA _ _ hAne).1).2
  have htb := I.tryBestItemLoopWith_spec hpI (charity st.alloc).card st.alloc st.level i
    (charity st.alloc) Finset.Subset.rfl le_rfl
  rw [hres] at htb
  obtain ⟨hgC, htf, hfail_denser⟩ := htb
  have hg : g ∉ st.alloc.allocatedGoods := mem_charity_iff.1 hgC
  have hts := I.tryFit_spec hmono hInv.levelInv hInv.sizeInv i g hg
  rw [htf] at hts
  obtain ⟨hL', hS', hfixL, hincL, σ, hfixσ, hA'⟩ := hts
  have hσ_fin : ∀ r : Fin n, r.val < st.activeStart → σ r = r :=
    fun r hr => hfixσ r (Nat.lt_of_lt_of_le hr hi_act)
  have hσ_symm_fin : ∀ r : Fin n, r.val < st.activeStart → σ.symm r = r := fun r hr => by
    have := congrArg σ.symm (hσ_fin r hr); simpa only [Equiv.symm_apply_apply] using this.symm
  have hσ_act : ∀ a : Fin n, st.activeStart ≤ a.val → st.activeStart ≤ (σ a).val := fun a ha => by
    by_contra hlt; push Not at hlt
    have hEq := hσ_symm_fin (σ a) hlt; rw [Equiv.symm_apply_apply] at hEq; omega
  have hbundle_fin : ∀ r : Fin n, r.val < st.activeStart → alloc'.bundle r = st.alloc.bundle r :=
    fun r hr => by
      have hri : r ≠ i := fun hEq => by omega
      rw [hA', BundleAllocation.relabel_bundle, hσ_fin r hr,
        BundleAllocation.giveGood_bundle_of_ne _ _ _ hri]
  have hlevel_fin : ∀ r : Fin n, r.val < st.activeStart → level' r = st.level r :=
    fun r hr => hfixL r (Nat.lt_of_lt_of_le hr hi_act)
  have hchar' : charity alloc' = (charity st.alloc).erase g := by
    rw [hA', charity_relabel, charity_giveGood]
  have hcard_lt : (charity alloc').card < (charity st.alloc).card := by
    rw [hchar']; exact Finset.card_erase_lt_of_mem hgC
  have hbundle_sup : ∀ k : Fin n, st.alloc.bundle (σ k) ⊆ alloc'.bundle k := fun k => by
    rw [hA', BundleAllocation.relabel_bundle]
    by_cases hσi : σ k = i
    · rw [hσi, BundleAllocation.giveGood_bundle_self]; exact Finset.subset_insert g _
    · rw [BundleAllocation.giveGood_bundle_of_ne _ _ _ hσi]
  have hfeas_give :
      I.IsFeasibleSizes (fun k => I.bundleSize ((st.alloc.giveGood i g hg).bundle k)) := by
    rw [← I.isFeasibleConfig_iff_isFeasibleSizes]
    exact ⟨σ, by rw [← hA']; exact I.isBudgetFeasible_of_invariants hmono hL' hS'⟩
  have hg_min_i : ∀ x ∈ st.alloc.bundle i, I.density g ≤ I.density x := fun x hx => by
    by_contra hlt; push Not at hlt
    apply hInv.denserInfeas i g hgC ⟨x, hx, hlt⟩
    refine I.isFeasibleSizes_of_le (fun k => ?_) hfeas_give
    by_cases hki : k = i
    · rw [hki, Function.update_self, BundleAllocation.giveGood_bundle_self]
      have hg_not_i : g ∉ st.alloc.bundle i := fun hmem =>
        hg (BundleAllocation.mem_allocatedGoods.2 ⟨i, hmem⟩)
      rw [I.bundleSize_insert hg_not_i]
      linarith [I.bundleSize_mono (Finset.filter_subset
        (fun y => I.density g ≤ I.density y) (st.alloc.bundle i))]
    · rw [Function.update_of_ne hki, BundleAllocation.giveGood_bundle_of_ne _ _ _ hki]
  refine ⟨?_, hcard_lt⟩
  refine
    { levelInv := hL', sizeInv := hS', activeLe := hInv.activeLe
      sep := fun r a hr ha => by
        dsimp only at hr ha ⊢; rw [hlevel_fin r hr]; exact (hInv.sep r a hr ha).trans_le (hincL a)
      activeEF1 := ?_, denserInfeas := ?_, finCharity := ?_, finPair := ?_, finAct := ?_ }
  · intro a ha hne
    by_cases hσi : σ a = i
    · have hba : alloc'.bundle a = insert g (st.alloc.bundle i) := by
        rw [hA', BundleAllocation.relabel_bundle, hσi, BundleAllocation.giveGood_bundle_self]
      refine ⟨g, hba ▸ Finset.mem_insert_self g _, fun x hx => ?_, fun b hb => ?_⟩
      · rw [hba, Finset.mem_insert] at hx; exact hx.elim (fun h => h ▸ le_rfl) (hg_min_i x)
      · have hg_not_i : g ∉ st.alloc.bundle i := fun hmem =>
          hg (BundleAllocation.mem_allocatedGoods.2 ⟨i, hmem⟩)
        rw [hba, Finset.erase_insert hg_not_i]
        have hmin := (hpA st.alloc activeSet hAne).2 _
          (Finset.mem_filter.2 ⟨Finset.mem_univ _, hσ_act b hb⟩)
        exact hmin.trans (I.bundleVal_mono (hbundle_sup b))
    · have hba : alloc'.bundle a = st.alloc.bundle (σ a) := by
        rw [hA', BundleAllocation.relabel_bundle, BundleAllocation.giveGood_bundle_of_ne _ _ _ hσi]
      obtain ⟨g₀, hg₀, hgd₀, hgval₀⟩ := hInv.activeEF1 (σ a) (hσ_act a ha) (hba ▸ hne)
      refine ⟨g₀, hba ▸ hg₀, fun x hx => hgd₀ x (hba ▸ hx), fun b hb => ?_⟩
      rw [hba]; exact (hgval₀ (σ b) (hσ_act b hb)).trans (I.bundleVal_mono (hbundle_sup b))
  · intro k e heC ⟨c, hc, hcd⟩
    have heC_old : e ∈ charity st.alloc := Finset.mem_of_mem_erase (hchar' ▸ heC)
    by_cases hσi : σ k = i
    · have hbk : alloc'.bundle k = insert g (st.alloc.bundle i) := by
        rw [hA', BundleAllocation.relabel_bundle, hσi, BundleAllocation.giveGood_bundle_self]
      by_cases hex_old : ∃ c₀ ∈ st.alloc.bundle i, I.density c₀ < I.density e
      · intro hfeas'
        apply hInv.denserInfeas i e heC_old hex_old
        rw [← I.isFeasibleSizes_comp_perm _ σ]
        refine I.isFeasibleSizes_of_le (fun r => ?_) hfeas'
        by_cases hrk : r = k
        · subst hrk; rw [Function.comp_apply, hσi, Function.update_self, Function.update_self]
          have hsub : (st.alloc.bundle i).filter (fun x => I.density e ≤ I.density x) ⊆
              (alloc'.bundle r).filter (fun x => I.density e ≤ I.density x) :=
            Finset.filter_subset_filter _ (hbk ▸ Finset.subset_insert g _)
          linarith [I.bundleSize_mono hsub]
        · have hσr : σ r ≠ i := fun hEq => hrk (σ.injective (hEq.trans hσi.symm))
          rw [Function.comp_apply, Function.update_of_ne hσr, Function.update_of_ne hrk]
          exact I.bundleSize_mono (hbundle_sup r)
      · push Not at hex_old; rw [hbk, Finset.mem_insert] at hc
        have hcg : c = g := hc.elim id fun hci => absurd hcd (not_lt_of_ge (hex_old c hci))
        rw [hcg] at hcd
        have hnotf_e : ¬ I.IsFeasibleConfig (st.alloc.giveGood i e (mem_charity_iff.1 heC_old)) :=
          (I.tryFit_isSome_iff_isFeasibleConfig hmono hInv.levelInv hInv.sizeInv i e _).not.1
            (by rw [hfail_denser e heC_old hcd]; simp)
        intro hfeas'; apply hnotf_e
        rw [I.isFeasibleConfig_iff_isFeasibleSizes, ← I.isFeasibleSizes_comp_perm _ σ]
        refine I.isFeasibleSizes_of_le (fun r => ?_) hfeas'
        by_cases hrk : r = k
        · subst hrk
          rw [Function.comp_apply, hσi, BundleAllocation.giveGood_bundle_self, Function.update_self]
          have he_not_i : e ∉ st.alloc.bundle i := fun hmem =>
            (mem_charity_iff.1 heC_old) (BundleAllocation.mem_allocatedGoods.2 ⟨i, hmem⟩)
          have hfilt : (alloc'.bundle r).filter (fun x => I.density e ≤ I.density x) =
              st.alloc.bundle i := Finset.ext fun x => by
            rw [hbk, Finset.mem_filter, Finset.mem_insert]
            exact ⟨fun ⟨h, hle⟩ => h.elim (fun h => absurd hcd (not_lt_of_ge (h ▸ hle))) id,
              fun hxi => ⟨Or.inr hxi, hex_old x hxi⟩⟩
          rw [hfilt, I.bundleSize_insert he_not_i]
        · have hσr : σ r ≠ i := fun hEq => hrk (σ.injective (hEq.trans hσi.symm))
          rw [Function.comp_apply, BundleAllocation.giveGood_bundle_of_ne _ _ _ hσr,
            Function.update_of_ne hrk]
          exact I.bundleSize_mono (hbundle_sup r)
    · have hbk : alloc'.bundle k = st.alloc.bundle (σ k) := by
        rw [hA', BundleAllocation.relabel_bundle, BundleAllocation.giveGood_bundle_of_ne _ _ _ hσi]
      intro hfeas'; apply hInv.denserInfeas (σ k) e heC_old ⟨c, hbk ▸ hc, hcd⟩
      rw [← I.isFeasibleSizes_comp_perm _ σ]
      refine I.isFeasibleSizes_of_le (fun r => ?_) hfeas'
      by_cases hrk : r = k
      · subst hrk; rw [Function.comp_apply, Function.update_self, Function.update_self, hbk]
      · have hσr : σ r ≠ σ k := fun hEq => hrk (σ.injective hEq)
        rw [Function.comp_apply, Function.update_of_ne hσr, Function.update_of_ne hrk]
        exact I.bundleSize_mono (hbundle_sup r)
  · intro r hr; obtain ⟨i₀, hri₀, hi₀_fin, hvi₀, hblock₀⟩ := hInv.finCharity r hr
    refine ⟨i₀, hri₀, hi₀_fin, ?_, fun e heC => ?_⟩
    · rw [hbundle_fin i₀ hi₀_fin, hbundle_fin r hr]; exact hvi₀
    · rw [hbundle_fin i₀ hi₀_fin]; exact hblock₀ e (Finset.mem_of_mem_erase (hchar' ▸ heC))
  · intro r j hr hj T hT hsT hTne; rw [hbundle_fin j hj] at hT; rw [hbundle_fin r hr]
    exact hInv.finPair r j hr hj T hT hsT hTne
  · intro r a hr ha
    obtain ⟨i₀, P, hri₀, hi₀_fin, hvi₀, hnotf₀, hblock₀, hPsub, hPdense, hPef1, hPsuf,
      hPzero, hPgrow, hAct_fin⟩ := hInv.finAct r (σ a) hr (hσ_act a ha)
    refine ⟨i₀, P, hri₀, hi₀_fin, ?_, ?_, ?_, hPsub.trans (hbundle_sup a), ?_, ?_, ?_, hPzero,
      ?_, ?_⟩
    · rw [hbundle_fin i₀ hi₀_fin, hbundle_fin r hr]; exact hvi₀
    · intro e heC hfeas'; apply hnotf₀ e (Finset.mem_of_mem_erase (hchar' ▸ heC))
      rw [← I.isFeasibleSizes_comp_perm _ σ]
      refine I.isFeasibleSizes_of_le (fun k => ?_) hfeas'
      by_cases hk : k = i₀
      · subst hk; rw [Function.comp_apply, hσ_fin k hi₀_fin, Function.update_self,
          Function.update_self, hbundle_fin k hi₀_fin]
      · have hσk : σ k ≠ i₀ := fun hEq => hk (by
          rw [← hσ_symm_fin i₀ hi₀_fin, ← hEq, Equiv.symm_apply_apply])
        rw [Function.comp_apply, Function.update_of_ne hσk, Function.update_of_ne hk]
        exact I.bundleSize_mono (hbundle_sup k)
    · intro e heC; rw [hbundle_fin i₀ hi₀_fin]
      exact hblock₀ e (Finset.mem_of_mem_erase (hchar' ▸ heC))
    · intro x hxP y hy
      by_cases hσi : σ a = i
      · have hba : alloc'.bundle a = insert g (st.alloc.bundle i) := by
          rw [hA', BundleAllocation.relabel_bundle, hσi, BundleAllocation.giveGood_bundle_self]
        have hy_mem := (Finset.mem_sdiff.1 hy).1; rw [hba, Finset.mem_insert] at hy_mem
        rcases hy_mem with rfl | hyi
        · exact hg_min_i x (hσi ▸ hPsub hxP)
        · exact hPdense x hxP y (Finset.mem_sdiff.2 ⟨hσi ▸ hyi, (Finset.mem_sdiff.1 hy).2⟩)
      · have hba : alloc'.bundle a = st.alloc.bundle (σ a) := by
          rw [hA', BundleAllocation.relabel_bundle,
            BundleAllocation.giveGood_bundle_of_ne _ _ _ hσi]
        exact hPdense x hxP y (hba ▸ hy)
    · rw [hbundle_fin i₀ hi₀_fin]; exact hPef1
    · intro e he; rw [hbundle_fin i₀ hi₀_fin]
      by_cases hσi : σ a = i
      · have hba : alloc'.bundle a = insert g (st.alloc.bundle i) := by
          rw [hA', BundleAllocation.relabel_bundle, hσi, BundleAllocation.giveGood_bundle_self]
        have he_mem := (Finset.mem_sdiff.1 he).1; rw [hba, Finset.mem_insert] at he_mem
        rcases he_mem with rfl | hei
        · exact hblock₀ e hgC
        · exact hPsuf e (Finset.mem_sdiff.2 ⟨hσi ▸ hei, (Finset.mem_sdiff.1 he).2⟩)
      · have hba : alloc'.bundle a = st.alloc.bundle (σ a) := by
          rw [hA', BundleAllocation.relabel_bundle,
            BundleAllocation.giveGood_bundle_of_ne _ _ _ hσi]
        exact hPsuf e (hba ▸ he)
    · intro hdiff_ne
      by_cases hσi : σ a = i
      · by_cases hold_ne : (st.alloc.bundle (σ a) \ P).Nonempty
        · exact hPgrow hold_ne
        · rw [Finset.not_nonempty_iff_eq_empty] at hold_ne
          have hPeq : P = st.alloc.bundle i := by
            rw [← hσi]; exact Finset.Subset.antisymm hPsub fun x hx => by
              by_contra hxP
              exact absurd (hold_ne ▸ Finset.mem_sdiff.2 ⟨hx, hxP⟩) (Finset.notMem_empty x)
          rw [hPeq]; by_contra hleBi; push Not at hleBi; apply hnotf₀ g hgC
          have hi₀_lt_i : i₀ < i := Nat.lt_of_lt_of_le hi₀_fin hi_act
          have hprefix : ∀ k : Fin n, k < i₀ → I.bundleSize (st.alloc.bundle k) ≤ I.budget k :=
            fun k _ => I.isBudgetFeasible_of_invariants hmono hInv.levelInv hInv.sizeInv k
          have hsi₀_le : I.bundleSize (st.alloc.bundle i₀) ≤ I.bundleSize (st.alloc.bundle i) :=
            (hInv.sizeInv i₀).1.trans (I.budget_lt_bundleSize_of_level_lt hmono hInv.sizeInv
              (hInv.sep i₀ i hi₀_fin hi_act)).le
          have hfa : I.IsFeasibleSizes (Function.update (fun k => I.bundleSize (st.alloc.bundle k))
              i (I.bundleSize (st.alloc.bundle i) + I.size g)) := by
            refine I.isFeasibleSizes_of_le (fun k => ?_) hfeas_give
            by_cases hki : k = i
            · rw [hki]
              have hg_not_i : g ∉ st.alloc.bundle i := fun hmem =>
                hg (BundleAllocation.mem_allocatedGoods.2 ⟨i, hmem⟩)
              rw [Function.update_self, BundleAllocation.giveGood_bundle_self,
                I.bundleSize_insert hg_not_i]
            · rw [Function.update_of_ne hki, BundleAllocation.giveGood_bundle_of_ne _ _ _ hki]
          exact I.isFeasibleSizes_update_of_le hmono hi₀_lt_i hprefix hsi₀_le hleBi hfa
      · have hba : alloc'.bundle a = st.alloc.bundle (σ a) := by
          rw [hA', BundleAllocation.relabel_bundle,
            BundleAllocation.giveGood_bundle_of_ne _ _ _ hσi]
        exact hPgrow (hba ▸ hdiff_ne)
    · intro hrne; rw [hbundle_fin r hr] at hrne ⊢
      obtain ⟨g₀, hg₀, hle⟩ := hAct_fin hrne
      exact ⟨g₀, hg₀, hle.trans (I.bundleVal_mono (hbundle_sup a))⟩

private theorem alg1_step_finalize (I : BudgetInstance n m R) (hmono : Monotone I.budget)
    {pickAgent : (alloc : BundleAllocation n m) → (S : Finset (Fin n)) → S.Nonempty → Fin n}
    {pickItem : (alloc : BundleAllocation n m) → Fin n → (U : Finset (Fin m)) →
      U.Nonempty → Fin m}
    (hpA : I.IsMinValAgentSelector pickAgent) (hpI : I.IsDensestItemSelector pickItem)
    {st : Alg1State n m} (hInv : I.Alg1Inv st) (hact : st.activeStart < n)
    (hres : (I.tryBestItemLoopWith pickItem (charity st.alloc).card st.alloc st.level
      (pickAgent st.alloc (Finset.univ.filter fun k : Fin n => st.activeStart ≤ k.val)
        ⟨⟨st.activeStart, hact⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, le_rfl⟩⟩)
      (charity st.alloc) Finset.Subset.rfl).ret = none) :
    let activeSet := Finset.univ.filter fun k : Fin n => st.activeStart ≤ k.val
    let hAne : activeSet.Nonempty :=
      ⟨⟨st.activeStart, hact⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, le_rfl⟩⟩
    let i := pickAgent st.alloc activeSet hAne
    let j := largestAtLevel st.level i
    let alloc' := st.alloc.relabel (Equiv.swap i j)
    I.Alg1Inv ⟨alloc', st.level, j.val + 1⟩ ∧ st.activeStart < j.val + 1 := by
  dsimp only
  set activeSet : Finset (Fin n) := Finset.univ.filter fun k : Fin n => st.activeStart ≤ k.val
  have hAne : activeSet.Nonempty :=
    ⟨⟨st.activeStart, hact⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, le_rfl⟩⟩
  set i := pickAgent st.alloc activeSet hAne
  have hi_act : st.activeStart ≤ i.val := (Finset.mem_filter.1 (hpA _ _ hAne).1).2
  set j := largestAtLevel st.level i
  have hij : i ≤ j := le_largestAtLevel st.level i
  have hj_act : st.activeStart ≤ j.val := hi_act.trans hij
  have hlev_j : st.level j = st.level i := level_largestAtLevel st.level i
  set sw : Equiv.Perm (Fin n) := Equiv.swap i j
  set alloc' := st.alloc.relabel sw
  have hsw_fin : ∀ r : Fin n, r.val < st.activeStart → sw r = r := fun r hr =>
    Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
  have hsw_act : ∀ a : Fin n, st.activeStart ≤ a.val → st.activeStart ≤ (sw a).val := by
    intro a ha
    by_cases hai : a = i
    · rw [hai, Equiv.swap_apply_left]; exact hj_act
    · by_cases haj : a = j
      · rw [haj, Equiv.swap_apply_right]; exact hi_act
      · rw [Equiv.swap_apply_of_ne_of_ne hai haj]; exact ha
  have hsw_gt : ∀ a : Fin n, j.val + 1 ≤ a.val → sw a = a := fun a ha =>
    Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
  have hbundle_fin : ∀ r : Fin n, r.val < st.activeStart → alloc'.bundle r = st.alloc.bundle r :=
    fun r hr => by rw [BundleAllocation.relabel_bundle, hsw_fin r hr]
  have hbundle_gt : ∀ a : Fin n, j.val + 1 ≤ a.val → alloc'.bundle a = st.alloc.bundle a :=
    fun a ha => by rw [BundleAllocation.relabel_bundle, hsw_gt a ha]
  have hS' : I.SizeInvariant alloc' st.level := I.sizeInvariant_relabel_swap hInv.sizeInv hlev_j
  have hfeas' : I.IsBudgetFeasible alloc' :=
    I.isBudgetFeasible_of_invariants hmono hInv.levelInv hS'
  have htb := I.tryBestItemLoopWith_spec hpI (charity st.alloc).card st.alloc st.level i
    (charity st.alloc) Finset.Subset.rfl le_rfl
  rw [hres] at htb
  have hnotf_j : ∀ e ∈ charity alloc',
      ¬ I.IsFeasibleSizes (Function.update (fun k => I.bundleSize (alloc'.bundle k)) j
          (I.bundleSize (alloc'.bundle j) + I.size e)) := by
    intro e heC hfeas_u
    have heC_old : e ∈ charity st.alloc := by rwa [charity_relabel] at heC
    have hnotf_e : ¬ I.IsFeasibleConfig (st.alloc.giveGood i e (mem_charity_iff.1 heC_old)) :=
      (I.tryFit_isSome_iff_isFeasibleConfig hmono hInv.levelInv hInv.sizeInv i e _).not.1
        (by rw [htb e heC_old]; simp)
    apply hnotf_e
    rw [I.isFeasibleConfig_iff_isFeasibleSizes, ← I.isFeasibleSizes_comp_perm _ sw]
    refine I.isFeasibleSizes_of_le (fun k => ?_) hfeas_u
    by_cases hkj : k = j
    · rw [hkj]
      have hswk : sw j = i := Equiv.swap_apply_right i j
      have he_not_i : e ∉ st.alloc.bundle i := fun hmem =>
        (mem_charity_iff.1 heC_old) (BundleAllocation.mem_allocatedGoods.2 ⟨i, hmem⟩)
      rw [Function.comp_apply, hswk, BundleAllocation.giveGood_bundle_self, Function.update_self,
        BundleAllocation.relabel_bundle, hswk, I.bundleSize_insert he_not_i]
    · have hswk : sw k ≠ i := fun hEq => hkj (by have := congrArg sw hEq; simpa [sw] using this)
      rw [Function.comp_apply, BundleAllocation.giveGood_bundle_of_ne _ _ _ hswk,
        Function.update_of_ne hkj, BundleAllocation.relabel_bundle]
  have hdenser' : ∀ (k : Fin n) (e : Fin m), e ∈ charity alloc' →
      (∃ c ∈ alloc'.bundle k, I.density c < I.density e) →
      ¬ I.IsFeasibleSizes (Function.update (fun r => I.bundleSize (alloc'.bundle r)) k
        (I.bundleSize ((alloc'.bundle k).filter fun x => I.density e ≤ I.density x) +
          I.size e)) := by
    intro k e heC ⟨c, hc, hcd⟩ hfeas_u
    have heC_old : e ∈ charity st.alloc := by rwa [charity_relabel] at heC
    apply hInv.denserInfeas (sw k) e heC_old ⟨c, by simpa [alloc'] using hc, hcd⟩
    rw [← I.isFeasibleSizes_comp_perm _ sw]
    refine I.isFeasibleSizes_of_le (fun r => ?_) hfeas_u
    by_cases hrk : r = k
    · subst hrk; rw [Function.comp_apply, Function.update_self, Function.update_self]; rfl
    · have hswr : sw r ≠ sw k := fun hEq => hrk (sw.injective hEq)
      rw [Function.comp_apply, Function.update_of_ne hswr, Function.update_of_ne hrk]; rfl
  have hblock_j : ∀ e ∈ charity alloc',
      I.budget j < I.bundleSize ((alloc'.bundle j).filter fun x => I.density e ≤ I.density x) +
        I.size e := by
    intro e heC; by_contra hle; push Not at hle
    have hfeas_id : I.IsFeasibleSizes (Function.update (fun r => I.bundleSize (alloc'.bundle r)) j
        (I.bundleSize ((alloc'.bundle j).filter fun x => I.density e ≤ I.density x) +
          I.size e)) := ⟨Equiv.refl _, fun k => by
      by_cases hkj : k = j
      · subst hkj; simpa only [Equiv.refl_apply, Function.update_self] using hle
      · simpa only [Equiv.refl_apply, Function.update_of_ne hkj] using hfeas' k⟩
    by_cases hex : ∃ c ∈ alloc'.bundle j, I.density c < I.density e
    · exact hdenser' j e heC hex hfeas_id
    · push Not at hex
      rw [Finset.filter_true_of_mem fun x hx => hex x hx] at hfeas_id
      exact hnotf_j e heC hfeas_id
  have hactiveEF1_all : ∀ a : Fin n, st.activeStart ≤ a.val → (alloc'.bundle a).Nonempty →
      ∃ g ∈ alloc'.bundle a, (∀ x ∈ alloc'.bundle a, I.density g ≤ I.density x) ∧
        ∀ b : Fin n, st.activeStart ≤ b.val →
          I.bundleVal ((alloc'.bundle a).erase g) ≤ I.bundleVal (alloc'.bundle b) := by
    intro a ha hne
    obtain ⟨g, hg, hgd, hgval⟩ := hInv.activeEF1 (sw a) (hsw_act a ha) hne
    exact ⟨g, hg, hgd, fun b hb => hgval (sw b) (hsw_act b hb)⟩
  refine ⟨?_, by omega⟩
  refine
    { levelInv := hInv.levelInv, sizeInv := hS', activeLe := Nat.succ_le_of_lt j.isLt
      sep := fun r a hr ha => by
        have hlt_lev : st.level j < st.level a := by
          rw [hlev_j]; exact level_lt_of_largestAtLevel_lt hInv.levelInv.1 ha
        exact (hInv.levelInv.1 (Nat.le_of_lt_succ hr)).trans_lt hlt_lev
      activeEF1 := fun a ha hne => by
        obtain ⟨g, hg, hgd, hgval⟩ := hactiveEF1_all a (hj_act.trans (Nat.le_of_succ_le ha)) hne
        exact ⟨g, hg, hgd, fun b hb => hgval b (hj_act.trans (Nat.le_of_succ_le hb))⟩
      denserInfeas := hdenser', finCharity := ?_, finPair := ?_, finAct := ?_ }
  · intro r hr; dsimp only at hr ⊢
    by_cases hr_old : r.val < st.activeStart
    · obtain ⟨i₀, hri₀, hi₀_fin, hvi₀, hblock₀⟩ := hInv.finCharity r hr_old
      refine ⟨i₀, hri₀, lt_of_lt_of_le hi₀_fin (by omega), ?_, fun e heC => ?_⟩
      · rw [hbundle_fin i₀ hi₀_fin, hbundle_fin r hr_old]; exact hvi₀
      · rw [hbundle_fin i₀ hi₀_fin]; exact hblock₀ e (by rwa [charity_relabel] at heC)
    · push Not at hr_old; have hrj : r ≤ j := Nat.le_of_lt_succ hr
      exact ⟨j, hrj, Nat.lt_succ_self j.val,
        (I.alg1_active_finalize_bound_with hmono hpA hact hr_old hrj).2, hblock_j⟩
  · intro r k hr hk
    by_cases hr_old : r.val < st.activeStart <;> by_cases hk_old : k.val < st.activeStart
    · intro T hT hsT hTne; rw [hbundle_fin k hk_old] at hT; rw [hbundle_fin r hr_old]
      exact hInv.finPair r k hr_old hk_old T hT hsT hTne
    · push Not at hk_old
      have hpg := I.pairGuarantee_of_finAct hmono (hInv.finAct r (sw k) hr_old (hsw_act k hk_old))
        (hsw_act k hk_old)
      intro T hT hsT hTne; rw [hbundle_fin r hr_old]; exact hpg T hT hsT hTne
    · push Not at hr_old
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hAct_fin⟩ :=
        hInv.finAct k (sw r) hk_old (hsw_act r hr_old)
      refine I.pairGuarantee_of_ef1 fun hne => ?_
      rw [hbundle_fin k hk_old] at hne ⊢; exact hAct_fin hne
    · push Not at hr_old hk_old
      refine I.pairGuarantee_of_ef1 fun hne => ?_
      obtain ⟨g, hg, _, hgval⟩ := hactiveEF1_all k hk_old hne; exact ⟨g, hg, hgval r hr_old⟩
  · intro r a hr ha; dsimp only [FinalizedActiveRel] at hr ha ⊢
    have ha_old : st.activeStart ≤ a.val := hj_act.trans (Nat.le_of_succ_le ha)
    by_cases hr_old : r.val < st.activeStart
    · obtain ⟨i₀, P, hri₀, hi₀_fin, hvi₀, hnotf₀, hblock₀, hPsub, hPdense, hPef1, hPsuf,
        hPzero, hPgrow, hAct_fin⟩ := hInv.finAct r a hr_old ha_old
      refine ⟨i₀, P, hri₀, lt_of_lt_of_le hi₀_fin (by omega), ?_, ?_, ?_, ?_, ?_, ?_, ?_,
        hPzero, ?_, ?_⟩
      · rw [hbundle_fin i₀ hi₀_fin, hbundle_fin r hr_old]; exact hvi₀
      · intro e heC hfeas_u
        apply hnotf₀ e (by rwa [charity_relabel] at heC)
        rw [← I.isFeasibleSizes_comp_perm _ sw]
        refine I.isFeasibleSizes_of_le (fun k => ?_) hfeas_u
        by_cases hk : k = i₀
        · subst hk; rw [Function.comp_apply, hsw_fin k hi₀_fin, Function.update_self,
            Function.update_self, hbundle_fin k hi₀_fin]
        · have hswk : sw k ≠ i₀ := fun hEq => hk (by
            have := congrArg sw hEq; simpa [sw, hsw_fin i₀ hi₀_fin] using this)
          rw [Function.comp_apply, Function.update_of_ne hswk, Function.update_of_ne hk]; rfl
      · intro e heC; rw [hbundle_fin i₀ hi₀_fin]; exact hblock₀ e (by rwa [charity_relabel] at heC)
      · rwa [hbundle_gt a ha]
      · simpa only [hbundle_gt a ha] using hPdense
      · rw [hbundle_fin i₀ hi₀_fin]; exact hPef1
      · intro e he; rw [hbundle_fin i₀ hi₀_fin]
        exact hPsuf e (by simpa only [hbundle_gt a ha] using he)
      · simpa only [hbundle_gt a ha] using hPgrow
      · rw [hbundle_fin r hr_old, hbundle_gt a ha]; exact hAct_fin
    · push Not at hr_old; have hrj : r ≤ j := Nat.le_of_lt_succ hr
      have hbound := (I.alg1_active_finalize_bound_with hmono hpA hact hr_old hrj).2
      have hlev_lt : st.level j < st.level a := by
        rw [hlev_j]; exact level_lt_of_largestAtLevel_lt hInv.levelInv.1 ha
      have hB0_lt : I.budget ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) r.isLt⟩ <
          I.bundleSize (alloc'.bundle a) :=
        (hmono (Nat.zero_le _)).trans_lt (I.budget_lt_bundleSize_of_level_lt hmono hS' hlev_lt)
      refine ⟨j, alloc'.bundle a, hrj, Nat.lt_succ_self j.val, hbound, hnotf_j, hblock_j,
        Finset.Subset.rfl, by simp [alloc'], ?_, by simp [alloc'], hB0_lt, by simp [alloc'], ?_⟩
      · intro hne; obtain ⟨g, hg, hgd, hgval⟩ := hactiveEF1_all a ha_old hne
        exact ⟨g, hg, hgd, hgval j hj_act⟩
      · intro hrne; obtain ⟨g, hg, _, hgval⟩ := hactiveEF1_all r hr_old hrne
        exact ⟨g, hg, hgval a ha_old⟩

private theorem alg1LoopWith_spec (I : BudgetInstance n m R) (hmono : Monotone I.budget)
    {pickAgent : (alloc : BundleAllocation n m) → (S : Finset (Fin n)) → S.Nonempty → Fin n}
    {pickItem : (alloc : BundleAllocation n m) → Fin n → (U : Finset (Fin m)) →
      U.Nonempty → Fin m}
    (hpA : I.IsMinValAgentSelector pickAgent) (hpI : I.IsDensestItemSelector pickItem) :
    ∀ (fuel : ℕ) (st : Alg1State n m),
      I.Alg1Inv st → (charity st.alloc).card + (n - st.activeStart) ≤ fuel →
      let st' := (I.alg1LoopWith pickAgent pickItem fuel st).ret
      I.Alg1Inv st' ∧ st'.activeStart = n
  | 0, st, hInv, hfuel => by
    simp only [alg1LoopWith, TimeM.ret_pure]; have := hInv.activeLe; exact ⟨hInv, by omega⟩
  | fuel + 1, st, hInv, hfuel => by
    simp only [alg1LoopWith, TimeM.ret_bind]
    by_cases hact : st.activeStart < n
    · rw [dite_eq_left hact]; simp only [TimeM.ret_bind]
      set activeSet : Finset (Fin n) := Finset.univ.filter fun k : Fin n => st.activeStart ≤ k.val
      have hAne : activeSet.Nonempty :=
        ⟨⟨st.activeStart, hact⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, le_rfl⟩⟩
      let i := pickAgent st.alloc activeSet hAne
      cases hres : (I.tryBestItemLoopWith pickItem (charity st.alloc).card st.alloc st.level i
          (charity st.alloc) Finset.Subset.rfl).ret with
      | some p =>
        rcases p with ⟨g, alloc', level'⟩
        obtain ⟨hInv', hcard_lt⟩ := I.alg1_step_commit hmono hpA hpI hInv hact hres
        exact I.alg1LoopWith_spec hmono hpA hpI fuel ⟨alloc', level', st.activeStart⟩ hInv'
          (by dsimp only; omega)
      | none =>
        obtain ⟨hInv', hact_gt⟩ := I.alg1_step_finalize hmono hpA hpI hInv hact hres
        simp only [TimeM.ret_bind]; set j := largestAtLevel st.level i
        have hchar_eq : (charity (st.alloc.relabel (Equiv.swap i j))).card =
            (charity st.alloc).card := by rw [charity_relabel]
        exact I.alg1LoopWith_spec hmono hpA hpI fuel
          ⟨st.alloc.relabel (Equiv.swap i j), st.level, j.val + 1⟩ hInv' (by dsimp only; omega)
    · rw [dite_eq_right hact, TimeM.ret_pure]; have := hInv.activeLe; exact ⟨hInv, by omega⟩

private theorem computeHalfEF1With_inv (I : BudgetInstance n m R) (hmono : Monotone I.budget)
    {pickAgent : (alloc : BundleAllocation n m) → (S : Finset (Fin n)) → S.Nonempty → Fin n}
    {pickItem : (alloc : BundleAllocation n m) → Fin n → (U : Finset (Fin m)) →
      U.Nonempty → Fin m}
    (hpA : I.IsMinValAgentSelector pickAgent) (hpI : I.IsDensestItemSelector pickItem)
    (hn : 0 < n) :
    let st' := (I.alg1LoopWith pickAgent pickItem (m + n)
      ⟨BundleAllocation.empty, fun _ => ⟨0, hn⟩, 0⟩).ret
    I.Alg1Inv st' ∧ st'.activeStart = n :=
  I.alg1LoopWith_spec hmono hpA hpI (m + n) ⟨BundleAllocation.empty, fun _ => ⟨0, hn⟩, 0⟩
    (I.alg1Inv_init hn) (by
      dsimp only
      have : (charity (BundleAllocation.empty : BundleAllocation n m)).card ≤ m :=
        (Finset.card_le_univ _).trans_eq (Fintype.card_fin m)
      omega)

/-! ### Main Results of Section 4 and Section 6.1 -/

/-- **Claim 4.1** of `arXiv:2106.14446` (arbitrary valid tie-breaking):
Throughout Algorithm 1 (after any number `steps` of outer-loop iterations), the active bundles
are `1`-EF1 among all active agents. -/
theorem alg1_active_ef1_with (I : BudgetInstance n m R) (hmono : Monotone I.budget)
    {pickAgent : (alloc : BundleAllocation n m) → (S : Finset (Fin n)) → S.Nonempty → Fin n}
    {pickItem : (alloc : BundleAllocation n m) → Fin n → (U : Finset (Fin m)) →
      U.Nonempty → Fin m}
    (hpA : I.IsMinValAgentSelector pickAgent) (hpI : I.IsDensestItemSelector pickItem)
    (hn : 0 < n) (steps : ℕ) :
    let st := (I.alg1LoopWith pickAgent pickItem steps
      ⟨BundleAllocation.empty, fun _ => ⟨0, hn⟩, 0⟩).ret
    ∀ i j : Fin n, st.activeStart ≤ i.val → st.activeStart ≤ j.val →
      (st.alloc.bundle j).Nonempty →
      ∃ g ∈ st.alloc.bundle j, I.bundleVal ((st.alloc.bundle j).erase g) ≤
        I.bundleVal (st.alloc.bundle i) := by
  have hstep : ∀ k : ℕ, ∀ st : Alg1State n m, I.Alg1Inv st →
      I.Alg1Inv (I.alg1LoopWith pickAgent pickItem k st).ret := by
    intro k
    induction k with
    | zero => intro st hInv; simpa only [alg1LoopWith, TimeM.ret_pure] using hInv
    | succ k ih =>
      intro st hInv; simp only [alg1LoopWith, TimeM.ret_bind]
      by_cases hact : st.activeStart < n
      · rw [dite_eq_left hact]; simp only [TimeM.ret_bind]
        set activeSet : Finset (Fin n) := Finset.univ.filter fun r : Fin n => st.activeStart ≤ r.val
        have hAne : activeSet.Nonempty :=
          ⟨⟨st.activeStart, hact⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, le_rfl⟩⟩
        let i := pickAgent st.alloc activeSet hAne
        cases hres : (I.tryBestItemLoopWith pickItem (charity st.alloc).card st.alloc st.level i
            (charity st.alloc) Finset.Subset.rfl).ret with
        | some p => exact ih _ (I.alg1_step_commit hmono hpA hpI hInv hact hres).1
        | none =>
          simp only [TimeM.ret_bind]
          exact ih _ (I.alg1_step_finalize hmono hpA hpI hInv hact hres).1
      · rw [dite_eq_right hact]; simpa only [TimeM.ret_pure] using hInv
  have hInvS := hstep steps ⟨BundleAllocation.empty, fun _ => ⟨0, hn⟩, 0⟩ (I.alg1Inv_init hn)
  dsimp only
  intro i j hi hj hne; obtain ⟨g, hg, _, hgval⟩ := hInvS.activeEF1 j hj hne
  exact ⟨g, hg, hgval i hi⟩

/-- **Claim 4.1** of `arXiv:2106.14446` (canonical smallest-index tie-breaker). -/
theorem alg1_active_ef1 (I : BudgetInstance n m R) (hmono : Monotone I.budget) (hn : 0 < n)
    (steps : ℕ) :
    let st := (I.alg1Loop steps ⟨BundleAllocation.empty, fun _ => ⟨0, hn⟩, 0⟩).ret
    ∀ i j : Fin n, st.activeStart ≤ i.val → st.activeStart ≤ j.val →
      (st.alloc.bundle j).Nonempty →
      ∃ g ∈ st.alloc.bundle j, I.bundleVal ((st.alloc.bundle j).erase g) ≤
        I.bundleVal (st.alloc.bundle i) :=
  I.alg1_active_ef1_with hmono I.isMinValAgentSelector_minValAgent
    I.isDensestItemSelector_densestItem hn steps

/-- Algorithm 1 always outputs a budget-feasible allocation for any valid tie-breakers. -/
theorem computeHalfEF1With_isBudgetFeasible (I : BudgetInstance n m R) (hmono : Monotone I.budget)
    {pickAgent : (alloc : BundleAllocation n m) → (S : Finset (Fin n)) → S.Nonempty → Fin n}
    {pickItem : (alloc : BundleAllocation n m) → Fin n → (U : Finset (Fin m)) →
      U.Nonempty → Fin m}
    (hpA : I.IsMinValAgentSelector pickAgent) (hpI : I.IsDensestItemSelector pickItem) :
    I.IsBudgetFeasible (I.computeHalfEF1With pickAgent pickItem) := by
  simp only [computeHalfEF1With, computeHalfEF1TimedWith]; split_ifs with hn
  · simp only [TimeM.ret_map]
    obtain ⟨hInv, _⟩ := I.computeHalfEF1With_inv hmono hpA hpI hn
    exact I.isBudgetFeasible_of_invariants hmono hInv.levelInv hInv.sizeInv
  · simpa only [TimeM.ret_pure] using I.isBudgetFeasible_empty

/-- Canonical Algorithm 1 always outputs a budget-feasible allocation. -/
theorem computeHalfEF1_isBudgetFeasible (I : BudgetInstance n m R) (hmono : Monotone I.budget) :
    I.IsBudgetFeasible I.computeHalfEF1 :=
  I.computeHalfEF1With_isBudgetFeasible hmono I.isMinValAgentSelector_minValAgent
    I.isDensestItemSelector_densestItem

/-- **Lemma 4.6** of `arXiv:2106.14446` (arbitrary valid tie-breaking):
For any pair of agents `i, j ∈ N` and any nonempty `T ⊆ X̄_j` with `s(T) ≤ B_i`, there exists
`g ∈ T` such that `v(X̄_i) ≥ (1 / 2) · v(T \ {g})`. -/
theorem computeHalfEF1With_agents_halfEF1 (I : BudgetInstance n m R) (hmono : Monotone I.budget)
    {pickAgent : (alloc : BundleAllocation n m) → (S : Finset (Fin n)) → S.Nonempty → Fin n}
    {pickItem : (alloc : BundleAllocation n m) → Fin n → (U : Finset (Fin m)) →
      U.Nonempty → Fin m}
    (hpA : I.IsMinValAgentSelector pickAgent) (hpI : I.IsDensestItemSelector pickItem)
    (i j : Fin n) (T : Finset (Fin m))
    (hT : T ⊆ (I.computeHalfEF1With pickAgent pickItem).bundle j)
    (hsT : I.bundleSize T ≤ I.budget i) (hTne : T.Nonempty) :
    ∃ g ∈ T, (1 / 2 : R) * I.bundleVal (T.erase g) ≤
      I.bundleVal ((I.computeHalfEF1With pickAgent pickItem).bundle i) := by
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
  simp only [computeHalfEF1With, computeHalfEF1TimedWith, dite_eq_left hn, TimeM.ret_map] at hT ⊢
  obtain ⟨hInv, hdone⟩ := I.computeHalfEF1With_inv hmono hpA hpI hn
  exact (hInv.finPair i j (by rw [hdone]; exact i.isLt) (by rw [hdone]; exact j.isLt)
    T hT hsT hTne).1

/-- **Lemma 4.6** of `arXiv:2106.14446` (canonical smallest-index tie-breaker). -/
theorem computeHalfEF1_agents_halfEF1 (I : BudgetInstance n m R) (hmono : Monotone I.budget)
    (i j : Fin n) (T : Finset (Fin m)) (hT : T ⊆ I.computeHalfEF1.bundle j)
    (hsT : I.bundleSize T ≤ I.budget i) (hTne : T.Nonempty) :
    ∃ g ∈ T, (1 / 2 : R) * I.bundleVal (T.erase g) ≤ I.bundleVal (I.computeHalfEF1.bundle i) :=
  I.computeHalfEF1With_agents_halfEF1 hmono I.isMinValAgentSelector_minValAgent
    I.isDensestItemSelector_densestItem i j T hT hsT hTne

/-- **Lemma 4.8** of `arXiv:2106.14446` (arbitrary valid tie-breaking):
For every agent `j ∈ N` and every nonempty `T ⊆ X̄₀` with `s(T) ≤ B_j`, there exists `g ∈ T`
such that `v(X̄_j) ≥ v(T \ {g})`. -/
theorem computeHalfEF1With_charity_ef1 (I : BudgetInstance n m R) (hmono : Monotone I.budget)
    {pickAgent : (alloc : BundleAllocation n m) → (S : Finset (Fin n)) → S.Nonempty → Fin n}
    {pickItem : (alloc : BundleAllocation n m) → Fin n → (U : Finset (Fin m)) →
      U.Nonempty → Fin m}
    (hpA : I.IsMinValAgentSelector pickAgent) (hpI : I.IsDensestItemSelector pickItem)
    (j : Fin n) (T : Finset (Fin m))
    (hT : T ⊆ charity (I.computeHalfEF1With pickAgent pickItem))
    (hsT : I.bundleSize T ≤ I.budget j) (hTne : T.Nonempty) :
    ∃ g ∈ T, I.bundleVal (T.erase g) ≤
      I.bundleVal ((I.computeHalfEF1With pickAgent pickItem).bundle j) := by
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt
  simp only [computeHalfEF1With, computeHalfEF1TimedWith, dite_eq_left hn, TimeM.ret_map] at hT ⊢
  obtain ⟨hInv, hdone⟩ := I.computeHalfEF1With_inv hmono hpA hpI hn
  obtain ⟨i, hji, _, hvi_le, hblock⟩ := hInv.finCharity j (by rw [hdone]; exact j.isLt)
  set A := (I.alg1LoopWith pickAgent pickItem (m + n)
    ⟨BundleAllocation.empty, fun _ => ⟨0, hn⟩, 0⟩).ret.alloc
  have hW : ∀ e ∈ T, I.budget i < I.bundleSize
      (insert e ((A.bundle i).filter fun x => I.density e ≤ I.density x)) := fun e he => by
    have heC : e ∈ charity A := hT he
    have henot : e ∉ (A.bundle i).filter fun x => I.density e ≤ I.density x := fun hmem =>
      Finset.disjoint_left.1 (charity_disjoint_bundle A i) heC (Finset.mem_filter.1 hmem).1
    rw [I.bundleSize_insert henot]; exact hblock e heC
  obtain ⟨g, hgT, hle⟩ := I.exists_erase_val_le_of_dense_prefix_gt (hsT.trans (hmono hji)) hTne hW
  exact ⟨g, hgT, hle.trans hvi_le⟩

/-- **Lemma 4.8** of `arXiv:2106.14446` (canonical smallest-index tie-breaker). -/
theorem computeHalfEF1_charity_ef1 (I : BudgetInstance n m R) (hmono : Monotone I.budget)
    (j : Fin n) (T : Finset (Fin m)) (hT : T ⊆ charity I.computeHalfEF1)
    (hsT : I.bundleSize T ≤ I.budget j) (hTne : T.Nonempty) :
    ∃ g ∈ T, I.bundleVal (T.erase g) ≤ I.bundleVal (I.computeHalfEF1.bundle j) :=
  I.computeHalfEF1With_charity_ef1 hmono I.isMinValAgentSelector_minValAgent
    I.isDensestItemSelector_densestItem j T hT hsT hTne

/-- **Theorem 4.4** of `arXiv:2106.14446` (arbitrary valid tie-breaking):
Algorithm 1 computes a budget-feasible `1/2`-EF1 allocation in polynomial time under any valid
agent/item tie-breakers. -/
theorem computeHalfEF1With_isHalfEF1 (I : BudgetInstance n m R) (hmono : Monotone I.budget)
    {pickAgent : (alloc : BundleAllocation n m) → (S : Finset (Fin n)) → S.Nonempty → Fin n}
    {pickItem : (alloc : BundleAllocation n m) → Fin n → (U : Finset (Fin m)) →
      U.Nonempty → Fin m}
    (hpA : I.IsMinValAgentSelector pickAgent) (hpI : I.IsDensestItemSelector pickItem) :
    I.IsBudgetFeasible (I.computeHalfEF1With pickAgent pickItem) ∧
    I.IsAlphaEF1 (1 / 2 : R) (I.computeHalfEF1With pickAgent pickItem) ∧
    (I.computeHalfEF1TimedWith pickAgent pickItem).time ≤
      (m + n) * (1 + n * (m + 1) + m * (m + 2 + (2 * n + 1) * (m + n + 2)) + (n + 1)) := by
  refine ⟨I.computeHalfEF1With_isBudgetFeasible hmono hpA hpI, ?_,
    I.computeHalfEF1TimedWith_time_le pickAgent pickItem⟩
  intro i j _ T hT hsT hTne; cases j with
  | none =>
    obtain ⟨g, hgT, hle⟩ := I.computeHalfEF1With_charity_ef1 hmono hpA hpI i T hT hsT hTne
    exact ⟨g, hgT, (mul_le_mul_of_nonneg_right (by norm_num : (1 / 2 : R) ≤ 1)
      (I.bundleVal_nonneg _)).trans (by simpa using hle)⟩
  | some k => exact I.computeHalfEF1With_agents_halfEF1 hmono hpA hpI i k T hT hsT hTne

/-- **Theorem 4.4** of `arXiv:2106.14446` (canonical smallest-index tie-breaker). -/
theorem computeHalfEF1_isHalfEF1 (I : BudgetInstance n m R) (hmono : Monotone I.budget) :
    I.IsBudgetFeasible I.computeHalfEF1 ∧ I.IsAlphaEF1 (1 / 2 : R) I.computeHalfEF1 ∧
    I.computeHalfEF1Timed.time ≤
      (m + n) * (1 + n * (m + 1) + m * (m + 2 + (2 * n + 1) * (m + n + 2)) + (n + 1)) :=
  I.computeHalfEF1With_isHalfEF1 hmono I.isMinValAgentSelector_minValAgent
    I.isDensestItemSelector_densestItem

/-- **Theorem 6.1** of `arXiv:2106.14446` (arbitrary valid tie-breaking):
In the large-budget setting where every item satisfies `s_g ≤ B_i / κ` (`κ > 0`), Algorithm 1
computes a budget-feasible `(1 - 1/κ)`-EF1 allocation in polynomial time under any valid
tie-breakers. -/
theorem computeHalfEF1With_isAlmostEF1 (I : BudgetInstance n m R) (hmono : Monotone I.budget)
    {pickAgent : (alloc : BundleAllocation n m) → (S : Finset (Fin n)) → S.Nonempty → Fin n}
    {pickItem : (alloc : BundleAllocation n m) → Fin n → (U : Finset (Fin m)) →
      U.Nonempty → Fin m}
    (hpA : I.IsMinValAgentSelector pickAgent) (hpI : I.IsDensestItemSelector pickItem)
    {κ : R} (hκ : 0 < κ) (hbound : ∀ (i : Fin n) (g : Fin m), I.size g ≤ I.budget i / κ) :
    I.IsBudgetFeasible (I.computeHalfEF1With pickAgent pickItem) ∧
    I.IsAlphaEF1 (1 - 1 / κ) (I.computeHalfEF1With pickAgent pickItem) ∧
    (I.computeHalfEF1TimedWith pickAgent pickItem).time ≤
      (m + n) * (1 + n * (m + 1) + m * (m + 2 + (2 * n + 1) * (m + n + 2)) + (n + 1)) := by
  refine ⟨I.computeHalfEF1With_isBudgetFeasible hmono hpA hpI, ?_,
    I.computeHalfEF1TimedWith_time_le pickAgent pickItem⟩
  intro i j _ T hT hsT hTne; cases j with
  | none =>
    obtain ⟨g, hgT, hle⟩ := I.computeHalfEF1With_charity_ef1 hmono hpA hpI i T hT hsT hTne
    have hle1 : (1 - 1 / κ : R) ≤ 1 := sub_le_self _ (div_nonneg zero_le_one hκ.le)
    exact ⟨g, hgT,
      (mul_le_mul_of_nonneg_right hle1 (I.bundleVal_nonneg _)).trans (by simpa using hle)⟩
  | some k =>
    have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
    simp only [computeHalfEF1With, computeHalfEF1TimedWith, dite_eq_left hn, TimeM.ret_map] at hT ⊢
    obtain ⟨hInv, hdone⟩ := I.computeHalfEF1With_inv hmono hpA hpI hn
    exact (hInv.finPair i k (by rw [hdone]; exact i.isLt) (by rw [hdone]; exact k.isLt)
      T hT hsT hTne).2 κ hκ hbound

/-- **Theorem 6.1** of `arXiv:2106.14446` (canonical smallest-index tie-breaker). -/
theorem computeHalfEF1_isAlmostEF1 (I : BudgetInstance n m R) (hmono : Monotone I.budget)
    {κ : R} (hκ : 0 < κ) (hbound : ∀ (i : Fin n) (g : Fin m), I.size g ≤ I.budget i / κ) :
    I.IsBudgetFeasible I.computeHalfEF1 ∧ I.IsAlphaEF1 (1 - 1 / κ) I.computeHalfEF1 ∧
    I.computeHalfEF1Timed.time ≤
      (m + n) * (1 + n * (m + 1) + m * (m + 2 + (2 * n + 1) * (m + n + 2)) + (n + 1)) :=
  I.computeHalfEF1With_isAlmostEF1 hmono I.isMinValAgentSelector_minValAgent
    I.isDensestItemSelector_densestItem hκ hbound

/-- Corollary of Theorem 6.1 instantiated directly at `κ = I.minBudgetRatio hn hm`. -/
theorem computeHalfEF1_isAlmostEF1_minBudgetRatio (I : BudgetInstance n m R)
    (hmono : Monotone I.budget) (hn : 0 < n) (hm : 0 < m) :
    I.IsBudgetFeasible I.computeHalfEF1 ∧
    I.IsAlphaEF1 (1 - 1 / I.minBudgetRatio hn hm) I.computeHalfEF1 :=
  let h := I.computeHalfEF1_isAlmostEF1 hmono (I.minBudgetRatio_pos hn hm)
    (I.size_le_budget_div_minBudgetRatio hn hm)
  ⟨h.1, h.2.1⟩

/-- Algorithm 1 wrapper for arbitrary (possibly unsorted) agent budgets and arbitrary valid
tie-breakers: sorts agents by budget using `Tuple.sort I.budget`, runs `computeHalfEF1TimedWith`,
and relabels back. -/
@[nolint defsWithUnderscore] def computeHalfEF1GeneralTimedWith (I : BudgetInstance n m R)
    (pickAgent : (alloc : BundleAllocation n m) → (S : Finset (Fin n)) → S.Nonempty → Fin n)
    (pickItem : (alloc : BundleAllocation n m) → Fin n → (U : Finset (Fin m)) →
      U.Nonempty → Fin m) : TimeM ℕ (BundleAllocation n m) :=
  TimeM.tick (n * n) >>= fun _ =>
    let σ := Tuple.sort I.budget
    let pickAgent' : (alloc : BundleAllocation n m) → (S : Finset (Fin n)) → S.Nonempty → Fin n :=
      fun alloc S hS => σ.symm (pickAgent (alloc.relabel σ.symm) (S.image σ) (hS.image σ))
    let pickItem' : (alloc : BundleAllocation n m) → Fin n → (U : Finset (Fin m)) →
        U.Nonempty → Fin m :=
      fun alloc i U hU => pickItem (alloc.relabel σ.symm) (σ i) U hU
    (fun A => A.relabel σ.symm) <$> (I.reindexAgents σ).computeHalfEF1TimedWith pickAgent' pickItem'

/-- Output allocation of Algorithm 1 for arbitrary unsorted budgets and tie-breakers. -/
@[nolint defsWithUnderscore] def computeHalfEF1GeneralWith (I : BudgetInstance n m R)
    (pickAgent : (alloc : BundleAllocation n m) → (S : Finset (Fin n)) → S.Nonempty → Fin n)
    (pickItem : (alloc : BundleAllocation n m) → Fin n → (U : Finset (Fin m)) →
      U.Nonempty → Fin m) : BundleAllocation n m :=
  (I.computeHalfEF1GeneralTimedWith pickAgent pickItem).ret

/-- Canonical timed Algorithm 1 wrapper for arbitrary (possibly unsorted) agent budgets. -/
def computeHalfEF1GeneralTimed (I : BudgetInstance n m R) : TimeM ℕ (BundleAllocation n m) :=
  TimeM.tick (n * n) >>= fun _ =>
    let σ := Tuple.sort I.budget
    (fun A => A.relabel σ.symm) <$> (I.reindexAgents σ).computeHalfEF1Timed

/-- Canonical output allocation of Algorithm 1 for arbitrary (possibly unsorted) agent budgets. -/
def computeHalfEF1General (I : BudgetInstance n m R) : BundleAllocation n m :=
  I.computeHalfEF1GeneralTimed.ret

private theorem isMinValAgentSelector_reindex (I : BudgetInstance n m R) (σ : Equiv.Perm (Fin n))
    {pickAgent : (alloc : BundleAllocation n m) → (S : Finset (Fin n)) → S.Nonempty → Fin n}
    (hpA : I.IsMinValAgentSelector pickAgent) :
    (I.reindexAgents σ).IsMinValAgentSelector
      (fun alloc S hS => σ.symm (pickAgent (alloc.relabel σ.symm) (S.image σ) (hS.image σ))) := by
  intro alloc S hS
  obtain ⟨hmem, hmin⟩ := hpA (alloc.relabel σ.symm) (S.image σ) (hS.image σ)
  obtain ⟨k, hkS, hkEq⟩ := Finset.mem_image.1 hmem
  refine ⟨by dsimp only; rw [← hkEq, Equiv.symm_apply_apply]; exact hkS, fun r hr => ?_⟩
  have h := hmin (σ r) (Finset.mem_image_of_mem _ hr)
  simp only [BundleAllocation.relabel_bundle, Equiv.symm_apply_apply] at h
  simpa only [reindexAgents_bundleVal, BundleAllocation.relabel_bundle] using h

private theorem isDensestItemSelector_reindex (I : BudgetInstance n m R) (σ : Equiv.Perm (Fin n))
    {pickItem : (alloc : BundleAllocation n m) → Fin n → (U : Finset (Fin m)) →
      U.Nonempty → Fin m} (hpI : I.IsDensestItemSelector pickItem) :
    (I.reindexAgents σ).IsDensestItemSelector
      (fun alloc i U hU => pickItem (alloc.relabel σ.symm) (σ i) U hU) := by
  intro alloc i U hU; simp only [reindexAgents_density]; exact hpI (alloc.relabel σ.symm) (σ i) U hU

private theorem reindex_rel_back (A : BundleAllocation n m) (σ : Equiv.Perm (Fin n)) :
    (A.relabel σ.symm).relabel σ = A := by
  ext k g; simp only [BundleAllocation.relabel_bundle, Equiv.symm_apply_apply]

/-- **Theorem 4.4 (general unsorted budgets, arbitrary valid tie-breaking)**: without assuming
`B_1 ≤ … ≤ B_n`, Algorithm 1 with budget sorting computes a budget-feasible `1/2`-EF1 allocation
in polynomial time for any valid tie-breakers. -/
theorem computeHalfEF1GeneralWith_isHalfEF1 (I : BudgetInstance n m R)
    {pickAgent : (alloc : BundleAllocation n m) → (S : Finset (Fin n)) → S.Nonempty → Fin n}
    {pickItem : (alloc : BundleAllocation n m) → Fin n → (U : Finset (Fin m)) →
      U.Nonempty → Fin m}
    (hpA : I.IsMinValAgentSelector pickAgent) (hpI : I.IsDensestItemSelector pickItem) :
    I.IsBudgetFeasible (I.computeHalfEF1GeneralWith pickAgent pickItem) ∧
    I.IsAlphaEF1 (1 / 2 : R) (I.computeHalfEF1GeneralWith pickAgent pickItem) ∧
    (I.computeHalfEF1GeneralTimedWith pickAgent pickItem).time ≤
      n * n + (m + n) * (1 + n * (m + 1) + m * (m + 2 + (2 * n + 1) * (m + n + 2)) + (n + 1)) := by
  set σ := Tuple.sort I.budget
  have hmono : Monotone (I.reindexAgents σ).budget := Tuple.monotone_sort I.budget
  obtain ⟨hfeas, hef1, htime⟩ := (I.reindexAgents σ).computeHalfEF1With_isHalfEF1 hmono
    (I.isMinValAgentSelector_reindex σ hpA) (I.isDensestItemSelector_reindex σ hpI)
  have hret : I.computeHalfEF1GeneralWith pickAgent pickItem =
      ((I.reindexAgents σ).computeHalfEF1With _ _).relabel σ.symm := rfl
  refine ⟨by rw [hret, ← I.isBudgetFeasible_reindexAgents_iff σ, reindex_rel_back]; exact hfeas,
    by rw [hret, ← I.isAlphaEF1_reindexAgents_iff σ, reindex_rel_back]; exact hef1, ?_⟩
  simp only [computeHalfEF1GeneralTimedWith, TimeM.time_bind, TimeM.time_tick, TimeM.time_map]
  exact Nat.add_le_add_left htime (n * n)

/-- **Theorem 4.4 (general unsorted budgets, canonical smallest-index tie-breaker)**. -/
theorem computeHalfEF1General_isHalfEF1 (I : BudgetInstance n m R) :
    I.IsBudgetFeasible I.computeHalfEF1General ∧
    I.IsAlphaEF1 (1 / 2 : R) I.computeHalfEF1General ∧
    I.computeHalfEF1GeneralTimed.time ≤
      n * n + (m + n) * (1 + n * (m + 1) + m * (m + 2 + (2 * n + 1) * (m + n + 2)) + (n + 1)) := by
  set σ := Tuple.sort I.budget
  have hmono : Monotone (I.reindexAgents σ).budget := Tuple.monotone_sort I.budget
  obtain ⟨hfeas, hef1, htime⟩ := (I.reindexAgents σ).computeHalfEF1_isHalfEF1 hmono
  have hret : I.computeHalfEF1General = ((I.reindexAgents σ).computeHalfEF1).relabel σ.symm := rfl
  refine ⟨by rw [hret, ← I.isBudgetFeasible_reindexAgents_iff σ, reindex_rel_back]; exact hfeas,
    by rw [hret, ← I.isAlphaEF1_reindexAgents_iff σ, reindex_rel_back]; exact hef1, ?_⟩
  simp only [computeHalfEF1GeneralTimed, TimeM.time_bind, TimeM.time_tick, TimeM.time_map]
  exact Nat.add_le_add_left htime (n * n)

/-- **Theorem 6.1 (general unsorted budgets, arbitrary valid tie-breaking)**: without assuming
`B_1 ≤ … ≤ B_n`, Algorithm 1 with budget sorting computes a budget-feasible `(1 - 1/κ)`-EF1
allocation in polynomial time for any valid tie-breakers. -/
theorem computeHalfEF1GeneralWith_isAlmostEF1 (I : BudgetInstance n m R)
    {pickAgent : (alloc : BundleAllocation n m) → (S : Finset (Fin n)) → S.Nonempty → Fin n}
    {pickItem : (alloc : BundleAllocation n m) → Fin n → (U : Finset (Fin m)) →
      U.Nonempty → Fin m}
    (hpA : I.IsMinValAgentSelector pickAgent) (hpI : I.IsDensestItemSelector pickItem)
    {κ : R} (hκ : 0 < κ) (hbound : ∀ (i : Fin n) (g : Fin m), I.size g ≤ I.budget i / κ) :
    I.IsBudgetFeasible (I.computeHalfEF1GeneralWith pickAgent pickItem) ∧
    I.IsAlphaEF1 (1 - 1 / κ) (I.computeHalfEF1GeneralWith pickAgent pickItem) ∧
    (I.computeHalfEF1GeneralTimedWith pickAgent pickItem).time ≤
      n * n + (m + n) * (1 + n * (m + 1) + m * (m + 2 + (2 * n + 1) * (m + n + 2)) + (n + 1)) := by
  set σ := Tuple.sort I.budget
  have hmono : Monotone (I.reindexAgents σ).budget := Tuple.monotone_sort I.budget
  obtain ⟨hfeas, hef1, htime⟩ := (I.reindexAgents σ).computeHalfEF1With_isAlmostEF1 hmono
    (I.isMinValAgentSelector_reindex σ hpA) (I.isDensestItemSelector_reindex σ hpI) hκ
    fun i g => hbound (σ i) g
  have hret : I.computeHalfEF1GeneralWith pickAgent pickItem =
      ((I.reindexAgents σ).computeHalfEF1With _ _).relabel σ.symm := rfl
  refine ⟨by rw [hret, ← I.isBudgetFeasible_reindexAgents_iff σ, reindex_rel_back]; exact hfeas,
    by rw [hret, ← I.isAlphaEF1_reindexAgents_iff σ, reindex_rel_back]; exact hef1, ?_⟩
  simp only [computeHalfEF1GeneralTimedWith, TimeM.time_bind, TimeM.time_tick, TimeM.time_map]
  exact Nat.add_le_add_left htime (n * n)

/-- **Theorem 6.1 (general unsorted budgets, canonical smallest-index tie-breaker)**. -/
theorem computeHalfEF1General_isAlmostEF1 (I : BudgetInstance n m R) {κ : R} (hκ : 0 < κ)
    (hbound : ∀ (i : Fin n) (g : Fin m), I.size g ≤ I.budget i / κ) :
    I.IsBudgetFeasible I.computeHalfEF1General ∧
    I.IsAlphaEF1 (1 - 1 / κ) I.computeHalfEF1General ∧
    I.computeHalfEF1GeneralTimed.time ≤
      n * n + (m + n) * (1 + n * (m + 1) + m * (m + 2 + (2 * n + 1) * (m + n + 2)) + (n + 1)) := by
  set σ := Tuple.sort I.budget
  have hmono : Monotone (I.reindexAgents σ).budget := Tuple.monotone_sort I.budget
  obtain ⟨hfeas, hef1, htime⟩ := (I.reindexAgents σ).computeHalfEF1_isAlmostEF1 hmono hκ
    fun i g => hbound (σ i) g
  have hret : I.computeHalfEF1General = ((I.reindexAgents σ).computeHalfEF1).relabel σ.symm := rfl
  refine ⟨by rw [hret, ← I.isBudgetFeasible_reindexAgents_iff σ, reindex_rel_back]; exact hfeas,
    by rw [hret, ← I.isAlphaEF1_reindexAgents_iff σ, reindex_rel_back]; exact hef1, ?_⟩
  simp only [computeHalfEF1GeneralTimed, TimeM.time_bind, TimeM.time_tick, TimeM.time_map]
  exact Nat.add_le_add_left htime (n * n)

attribute [nolint defsWithUnderscore] tryBestItemLoop alg1Loop computeHalfEF1Timed computeHalfEF1
  computeHalfEF1GeneralTimed computeHalfEF1General
end BudgetInstance
attribute [nolint defsWithUnderscore] Alg1State.alloc Alg1State.level Alg1State.activeStart
end Papers.arxiv_2106_14446
