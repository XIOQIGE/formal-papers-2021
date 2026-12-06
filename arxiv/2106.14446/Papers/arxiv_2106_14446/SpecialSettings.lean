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

public import Papers.arxiv_2106_14446.Defs
public import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Exact EF1 Allocations in Two Special Settings (Identical Budgets and Two Agents)

This module formalizes Section 5 of Jiarui Gan, Bo Li, and Xiaowei Wu,
*"Approximately Envy-Free Budget-Feasible Allocation"* (`arXiv:2106.14446`):

* **Section 5.1 (Identical Budget)**: Algorithm 3 (`BudgetInstance.uniformBudgetTimedWith` /
  `.uniformBudgetAlgWith` for arbitrary valid tie-breakers, and canonical `.uniformBudgetTimed` /
  `.uniformBudgetAlg`) and Theorem 5.1 (`BudgetInstance.uniformBudgetAlgWith_isEF1`,
  `.uniformBudgetAlg_isEF1`).
* **Section 5.2 (Two Agents)**:
  * Formalization Note (Line 741 `argmin` vs `argmax`): Line 741 of Algorithm 4 prints
    `X₁ ← argmin_{X ∈ {X'₁, X'₂}} v(X)`, whereas the proof of Theorem 5.2 (Lines 768, 783, 791)
    requires `X₁ ← argmax_{X ∈ {X'₁, X'₂}} v(X)` (keeping the smaller-size tie-breaker). We prove
    that literal Algorithm 4 (`BudgetInstance.twoAgentsLiteralAlgWith` / `.twoAgentsLiteralAlg`)
    fails EF1 on `twoAgentsCounterexample` for every valid tie-breaker
    (`twoAgentsLiteralAlgWith_not_ef1`, `twoAgentsLiteralAlg_not_ef1`), and prove Theorem 5.2
    (`BudgetInstance.twoAgentsAlgWith_isEF1`, `.twoAgentsAlg_isEF1`) for repaired Algorithm 4 under
    arbitrary agent tie-breaking and any consistent strict total order breaking equal-density
    item ties across Phases 1 and 2 (see `Examples.lean` for a counterexample when Phases 1 and 2
    use inconsistent item tie-breakers).

## Main definitions

* `Papers.arxiv_2106_14446.BudgetInstance.uniformBudgetTimedWith`, `.uniformBudgetAlgWith`,
  `.uniformBudgetTimed`, `.uniformBudgetAlg`: Algorithm 3 with arbitrary and canonical tie-breaking.
* `Papers.arxiv_2106_14446.BudgetInstance.twoAgentsLiteralAlgWith`, `.twoAgentsLiteralAlg`:
  literal Algorithm 4 with `argmin` (Line 741).
* `Papers.arxiv_2106_14446.BudgetInstance.twoAgentsTimedWith`, `.twoAgentsAlgWith`,
  `.twoAgentsTimed`, `.twoAgentsAlg`: repaired Algorithm 4 with `argmax` matching Theorem 5.2.

## Main results

* `Papers.arxiv_2106_14446.BudgetInstance.uniformBudgetAlgWith_isEF1`, `.uniformBudgetAlg_isEF1`:
  Theorem 5.1: exact EF1 in polynomial time for identical budgets.
* `Papers.arxiv_2106_14446.twoAgentsLiteralAlgWith_not_ef1`, `.twoAgentsLiteralAlg_not_ef1`:
  counterexamples showing literal Algorithm 4 (`argmin`) is not EF1 under any tie-breaker.
* `Papers.arxiv_2106_14446.BudgetInstance.twoAgentsAlgWith_isEF1`, `.twoAgentsAlg_isEF1`:
  Theorem 5.2: exact EF1 in polynomial time for two agents.
-/

public section

namespace Papers.arxiv_2106_14446

open Cslib.Algorithms.Lean Cslib.GameTheory.FairDivision.Indivisible

namespace BudgetInstance

variable {n m : ℕ} {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-! ### Strict Density-Preference Order -/

/-- Item preference order parameterized by a strict total order `itemLt` for equal-density ties:
higher density first, breaking equal-density ties by `itemLt`. -/
private def itemPrefersBy (I : BudgetInstance n m R) (itemLt : Fin m → Fin m → Prop)
    (x y : Fin m) : Prop :=
  I.density y < I.density x ∨ (I.density x = I.density y ∧ itemLt x y)

private instance instDecidableItemPrefersBy (I : BudgetInstance n m R)
    (itemLt : Fin m → Fin m → Prop) [DecidableRel itemLt] (x y : Fin m) :
    Decidable (I.itemPrefersBy itemLt x y) :=
  inferInstanceAs (Decidable (I.density y < I.density x ∨ (I.density x = I.density y ∧ itemLt x y)))

private theorem itemPrefersBy_irrefl (I : BudgetInstance n m R) (itemLt : Fin m → Fin m → Prop)
    [IsStrictTotalOrder (Fin m) itemLt] (x : Fin m) : ¬ I.itemPrefersBy itemLt x x := by
  rintro (hlt | ⟨_, hlt⟩)
  · exact lt_irrefl _ hlt
  · exact irrefl_of itemLt x hlt

private theorem itemPrefersBy_trans (I : BudgetInstance n m R) (itemLt : Fin m → Fin m → Prop)
    [IsStrictTotalOrder (Fin m) itemLt] {x y z : Fin m}
    (hxy : I.itemPrefersBy itemLt x y) (hyz : I.itemPrefersBy itemLt y z) :
    I.itemPrefersBy itemLt x z := by
  rcases hxy with h1 | ⟨he1, hl1⟩ <;> rcases hyz with h2 | ⟨he2, hl2⟩
  · exact Or.inl (h2.trans h1)
  · exact Or.inl (he2 ▸ h1)
  · exact Or.inl (he1.symm ▸ h2)
  · exact Or.inr ⟨he1.trans he2, trans_of itemLt hl1 hl2⟩

private theorem itemPrefersBy_total_of_ne (I : BudgetInstance n m R)
    (itemLt : Fin m → Fin m → Prop) [IsStrictTotalOrder (Fin m) itemLt]
    {x y : Fin m} (hne : x ≠ y) :
    I.itemPrefersBy itemLt x y ∨ I.itemPrefersBy itemLt y x := by
  rcases lt_trichotomy (I.density x) (I.density y) with hlt | hEq | hgt
  · exact Or.inr (Or.inl hlt)
  · rcases trichotomous_of itemLt x y with hxy | rfl | hyx
    · exact Or.inl (Or.inr ⟨hEq, hxy⟩)
    · exact absurd rfl hne
    · exact Or.inr (Or.inr ⟨hEq.symm, hyx⟩)
  · exact Or.inl (Or.inl hgt)

private theorem density_le_of_itemPrefersBy (I : BudgetInstance n m R)
    (itemLt : Fin m → Fin m → Prop) {x y : Fin m} (h : I.itemPrefersBy itemLt x y) :
    I.density y ≤ I.density x :=
  h.elim le_of_lt (fun hEq => hEq.1.symm.le)

private theorem density_le_of_not_itemPrefersBy (I : BudgetInstance n m R)
    (itemLt : Fin m → Fin m → Prop) {x y : Fin m} (h : ¬ I.itemPrefersBy itemLt x y) :
    I.density x ≤ I.density y := by
  by_contra hgt; push Not at hgt; exact h (Or.inl hgt)

private theorem itemPrefersBy_densestItemBy (I : BudgetInstance n m R)
    (itemLt : Fin m → Fin m → Prop) [DecidableRel itemLt] [IsStrictTotalOrder (Fin m) itemLt]
    {U : Finset (Fin m)} (hU : U.Nonempty) {y : Fin m} (hy : y ∈ U)
    (hne : y ≠ I.densestItemBy itemLt U hU) :
    I.itemPrefersBy itemLt (I.densestItemBy itemLt U hU) y := by
  have hle : I.density y ≤ I.density (I.densestItemBy itemLt U hU) :=
    I.density_le_densestItemBy itemLt hU hy
  rcases lt_or_eq_of_le hle with hlt | hEq
  · exact Or.inl hlt
  · exact Or.inr ⟨hEq.symm, I.densestItemBy_lt_of_density_eq itemLt hU hy hEq hne⟩

/-! ### Section 5.1: Algorithm 3 (Identical Budget) -/

/-- Main loop of Algorithm 3 parameterized by arbitrary valid agent and item tie-breakers
`pickAgent` and `pickItem`: repeatedly pick a minimum-value agent and allocate the densest fitting
unallocated item under uniform budget `C`, stopping early when no unallocated item fits. -/
@[nolint defsWithUnderscore] def uniformBudgetLoopWith (I : BudgetInstance n m R)
    (pickAgent : (alloc : BundleAllocation n m) → (S : Finset (Fin n)) → S.Nonempty → Fin n)
    (pickItem : (alloc : BundleAllocation n m) → Fin n → (U : Finset (Fin m)) →
      U.Nonempty → Fin m)
    (C : R) (hn : 0 < n) : ℕ → BundleAllocation n m → TimeM ℕ (BundleAllocation n m)
  | 0, alloc => pure alloc
  | fuel + 1, alloc =>
    TimeM.tick (n * (m + 1) + m * (m + 1) + 1) >>= fun _ =>
      let i := pickAgent alloc Finset.univ ⟨⟨0, hn⟩, Finset.mem_univ _⟩
      let U := (charity alloc).filter fun g => I.bundleSize (insert g (alloc.bundle i)) ≤ C
      if hne : U.Nonempty then
        let g := pickItem alloc i U hne
        if hgU : g ∈ U then
          have hg : g ∉ alloc.allocatedGoods := mem_charity_iff.1 (Finset.mem_filter.1 hgU).1
          I.uniformBudgetLoopWith pickAgent pickItem C hn fuel (alloc.giveGood i g hg)
        else
          pure alloc
      else
        pure alloc

/-- Canonical main loop of Algorithm 3 breaking ties by smallest index. -/
abbrev uniformBudgetLoop (I : BudgetInstance n m R) :=
  I.uniformBudgetLoopWith I.minValAgent (fun _ _ U hU => I.densestItem U hU)

/-- Timed Algorithm 3 with uniform budget `C` and arbitrary valid tie-breakers. -/
@[nolint defsWithUnderscore] def uniformBudgetTimedWith (I : BudgetInstance n m R)
    (pickAgent : (alloc : BundleAllocation n m) → (S : Finset (Fin n)) → S.Nonempty → Fin n)
    (pickItem : (alloc : BundleAllocation n m) → Fin n → (U : Finset (Fin m)) →
      U.Nonempty → Fin m)
    (C : R) : TimeM ℕ (BundleAllocation n m) :=
  if hn : 0 < n then
    I.uniformBudgetLoopWith pickAgent pickItem C hn m BundleAllocation.empty
  else
    pure BundleAllocation.empty

/-- Output allocation of Algorithm 3 with uniform budget `C` and arbitrary valid tie-breakers. -/
@[nolint defsWithUnderscore] def uniformBudgetAlgWith (I : BudgetInstance n m R)
    (pickAgent : (alloc : BundleAllocation n m) → (S : Finset (Fin n)) → S.Nonempty → Fin n)
    (pickItem : (alloc : BundleAllocation n m) → Fin n → (U : Finset (Fin m)) →
      U.Nonempty → Fin m)
    (C : R) : BundleAllocation n m :=
  (I.uniformBudgetTimedWith pickAgent pickItem C).ret

/-- Canonical timed Algorithm 3 with uniform budget `C`. -/
abbrev uniformBudgetTimed (I : BudgetInstance n m R) :=
  I.uniformBudgetTimedWith I.minValAgent (fun _ _ U hU => I.densestItem U hU)

/-- Canonical output allocation of Algorithm 3 with uniform budget `C`. -/
abbrev uniformBudgetAlg (I : BudgetInstance n m R) (C : R) : BundleAllocation n m :=
  (I.uniformBudgetTimed C).ret

theorem uniformBudgetAlgWith_eq_loop (I : BudgetInstance n m R)
    (pickAgent : (alloc : BundleAllocation n m) → (S : Finset (Fin n)) → S.Nonempty → Fin n)
    (pickItem : (alloc : BundleAllocation n m) → Fin n → (U : Finset (Fin m)) →
      U.Nonempty → Fin m)
    (C : R) (hn : 0 < n) :
    I.uniformBudgetAlgWith pickAgent pickItem C =
      (I.uniformBudgetLoopWith pickAgent pickItem C hn m BundleAllocation.empty).ret := by
  change (I.uniformBudgetTimedWith pickAgent pickItem C).ret = _
  simp only [uniformBudgetTimedWith, dite_eq_left hn]

theorem uniformBudgetLoopWith_step_some (I : BudgetInstance n m R)
    {pickAgent : (alloc : BundleAllocation n m) → (S : Finset (Fin n)) → S.Nonempty → Fin n}
    {pickItem : (alloc : BundleAllocation n m) → Fin n → (U : Finset (Fin m)) →
      U.Nonempty → Fin m}
    (C : R) (hn : 0 < n) (fuel : ℕ) (alloc : BundleAllocation n m) (i : Fin n)
    (U₀ : Finset (Fin m)) (g : Fin m)
    (hi : pickAgent alloc Finset.univ ⟨⟨0, hn⟩, Finset.mem_univ _⟩ = i)
    (hU : ((charity alloc).filter fun x => I.bundleSize (insert x (alloc.bundle i)) ≤ C) = U₀)
    (hUne : U₀.Nonempty) (hg_eq : pickItem alloc i U₀ hUne = g) (hgU : g ∈ U₀)
    (hgAlloc : g ∉ alloc.allocatedGoods) :
    (I.uniformBudgetLoopWith pickAgent pickItem C hn (fuel + 1) alloc).ret =
      (I.uniformBudgetLoopWith pickAgent pickItem C hn fuel
        (alloc.giveGood i g hgAlloc)).ret := by
  have hU' : ((charity alloc).filter fun x => I.bundleSize (insert x (alloc.bundle i)) ≤ C) = U₀ :=
    hU
  subst hi; subst hU'
  simp only [uniformBudgetLoopWith, TimeM.ret_bind, dite_eq_left hUne]
  subst hg_eq; rw [dite_eq_left hgU]

theorem uniformBudgetLoopWith_step_none (I : BudgetInstance n m R)
    {pickAgent : (alloc : BundleAllocation n m) → (S : Finset (Fin n)) → S.Nonempty → Fin n}
    (pickItem : (alloc : BundleAllocation n m) → Fin n → (U : Finset (Fin m)) →
      U.Nonempty → Fin m)
    (C : R) (hn : 0 < n) (fuel : ℕ) (alloc : BundleAllocation n m) (i : Fin n)
    (hi : pickAgent alloc Finset.univ ⟨⟨0, hn⟩, Finset.mem_univ _⟩ = i)
    (hU : ((charity alloc).filter fun x => I.bundleSize (insert x (alloc.bundle i)) ≤ C) = ∅) :
    (I.uniformBudgetLoopWith pickAgent pickItem C hn (fuel + 1) alloc).ret = alloc := by
  subst hi; simp only [uniformBudgetLoopWith, TimeM.ret_bind]
  have hne : ¬ ((charity alloc).filter fun x =>
      I.bundleSize (insert x (alloc.bundle (pickAgent alloc Finset.univ
        ⟨⟨0, hn⟩, Finset.mem_univ _⟩))) ≤ C).Nonempty := by
    rw [hU]; exact Finset.not_nonempty_empty
  rw [dite_eq_right hne, TimeM.ret_pure]

theorem uniformBudgetLoopWith_time_le (I : BudgetInstance n m R)
    (pickAgent : (alloc : BundleAllocation n m) → (S : Finset (Fin n)) → S.Nonempty → Fin n)
    (pickItem : (alloc : BundleAllocation n m) → Fin n → (U : Finset (Fin m)) →
      U.Nonempty → Fin m)
    (C : R) (hn : 0 < n) :
    ∀ (fuel : ℕ) (alloc : BundleAllocation n m),
      (I.uniformBudgetLoopWith pickAgent pickItem C hn fuel alloc).time ≤
        fuel * (n * (m + 1) + m * (m + 1) + 1)
  | 0, _ => by simp [uniformBudgetLoopWith]
  | fuel + 1, alloc => by
    simp only [uniformBudgetLoopWith, TimeM.time_bind, TimeM.time_tick]
    set stepC := n * (m + 1) + m * (m + 1) + 1
    have hmul : (fuel + 1) * stepC = fuel * stepC + stepC := by rw [Nat.add_mul, Nat.one_mul]
    set i := pickAgent alloc Finset.univ ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    set U := (charity alloc).filter fun g => I.bundleSize (insert g (alloc.bundle i)) ≤ C
    have hfz : 0 ≤ fuel * stepC := Nat.zero_le _
    by_cases hne : U.Nonempty
    · rw [dite_eq_left hne]
      by_cases hgU : pickItem alloc i U hne ∈ U
      · rw [dite_eq_left hgU]
        have ih := I.uniformBudgetLoopWith_time_le pickAgent pickItem C hn fuel
          (alloc.giveGood i _ (mem_charity_iff.1 (Finset.mem_filter.1 hgU).1))
        dsimp only [i, U] at ih; change _ ≤ fuel * stepC at ih; omega
      · rw [dite_eq_right hgU, TimeM.time_pure]; omega
    · rw [dite_eq_right hne, TimeM.time_pure]; omega

theorem uniformBudgetLoop_time_le (I : BudgetInstance n m R) (C : R) (hn : 0 < n) :
    ∀ (fuel : ℕ) (alloc : BundleAllocation n m),
      (I.uniformBudgetLoop C hn fuel alloc).time ≤
        fuel * (n * (m + 1) + m * (m + 1) + 1) :=
  I.uniformBudgetLoopWith_time_le _ _ C hn

/-- Explicit polynomial runtime bound for Algorithm 3 with arbitrary tie-breakers. -/
theorem uniformBudgetTimedWith_time_le (I : BudgetInstance n m R)
    (pickAgent : (alloc : BundleAllocation n m) → (S : Finset (Fin n)) → S.Nonempty → Fin n)
    (pickItem : (alloc : BundleAllocation n m) → Fin n → (U : Finset (Fin m)) →
      U.Nonempty → Fin m)
    (C : R) :
    (I.uniformBudgetTimedWith pickAgent pickItem C).time ≤
      m * (n * (m + 1) + m * (m + 1) + 1) := by
  simp only [uniformBudgetTimedWith]
  split_ifs with hn
  · exact I.uniformBudgetLoopWith_time_le pickAgent pickItem C hn m BundleAllocation.empty
  · simp only [TimeM.time_pure]; exact Nat.zero_le _

/-- Explicit polynomial runtime bound for canonical Algorithm 3. -/
theorem uniformBudgetTimed_time_le (I : BudgetInstance n m R) (C : R) :
    (I.uniformBudgetTimed C).time ≤ m * (n * (m + 1) + m * (m + 1) + 1) :=
  I.uniformBudgetTimedWith_time_le _ _ C

/-- Loop invariant for Algorithm 3 under uniform budget `C` and arbitrary tie-breaking:
budget feasibility, pairwise EF1 among agents, and density-prefix blocking for every skipped
charity item. -/
private structure UniformInv (I : BudgetInstance n m R) (C : R) (alloc : BundleAllocation n m) :
    Prop where
  feas : ∀ i : Fin n, I.bundleSize (alloc.bundle i) ≤ C
  ef1 : ∀ j : Fin n, (alloc.bundle j).Nonempty →
    ∃ g ∈ alloc.bundle j, ∀ i : Fin n,
      I.bundleVal ((alloc.bundle j).erase g) ≤ I.bundleVal (alloc.bundle i)
  denseBlocked : ∀ (i : Fin n) (e : Fin m), e ∈ charity alloc →
    (∃ c ∈ alloc.bundle i, I.density c < I.density e) →
    C < I.bundleSize ((alloc.bundle i).filter fun x => I.density e ≤ I.density x) + I.size e

private theorem uniformBudgetLoopWith_spec (I : BudgetInstance n m R)
    {pickAgent : (alloc : BundleAllocation n m) → (S : Finset (Fin n)) → S.Nonempty → Fin n}
    {pickItem : (alloc : BundleAllocation n m) → Fin n → (U : Finset (Fin m)) →
      U.Nonempty → Fin m}
    (hpA : I.IsMinValAgentSelector pickAgent) (hpI : I.IsDensestItemSelector pickItem)
    {C : R} (hn : 0 < n) :
    ∀ (fuel : ℕ) (alloc : BundleAllocation n m),
      I.UniformInv C alloc → (charity alloc).card ≤ fuel →
      let A := (I.uniformBudgetLoopWith pickAgent pickItem C hn fuel alloc).ret
      I.UniformInv C A ∧
        ∃ iStar : Fin n,
          (∀ k : Fin n, I.bundleVal (A.bundle iStar) ≤ I.bundleVal (A.bundle k)) ∧
          ∀ g ∈ charity A, C < I.bundleSize (insert g (A.bundle iStar))
  | 0, alloc, hInv, hcard => by
    simp only [uniformBudgetLoopWith, TimeM.ret_pure]
    have hemp : charity alloc = ∅ := Finset.card_eq_zero.1 (Nat.eq_zero_of_le_zero hcard)
    have hA := hpA alloc Finset.univ ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    exact ⟨hInv, _, fun k => hA.2 k (Finset.mem_univ k),
      fun g hg => absurd (hemp ▸ hg) (Finset.notMem_empty g)⟩
  | fuel + 1, alloc, hInv, hcard => by
    simp only [uniformBudgetLoopWith, TimeM.ret_bind]
    set hAne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    set i := pickAgent alloc Finset.univ hAne
    set U := (charity alloc).filter fun g => I.bundleSize (insert g (alloc.bundle i)) ≤ C
    by_cases hne : U.Nonempty
    · rw [dite_eq_left hne]
      obtain ⟨hgU, hgmax⟩ := hpI alloc i U hne
      rw [dite_eq_left hgU]
      set g := pickItem alloc i U hne
      have hgC : g ∈ charity alloc := (Finset.mem_filter.1 hgU).1
      have hgFit : I.bundleSize (insert g (alloc.bundle i)) ≤ C := (Finset.mem_filter.1 hgU).2
      have hg : g ∉ alloc.allocatedGoods := mem_charity_iff.1 hgC
      have hg_not_i : g ∉ alloc.bundle i := fun hmem =>
        hg (BundleAllocation.mem_allocatedGoods.2 ⟨i, hmem⟩)
      have hcard' : (charity (alloc.giveGood i g hg)).card ≤ fuel := by
        rw [charity_giveGood]
        have := Finset.card_erase_of_mem hgC; have := Finset.card_pos.2 ⟨g, hgC⟩; omega
      have hInv' : I.UniformInv C (alloc.giveGood i g hg) := by
        refine ⟨?_, ?_, ?_⟩
        · intro k
          by_cases hki : k = i
          · rw [hki, BundleAllocation.giveGood_bundle_self]; exact hgFit
          · rw [BundleAllocation.giveGood_bundle_of_ne _ _ _ hki]; exact hInv.feas k
        · intro j hjne
          by_cases hji : j = i
          · rw [hji, BundleAllocation.giveGood_bundle_self]
            refine ⟨g, Finset.mem_insert_self g _, fun k => ?_⟩
            rw [Finset.erase_insert hg_not_i]
            have hmin := (hpA alloc Finset.univ hAne).2 k (Finset.mem_univ k)
            by_cases hki : k = i
            · rw [hki, BundleAllocation.giveGood_bundle_self]; exact I.bundleVal_le_insert g _
            · rw [BundleAllocation.giveGood_bundle_of_ne _ _ _ hki]; exact hmin
          · rw [BundleAllocation.giveGood_bundle_of_ne _ _ _ hji] at hjne ⊢
            obtain ⟨e, he, hle⟩ := hInv.ef1 j hjne
            refine ⟨e, he, fun k => ?_⟩
            by_cases hki : k = i
            · rw [hki, BundleAllocation.giveGood_bundle_self]
              exact (hle i).trans (I.bundleVal_le_insert g _)
            · rw [BundleAllocation.giveGood_bundle_of_ne _ _ _ hki]; exact hle k
        · intro k e heC ⟨c, hc, hden⟩
          have heC_old : e ∈ charity alloc :=
            Finset.mem_of_mem_erase (charity_giveGood alloc i g hg ▸ heC)
          by_cases hki : k = i
          · rw [hki, BundleAllocation.giveGood_bundle_self] at hc ⊢
            by_cases hex_old : ∃ c₀ ∈ alloc.bundle i, I.density c₀ < I.density e
            · have hlt := hInv.denseBlocked i e heC_old hex_old
              have hsub : (alloc.bundle i).filter (fun x => I.density e ≤ I.density x) ⊆
                  (insert g (alloc.bundle i)).filter (fun x => I.density e ≤ I.density x) :=
                Finset.filter_subset_filter _ (Finset.subset_insert g _)
              linarith [I.bundleSize_mono hsub]
            · push Not at hex_old
              rw [Finset.mem_insert] at hc
              have hcg : c = g := hc.elim id fun hci => absurd hden (not_lt_of_ge (hex_old c hci))
              rw [hcg] at hden
              have he_not_U : e ∉ U := fun heU =>
                not_lt_of_ge (hgmax e heU) hden
              have hgt : C < I.bundleSize (insert e (alloc.bundle i)) := by
                by_contra hle; push Not at hle; exact he_not_U (Finset.mem_filter.2 ⟨heC_old, hle⟩)
              have he_not_i : e ∉ alloc.bundle i := fun hmem =>
                (mem_charity_iff.1 heC_old) (BundleAllocation.mem_allocatedGoods.2 ⟨i, hmem⟩)
              have hfilt : (insert g (alloc.bundle i)).filter (fun x => I.density e ≤ I.density x) =
                  alloc.bundle i := Finset.ext fun x => by
                rw [Finset.mem_filter, Finset.mem_insert]
                exact ⟨fun ⟨h, hle⟩ => h.elim (fun hx => absurd hden (not_lt_of_ge (hx ▸ hle))) id,
                  fun hx => ⟨Or.inr hx, hex_old x hx⟩⟩
              rw [hfilt]; rwa [I.bundleSize_insert he_not_i] at hgt
          · rw [BundleAllocation.giveGood_bundle_of_ne _ _ _ hki] at hc ⊢
            exact hInv.denseBlocked k e heC_old ⟨c, hc, hden⟩
      exact I.uniformBudgetLoopWith_spec hpA hpI hn fuel (alloc.giveGood i g hg) hInv' hcard'
    · rw [dite_eq_right hne, TimeM.ret_pure]
      refine ⟨hInv, i, fun k => (hpA alloc Finset.univ hAne).2 k (Finset.mem_univ k), ?_⟩
      intro g hgC; by_contra hle; push Not at hle; exact hne ⟨g, Finset.mem_filter.2 ⟨hgC, hle⟩⟩

private theorem uniformBudget_tight_blocks_prefix (I : BudgetInstance n m R) {C : R}
    {A : BundleAllocation n m} (hInv : I.UniformInv C A) {i : Fin n}
    (htight : ∀ e ∈ charity A, C < I.bundleSize (insert e (A.bundle i)))
    {e : Fin m} (heC : e ∈ charity A) :
    C < I.bundleSize ((A.bundle i).filter fun x => I.density e ≤ I.density x) + I.size e := by
  by_cases hex : ∃ c ∈ A.bundle i, I.density c < I.density e
  · exact hInv.denseBlocked i e heC hex
  · push Not at hex
    have he_not_i : e ∉ A.bundle i := fun hmem =>
      (mem_charity_iff.1 heC) (BundleAllocation.mem_allocatedGoods.2 ⟨i, hmem⟩)
    rw [Finset.filter_true_of_mem fun x hx => hex x hx, ← I.bundleSize_insert he_not_i]
    exact htight e heC

/-- **Theorem 5.1** of `arXiv:2106.14446` (arbitrary valid tie-breaking):
When all agents share the same budget `B_i = C`, Algorithm 3 computes a budget-feasible exact EF1
allocation in polynomial time under any valid agent/item tie-breakers. -/
theorem uniformBudgetAlgWith_isEF1 (I : BudgetInstance n m R)
    {pickAgent : (alloc : BundleAllocation n m) → (S : Finset (Fin n)) → S.Nonempty → Fin n}
    {pickItem : (alloc : BundleAllocation n m) → Fin n → (U : Finset (Fin m)) →
      U.Nonempty → Fin m}
    (hpA : I.IsMinValAgentSelector pickAgent) (hpI : I.IsDensestItemSelector pickItem)
    {C : R} (hB : ∀ i : Fin n, I.budget i = C) :
    I.IsBudgetFeasible (I.uniformBudgetAlgWith pickAgent pickItem C) ∧
    I.IsEF1 (I.uniformBudgetAlgWith pickAgent pickItem C) ∧
    (I.uniformBudgetTimedWith pickAgent pickItem C).time ≤
      m * (n * (m + 1) + m * (m + 1) + 1) := by
  refine ⟨?_, ?_, I.uniformBudgetTimedWith_time_le pickAgent pickItem C⟩
  · intro i
    have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
    have hCpos : 0 ≤ C := by rw [← hB i]; exact (I.budget_pos i).le
    have hInv0 : I.UniformInv C BundleAllocation.empty :=
      ⟨fun _ => by simp [hCpos], fun _ hne => by simp at hne, fun _ _ _ ⟨_, hc, _⟩ => by simp at hc⟩
    have hcard : (charity (BundleAllocation.empty : BundleAllocation n m)).card ≤ m :=
      (Finset.card_le_univ _).trans_eq (Fintype.card_fin m)
    have hspec := I.uniformBudgetLoopWith_spec hpA hpI (C := C) hn m
      BundleAllocation.empty hInv0 hcard
    simp only [uniformBudgetAlgWith, uniformBudgetTimedWith, dite_eq_left hn, hB i]
    exact hspec.1.feas i
  · intro i j _ T hT hsT hTne
    have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
    have hCpos : 0 ≤ C := by rw [← hB i]; exact (I.budget_pos i).le
    have hInv0 : I.UniformInv C BundleAllocation.empty :=
      ⟨fun _ => by simp [hCpos], fun _ hne => by simp at hne, fun _ _ _ ⟨_, hc, _⟩ => by simp at hc⟩
    have hcard : (charity (BundleAllocation.empty : BundleAllocation n m)).card ≤ m :=
      (Finset.card_le_univ _).trans_eq (Fintype.card_fin m)
    obtain ⟨hInv, iStar, hmin, htight⟩ :=
      I.uniformBudgetLoopWith_spec hpA hpI (C := C) hn m BundleAllocation.empty hInv0 hcard
    simp only [uniformBudgetAlgWith, uniformBudgetTimedWith, dite_eq_left hn] at hT ⊢
    set A := (I.uniformBudgetLoopWith pickAgent pickItem C hn m BundleAllocation.empty).ret
    cases j with
    | some k =>
      obtain ⟨g, _, hgle⟩ := hInv.ef1 k (hTne.mono hT)
      by_cases hgT : g ∈ T
      · exact ⟨g, hgT, by rw [one_mul]; exact (I.bundleVal_mono
          (Finset.erase_subset_erase g hT)).trans (hgle i)⟩
      · obtain ⟨e, heT⟩ := hTne
        have hsub : T.erase e ⊆ (A.bundle k).erase g := fun x hx =>
          Finset.mem_erase.2 ⟨fun hEq => hgT (hEq ▸ Finset.mem_of_mem_erase hx),
            hT (Finset.mem_of_mem_erase hx)⟩
        exact ⟨e, heT, by rw [one_mul]; exact (I.bundleVal_mono hsub).trans (hgle i)⟩
    | none =>
      have hsT_C : I.bundleSize T ≤ C := hB i ▸ hsT
      have hW : ∀ e ∈ T, C < I.bundleSize
          (insert e ((A.bundle iStar).filter fun x => I.density e ≤ I.density x)) := fun e he => by
        have heC : e ∈ charity A := hT he
        have he_not : e ∉ (A.bundle iStar).filter fun x => I.density e ≤ I.density x := fun hmem =>
          Finset.disjoint_left.1 (charity_disjoint_bundle A iStar) heC
            (Finset.mem_filter.1 hmem).1
        rw [I.bundleSize_insert he_not]
        exact I.uniformBudget_tight_blocks_prefix hInv htight heC
      obtain ⟨g, hgT, hle⟩ := I.exists_erase_val_le_of_dense_prefix_gt hsT_C hTne hW
      exact ⟨g, hgT, by rw [one_mul]; exact hle.trans (hmin i)⟩

/-- **Theorem 5.1** of `arXiv:2106.14446` (canonical smallest-index tie-breaker). -/
theorem uniformBudgetAlg_isEF1 (I : BudgetInstance n m R) {C : R}
    (hB : ∀ i : Fin n, I.budget i = C) :
    I.IsBudgetFeasible (I.uniformBudgetAlg C) ∧
    I.IsEF1 (I.uniformBudgetAlg C) ∧
    (I.uniformBudgetTimed C).time ≤ m * (n * (m + 1) + m * (m + 1) + 1) :=
  I.uniformBudgetAlgWith_isEF1 I.isMinValAgentSelector_minValAgent
    I.isDensestItemSelector_densestItem hB

/-! ### Section 5.2: Algorithm 4 (Two Agents) and Counterexamples -/

private theorem uniformBudgetLoopWith_feas (I : BudgetInstance n m R)
    (pickAgent : (alloc : BundleAllocation n m) → (S : Finset (Fin n)) → S.Nonempty → Fin n)
    (pickItem : (alloc : BundleAllocation n m) → Fin n → (U : Finset (Fin m)) →
      U.Nonempty → Fin m)
    (C : R) (hn : 0 < n) :
    ∀ (fuel : ℕ) (alloc : BundleAllocation n m),
      (∀ i : Fin n, I.bundleSize (alloc.bundle i) ≤ C) →
      ∀ i : Fin n,
        I.bundleSize ((I.uniformBudgetLoopWith pickAgent pickItem C hn fuel alloc).ret.bundle i) ≤ C
  | 0, alloc, hfeas, i => by simpa [uniformBudgetLoopWith] using hfeas i
  | fuel + 1, alloc, hfeas, i => by
    simp only [uniformBudgetLoopWith, TimeM.ret_bind]
    set j := pickAgent alloc Finset.univ ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    set U := (charity alloc).filter fun g => I.bundleSize (insert g (alloc.bundle j)) ≤ C
    by_cases hne : U.Nonempty
    · rw [dite_eq_left hne]
      by_cases hgU : pickItem alloc j U hne ∈ U
      · rw [dite_eq_left hgU]
        apply I.uniformBudgetLoopWith_feas pickAgent pickItem C hn fuel
        intro k
        by_cases hkj : k = j
        · rw [hkj, BundleAllocation.giveGood_bundle_self]; exact (Finset.mem_filter.1 hgU).2
        · rw [BundleAllocation.giveGood_bundle_of_ne _ _ _ hkj]; exact hfeas k
      · rw [dite_eq_right hgU, TimeM.ret_pure]; exact hfeas i
    · rw [dite_eq_right hne, TimeM.ret_pure]; exact hfeas i

private theorem uniformBudgetAlgWith_feas (I : BudgetInstance n m R)
    (pickAgent : (alloc : BundleAllocation n m) → (S : Finset (Fin n)) → S.Nonempty → Fin n)
    (pickItem : (alloc : BundleAllocation n m) → Fin n → (U : Finset (Fin m)) →
      U.Nonempty → Fin m)
    {C : R} (hC : 0 ≤ C) (i : Fin n) :
    I.bundleSize ((I.uniformBudgetAlgWith pickAgent pickItem C).bundle i) ≤ C := by
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
  simp only [uniformBudgetAlgWith, uniformBudgetTimedWith, dite_eq_left hn]
  exact I.uniformBudgetLoopWith_feas pickAgent pickItem C hn m BundleAllocation.empty
    (fun _ => by simp [hC]) i

/-- Stronger strict-order prefix-blocking invariant for Algorithm 3 when items are chosen by
`I.densestItemBy itemLt` under a fixed strict total order `itemLt`. -/
private def StrictOrderInv (I : BudgetInstance n m R) (itemLt : Fin m → Fin m → Prop)
    [DecidableRel itemLt] (C : R) (alloc : BundleAllocation n m) : Prop :=
  ∀ (i : Fin n) (e : Fin m), e ∈ charity alloc →
    (∃ c ∈ alloc.bundle i, I.itemPrefersBy itemLt e c) →
    C < I.bundleSize ((alloc.bundle i).filter fun x => I.itemPrefersBy itemLt x e) + I.size e

private theorem uniformBudgetLoop_densestItemBy_strictInv (I : BudgetInstance n m R)
    (pickAgent : (alloc : BundleAllocation n m) → (S : Finset (Fin n)) → S.Nonempty → Fin n)
    (itemLt : Fin m → Fin m → Prop) [DecidableRel itemLt] [IsStrictTotalOrder (Fin m) itemLt]
    (C : R) (hn : 0 < n) :
    ∀ (fuel : ℕ) (alloc : BundleAllocation n m),
      I.StrictOrderInv itemLt C alloc →
      I.StrictOrderInv itemLt C
        ((I.uniformBudgetLoopWith pickAgent (fun _ _ U hU => I.densestItemBy itemLt U hU)
          C hn fuel alloc).ret)
  | 0, alloc, hS => by simpa [uniformBudgetLoopWith] using hS
  | fuel + 1, alloc, hS => by
    simp only [uniformBudgetLoopWith, TimeM.ret_bind]
    set i := pickAgent alloc Finset.univ ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    set U := (charity alloc).filter fun g => I.bundleSize (insert g (alloc.bundle i)) ≤ C
    by_cases hne : U.Nonempty
    · rw [dite_eq_left hne]
      set g := I.densestItemBy itemLt U hne
      have hgU : g ∈ U := I.densestItemBy_mem itemLt U hne
      rw [dite_eq_left hgU]
      have hg : g ∉ alloc.allocatedGoods := mem_charity_iff.1 (Finset.mem_filter.1 hgU).1
      refine I.uniformBudgetLoop_densestItemBy_strictInv pickAgent itemLt C hn fuel
        (alloc.giveGood i g hg) ?_
      intro k e heC ⟨c, hc, hpref⟩
      have heC_old : e ∈ charity alloc :=
        Finset.mem_of_mem_erase (charity_giveGood alloc i g hg ▸ heC)
      by_cases hki : k = i
      · rw [hki, BundleAllocation.giveGood_bundle_self] at hc ⊢
        by_cases hex_old : ∃ c₀ ∈ alloc.bundle i, I.itemPrefersBy itemLt e c₀
        · have hlt := hS i e heC_old hex_old
          have hsub : (alloc.bundle i).filter (fun x => I.itemPrefersBy itemLt x e) ⊆
              (insert g (alloc.bundle i)).filter (fun x => I.itemPrefersBy itemLt x e) :=
            Finset.filter_subset_filter _ (Finset.subset_insert g _)
          linarith [I.bundleSize_mono hsub]
        · push Not at hex_old
          rw [Finset.mem_insert] at hc
          have hcg : c = g := hc.elim id fun hci => absurd hpref (hex_old c hci)
          rw [hcg] at hpref
          have he_not_U : e ∉ U := fun heU => by
            by_cases heq : e = g
            · exact I.itemPrefersBy_irrefl itemLt g (heq ▸ hpref)
            · exact I.itemPrefersBy_irrefl itemLt e
                (I.itemPrefersBy_trans itemLt hpref
                  (I.itemPrefersBy_densestItemBy itemLt hne heU heq))
          have hgt : C < I.bundleSize (insert e (alloc.bundle i)) := by
            by_contra hle; push Not at hle; exact he_not_U (Finset.mem_filter.2 ⟨heC_old, hle⟩)
          have he_not_i : e ∉ alloc.bundle i := fun hmem =>
            (mem_charity_iff.1 heC_old) (BundleAllocation.mem_allocatedGoods.2 ⟨i, hmem⟩)
          have hfilt : (insert g (alloc.bundle i)).filter (fun x => I.itemPrefersBy itemLt x e) =
              alloc.bundle i := Finset.ext fun x => by
            rw [Finset.mem_filter, Finset.mem_insert]
            constructor
            · rintro ⟨hx | hx, hpxe⟩
              · exfalso
                exact I.itemPrefersBy_irrefl itemLt g
                  (I.itemPrefersBy_trans itemLt (hx ▸ hpxe) hpref)
              · exact hx
            · intro hx
              refine ⟨Or.inr hx, ?_⟩
              have hne_x : x ≠ e := fun hEq => he_not_i (hEq ▸ hx)
              exact (I.itemPrefersBy_total_of_ne itemLt hne_x).resolve_right (hex_old x hx)
          rw [hfilt]; rwa [I.bundleSize_insert he_not_i] at hgt
      · rw [BundleAllocation.giveGood_bundle_of_ne _ _ _ hki] at hc ⊢
        exact hS k e heC_old ⟨c, hc, hpref⟩
    · rw [dite_eq_right hne, TimeM.ret_pure]; exact hS

private theorem uniformBudget_tight_blocks_itemPrefersBy (I : BudgetInstance n m R)
    (itemLt : Fin m → Fin m → Prop) [DecidableRel itemLt] [IsStrictTotalOrder (Fin m) itemLt]
    {C : R} {A : BundleAllocation n m} (hStrict : I.StrictOrderInv itemLt C A) {i : Fin n}
    (htight : ∀ e ∈ charity A, C < I.bundleSize (insert e (A.bundle i)))
    {e : Fin m} (heC : e ∈ charity A) :
    C < I.bundleSize ((A.bundle i).filter fun x => I.itemPrefersBy itemLt x e) + I.size e := by
  by_cases hex : ∃ c ∈ A.bundle i, I.itemPrefersBy itemLt e c
  · exact hStrict i e heC hex
  · push Not at hex
    have he_not_i : e ∉ A.bundle i := fun hmem =>
      (mem_charity_iff.1 heC) (BundleAllocation.mem_allocatedGoods.2 ⟨i, hmem⟩)
    have hfilt : (A.bundle i).filter (fun x => I.itemPrefersBy itemLt x e) = A.bundle i :=
      Finset.filter_true_of_mem fun x hx =>
        (I.itemPrefersBy_total_of_ne itemLt fun (hEq : x = e) => he_not_i (hEq ▸ hx)).resolve_right
          (hex x hx)
    rw [hfilt, ← I.bundleSize_insert he_not_i]
    exact htight e heC

/-- Auxiliary two-agent uniform-budget instance `(s, v; (B₁, B₁))` for Phase (1) of Algorithm 4. -/
def phase1Instance (I : BudgetInstance 2 m R) : BudgetInstance 2 m R where
  size := I.size
  value := I.value
  budget _ := I.budget 0
  size_pos := I.size_pos
  value_nonneg := I.value_nonneg
  budget_pos _ := I.budget_pos 0

/-- Auxiliary single-agent instance `(s̃, v; B₂)` for Phase (2) of Algorithm 4, setting
`s̃(g) = B₂ + 1 > B₂` for every `g ∈ X₁` so items already assigned to agent 1 cannot fit
(corresponding to `s̃(g) ← ∞` in Line 743 of `main.tex`). -/
def phase2Instance (I : BudgetInstance 2 m R) (X₁ : Finset (Fin m)) : BudgetInstance 1 m R where
  size g := if g ∈ X₁ then I.budget 1 + 1 else I.size g
  value := I.value
  budget _ := I.budget 1
  size_pos g := by
    split_ifs
    · linarith [I.budget_pos 1]
    · exact I.size_pos g
  value_nonneg := I.value_nonneg
  budget_pos _ := I.budget_pos 1

theorem phase1_bundleSize (I : BudgetInstance 2 m R) (S : Finset (Fin m)) :
    I.phase1Instance.bundleSize S = I.bundleSize S := by
  rw [I.phase1Instance.bundleSize_eq_sum, I.bundleSize_eq_sum]; rfl

theorem phase1_bundleVal (I : BudgetInstance 2 m R) (S : Finset (Fin m)) :
    I.phase1Instance.bundleVal S = I.bundleVal S := by
  rw [I.phase1Instance.bundleVal_eq_sum, I.bundleVal_eq_sum]; rfl

theorem phase1_density (I : BudgetInstance 2 m R) (g : Fin m) :
    I.phase1Instance.density g = I.density g := by
  rw [I.phase1Instance.density_eq_div, I.density_eq_div]; rfl

private theorem phase2_disjointWith (I : BudgetInstance 2 m R) (X₁ : Finset (Fin m))
    (pickAgent2 : (alloc : BundleAllocation 1 m) → (S : Finset (Fin 1)) → S.Nonempty → Fin 1)
    (pickItem2 : (alloc : BundleAllocation 1 m) → Fin 1 → (U : Finset (Fin m)) →
      U.Nonempty → Fin m) :
    Disjoint X₁ (((I.phase2Instance X₁).uniformBudgetAlgWith pickAgent2 pickItem2
      (I.budget 1)).bundle 0) := by
  have hfeas := (I.phase2Instance X₁).uniformBudgetAlgWith_feas pickAgent2 pickItem2
    (I.budget_pos 1).le 0
  refine Finset.disjoint_left.2 fun g hg1 hg2 => ?_
  have hsing : (I.phase2Instance X₁).size g ≤ (I.phase2Instance X₁).bundleSize
      (((I.phase2Instance X₁).uniformBudgetAlgWith pickAgent2 pickItem2
        (I.budget 1)).bundle 0) := by
    rw [← (I.phase2Instance X₁).bundleSize_singleton g]
    exact (I.phase2Instance X₁).bundleSize_mono (Finset.singleton_subset_iff.2 hg2)
  have hbig : (I.phase2Instance X₁).size g = I.budget 1 + 1 := by
    simp only [phase2Instance, ite_eq_left hg1]
  linarith

theorem phase2_bundleSize_of_disjoint (I : BudgetInstance 2 m R) {X₁ S : Finset (Fin m)}
    (hdisj : Disjoint X₁ S) : (I.phase2Instance X₁).bundleSize S = I.bundleSize S := by
  rw [(I.phase2Instance X₁).bundleSize_eq_sum, I.bundleSize_eq_sum]
  refine Finset.sum_congr rfl fun g hg => by simp [phase2Instance, Finset.disjoint_right.1 hdisj hg]

theorem phase2_bundleVal (I : BudgetInstance 2 m R) (X₁ S : Finset (Fin m)) :
    (I.phase2Instance X₁).bundleVal S = I.bundleVal S := by
  rw [(I.phase2Instance X₁).bundleVal_eq_sum, I.bundleVal_eq_sum]; rfl

theorem phase2_density_of_notMem (I : BudgetInstance 2 m R) {X₁ : Finset (Fin m)}
    {g : Fin m} (hg : g ∉ X₁) : (I.phase2Instance X₁).density g = I.density g := by
  rw [(I.phase2Instance X₁).density_eq_div, I.density_eq_div]; simp [phase2Instance, hg]

theorem phase2_size_of_mem (I : BudgetInstance 2 m R) {X₁ : Finset (Fin m)}
    {g : Fin m} (hg : g ∈ X₁) : (I.phase2Instance X₁).size g = I.budget 1 + 1 :=
  show (if g ∈ X₁ then I.budget 1 + 1 else I.size g) = I.budget 1 + 1 from ite_eq_left hg

theorem phase2_size_of_notMem (I : BudgetInstance 2 m R) {X₁ : Finset (Fin m)}
    {g : Fin m} (hg : g ∉ X₁) : (I.phase2Instance X₁).size g = I.size g :=
  show (if g ∈ X₁ then I.budget 1 + 1 else I.size g) = I.size g from ite_eq_right hg

/-- Constructs a `BundleAllocation 2 m` from two disjoint bundles `X₁, X₂`. -/
@[expose] def mkTwoAgentAlloc (X₁ X₂ : Finset (Fin m)) (hdisj : Disjoint X₁ X₂) :
    BundleAllocation 2 m where
  bundle i := if i = 0 then X₁ else X₂
  pairwiseDisjoint x y hxy := by
    fin_cases x <;> fin_cases y
    · exact absurd rfl hxy
    · exact hdisj
    · exact hdisj.symm
    · exact absurd rfl hxy

theorem mkTwoAgentAlloc_bundle_zero {X₁ X₂ : Finset (Fin m)} (hdisj : Disjoint X₁ X₂) :
    (mkTwoAgentAlloc X₁ X₂ hdisj).bundle 0 = X₁ := rfl

/-- **Literal Algorithm 4** (Line 741 as printed in `arXiv:2106.14446`, using `argmin` for `X₁`)
parameterized by arbitrary Phase 1/Phase 2 tie-breakers and exact-tie flag `preferZero`. -/
@[nolint defsWithUnderscore] def twoAgentsLiteralAlgWith (I : BudgetInstance 2 m R)
    (pickAgent1 : (alloc : BundleAllocation 2 m) → (S : Finset (Fin 2)) → S.Nonempty → Fin 2)
    (pickItem1 : (alloc : BundleAllocation 2 m) → Fin 2 → (U : Finset (Fin m)) →
      U.Nonempty → Fin m)
    (pickAgent2 : Finset (Fin m) → (alloc : BundleAllocation 1 m) → (S : Finset (Fin 1)) →
      S.Nonempty → Fin 1)
    (pickItem2 : Finset (Fin m) → (alloc : BundleAllocation 1 m) → Fin 1 → (U : Finset (Fin m)) →
      U.Nonempty → Fin m)
    (preferZero : Bool := true) : BundleAllocation 2 m :=
  let A₁ := I.phase1Instance.uniformBudgetAlgWith pickAgent1 pickItem1 (I.budget 0)
  let X₁ :=
    if I.bundleVal (A₁.bundle 0) < I.bundleVal (A₁.bundle 1) ∨
      (I.bundleVal (A₁.bundle 0) = I.bundleVal (A₁.bundle 1) ∧
        (I.bundleSize (A₁.bundle 0) < I.bundleSize (A₁.bundle 1) ∨
          (I.bundleSize (A₁.bundle 0) = I.bundleSize (A₁.bundle 1) ∧ preferZero = true))) then
      A₁.bundle 0
    else
      A₁.bundle 1
  let X₂ := ((I.phase2Instance X₁).uniformBudgetAlgWith (pickAgent2 X₁) (pickItem2 X₁)
    (I.budget 1)).bundle 0
  mkTwoAgentAlloc X₁ X₂ (I.phase2_disjointWith X₁ (pickAgent2 X₁) (pickItem2 X₁))

/-- Canonical **Literal Algorithm 4** (Line 741 `argmin` with smallest-index tie-breaking). Shown
to violate EF1 by `twoAgentsLiteralAlg_not_ef1`. -/
abbrev twoAgentsLiteralAlg (I : BudgetInstance 2 m R) : BundleAllocation 2 m :=
  I.twoAgentsLiteralAlgWith I.phase1Instance.minValAgent
    (fun _ _ U hU => I.phase1Instance.densestItem U hU)
    (fun X₁ => (I.phase2Instance X₁).minValAgent)
    (fun X₁ _ _ U hU => (I.phase2Instance X₁).densestItem U hU) true

/-- **Timed repaired Algorithm 4** with arbitrary Phase-1 agent tie-breaking `pickAgent`, a
consistent strict total order `itemLt` breaking equal-density item ties across both Phases 1 and 2,
and flag `preferZero` breaking exact `(bundleVal, bundleSize)` ties on Line 741 `argmax`.
(In Phase 2, `n = 1` so `Fin 1` has a unique agent `0`.) -/
@[nolint defsWithUnderscore] def twoAgentsTimedWith (I : BudgetInstance 2 m R)
    (pickAgent : (alloc : BundleAllocation 2 m) → (S : Finset (Fin 2)) → S.Nonempty → Fin 2)
    (itemLt : Fin m → Fin m → Prop) [DecidableRel itemLt] (preferZero : Bool := true) :
    TimeM ℕ (BundleAllocation 2 m) :=
  let pickItem1 : (alloc : BundleAllocation 2 m) → Fin 2 → (U : Finset (Fin m)) →
      U.Nonempty → Fin m := fun _ _ U hU => I.phase1Instance.densestItemBy itemLt U hU
  I.phase1Instance.uniformBudgetTimedWith pickAgent pickItem1 (I.budget 0) >>= fun A₁ =>
    TimeM.tick (2 * m + 2) >>= fun _ =>
      let X₁ :=
        if I.bundleVal (A₁.bundle 1) < I.bundleVal (A₁.bundle 0) ∨
          (I.bundleVal (A₁.bundle 0) = I.bundleVal (A₁.bundle 1) ∧
            (I.bundleSize (A₁.bundle 0) < I.bundleSize (A₁.bundle 1) ∨
              (I.bundleSize (A₁.bundle 0) = I.bundleSize (A₁.bundle 1) ∧
                preferZero = true))) then
          A₁.bundle 0
        else
          A₁.bundle 1
      let pickAgent2 : (alloc : BundleAllocation 1 m) → (S : Finset (Fin 1)) →
          S.Nonempty → Fin 1 := fun _ _ _ => 0
      let pickItem2 : (alloc : BundleAllocation 1 m) → Fin 1 → (U : Finset (Fin m)) →
          U.Nonempty → Fin m := fun _ _ U hU => (I.phase2Instance X₁).densestItemBy itemLt U hU
      let t₂ := (I.phase2Instance X₁).uniformBudgetTimedWith pickAgent2 pickItem2 (I.budget 1)
      ⟨mkTwoAgentAlloc X₁ (t₂.ret.bundle 0)
        (I.phase2_disjointWith X₁ pickAgent2 pickItem2), t₂.time⟩

/-- Output allocation of repaired Algorithm 4 under `pickAgent`, shared `itemLt`,
and `preferZero`. -/
@[nolint defsWithUnderscore] def twoAgentsAlgWith (I : BudgetInstance 2 m R)
    (pickAgent : (alloc : BundleAllocation 2 m) → (S : Finset (Fin 2)) → S.Nonempty → Fin 2)
    (itemLt : Fin m → Fin m → Prop) [DecidableRel itemLt] (preferZero : Bool := true) :
    BundleAllocation 2 m :=
  (I.twoAgentsTimedWith pickAgent itemLt preferZero).ret

/-- Canonical timed repaired Algorithm 4 (`(· < ·)` and `preferZero`). -/
abbrev twoAgentsTimed (I : BudgetInstance 2 m R) : TimeM ℕ (BundleAllocation 2 m) :=
  I.twoAgentsTimedWith I.phase1Instance.minValAgent (· < ·) true

/-- Canonical output allocation of repaired Algorithm 4. -/
abbrev twoAgentsAlg (I : BudgetInstance 2 m R) : BundleAllocation 2 m :=
  I.twoAgentsAlgWith I.phase1Instance.minValAgent (· < ·) true

/-- Explicit polynomial runtime bound for repaired Algorithm 4 under arbitrary tie-breakers. -/
theorem twoAgentsTimedWith_time_le (I : BudgetInstance 2 m R)
    (pickAgent : (alloc : BundleAllocation 2 m) → (S : Finset (Fin 2)) → S.Nonempty → Fin 2)
    (itemLt : Fin m → Fin m → Prop) [DecidableRel itemLt] (preferZero : Bool := true) :
    (I.twoAgentsTimedWith pickAgent itemLt preferZero).time ≤
      m * (2 * (m + 1) + m * (m + 1) + 1) + (2 * m + 2) +
        m * (1 * (m + 1) + m * (m + 1) + 1) := by
  simp only [twoAgentsTimedWith, TimeM.time_bind, TimeM.time_tick]
  set pickItem1 : (alloc : BundleAllocation 2 m) → Fin 2 → (U : Finset (Fin m)) →
      U.Nonempty → Fin m := fun _ _ U hU => I.phase1Instance.densestItemBy itemLt U hU
  set A₁ := (I.phase1Instance.uniformBudgetTimedWith pickAgent pickItem1 (I.budget 0)).ret
  set X₁ :=
    if I.bundleVal (A₁.bundle 1) < I.bundleVal (A₁.bundle 0) ∨
      (I.bundleVal (A₁.bundle 0) = I.bundleVal (A₁.bundle 1) ∧
        (I.bundleSize (A₁.bundle 0) < I.bundleSize (A₁.bundle 1) ∨
          (I.bundleSize (A₁.bundle 0) = I.bundleSize (A₁.bundle 1) ∧ preferZero = true))) then
      A₁.bundle 0
    else
      A₁.bundle 1
  have h1 := I.phase1Instance.uniformBudgetTimedWith_time_le pickAgent pickItem1 (I.budget 0)
  have h2 := (I.phase2Instance X₁).uniformBudgetTimedWith_time_le (fun _ _ _ => 0)
    (fun _ _ U hU => (I.phase2Instance X₁).densestItemBy itemLt U hU) (I.budget 1)
  omega

/-- Explicit polynomial runtime bound for canonical Algorithm 4. -/
theorem twoAgentsTimed_time_le (I : BudgetInstance 2 m R) :
    I.twoAgentsTimed.time ≤
      m * (2 * (m + 1) + m * (m + 1) + 1) + (2 * m + 2) +
        m * (1 * (m + 1) + m * (m + 1) + 1) :=
  I.twoAgentsTimedWith_time_le _ _ _

/-- **Theorem 5.2** of `arXiv:2106.14446` (general tie-breaking):
When `n = 2` and `B₁ ≤ B₂`, repaired Algorithm 4 (`argmax` on Line 741) computes a budget-feasible
exact EF1 allocation in polynomial time for any valid agent tie-breaker `pickAgent`, any consistent
strict total order `itemLt` shared across Phases 1 and 2, and any exact `(val, size)` tie flag
`preferZero`. -/
theorem twoAgentsAlgWith_isEF1 (I : BudgetInstance 2 m R)
    {pickAgent : (alloc : BundleAllocation 2 m) → (S : Finset (Fin 2)) → S.Nonempty → Fin 2}
    (hpA : I.phase1Instance.IsMinValAgentSelector pickAgent)
    (itemLt : Fin m → Fin m → Prop) [DecidableRel itemLt] [IsStrictTotalOrder (Fin m) itemLt]
    (preferZero : Bool) (hB : I.budget 0 ≤ I.budget 1) :
    I.IsBudgetFeasible (I.twoAgentsAlgWith pickAgent itemLt preferZero) ∧
    I.IsEF1 (I.twoAgentsAlgWith pickAgent itemLt preferZero) ∧
    (I.twoAgentsTimedWith pickAgent itemLt preferZero).time ≤
      m * (2 * (m + 1) + m * (m + 1) + 1) + (2 * m + 2) +
        m * (1 * (m + 1) + m * (m + 1) + 1) := by
  have hB0pos : 0 ≤ I.budget 0 := (I.budget_pos 0).le
  have hB1pos : 0 ≤ I.budget 1 := (I.budget_pos 1).le
  let pickItem1 : (alloc : BundleAllocation 2 m) → Fin 2 → (U : Finset (Fin m)) →
      U.Nonempty → Fin m := fun _ _ U hU => I.phase1Instance.densestItemBy itemLt U hU
  have hpI1 : I.phase1Instance.IsDensestItemSelector pickItem1 := fun _ _ U hU =>
    ⟨I.phase1Instance.densestItemBy_mem itemLt U hU,
      fun _ hg => I.phase1Instance.density_le_densestItemBy itemLt hU hg⟩
  have hInv1_0 : I.phase1Instance.UniformInv (I.budget 0) BundleAllocation.empty :=
    ⟨fun _ => by simp [hB0pos], fun _ hne => by simp at hne, fun _ _ _ ⟨_, hc, _⟩ => by simp at hc⟩
  have hStrict1_0 : I.phase1Instance.StrictOrderInv itemLt (I.budget 0) BundleAllocation.empty :=
    fun _ _ _ ⟨_, hc, _⟩ => by simp at hc
  have hcard1 : (charity (BundleAllocation.empty : BundleAllocation 2 m)).card ≤ m :=
    (Finset.card_le_univ _).trans_eq (Fintype.card_fin m)
  obtain ⟨hInv1, iStar1, hmin1, htight1⟩ :=
    I.phase1Instance.uniformBudgetLoopWith_spec hpA hpI1 (C := I.budget 0) (by omega) m
      BundleAllocation.empty hInv1_0 hcard1
  have hStrict1 := I.phase1Instance.uniformBudgetLoop_densestItemBy_strictInv pickAgent itemLt
    (I.budget 0) (by omega) m BundleAllocation.empty hStrict1_0
  set A₁ := (I.phase1Instance.uniformBudgetLoopWith pickAgent pickItem1 (I.budget 0) (by omega) m
    BundleAllocation.empty).ret
  have hA1_eq : (I.phase1Instance.uniformBudgetTimedWith pickAgent pickItem1 (I.budget 0)).ret =
      A₁ := by
    simp only [uniformBudgetTimedWith, dite_eq_left (show 0 < 2 by omega), A₁]
  set cond : Prop :=
    I.bundleVal (A₁.bundle 1) < I.bundleVal (A₁.bundle 0) ∨
      (I.bundleVal (A₁.bundle 0) = I.bundleVal (A₁.bundle 1) ∧
        (I.bundleSize (A₁.bundle 0) < I.bundleSize (A₁.bundle 1) ∨
          (I.bundleSize (A₁.bundle 0) = I.bundleSize (A₁.bundle 1) ∧ preferZero = true)))
  let idx₁ : Fin 2 := if cond then 0 else 1
  let idx₂ : Fin 2 := if cond then 1 else 0
  have hidx_ne : idx₁ ≠ idx₂ := by dsimp only [idx₁, idx₂]; split_ifs <;> decide
  set X₁ := A₁.bundle idx₁
  set X'₂ := A₁.bundle idx₂
  have hX₁_eq : (if cond then A₁.bundle 0 else A₁.bundle 1) = X₁ := by
    dsimp only [X₁, idx₁]; split_ifs <;> rfl
  have hval_ge : I.bundleVal X'₂ ≤ I.bundleVal X₁ := by
    dsimp only [X₁, X'₂, idx₁, idx₂]
    by_cases hc : cond
    · rw [ite_eq_left hc, ite_eq_left hc]
      rcases hc with hlt | ⟨hEq, _⟩
      · exact hlt.le
      · exact hEq.symm.le
    · rw [ite_eq_right hc, ite_eq_right hc]
      dsimp only [cond] at hc; push Not at hc; exact hc.1
  have hX'2_tight : ∀ e ∈ charity A₁, I.budget 0 < I.bundleSize (insert e X'₂) := by
    intro e heC
    have hti := htight1 e heC
    rw [I.phase1_bundleSize] at hti
    have hsi_le : I.bundleSize (A₁.bundle iStar1) ≤ I.bundleSize X'₂ := by
      rcases eq_or_ne iStar1 idx₂ with rfl | hne
      · exact le_rfl
      · have hi1 : iStar1 = idx₁ := by
          fin_cases iStar1 <;> dsimp only [idx₁, idx₂] at hne ⊢ <;> split_ifs at hne ⊢ <;>
            first | rfl | exact absurd rfl hne
        have hveq : I.bundleVal X₁ = I.bundleVal X'₂ := le_antisymm (by
          have hm := hmin1 idx₂
          rw [hi1, I.phase1_bundleVal, I.phase1_bundleVal] at hm; exact hm) hval_ge
        rw [hi1]
        dsimp only [X₁, X'₂, idx₁, idx₂] at hveq ⊢
        by_cases hc : cond
        · rw [ite_eq_left hc, ite_eq_left hc] at hveq ⊢
          rcases hc with hlt | ⟨_, hs | ⟨hs, _⟩⟩
          · linarith
          · exact hs.le
          · exact hs.le
        · rw [ite_eq_right hc, ite_eq_right hc] at hveq ⊢
          dsimp only [cond] at hc; push Not at hc
          exact (hc.2 hveq.symm).1
    have he_not1 : e ∉ A₁.bundle iStar1 := fun hmem =>
      (mem_charity_iff.1 heC) (BundleAllocation.mem_allocatedGoods.2 ⟨iStar1, hmem⟩)
    have he_not2 : e ∉ X'₂ := fun hmem =>
      (mem_charity_iff.1 heC) (BundleAllocation.mem_allocatedGoods.2 ⟨idx₂, hmem⟩)
    rw [I.bundleSize_insert he_not2]
    rw [I.bundleSize_insert he_not1] at hti
    linarith
  have hX'2_block : ∀ e ∈ charity A₁,
      I.budget 0 < I.bundleSize (X'₂.filter fun x => I.itemPrefersBy itemLt x e) + I.size e := by
    intro e heC
    have hblk := I.phase1Instance.uniformBudget_tight_blocks_itemPrefersBy itemLt hStrict1
      (fun g hg => by rw [I.phase1_bundleSize]; exact hX'2_tight g hg) heC
    have hfilt : (X'₂.filter fun x => I.phase1Instance.itemPrefersBy itemLt x e) =
        (X'₂.filter fun x => I.itemPrefersBy itemLt x e) :=
      Finset.filter_congr fun x _ => by simp only [itemPrefersBy, I.phase1_density]
    rw [I.phase1_bundleSize] at hblk
    change I.budget 0 < I.bundleSize (X'₂.filter fun x =>
      I.phase1Instance.itemPrefersBy itemLt x e) + I.size e at hblk
    rwa [hfilt] at hblk
  -- Phase 2 specification
  let pickAgent2 : (alloc : BundleAllocation 1 m) → (S : Finset (Fin 1)) → S.Nonempty → Fin 1 :=
    fun _ _ _ => 0
  have hpA2 : (I.phase2Instance X₁).IsMinValAgentSelector pickAgent2 := fun alloc S ⟨k, hk⟩ =>
    ⟨by rwa [Subsingleton.elim (pickAgent2 alloc S ⟨k, hk⟩) k],
      fun r _ => by rw [Subsingleton.elim (pickAgent2 alloc S ⟨k, hk⟩) r]⟩
  let pickItem2 : (alloc : BundleAllocation 1 m) → Fin 1 → (U : Finset (Fin m)) →
      U.Nonempty → Fin m := fun _ _ U hU => (I.phase2Instance X₁).densestItemBy itemLt U hU
  have hpI2 : (I.phase2Instance X₁).IsDensestItemSelector pickItem2 := fun _ _ U hU =>
    ⟨(I.phase2Instance X₁).densestItemBy_mem itemLt U hU,
      fun _ hg => (I.phase2Instance X₁).density_le_densestItemBy itemLt hU hg⟩
  have hInv2_0 : (I.phase2Instance X₁).UniformInv (I.budget 1) BundleAllocation.empty :=
    ⟨fun _ => by simp [hB1pos], fun _ hne => by simp at hne, fun _ _ _ ⟨_, hc, _⟩ => by simp at hc⟩
  have hStrict2_0 : (I.phase2Instance X₁).StrictOrderInv itemLt (I.budget 1)
      BundleAllocation.empty := fun _ _ _ ⟨_, hc, _⟩ => by simp at hc
  have hcard2 : (charity (BundleAllocation.empty : BundleAllocation 1 m)).card ≤ m :=
    (Finset.card_le_univ _).trans_eq (Fintype.card_fin m)
  obtain ⟨hInv2, iStar2, _, htight2⟩ :=
    (I.phase2Instance X₁).uniformBudgetLoopWith_spec hpA2 hpI2 (C := I.budget 1) (by omega) m
      BundleAllocation.empty hInv2_0 hcard2
  have hStrict2 := (I.phase2Instance X₁).uniformBudgetLoop_densestItemBy_strictInv pickAgent2 itemLt
    (I.budget 1) (by omega) m BundleAllocation.empty hStrict2_0
  set A₂ := ((I.phase2Instance X₁).uniformBudgetLoopWith pickAgent2 pickItem2 (I.budget 1)
    (by omega) m BundleAllocation.empty).ret
  have hA2_eq : ((I.phase2Instance X₁).uniformBudgetTimedWith pickAgent2 pickItem2
      (I.budget 1)).ret = A₂ := by
    simp only [uniformBudgetTimedWith, dite_eq_left (show 0 < 1 by omega), A₂]
  set X₂ := A₂.bundle 0
  have hdisj12 : Disjoint X₁ X₂ := by
    simpa only [X₂, ← hA2_eq, uniformBudgetAlgWith] using
      I.phase2_disjointWith X₁ pickAgent2 pickItem2
  have hout_eq : I.twoAgentsAlgWith pickAgent itemLt preferZero =
      mkTwoAgentAlloc X₁ X₂ hdisj12 := by
    have hA1_raw : (I.phase1Instance.uniformBudgetTimedWith pickAgent
        (fun _ _ U hU => I.phase1Instance.densestItemBy itemLt U hU) (I.budget 0)).ret = A₁ :=
      hA1_eq
    have hA2_raw : ((I.phase2Instance X₁).uniformBudgetTimedWith (fun _ _ _ => (0 : Fin 1))
        (fun _ _ U hU => (I.phase2Instance X₁).densestItemBy itemLt U hU) (I.budget 1)).ret =
        A₂ :=
      hA2_eq
    have hX₁_raw :
        (if I.bundleVal (A₁.bundle 1) < I.bundleVal (A₁.bundle 0) ∨
            (I.bundleVal (A₁.bundle 0) = I.bundleVal (A₁.bundle 1) ∧
              (I.bundleSize (A₁.bundle 0) < I.bundleSize (A₁.bundle 1) ∨
                (I.bundleSize (A₁.bundle 0) = I.bundleSize (A₁.bundle 1) ∧ preferZero = true)))
          then A₁.bundle 0 else A₁.bundle 1) = X₁ := hX₁_eq
    apply BundleAllocation.ext
    funext k
    simp only [twoAgentsAlgWith, twoAgentsTimedWith, TimeM.ret_bind, mkTwoAgentAlloc, hA1_raw,
      hX₁_raw, hA2_raw]
    rfl
  have hbundle0 : (I.twoAgentsAlgWith pickAgent itemLt preferZero).bundle 0 = X₁ := by
    rw [hout_eq]; rfl
  have hbundle1 : (I.twoAgentsAlgWith pickAgent itemLt preferZero).bundle 1 = X₂ := by
    rw [hout_eq]; rfl
  have hsX1 : I.bundleSize X₁ ≤ I.budget 0 := by
    simpa only [I.phase1_bundleSize] using hInv1.feas idx₁
  have hsX'2 : I.bundleSize X'₂ ≤ I.budget 0 := by
    simpa only [I.phase1_bundleSize] using hInv1.feas idx₂
  have hsX2 : I.bundleSize X₂ ≤ I.budget 1 := by
    rw [← I.phase2_bundleSize_of_disjoint hdisj12]; exact hInv2.feas 0
  have hdisj_X1_X'2 : Disjoint X₁ X'₂ := A₁.pairwiseDisjoint hidx_ne
  -- Key Phase-2 inequality (Lines 789-806): `v(X'_2) ≤ v(X_2)`
  have hvX'2_le_X2 : I.bundleVal X'₂ ≤ I.bundleVal X₂ := by
    have htight2_0 : ∀ e ∈ charity A₂, I.budget 1 <
        (I.phase2Instance X₁).bundleSize (insert e X₂) := by
      have hi0 : iStar2 = 0 := Subsingleton.elim iStar2 0
      simpa only [hi0, X₂] using htight2
    rcases (X₂ \ X'₂).eq_empty_or_nonempty with hemp | hne_diff
    · have hsub21 : X₂ ⊆ X'₂ := Finset.sdiff_eq_empty_iff_subset.1 hemp
      have hsub12 : X'₂ ⊆ X₂ := by
        intro y hy; by_contra hy2
        have hyC2 : y ∈ charity A₂ := mem_charity_iff.2 fun hmem => by
          obtain ⟨k, hk⟩ := BundleAllocation.mem_allocatedGoods.1 hmem
          have hk0 : k = 0 := Subsingleton.elim k 0
          exact hy2 (by simpa only [X₂, hk0] using hk)
        have hgt := htight2_0 y hyC2
        have hdisj_ins : Disjoint X₁ (insert y X₂) :=
          Finset.disjoint_insert_right.2 ⟨Finset.disjoint_right.1 hdisj_X1_X'2 hy, hdisj12⟩
        rw [I.phase2_bundleSize_of_disjoint hdisj_ins] at hgt
        have hins_sub : insert y X₂ ⊆ X'₂ := Finset.insert_subset_iff.2 ⟨hy, hsub21⟩
        linarith [(I.bundleSize_mono hins_sub).trans (hsX'2.trans hB)]
      exact I.bundleVal_mono hsub12
    · set jStar := I.densestItemBy itemLt (X₂ \ X'₂) hne_diff
      have hjStar_mem : jStar ∈ X₂ \ X'₂ := I.densestItemBy_mem itemLt _ hne_diff
      have hjStar_X2 : jStar ∈ X₂ := (Finset.mem_sdiff.1 hjStar_mem).1
      have hjStar_not_X'2 : jStar ∉ X'₂ := (Finset.mem_sdiff.1 hjStar_mem).2
      have hjStar_not_X1 : jStar ∉ X₁ := Finset.disjoint_right.1 hdisj12 hjStar_X2
      have hjStar_char1 : jStar ∈ charity A₁ := mem_charity_iff.2 fun hmem => by
        obtain ⟨k, hk⟩ := BundleAllocation.mem_allocatedGoods.1 hmem
        have hcases : k = idx₁ ∨ k = idx₂ := by
          fin_cases k <;> dsimp only [idx₁, idx₂] <;> split_ifs <;> simp
        rcases hcases with rfl | rfl
        · exact hjStar_not_X1 hk
        · exact hjStar_not_X'2 hk
      let Y := X₂.filter fun x => I.itemPrefersBy itemLt x jStar
      have hY_eq : Y = X'₂.filter fun x => I.itemPrefersBy itemLt x jStar := by
        ext z; simp only [Y, Finset.mem_filter]; constructor
        · rintro ⟨hz2, hpref⟩; refine ⟨?_, hpref⟩; by_contra hz_not
          have hz_diff : z ∈ X₂ \ X'₂ := Finset.mem_sdiff.2 ⟨hz2, hz_not⟩
          have hne_z : z ≠ jStar := fun hEq => I.itemPrefersBy_irrefl itemLt z (hEq ▸ hpref)
          exact I.itemPrefersBy_irrefl itemLt z (I.itemPrefersBy_trans itemLt hpref
            (I.itemPrefersBy_densestItemBy itemLt hne_diff hz_diff hne_z))
        · rintro ⟨hz', hpref⟩; refine ⟨?_, hpref⟩; by_contra hz2
          have hzC2 : z ∈ charity A₂ := mem_charity_iff.2 fun hmem => by
            obtain ⟨k, hk⟩ := BundleAllocation.mem_allocatedGoods.1 hmem
            have hk0 : k = 0 := Subsingleton.elim k 0
            exact hz2 (by simpa only [X₂, hk0] using hk)
          have hz_not_X1 : z ∉ X₁ := Finset.disjoint_right.1 hdisj_X1_X'2 hz'
          have hpref_p2 : (I.phase2Instance X₁).itemPrefersBy itemLt z jStar := by
            simpa only [itemPrefersBy, I.phase2_density_of_notMem hz_not_X1,
              I.phase2_density_of_notMem hjStar_not_X1] using hpref
          have hblk := hStrict2 0 z hzC2 ⟨jStar, hjStar_X2, hpref_p2⟩
          have hsub_p2 : (X₂.filter fun x =>
              (I.phase2Instance X₁).itemPrefersBy itemLt x z) ⊆ X'₂ := by
            intro x hx
            have hx2 : x ∈ X₂ := (Finset.mem_filter.1 hx).1
            have hx_not1 : x ∉ X₁ := Finset.disjoint_right.1 hdisj12 hx2
            have hpxz : I.itemPrefersBy itemLt x z := by
              simpa only [itemPrefersBy, I.phase2_density_of_notMem hx_not1,
                I.phase2_density_of_notMem hz_not_X1] using (Finset.mem_filter.1 hx).2
            have hpxj : I.itemPrefersBy itemLt x jStar :=
              I.itemPrefersBy_trans itemLt hpxz hpref
            by_contra hx_not'
            have hne_x : x ≠ jStar := fun hEq => I.itemPrefersBy_irrefl itemLt x (hEq ▸ hpxj)
            exact I.itemPrefersBy_irrefl itemLt x (I.itemPrefersBy_trans itemLt hpxj
              (I.itemPrefersBy_densestItemBy itemLt hne_diff
                (Finset.mem_sdiff.2 ⟨hx2, hx_not'⟩) hne_x))
          have hdisj_f : Disjoint X₁ (X₂.filter fun x =>
              (I.phase2Instance X₁).itemPrefersBy itemLt x z) :=
            hdisj12.mono_right (Finset.filter_subset _ _)
          have hsz_z : (I.phase2Instance X₁).size z = I.size z := by
            simp only [phase2Instance, ite_eq_right hz_not_X1]
          rw [I.phase2_bundleSize_of_disjoint hdisj_f, hsz_z] at hblk
          have hz_not_f : z ∉ X₂.filter fun x =>
              (I.phase2Instance X₁).itemPrefersBy itemLt x z := fun hm =>
            hz2 (Finset.mem_filter.1 hm).1
          rw [← I.bundleSize_insert hz_not_f] at hblk
          have hins_sub : insert z (X₂.filter fun x =>
              (I.phase2Instance X₁).itemPrefersBy itemLt x z) ⊆ X'₂ :=
            Finset.insert_subset_iff.2 ⟨hz', hsub_p2⟩
          linarith [(I.bundleSize_mono hins_sub).trans (hsX'2.trans hB)]
      have hblk_j : I.budget 0 < I.bundleSize Y + I.size jStar := by
        rw [hY_eq]; exact hX'2_block jStar hjStar_char1
      have hYsub' : Y ⊆ X'₂ := hY_eq ▸ Finset.filter_subset _ _
      have hsdiff_lt : I.bundleSize (X'₂ \ Y) < I.size jStar := by
        have hsum := I.bundleSize_sdiff_add hYsub'; linarith
      have hvdiff_le : I.bundleVal (X'₂ \ Y) ≤ I.value jStar := calc
        I.bundleVal (X'₂ \ Y) ≤ I.density jStar * I.bundleSize (X'₂ \ Y) := by
          refine I.bundleVal_le_mul_bundleSize fun x hx => ?_
          have hxnotY : x ∉ Y := (Finset.mem_sdiff.1 hx).2
          rw [hY_eq, Finset.mem_filter] at hxnotY
          exact I.density_le_of_not_itemPrefersBy itemLt fun hp =>
            hxnotY ⟨(Finset.mem_sdiff.1 hx).1, hp⟩
        _ ≤ I.density jStar * I.size jStar :=
          mul_le_mul_of_nonneg_left hsdiff_lt.le (I.density_nonneg jStar)
        _ = I.value jStar := I.density_mul_size jStar
      have hj_not_Y : jStar ∉ Y := fun hm =>
        I.itemPrefersBy_irrefl itemLt jStar (Finset.mem_filter.1 hm).2
      have hsum_v := I.bundleVal_sdiff_add hYsub'
      have hval_ins : I.bundleVal (insert jStar Y) ≤ I.bundleVal X₂ :=
        I.bundleVal_mono (Finset.insert_subset_iff.2 ⟨hjStar_X2, Finset.filter_subset _ _⟩)
      rw [I.bundleVal_insert hj_not_Y] at hval_ins
      linarith
  have fin2Cases : ∀ x : Fin 2, x = 0 ∨ x = 1 := fun x => by
    rcases x with ⟨_ | _ | _, hx⟩ <;> [left; right; omega] <;> rfl
  refine ⟨?_, ?_, I.twoAgentsTimedWith_time_le pickAgent itemLt preferZero⟩
  · intro k; rcases fin2Cases k with rfl | rfl
    · simpa only [hbundle0] using hsX1
    · simpa only [hbundle1] using hsX2
  · intro i j hij T hT hsT hTne
    rcases fin2Cases i with rfl | rfl
    · have hT_disj : Disjoint X₁ T := by
        cases j with
        | none =>
          have hdisj0 :
              Disjoint X₁ (charity (I.twoAgentsAlgWith pickAgent itemLt preferZero)) := by
            rw [← hbundle0]
            exact (charity_disjoint_bundle
              (I.twoAgentsAlgWith pickAgent itemLt preferZero) 0).symm
          exact hdisj0.mono_right (by simpa only [bundlePlus_none] using hT)
        | some k =>
          rcases fin2Cases k with rfl | rfl
          · exact absurd rfl hij
          · exact hdisj12.mono_right (by simpa only [bundlePlus_some, hbundle1] using hT)
      have hT_sub : T ⊆ X'₂ ∪ charity A₁ := by
        intro x hx
        by_cases hx2 : x ∈ X'₂
        · exact Finset.mem_union_left _ hx2
        · refine Finset.mem_union_right _ (mem_charity_iff.2 fun hmem => ?_)
          obtain ⟨k, hk⟩ := BundleAllocation.mem_allocatedGoods.1 hmem
          have hcases : k = idx₁ ∨ k = idx₂ := by
            fin_cases k <;> dsimp only [idx₁, idx₂] <;> split_ifs <;> simp
          rcases hcases with rfl | rfl
          · exact Finset.disjoint_right.1 hT_disj hx hk
          · exact hx2 hk
      rw [hbundle0]
      rcases (T ∩ charity A₁).eq_empty_or_nonempty with hemp | hne_c
      · obtain ⟨e, heT⟩ := hTne
        have hTX'2 : T ⊆ X'₂ := fun x hx =>
          (Finset.mem_union.1 (hT_sub hx)).resolve_right fun hxc =>
            absurd (hemp ▸ Finset.mem_inter.2 ⟨hx, hxc⟩) (Finset.notMem_empty x)
        exact ⟨e, heT, by rw [one_mul]; exact ((I.bundleVal_erase_le e T).trans
          (I.bundleVal_mono hTX'2)).trans hval_ge⟩
      · set jStar := I.densestItemBy itemLt (T ∩ charity A₁) hne_c
        have hjStar_mem : jStar ∈ T ∩ charity A₁ := I.densestItemBy_mem itemLt _ hne_c
        have hjStar_T : jStar ∈ T := (Finset.mem_inter.1 hjStar_mem).1
        have hjStar_C : jStar ∈ charity A₁ := (Finset.mem_inter.1 hjStar_mem).2
        refine ⟨jStar, hjStar_T, ?_⟩; rw [one_mul]
        let X''₂ := X'₂.filter fun x => I.itemPrefersBy itemLt x jStar
        have hblk := hX'2_block jStar hjStar_C
        have hs_le : I.bundleSize (T.erase jStar) ≤ I.bundleSize X''₂ := by
          have hse := I.bundleSize_erase_add hjStar_T; linarith
        have hv_le : I.bundleVal (T.erase jStar) ≤ I.bundleVal X''₂ := by
          refine I.bundleVal_le_of_threshold_of_size_le (I.density_nonneg jStar) hs_le ?_ ?_
          · intro x hx
            exact I.density_le_of_itemPrefersBy itemLt
              (Finset.mem_filter.1 (Finset.mem_sdiff.1 hx).1).2
          · intro y hy
            have hyT : y ∈ T := Finset.mem_of_mem_erase (Finset.mem_sdiff.1 hy).1
            have hynot : y ∉ X''₂ := (Finset.mem_sdiff.1 hy).2
            rcases Finset.mem_union.1 (hT_sub hyT) with hy2 | hyC
            · exact I.density_le_of_not_itemPrefersBy itemLt fun hp =>
                hynot (Finset.mem_filter.2 ⟨hy2, hp⟩)
            · exact I.density_le_densestItemBy itemLt hne_c (Finset.mem_inter.2 ⟨hyT, hyC⟩)
        exact hv_le.trans ((I.bundleVal_mono (Finset.filter_subset _ _)).trans hval_ge)
    · rw [hbundle1]
      cases j with
      | none =>
        have hEF1_2 := ((I.phase2Instance X₁).uniformBudgetAlgWith_isEF1 hpA2 hpI2
          (C := I.budget 1) fun _ => rfl).2.1
        have hT_char2 : T ⊆ charity A₂ := fun x hx => mem_charity_iff.2 fun hmem => by
          obtain ⟨k, hk⟩ := BundleAllocation.mem_allocatedGoods.1 hmem
          have hk0 : k = 0 := Subsingleton.elim k 0
          exact (mem_charity_iff.1 (hT hx)) (BundleAllocation.mem_allocatedGoods.2
            ⟨1, by rw [hbundle1]; simpa only [X₂, hk0] using hk⟩)
        have hT_disj1 : Disjoint X₁ T := by
          have hdisj0 :
              Disjoint X₁ (charity (I.twoAgentsAlgWith pickAgent itemLt preferZero)) := by
            rw [← hbundle0]
            exact (charity_disjoint_bundle
              (I.twoAgentsAlgWith pickAgent itemLt preferZero) 0).symm
          exact hdisj0.mono_right (by simpa only [bundlePlus_none] using hT)
        have hsT2 : (I.phase2Instance X₁).bundleSize T ≤ (I.phase2Instance X₁).budget 0 := by
          rw [I.phase2_bundleSize_of_disjoint hT_disj1]; exact hsT
        have hT2 : T ⊆ bundlePlus ((I.phase2Instance X₁).uniformBudgetAlgWith pickAgent2
            pickItem2 (I.budget 1)) none := by
          simpa only [bundlePlus_none, uniformBudgetAlgWith, hA2_eq] using hT_char2
        obtain ⟨e, heT, hle⟩ := hEF1_2 0 none (by simp) T hT2 hsT2 hTne
        exact ⟨e, heT,
          by simpa only [uniformBudgetAlgWith, hA2_eq, X₂, I.phase2_bundleVal] using hle⟩
      | some k =>
        rcases fin2Cases k with rfl | rfl
        · rw [bundlePlus_some, hbundle0] at hT
          obtain ⟨g, _, hgle⟩ := hInv1.ef1 idx₁ (hTne.mono hT)
          have hgle' : I.bundleVal (X₁.erase g) ≤ I.bundleVal X'₂ := by
            simpa only [I.phase1_bundleVal] using hgle idx₂
          by_cases hgT : g ∈ T
          · exact ⟨g, hgT, by rw [one_mul]; exact ((I.bundleVal_mono
              (Finset.erase_subset_erase g hT)).trans hgle').trans hvX'2_le_X2⟩
          · obtain ⟨e, heT⟩ := hTne
            have hsub : T.erase e ⊆ X₁.erase g := fun x hx =>
              Finset.mem_erase.2 ⟨fun hEq => hgT (hEq ▸ Finset.mem_of_mem_erase hx),
                hT (Finset.mem_of_mem_erase hx)⟩
            exact ⟨e, heT, by
              rw [one_mul]
              exact ((I.bundleVal_mono hsub).trans hgle').trans hvX'2_le_X2⟩
        · exact absurd rfl hij

/-- **Theorem 5.2** of `arXiv:2106.14446` (canonical smallest-index tie-breaker, repaired
Algorithm 4 with `argmax` on Line 741). -/
theorem twoAgentsAlg_isEF1 (I : BudgetInstance 2 m R) (hB : I.budget 0 ≤ I.budget 1) :
    I.IsBudgetFeasible I.twoAgentsAlg ∧
    I.IsEF1 I.twoAgentsAlg ∧
    I.twoAgentsTimed.time ≤
      m * (2 * (m + 1) + m * (m + 1) + 1) + (2 * m + 2) +
        m * (1 * (m + 1) + m * (m + 1) + 1) :=
  I.twoAgentsAlgWith_isEF1 I.phase1Instance.isMinValAgentSelector_minValAgent (· < ·) true hB

attribute [nolint defsWithUnderscore] uniformBudgetLoop uniformBudgetTimed uniformBudgetAlg
  phase1Instance phase2Instance mkTwoAgentAlloc twoAgentsLiteralAlg twoAgentsTimed twoAgentsAlg
end BudgetInstance

/-! ### Counterexamples to Literal Algorithm 4 (Line 741 `argmin`) and Inconsistent Tie-Breaking -/

/-- Explicit 2-agent, 4-item counterexample (`B = (9, 12)`, `s = (1, 3, 1, 7)`,
`v = (26, 30, 9, 26)`) with strictly distinct item densities (`26 > 10 > 9 > 26/7`) and strictly
distinct Phase-1 bundle values (`35 > 30`), showing that literal Algorithm 4 (Line 741 `argmin`)
does not produce an EF1 allocation under any valid tie-breakers. -/
@[nolint defsWithUnderscore] def twoAgentsCounterexample : BudgetInstance 2 4 ℚ where
  size := ![1, 3, 1, 7]
  value := ![26, 30, 9, 26]
  budget := ![9, 12]
  size_pos g := by fin_cases g <;> norm_num
  value_nonneg g := by fin_cases g <;> norm_num
  budget_pos i := by fin_cases i <;> norm_num

/-- **Formalization Note Disproof (Algorithm 4, Line 741, arbitrary tie-breaking)**:
`twoAgentsCounterexample` satisfies `B₁ ≤ B₂` (`9 ≤ 12`), yet literal Algorithm 4 (`argmin`) fails
EF1 for every valid Phase 1 and Phase 2 tie-breaker and `preferZero` flag. -/
theorem twoAgentsLiteralAlgWith_not_ef1
    (pickAgent1 : (alloc : BundleAllocation 2 4) → (S : Finset (Fin 2)) → S.Nonempty → Fin 2)
    (pickItem1 : (alloc : BundleAllocation 2 4) → Fin 2 → (U : Finset (Fin 4)) →
      U.Nonempty → Fin 4)
    (pickAgent2 : Finset (Fin 4) → (alloc : BundleAllocation 1 4) → (S : Finset (Fin 1)) →
      S.Nonempty → Fin 1)
    (pickItem2 : Finset (Fin 4) → (alloc : BundleAllocation 1 4) → Fin 1 → (U : Finset (Fin 4)) →
      U.Nonempty → Fin 4)
    (hpA1 : twoAgentsCounterexample.phase1Instance.IsMinValAgentSelector pickAgent1)
    (hpI1 : twoAgentsCounterexample.phase1Instance.IsDensestItemSelector pickItem1)
    (hpA2 : ∀ X₁, (twoAgentsCounterexample.phase2Instance X₁).IsMinValAgentSelector
      (pickAgent2 X₁))
    (hpI2 : ∀ X₁, (twoAgentsCounterexample.phase2Instance X₁).IsDensestItemSelector
      (pickItem2 X₁))
    (preferZero : Bool) :
    twoAgentsCounterexample.budget 0 ≤ twoAgentsCounterexample.budget 1 ∧
      ¬ twoAgentsCounterexample.IsEF1 (twoAgentsCounterexample.twoAgentsLiteralAlgWith
        pickAgent1 pickItem1 pickAgent2 pickItem2 preferZero) := by
  let I := twoAgentsCounterexample
  have hB0 : I.budget 0 = 9 := rfl
  have hB1 : I.budget 1 = 12 := rfl
  have hs0 : I.size 0 = 1 := rfl
  have hs1 : I.size 1 = 3 := rfl
  have hs2 : I.size 2 = 1 := rfl
  have hs3 : I.size 3 = 7 := rfl
  have hv0 : I.value 0 = 26 := rfl
  have hv1 : I.value 1 = 30 := rfl
  have hv2 : I.value 2 = 9 := rfl
  have hv3 : I.value 3 = 26 := rfl
  have hd0 : I.density 0 = 26 := by simp [BudgetInstance.density_eq_div, hv0, hs0]
  have hd1 : I.density 1 = 10 := by simp [BudgetInstance.density_eq_div, hv1, hs1]; norm_num
  have hd2 : I.density 2 = 9 := by simp [BudgetInstance.density_eq_div, hv2, hs2]
  have hd3 : I.density 3 = 26 / 7 := by simp [BudgetInstance.density_eq_div, hv3, hs3]
  have hminAgent : ∀ (A : BundleAllocation 2 4) (i₀ : Fin 2),
      (∀ k : Fin 2, k ≠ i₀ →
        I.phase1Instance.bundleVal (A.bundle i₀) < I.phase1Instance.bundleVal (A.bundle k)) →
      pickAgent1 A Finset.univ ⟨0, Finset.mem_univ 0⟩ = i₀ := by
    intro A i₀ hopt
    set j := pickAgent1 A Finset.univ ⟨0, Finset.mem_univ 0⟩
    by_contra hne
    have hle := (hpA1 A Finset.univ ⟨0, Finset.mem_univ 0⟩).2 i₀ (Finset.mem_univ i₀)
    exact not_lt_of_ge hle (hopt j hne)
  have hdensest : ∀ (alloc : BundleAllocation 2 4) (i : Fin 2) (U : Finset (Fin 4))
      (hU : U.Nonempty) (g₀ : Fin 4), g₀ ∈ U →
      (∀ g ∈ U, g ≠ g₀ → I.phase1Instance.density g < I.phase1Instance.density g₀) →
      pickItem1 alloc i U hU = g₀ := by
    intro alloc i U hU g₀ hg₀ hopt
    set g := pickItem1 alloc i U hU
    by_contra hne
    obtain ⟨hmem, hmax⟩ := hpI1 alloc i U hU
    exact not_lt_of_ge (hmax g₀ hg₀) (hopt g hmem hne)
  let P1 := I.phase1Instance
  have hP1_d : ∀ g, P1.density g = I.density g := fun g => I.phase1_density g
  have hP1_s : ∀ S, P1.bundleSize S = I.bundleSize S := fun S => I.phase1_bundleSize S
  have hP1_v : ∀ S, P1.bundleVal S = I.bundleVal S := fun S => I.phase1_bundleVal S
  have fin2Cases : ∀ x : Fin 2, x = 0 ∨ x = 1 := fun x => by
    rcases x with ⟨_ | _ | _, hx⟩ <;> [left; right; omega] <;> rfl
  let A_0 : BundleAllocation 2 4 := BundleAllocation.empty
  let i₀ : Fin 2 := pickAgent1 A_0 Finset.univ ⟨0, Finset.mem_univ 0⟩
  let j₀ : Fin 2 := if i₀ = 0 then 1 else 0
  have hij_ne : j₀ ≠ i₀ := by
    rcases fin2Cases i₀ with hi | hi <;> simp [j₀, hi]
  have hij_other : ∀ k : Fin 2, k = i₀ ∨ k = j₀ := fun k => by
    rcases fin2Cases i₀ with hi | hi <;>
      rcases fin2Cases k with hk | hk <;> simp [j₀, hi, hk]
  have h0_mem : (0 : Fin 4) ∉ A_0.allocatedGoods := by simp [A_0]
  let A_1 : BundleAllocation 2 4 := A_0.giveGood i₀ 0 h0_mem
  have h1_mem : (1 : Fin 4) ∉ A_1.allocatedGoods := by simp [A_1, A_0]
  let A_2 : BundleAllocation 2 4 := A_1.giveGood j₀ 1 h1_mem
  have h2_mem : (2 : Fin 4) ∉ A_2.allocatedGoods := by simp [A_2, A_1, A_0]
  let A_3 : BundleAllocation 2 4 := A_2.giveGood i₀ 2 h2_mem
  have hA3_i0 : A_3.bundle i₀ = {0, 2} := by
    ext x; simp [A_3, A_2, A_1, A_0, BundleAllocation.giveGood, hij_ne.symm]; tauto
  have hA3_j0 : A_3.bundle j₀ = {1} := by
    ext x; simp [A_3, A_2, A_1, A_0, BundleAllocation.giveGood, hij_ne, hij_ne.symm]
  have hA3_char : charity A_3 = {3} := by
    ext x
    simp only [mem_charity_iff, BundleAllocation.mem_allocatedGoods, Finset.mem_singleton]
    constructor
    · intro hnot
      fin_cases x
      · exact absurd ⟨i₀, by rw [hA3_i0]; simp⟩ hnot
      · exact absurd ⟨j₀, by rw [hA3_j0]; simp⟩ hnot
      · exact absurd ⟨i₀, by rw [hA3_i0]; simp⟩ hnot
      · rfl
    · rintro rfl ⟨k, hk⟩
      rcases hij_other k with rfl | rfl
      · rw [hA3_i0] at hk; simp at hk
      · rw [hA3_j0] at hk; simp at hk
  have hstep3 : (P1.uniformBudgetLoopWith pickAgent1 pickItem1 9 (by omega) 1 A_3).ret = A_3 := by
    refine P1.uniformBudgetLoopWith_step_none pickItem1 9 (by omega) 0 A_3 j₀ ?_ ?_
    · refine hminAgent A_3 j₀ fun k hk => ?_
      rcases hij_other k with rfl | rfl
      · rw [hP1_v, hP1_v, hA3_j0, hA3_i0]
        simp [BudgetInstance.bundleVal_eq_sum, hv0, hv1, hv2]; norm_num
      · exact absurd rfl hk
    · rw [hA3_char, Finset.filter_eq_empty_iff]
      intro g hg
      rw [Finset.mem_singleton.1 hg, hP1_s, hA3_j0]
      simp [BudgetInstance.bundleSize_eq_sum, hs1, hs3]; norm_num
  have hstep2 : (P1.uniformBudgetLoopWith pickAgent1 pickItem1 9 (by omega) 2 A_2).ret = A_3 := by
    have h2i : A_2.bundle i₀ = {0} := by
      ext x; simp [A_2, A_1, A_0, BundleAllocation.giveGood, hij_ne.symm]
    have h2j : A_2.bundle j₀ = {1} := by
      ext x; simp [A_2, A_1, A_0, BundleAllocation.giveGood, hij_ne]
    rw [P1.uniformBudgetLoopWith_step_some 9 (by omega) 1 A_2 i₀ {2, 3} 2
      (hminAgent A_2 i₀ fun k hk => by
        rcases hij_other k with rfl | rfl
        · exact absurd rfl hk
        · rw [hP1_v, hP1_v, h2i, h2j]; simp [BudgetInstance.bundleVal_eq_sum, hv0, hv1]; norm_num)
      (by
        ext g
        simp only [Finset.mem_filter, mem_charity_iff, BundleAllocation.mem_allocatedGoods,
          hP1_s, h2i, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hnot, hsz⟩
          have hg0 : g ≠ 0 := fun hEq => hnot ⟨i₀, by rw [h2i, hEq]; simp⟩
          have hg1 : g ≠ 1 := fun hEq => hnot ⟨j₀, by rw [h2j, hEq]; simp⟩
          fin_cases g <;> simp_all
        · intro hg
          have hnot : ¬ ∃ k, g ∈ A_2.bundle k := by
            rintro ⟨k, hk⟩
            rcases hij_other k with rfl | rfl
            · rw [h2i] at hk; rcases hg with rfl | rfl <;> simp at hk
            · rw [h2j] at hk; rcases hg with rfl | rfl <;> simp at hk
          refine ⟨hnot, ?_⟩
          rcases hg with rfl | rfl <;>
            simp [BudgetInstance.bundleSize_eq_sum, hs0, hs2, hs3] <;> norm_num)
      ⟨2, by simp⟩
      (hdensest A_2 i₀ {2, 3} ⟨2, by simp⟩ 2 (by simp) fun g hg hne => by
        rcases Finset.mem_insert.1 hg with rfl | hg'
        · exact absurd rfl hne
        · rw [Finset.mem_singleton.1 hg', hP1_d, hP1_d, hd2, hd3]; norm_num)
      (by simp) h2_mem]
    exact hstep3
  have hstep1 : (P1.uniformBudgetLoopWith pickAgent1 pickItem1 9 (by omega) 3 A_1).ret = A_3 := by
    have h1i : A_1.bundle i₀ = {0} := by ext x; simp [A_1, A_0, BundleAllocation.giveGood]
    have h1j : A_1.bundle j₀ = ∅ := by
      ext x; simp [A_1, A_0, BundleAllocation.giveGood, hij_ne]
    rw [P1.uniformBudgetLoopWith_step_some 9 (by omega) 2 A_1 j₀ {1, 2, 3} 1
      (hminAgent A_1 j₀ fun k hk => by
        rcases hij_other k with rfl | rfl
        · rw [hP1_v, hP1_v, h1i, h1j]; simp [BudgetInstance.bundleVal_eq_sum, hv0]
        · exact absurd rfl hk)
      (by
        ext g
        simp only [Finset.mem_filter, mem_charity_iff, BundleAllocation.mem_allocatedGoods,
          hP1_s, h1j, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hnot, _⟩
          have hg0 : g ≠ 0 := fun hEq => hnot ⟨i₀, by rw [h1i, hEq]; simp⟩
          fin_cases g <;> simp_all
        · intro hg
          have hnot : ¬ ∃ k, g ∈ A_1.bundle k := by
            rintro ⟨k, hk⟩
            rcases hij_other k with rfl | rfl
            · rw [h1i] at hk; rcases hg with rfl | rfl | rfl <;> simp at hk
            · rw [h1j] at hk; simp at hk
          refine ⟨hnot, ?_⟩
          rcases hg with rfl | rfl | rfl <;>
            simp [BudgetInstance.bundleSize_eq_sum, hs1, hs2, hs3] <;> norm_num)
      ⟨1, by simp⟩
      (hdensest A_1 j₀ {1, 2, 3} ⟨1, by simp⟩ 1 (by simp) fun g hg hne => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hg
        rcases hg with rfl | rfl | rfl
        · exact absurd rfl hne
        · rw [hP1_d, hP1_d, hd1, hd2]; norm_num
        · rw [hP1_d, hP1_d, hd1, hd3]; norm_num)
      (by simp) h1_mem]
    exact hstep2
  have hPhase1 : P1.uniformBudgetAlgWith pickAgent1 pickItem1 9 = A_3 := by
    simp only [BudgetInstance.uniformBudgetAlgWith, BudgetInstance.uniformBudgetTimedWith,
      dite_eq_left (show 0 < 2 by omega)]
    rw [P1.uniformBudgetLoopWith_step_some 9 (by omega) 3 A_0 i₀ Finset.univ 0 rfl
      (by
        ext g
        simp only [Finset.mem_filter, charity_empty, Finset.mem_univ, true_and,
          BundleAllocation.empty_bundle, hP1_s, A_0]
        fin_cases g <;> simp [BudgetInstance.bundleSize_eq_sum, hs0, hs1, hs2, hs3] <;> norm_num)
      ⟨0, Finset.mem_univ 0⟩
      (hdensest A_0 i₀ Finset.univ ⟨0, Finset.mem_univ 0⟩ 0 (Finset.mem_univ 0) fun g _ hne => by
        fin_cases g <;> dsimp at hne ⊢
        · exact absurd rfl hne
        · rw [hP1_d, hP1_d, hd0, hd1]; norm_num
        · rw [hP1_d, hP1_d, hd0, hd2]; norm_num
        · rw [hP1_d, hP1_d, hd0, hd3]; norm_num)
      (Finset.mem_univ 0) h0_mem]
    exact hstep1
  have hA3_pairs : A_3.bundle 0 = {0, 2} ∧ A_3.bundle 1 = {1} ∨
      A_3.bundle 0 = {1} ∧ A_3.bundle 1 = {0, 2} := by
    rcases fin2Cases i₀ with hi | hi
    · left; refine ⟨hi ▸ hA3_i0, ?_⟩; simpa [j₀, hi] using hA3_j0
    · right; refine ⟨?_, hi ▸ hA3_i0⟩; simpa [j₀, hi] using hA3_j0
  have hv02 : I.bundleVal ({0, 2} : Finset (Fin 4)) = 35 := by
    simp [BudgetInstance.bundleVal_eq_sum, hv0, hv2]; norm_num
  have hv1s : I.bundleVal ({1} : Finset (Fin 4)) = 30 := by
    simp [BudgetInstance.bundleVal_eq_sum, hv1]
  have hX1_val :
      (if I.bundleVal (A_3.bundle 0) < I.bundleVal (A_3.bundle 1) ∨
        (I.bundleVal (A_3.bundle 0) = I.bundleVal (A_3.bundle 1) ∧
          (I.bundleSize (A_3.bundle 0) < I.bundleSize (A_3.bundle 1) ∨
            (I.bundleSize (A_3.bundle 0) = I.bundleSize (A_3.bundle 1) ∧
              preferZero = true))) then A_3.bundle 0 else A_3.bundle 1) =
        ({1} : Finset (Fin 4)) := by
    rcases hA3_pairs with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · rw [h0, h1, hv02, hv1s]
      rw [ite_eq_right (by norm_num)]
    · rw [h0, h1, hv1s, hv02]
      rw [ite_eq_left (by norm_num)]
  have hX1 : (I.twoAgentsLiteralAlgWith pickAgent1 pickItem1 pickAgent2 pickItem2
      preferZero).bundle 0 = {1} := by
    simp only [BudgetInstance.twoAgentsLiteralAlgWith, BudgetInstance.mkTwoAgentAlloc, ↓reduceIte,
      hB0]
    rw [hPhase1, hX1_val]
  have hX2_sup : ({0, 2, 3} : Finset (Fin 4)) ⊆
      (I.twoAgentsLiteralAlgWith pickAgent1 pickItem1 pickAgent2 pickItem2
        preferZero).bundle 1 := by
    have hP2_eq : (I.twoAgentsLiteralAlgWith pickAgent1 pickItem1 pickAgent2 pickItem2
        preferZero).bundle 1 = ((I.phase2Instance {1}).uniformBudgetAlgWith
          (pickAgent2 {1}) (pickItem2 {1}) 12).bundle 0 := by
      simp only [BudgetInstance.twoAgentsLiteralAlgWith, BudgetInstance.mkTwoAgentAlloc,
        show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, hB0, hB1]
      rw [hPhase1, hX1_val]
    rw [hP2_eq]
    have hspec2 := (I.phase2Instance {1}).uniformBudgetLoopWith_spec (hpA2 {1}) (hpI2 {1})
      (C := 12) (by omega) 4 BundleAllocation.empty
      ⟨fun _ => by simp, fun _ hne => by simp at hne, fun _ _ _ ⟨_, hc, _⟩ => by simp at hc⟩
      (by simp)
    obtain ⟨_, iStar2, _, htight2⟩ := hspec2
    have hi0 : iStar2 = 0 := Subsingleton.elim iStar2 0
    rw [hi0] at htight2
    set B2 := ((I.phase2Instance {1}).uniformBudgetAlgWith (pickAgent2 {1})
      (pickItem2 {1}) 12).bundle 0
    have hB2_eq : B2 = ((I.phase2Instance {1}).uniformBudgetLoopWith (pickAgent2 {1})
        (pickItem2 {1}) 12 (by omega) 4 BundleAllocation.empty).ret.bundle 0 := by
      simp only [B2, BudgetInstance.uniformBudgetAlgWith, BudgetInstance.uniformBudgetTimedWith,
        dite_eq_left (show 0 < 1 by omega)]
    have hdisj2 : Disjoint ({1} : Finset (Fin 4)) B2 := by
      simpa only [hB1] using I.phase2_disjointWith {1} (pickAgent2 {1}) (pickItem2 {1})
    intro g hg
    by_contra hgB2
    have hgC2 : g ∈ charity ((I.phase2Instance {1}).uniformBudgetLoopWith (pickAgent2 {1})
        (pickItem2 {1}) 12 (by omega) 4 BundleAllocation.empty).ret :=
      mem_charity_iff.2 fun hmem => by
        obtain ⟨k, hk⟩ := BundleAllocation.mem_allocatedGoods.1 hmem
        have hk0 : k = 0 := Subsingleton.elim k 0
        exact hgB2 (hB2_eq.symm ▸ (hk0 ▸ hk))
    have hgt := htight2 g hgC2
    have hg_not1 : g ∉ ({1} : Finset (Fin 4)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hg ⊢
      rcases hg with rfl | rfl | rfl <;> decide
    have hsub_u : insert g B2 ⊆ ({0, 2, 3} : Finset (Fin 4)) := by
      intro x hx
      rw [Finset.mem_insert] at hx
      rcases hx with rfl | hxB2
      · exact hg
      · have hx1 : x ≠ 1 := fun hEq =>
          Finset.disjoint_left.1 hdisj2 (by simp) (hEq ▸ hxB2)
        fin_cases x <;> simp_all
    have hdisj_ins : Disjoint ({1} : Finset (Fin 4)) (insert g B2) :=
      Finset.disjoint_insert_right.2 ⟨hg_not1, hdisj2⟩
    rw [← hB2_eq, I.phase2_bundleSize_of_disjoint hdisj_ins] at hgt
    have hle : I.bundleSize (insert g B2) ≤ 9 := calc
      I.bundleSize (insert g B2) ≤ I.bundleSize ({0, 2, 3} : Finset (Fin 4)) :=
        I.bundleSize_mono hsub_u
      _ = 9 := by simp [BudgetInstance.bundleSize_eq_sum, hs0, hs2, hs3]; norm_num
    linarith
  refine ⟨by rw [hB0, hB1]; norm_num, fun hEF1 => ?_⟩
  let T : Finset (Fin 4) := {0, 2, 3}
  have hsT : I.bundleSize T ≤ I.budget 0 := by
    rw [hB0]; simp [T, BudgetInstance.bundleSize_eq_sum, hs0, hs2, hs3]; norm_num
  obtain ⟨e, heT, hle⟩ := hEF1 0 (some 1) (by decide) T hX2_sup hsT ⟨0, by simp [T]⟩
  rw [hX1, one_mul, hv1s] at hle
  simp only [T, Finset.mem_insert, Finset.mem_singleton] at heT
  rcases heT with rfl | rfl | rfl
  · rw [show T.erase 0 = {2, 3} by decide] at hle
    simp [BudgetInstance.bundleVal_eq_sum] at hle; linarith
  · rw [show T.erase 2 = {0, 3} by decide] at hle
    simp [BudgetInstance.bundleVal_eq_sum] at hle; linarith
  · rw [show T.erase 3 = {0, 2} by decide] at hle
    simp [BudgetInstance.bundleVal_eq_sum] at hle; linarith

/-- **Formalization Note Disproof (Algorithm 4, Line 741, canonical tie-breaking)**:
specialization of `twoAgentsLiteralAlgWith_not_ef1` to canonical smallest-index tie-breakers. -/
theorem twoAgentsLiteralAlg_not_ef1 :
    twoAgentsCounterexample.budget 0 ≤ twoAgentsCounterexample.budget 1 ∧
      ¬ twoAgentsCounterexample.IsEF1 twoAgentsCounterexample.twoAgentsLiteralAlg :=
  twoAgentsLiteralAlgWith_not_ef1 twoAgentsCounterexample.phase1Instance.minValAgent
    (fun _ _ U hU => twoAgentsCounterexample.phase1Instance.densestItem U hU)
    (fun X₁ => (twoAgentsCounterexample.phase2Instance X₁).minValAgent)
    (fun X₁ _ _ U hU => (twoAgentsCounterexample.phase2Instance X₁).densestItem U hU)
    twoAgentsCounterexample.phase1Instance.isMinValAgentSelector_minValAgent
    twoAgentsCounterexample.phase1Instance.isDensestItemSelector_densestItem
    (fun X₁ => (twoAgentsCounterexample.phase2Instance X₁).isMinValAgentSelector_minValAgent)
    (fun X₁ => (twoAgentsCounterexample.phase2Instance X₁).isDensestItemSelector_densestItem)
    true

end Papers.arxiv_2106_14446
