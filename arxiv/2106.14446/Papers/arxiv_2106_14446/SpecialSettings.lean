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

* **Section 5.1 (Identical Budget)**: Algorithm 3 (`\label{alg:uniform-budget}`,
  `BudgetInstance.uniformBudgetTimed` / `.uniformBudgetAlg`) and Theorem 5.1
  (`\label{lemma:idenV+idenB}`, `BudgetInstance.uniformBudgetAlg_isEF1`).
* **Section 5.2 (Two Agents)**:
  * Formalization Note (Case-1 discrepancy): Line 741 of Algorithm 4
    prints `X₁ ← argmin_{X ∈ {X'₁, X'₂}} v(X)`, whereas the proof of Theorem 5.2 (Lines 768, 783,
    791) requires `X₁ ← argmax_{X ∈ {X'₁, X'₂}} v(X)` (keeping the smaller-size tie-breaker).
    We prove that literal Algorithm 4 (`BudgetInstance.twoAgentsLiteralAlg`) fails to be EF1 on a
    4-item instance with strictly distinct densities and Phase-1 bundle values
    (`twoAgentsLiteralAlg_not_ef1`), and prove Theorem 5.2 (`\label{thm:n=2}`,
    `BudgetInstance.twoAgentsAlg_isEF1`) for the repaired Algorithm 4
    (`BudgetInstance.twoAgentsTimed` / `.twoAgentsAlg`).

## Main definitions

* `Papers.arxiv_2106_14446.BudgetInstance.uniformBudgetTimed`, `.uniformBudgetAlg`:
  Algorithm 3.
* `Papers.arxiv_2106_14446.BudgetInstance.twoAgentsLiteralAlg`:
  literal Algorithm 4 with `argmin` (Line 741).
* `Papers.arxiv_2106_14446.BudgetInstance.twoAgentsTimed`, `.twoAgentsAlg`:
  repaired Algorithm 4 with `argmax` matching the proof of Theorem 5.2.

## Main results

* `Papers.arxiv_2106_14446.BudgetInstance.uniformBudgetAlg_isEF1`:
  Theorem 5.1: exact EF1 in polynomial time for identical budgets.
* `Papers.arxiv_2106_14446.twoAgentsLiteralAlg_not_ef1`:
  compiling counterexample showing literal Algorithm 4 (`argmin`) is not EF1.
* `Papers.arxiv_2106_14446.BudgetInstance.twoAgentsAlg_isEF1`:
  Theorem 5.2: exact EF1 in polynomial time for two agents.
-/

public section

namespace Papers.arxiv_2106_14446

open Cslib.Algorithms.Lean Cslib.GameTheory.FairDivision.Indivisible

namespace BudgetInstance

variable {n m : ℕ} {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-! ### Strict Density-Preference Order -/

/-- Deterministic item preference order matching `densestItem`: higher density first, breaking ties
by smaller item index. -/
private def itemPrefers (I : BudgetInstance n m R) (x y : Fin m) : Prop :=
  I.density y < I.density x ∨ (I.density x = I.density y ∧ x < y)

private instance instDecidableItemPrefers (I : BudgetInstance n m R) (x y : Fin m) :
    Decidable (I.itemPrefers x y) :=
  inferInstanceAs (Decidable (I.density y < I.density x ∨ (I.density x = I.density y ∧ x < y)))

private theorem itemPrefers_irrefl (I : BudgetInstance n m R) (x : Fin m) :
    ¬ I.itemPrefers x x := by
  rintro (hlt | ⟨_, hlt⟩)
  · exact lt_irrefl _ hlt
  · exact lt_irrefl _ hlt

private theorem itemPrefers_trans (I : BudgetInstance n m R) {x y z : Fin m}
    (hxy : I.itemPrefers x y) (hyz : I.itemPrefers y z) : I.itemPrefers x z := by
  rcases hxy with h1 | ⟨he1, hl1⟩ <;> rcases hyz with h2 | ⟨he2, hl2⟩
  · exact Or.inl (h2.trans h1)
  · exact Or.inl (he2 ▸ h1)
  · exact Or.inl (he1.symm ▸ h2)
  · exact Or.inr ⟨he1.trans he2, hl1.trans hl2⟩

private theorem itemPrefers_total_of_ne (I : BudgetInstance n m R) {x y : Fin m} (hne : x ≠ y) :
    I.itemPrefers x y ∨ I.itemPrefers y x := by
  rcases lt_trichotomy (I.density x) (I.density y) with hlt | hEq | hgt
  · exact Or.inr (Or.inl hlt)
  · rcases lt_trichotomy x y with hxy | rfl | hyx
    · exact Or.inl (Or.inr ⟨hEq, hxy⟩)
    · exact absurd rfl hne
    · exact Or.inr (Or.inr ⟨hEq.symm, hyx⟩)
  · exact Or.inl (Or.inl hgt)

private theorem density_le_of_itemPrefers (I : BudgetInstance n m R) {x y : Fin m}
    (h : I.itemPrefers x y) : I.density y ≤ I.density x :=
  h.elim le_of_lt (fun hEq => hEq.1.symm.le)

private theorem density_le_of_not_itemPrefers (I : BudgetInstance n m R) {x y : Fin m}
    (h : ¬ I.itemPrefers x y) : I.density x ≤ I.density y := by
  by_contra hgt
  push Not at hgt
  exact h (Or.inl hgt)

private theorem itemPrefers_densestItem (I : BudgetInstance n m R) {U : Finset (Fin m)}
    (hU : U.Nonempty) {y : Fin m} (hy : y ∈ U) (hne : y ≠ I.densestItem U hU) :
    I.itemPrefers (I.densestItem U hU) y := by
  have hle : I.density y ≤ I.density (I.densestItem U hU) := I.density_le_densestItem hU hy
  rcases lt_or_eq_of_le hle with hlt | hEq
  · exact Or.inl hlt
  · exact Or.inr ⟨hEq.symm,
      lt_of_le_of_ne (I.densestItem_le_of_density_eq hU hy hEq) hne.symm⟩

/-! ### Section 5.1: Algorithm 3 (Identical Budget) -/

/-- Main loop of Algorithm 3: repeatedly pick a minimum-value agent
and allocate the densest fitting unallocated item under uniform budget `C`, stopping early when no
unallocated item fits. -/
def uniformBudgetLoop (I : BudgetInstance n m R) (C : R) (hn : 0 < n) :
    ℕ → BundleAllocation n m → TimeM ℕ (BundleAllocation n m)
  | 0, alloc => pure alloc
  | fuel + 1, alloc =>
    TimeM.tick (n * (m + 1) + m * (m + 1) + 1) >>= fun _ =>
      let i := I.minValAgent alloc Finset.univ ⟨⟨0, hn⟩, Finset.mem_univ _⟩
      let U := (charity alloc).filter fun g => I.bundleSize (insert g (alloc.bundle i)) ≤ C
      if hne : U.Nonempty then
        let g := I.densestItem U hne
        have hg : g ∉ alloc.allocatedGoods :=
          mem_charity_iff.1 (Finset.mem_filter.1 (I.densestItem_mem U hne)).1
        I.uniformBudgetLoop C hn fuel (alloc.giveGood i g hg)
      else
        pure alloc

/-- Timed Algorithm 3 with uniform budget `C`. -/
def uniformBudgetTimed (I : BudgetInstance n m R) (C : R) : TimeM ℕ (BundleAllocation n m) :=
  if hn : 0 < n then
    I.uniformBudgetLoop C hn m BundleAllocation.empty
  else
    pure BundleAllocation.empty

/-- Output allocation of Algorithm 3 with uniform budget `C`. -/
def uniformBudgetAlg (I : BudgetInstance n m R) (C : R) : BundleAllocation n m :=
  (I.uniformBudgetTimed C).ret

private theorem uniformBudgetLoop_step_some (I : BudgetInstance n m R) (C : R) (hn : 0 < n)
    (fuel : ℕ) (alloc : BundleAllocation n m) (i : Fin n) (U₀ : Finset (Fin m)) (g : Fin m)
    (hi : I.minValAgent alloc Finset.univ ⟨⟨0, hn⟩, Finset.mem_univ _⟩ = i)
    (hU : ((charity alloc).filter fun x => I.bundleSize (insert x (alloc.bundle i)) ≤ C) = U₀)
    (hUne : U₀.Nonempty) (hg : I.densestItem U₀ hUne = g)
    (hgAlloc : g ∉ alloc.allocatedGoods) :
    (I.uniformBudgetLoop C hn (fuel + 1) alloc).ret =
      (I.uniformBudgetLoop C hn fuel (alloc.giveGood i g hgAlloc)).ret := by
  subst hi
  subst hU
  simp only [uniformBudgetLoop, TimeM.ret_bind]
  rw [dite_eq_left hUne]
  subst hg
  rfl

private theorem uniformBudgetLoop_step_none (I : BudgetInstance n m R) (C : R) (hn : 0 < n)
    (fuel : ℕ) (alloc : BundleAllocation n m) (i : Fin n)
    (hi : I.minValAgent alloc Finset.univ ⟨⟨0, hn⟩, Finset.mem_univ _⟩ = i)
    (hU : ((charity alloc).filter fun x => I.bundleSize (insert x (alloc.bundle i)) ≤ C) = ∅) :
    (I.uniformBudgetLoop C hn (fuel + 1) alloc).ret = alloc := by
  subst hi
  simp only [uniformBudgetLoop, TimeM.ret_bind]
  have hne : ¬ ((charity alloc).filter fun x =>
      I.bundleSize (insert x (alloc.bundle (I.minValAgent alloc Finset.univ
        ⟨⟨0, hn⟩, Finset.mem_univ _⟩))) ≤ C).Nonempty := by
    rw [hU]
    exact Finset.not_nonempty_empty
  rw [dite_eq_right hne, TimeM.ret_pure]

theorem uniformBudgetLoop_time_le (I : BudgetInstance n m R) (C : R) (hn : 0 < n) :
    ∀ (fuel : ℕ) (alloc : BundleAllocation n m),
      (I.uniformBudgetLoop C hn fuel alloc).time ≤
        fuel * (n * (m + 1) + m * (m + 1) + 1)
  | 0, _ => by simp [uniformBudgetLoop]
  | fuel + 1, alloc => by
    simp only [uniformBudgetLoop, TimeM.time_bind, TimeM.time_tick]
    set stepC := n * (m + 1) + m * (m + 1) + 1
    have hmul : (fuel + 1) * stepC = fuel * stepC + stepC := by
      rw [Nat.add_mul, Nat.one_mul]
    set i := I.minValAgent alloc Finset.univ ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    set U := (charity alloc).filter fun g => I.bundleSize (insert g (alloc.bundle i)) ≤ C
    by_cases hne : U.Nonempty
    · rw [dite_eq_left hne]
      have ih := I.uniformBudgetLoop_time_le C hn fuel
        (alloc.giveGood i (I.densestItem U hne)
          (mem_charity_iff.1 (Finset.mem_filter.1 (I.densestItem_mem U hne)).1))
      dsimp only [i, U] at ih
      change _ ≤ fuel * stepC at ih
      omega
    · rw [dite_eq_right hne]
      simp only [TimeM.time_pure]
      have : 0 ≤ fuel * stepC := Nat.zero_le _
      omega

/-- Explicit polynomial runtime bound for Algorithm 3. -/
theorem uniformBudgetTimed_time_le (I : BudgetInstance n m R) (C : R) :
    (I.uniformBudgetTimed C).time ≤ m * (n * (m + 1) + m * (m + 1) + 1) := by
  simp only [uniformBudgetTimed]
  split_ifs with hn
  · exact I.uniformBudgetLoop_time_le C hn m BundleAllocation.empty
  · simp only [TimeM.time_pure]
    exact Nat.zero_le _

/-- Loop invariant for Algorithm 3 under uniform budget `C`:
budget feasibility, pairwise EF1 among agents, and strict density-order blocking for every
skipped charity item. -/
private structure UniformInv (I : BudgetInstance n m R) (C : R) (alloc : BundleAllocation n m) :
    Prop where
  feas : ∀ i : Fin n, I.bundleSize (alloc.bundle i) ≤ C
  ef1 : ∀ j : Fin n, (alloc.bundle j).Nonempty →
    ∃ g ∈ alloc.bundle j, ∀ i : Fin n,
      I.bundleVal ((alloc.bundle j).erase g) ≤ I.bundleVal (alloc.bundle i)
  denseStrict : ∀ (i : Fin n) (e : Fin m), e ∈ charity alloc →
    (∃ c ∈ alloc.bundle i, I.itemPrefers e c) →
    C < I.bundleSize ((alloc.bundle i).filter fun x => I.itemPrefers x e) + I.size e

private theorem uniformBudgetLoop_spec (I : BudgetInstance n m R) {C : R} (hn : 0 < n) :
    ∀ (fuel : ℕ) (alloc : BundleAllocation n m),
      I.UniformInv C alloc →
      (charity alloc).card ≤ fuel →
      let A := (I.uniformBudgetLoop C hn fuel alloc).ret
      I.UniformInv C A ∧
        ∃ iStar : Fin n,
          (∀ k : Fin n, I.bundleVal (A.bundle iStar) ≤ I.bundleVal (A.bundle k)) ∧
          ∀ g ∈ charity A, C < I.bundleSize (insert g (A.bundle iStar)) := by
  intro fuel
  induction fuel with
  | zero =>
    intro alloc hInv hcard
    simp only [uniformBudgetLoop, TimeM.ret_pure]
    have hemp : charity alloc = ∅ := Finset.card_eq_zero.1 (Nat.eq_zero_of_le_zero hcard)
    refine ⟨hInv, I.minValAgent alloc Finset.univ ⟨⟨0, hn⟩, Finset.mem_univ _⟩,
      fun k => I.minValAgent_le_bundleVal alloc _ (Finset.mem_univ k),
      fun g hg => absurd (hemp ▸ hg) (Finset.notMem_empty g)⟩
  | succ fuel ih =>
    intro alloc hInv hcard
    simp only [uniformBudgetLoop, TimeM.ret_bind]
    set i := I.minValAgent alloc Finset.univ ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    set U := (charity alloc).filter fun g => I.bundleSize (insert g (alloc.bundle i)) ≤ C
    by_cases hne : U.Nonempty
    · rw [dite_eq_left hne]
      set g := I.densestItem U hne
      have hgU : g ∈ U := I.densestItem_mem U hne
      have hgC : g ∈ charity alloc := (Finset.mem_filter.1 hgU).1
      have hgFit : I.bundleSize (insert g (alloc.bundle i)) ≤ C := (Finset.mem_filter.1 hgU).2
      have hg : g ∉ alloc.allocatedGoods := mem_charity_iff.1 hgC
      have hg_not_i : g ∉ alloc.bundle i := fun hmem =>
        hg (BundleAllocation.mem_allocatedGoods.2 ⟨i, hmem⟩)
      have hcard' : (charity (alloc.giveGood i g hg)).card ≤ fuel := by
        rw [charity_giveGood]
        have hce : ((charity alloc).erase g).card = (charity alloc).card - 1 :=
          Finset.card_erase_of_mem hgC
        have hpos : 0 < (charity alloc).card := Finset.card_pos.2 ⟨g, hgC⟩
        omega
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
            have hmin := I.minValAgent_le_bundleVal alloc ⟨⟨0, hn⟩, Finset.mem_univ _⟩
              (Finset.mem_univ k)
            by_cases hki : k = i
            · rw [hki, BundleAllocation.giveGood_bundle_self]
              exact I.bundleVal_le_insert g _
            · rw [BundleAllocation.giveGood_bundle_of_ne _ _ _ hki]
              exact hmin
          · rw [BundleAllocation.giveGood_bundle_of_ne _ _ _ hji] at hjne ⊢
            obtain ⟨e, he, hle⟩ := hInv.ef1 j hjne
            refine ⟨e, he, fun k => ?_⟩
            by_cases hki : k = i
            · rw [hki, BundleAllocation.giveGood_bundle_self]
              exact (hle i).trans (I.bundleVal_le_insert g _)
            · rw [BundleAllocation.giveGood_bundle_of_ne _ _ _ hki]
              exact hle k
        · intro k e heC ⟨c, hc, hpref⟩
          have heC_old : e ∈ charity alloc :=
            Finset.mem_of_mem_erase (charity_giveGood alloc i g hg ▸ heC)
          have heg : e ≠ g := (Finset.mem_erase.1 (charity_giveGood alloc i g hg ▸ heC)).1
          by_cases hki : k = i
          · rw [hki, BundleAllocation.giveGood_bundle_self] at hc ⊢
            by_cases hex_old : ∃ c₀ ∈ alloc.bundle i, I.itemPrefers e c₀
            · have hlt := hInv.denseStrict i e heC_old hex_old
              have hsub : (alloc.bundle i).filter (fun x => I.itemPrefers x e) ⊆
                  (insert g (alloc.bundle i)).filter (fun x => I.itemPrefers x e) :=
                Finset.filter_subset_filter _ (Finset.subset_insert g _)
              linarith [I.bundleSize_mono hsub]
            · push Not at hex_old
              rw [Finset.mem_insert] at hc
              have hcg : c = g := hc.elim id fun hci => absurd hpref (hex_old c hci)
              rw [hcg] at hpref
              -- Since `e` is strictly preferred to `g = densestItem U`, `e ∉ U`,
              -- so `C < s(insert e (alloc.bundle i))`.
              have he_not_U : e ∉ U := fun heU => by
                have hge := I.itemPrefers_densestItem hne heU heg
                exact I.itemPrefers_irrefl e (I.itemPrefers_trans hpref hge)
              have hgt : C < I.bundleSize (insert e (alloc.bundle i)) := by
                by_contra hle
                push Not at hle
                exact he_not_U (Finset.mem_filter.2 ⟨heC_old, hle⟩)
              have he_not_i : e ∉ alloc.bundle i := fun hmem =>
                (mem_charity_iff.1 heC_old) (BundleAllocation.mem_allocatedGoods.2 ⟨i, hmem⟩)
              have hfilt : (insert g (alloc.bundle i)).filter (fun x => I.itemPrefers x e) =
                  alloc.bundle i := by
                ext x
                rw [Finset.mem_filter, Finset.mem_insert]
                constructor
                · rintro ⟨rfl | hxi, hpx⟩
                  · exact absurd (I.itemPrefers_trans hpx hpref) (I.itemPrefers_irrefl _)
                  · exact hxi
                · intro hxi
                  refine ⟨Or.inr hxi, ?_⟩
                  have hxe : x ≠ e := fun hEq => he_not_i (hEq ▸ hxi)
                  exact (I.itemPrefers_total_of_ne hxe).resolve_right (hex_old x hxi)
              rw [hfilt]
              rwa [I.bundleSize_insert he_not_i] at hgt
          · rw [BundleAllocation.giveGood_bundle_of_ne _ _ _ hki] at hc ⊢
            exact hInv.denseStrict k e heC_old ⟨c, hc, hpref⟩
      exact ih (alloc.giveGood i g hg) hInv' hcard'
    · rw [dite_eq_right hne]
      simp only [TimeM.ret_pure]
      refine ⟨hInv, i, fun k => I.minValAgent_le_bundleVal alloc _ (Finset.mem_univ k), ?_⟩
      intro g hgC
      by_contra hle
      push Not at hle
      exact hne ⟨g, Finset.mem_filter.2 ⟨hgC, hle⟩⟩

private theorem uniformBudget_tight_blocks_prefix (I : BudgetInstance n m R) {C : R}
    {A : BundleAllocation n m} (hInv : I.UniformInv C A) {i : Fin n}
    (htight : ∀ e ∈ charity A, C < I.bundleSize (insert e (A.bundle i)))
    {e : Fin m} (heC : e ∈ charity A) :
    C < I.bundleSize ((A.bundle i).filter fun x => I.itemPrefers x e) + I.size e := by
  by_cases hex : ∃ c ∈ A.bundle i, I.itemPrefers e c
  · exact hInv.denseStrict i e heC hex
  · push Not at hex
    have he_not_i : e ∉ A.bundle i := fun hmem =>
      (mem_charity_iff.1 heC) (BundleAllocation.mem_allocatedGoods.2 ⟨i, hmem⟩)
    have hfilt : (A.bundle i).filter (fun x => I.itemPrefers x e) = A.bundle i := by
      refine Finset.filter_true_of_mem fun x hx => ?_
      have hxe : x ≠ e := fun hEq => he_not_i (hEq ▸ hx)
      exact (I.itemPrefers_total_of_ne hxe).resolve_right (hex x hx)
    rw [hfilt, ← I.bundleSize_insert he_not_i]
    exact htight e heC

/-- **Theorem 5.1** of `arXiv:2106.14446`:
When all agents share the same budget `B_i = C`, Algorithm 3 computes a budget-feasible exact EF1
allocation in polynomial time. -/
theorem uniformBudgetAlg_isEF1 (I : BudgetInstance n m R) {C : R}
    (hB : ∀ i : Fin n, I.budget i = C) :
    I.IsBudgetFeasible (I.uniformBudgetAlg C) ∧
    I.IsEF1 (I.uniformBudgetAlg C) ∧
    (I.uniformBudgetTimed C).time ≤ m * (n * (m + 1) + m * (m + 1) + 1) := by
  refine ⟨?_, ?_, I.uniformBudgetTimed_time_le C⟩
  · intro i
    have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
    have hCpos : 0 ≤ C := by rw [← hB i]; exact (I.budget_pos i).le
    have hInv0 : I.UniformInv C BundleAllocation.empty :=
      ⟨fun _ => by simp [hCpos], fun _ hne => by simp at hne, fun _ _ _ ⟨_, hc, _⟩ => by simp at hc⟩
    have hcard : (charity (BundleAllocation.empty : BundleAllocation n m)).card ≤ m :=
      (Finset.card_le_univ _).trans_eq (Fintype.card_fin m)
    have hspec := I.uniformBudgetLoop_spec (C := C) hn m BundleAllocation.empty hInv0 hcard
    simp only [uniformBudgetAlg, uniformBudgetTimed, dite_eq_left hn, hB i]
    exact hspec.1.feas i
  · intro i j _ T hT hsT hTne
    have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
    have hCpos : 0 ≤ C := by rw [← hB i]; exact (I.budget_pos i).le
    have hInv0 : I.UniformInv C BundleAllocation.empty :=
      ⟨fun _ => by simp [hCpos], fun _ hne => by simp at hne, fun _ _ _ ⟨_, hc, _⟩ => by simp at hc⟩
    have hcard : (charity (BundleAllocation.empty : BundleAllocation n m)).card ≤ m :=
      (Finset.card_le_univ _).trans_eq (Fintype.card_fin m)
    obtain ⟨hInv, iStar, hmin, htight⟩ :=
      I.uniformBudgetLoop_spec (C := C) hn m BundleAllocation.empty hInv0 hcard
    simp only [uniformBudgetAlg, uniformBudgetTimed, dite_eq_left hn] at hT ⊢
    set A := (I.uniformBudgetLoop C hn m BundleAllocation.empty).ret
    cases j with
    | some k =>
      have hkne : (A.bundle k).Nonempty := hTne.mono hT
      obtain ⟨g, _, hgle⟩ := hInv.ef1 k hkne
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
          (insert e ((A.bundle iStar).filter fun x => I.density e ≤ I.density x)) := by
        intro e he
        have heC : e ∈ charity A := hT he
        have hblk := I.uniformBudget_tight_blocks_prefix hInv htight heC
        have he_not : e ∉ (A.bundle iStar).filter fun x => I.density e ≤ I.density x :=
          fun hmem =>
            Finset.disjoint_left.1 (charity_disjoint_bundle A iStar) heC
              (Finset.mem_filter.1 hmem).1
        rw [I.bundleSize_insert he_not]
        have hsub : (A.bundle iStar).filter (fun x => I.itemPrefers x e) ⊆
            (A.bundle iStar).filter (fun x => I.density e ≤ I.density x) := fun x hx =>
          Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hx).1,
            I.density_le_of_itemPrefers (Finset.mem_filter.1 hx).2⟩
        linarith [I.bundleSize_mono hsub]
      obtain ⟨g, hgT, hle⟩ := I.exists_erase_val_le_of_dense_prefix_gt hsT_C hTne hW
      exact ⟨g, hgT, by rw [one_mul]; exact hle.trans (hmin i)⟩

/-! ### Section 5.2: Algorithm 4 (Two Agents) and Formalization Note Counterexample -/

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

private theorem phase1_bundleSize (I : BudgetInstance 2 m R) (S : Finset (Fin m)) :
    I.phase1Instance.bundleSize S = I.bundleSize S := by
  simp only [phase1Instance, bundleSize_eq_sum]

private theorem phase1_bundleVal (I : BudgetInstance 2 m R) (S : Finset (Fin m)) :
    I.phase1Instance.bundleVal S = I.bundleVal S := by
  simp only [phase1Instance, bundleVal_eq_sum]

private theorem phase1_density (I : BudgetInstance 2 m R) (g : Fin m) :
    I.phase1Instance.density g = I.density g := by
  simp only [phase1Instance, density_eq_div]

private theorem phase2_disjoint (I : BudgetInstance 2 m R) (X₁ : Finset (Fin m)) :
    Disjoint X₁ (((I.phase2Instance X₁).uniformBudgetAlg (I.budget 1)).bundle 0) := by
  have hfeas := ((I.phase2Instance X₁).uniformBudgetAlg_isEF1 (C := I.budget 1)
    fun _ => rfl).1 0
  refine Finset.disjoint_left.2 fun g hg1 hg2 => ?_
  have hsing : (I.phase2Instance X₁).size g ≤
      (I.phase2Instance X₁).bundleSize
        (((I.phase2Instance X₁).uniformBudgetAlg (I.budget 1)).bundle 0) := by
    rw [← (I.phase2Instance X₁).bundleSize_singleton g]
    exact (I.phase2Instance X₁).bundleSize_mono (Finset.singleton_subset_iff.2 hg2)
  have hbig : (I.phase2Instance X₁).size g = I.budget 1 + 1 := by
    simp only [phase2Instance, ite_eq_left hg1]
  have hbud : (I.phase2Instance X₁).budget 0 = I.budget 1 := rfl
  linarith

private theorem phase2_bundleSize_of_disjoint (I : BudgetInstance 2 m R) {X₁ S : Finset (Fin m)}
    (hdisj : Disjoint X₁ S) : (I.phase2Instance X₁).bundleSize S = I.bundleSize S := by
  simp only [phase2Instance, bundleSize_eq_sum]
  refine Finset.sum_congr rfl fun g hg => ?_
  have hnot : g ∉ X₁ := Finset.disjoint_right.1 hdisj hg
  exact ite_eq_right hnot

private theorem phase2_bundleVal (I : BudgetInstance 2 m R) (X₁ S : Finset (Fin m)) :
    (I.phase2Instance X₁).bundleVal S = I.bundleVal S := by
  simp only [phase2Instance, bundleVal_eq_sum]

private theorem phase2_density_of_notMem (I : BudgetInstance 2 m R) {X₁ : Finset (Fin m)}
    {g : Fin m} (hg : g ∉ X₁) : (I.phase2Instance X₁).density g = I.density g := by
  simp only [phase2Instance, density_eq_div, ite_eq_right hg]

/-- Constructs a `BundleAllocation 2 m` from two disjoint bundles `X₁, X₂`. -/
private def mkTwoAgentAlloc (X₁ X₂ : Finset (Fin m)) (hdisj : Disjoint X₁ X₂) :
    BundleAllocation 2 m where
  bundle i := if i = 0 then X₁ else X₂
  pairwiseDisjoint x y hxy := by
    fin_cases x <;> fin_cases y
    · exact absurd rfl hxy
    · exact hdisj
    · exact hdisj.symm
    · exact absurd rfl hxy

/-- **Literal Algorithm 4** (Line 741 as printed in `arXiv:2106.14446`, using `argmin` for `X₁`).
Shown to violate EF1 by `twoAgentsLiteralAlg_not_ef1`. -/
def twoAgentsLiteralAlg (I : BudgetInstance 2 m R) : BundleAllocation 2 m :=
  let A₁ := I.phase1Instance.uniformBudgetAlg (I.budget 0)
  let X₁ :=
    if I.bundleVal (A₁.bundle 0) < I.bundleVal (A₁.bundle 1) ∨
      (I.bundleVal (A₁.bundle 0) = I.bundleVal (A₁.bundle 1) ∧
        I.bundleSize (A₁.bundle 0) ≤ I.bundleSize (A₁.bundle 1)) then
      A₁.bundle 0
    else
      A₁.bundle 1
  let X₂ := ((I.phase2Instance X₁).uniformBudgetAlg (I.budget 1)).bundle 0
  mkTwoAgentAlloc X₁ X₂ (I.phase2_disjoint X₁)

/-- **Timed repaired Algorithm 4**: replaces the Line 741 `argmin` typo
with `argmax` (matching Lines 768, 783, 791 of the proof of Theorem 5.2, retaining the smaller-size
tie-breaker). -/
def twoAgentsTimed (I : BudgetInstance 2 m R) : TimeM ℕ (BundleAllocation 2 m) :=
  I.phase1Instance.uniformBudgetTimed (I.budget 0) >>= fun A₁ =>
    TimeM.tick (2 * m + 2) >>= fun _ =>
      let X₁ :=
        if I.bundleVal (A₁.bundle 1) < I.bundleVal (A₁.bundle 0) ∨
          (I.bundleVal (A₁.bundle 0) = I.bundleVal (A₁.bundle 1) ∧
            I.bundleSize (A₁.bundle 0) ≤ I.bundleSize (A₁.bundle 1)) then
          A₁.bundle 0
        else
          A₁.bundle 1
      let t₂ := (I.phase2Instance X₁).uniformBudgetTimed (I.budget 1)
      ⟨mkTwoAgentAlloc X₁ (t₂.ret.bundle 0) (I.phase2_disjoint X₁), t₂.time⟩

/-- Output allocation of repaired Algorithm 4. -/
def twoAgentsAlg (I : BudgetInstance 2 m R) : BundleAllocation 2 m :=
  I.twoAgentsTimed.ret

/-- Explicit polynomial runtime bound for Algorithm 4. -/
theorem twoAgentsTimed_time_le (I : BudgetInstance 2 m R) :
    I.twoAgentsTimed.time ≤
      m * (2 * (m + 1) + m * (m + 1) + 1) + (2 * m + 2) +
        m * (1 * (m + 1) + m * (m + 1) + 1) := by
  simp only [twoAgentsTimed, TimeM.time_bind, TimeM.time_tick]
  set A₁ := (I.phase1Instance.uniformBudgetTimed (I.budget 0)).ret
  set X₁ :=
    if I.bundleVal (A₁.bundle 1) < I.bundleVal (A₁.bundle 0) ∨
      (I.bundleVal (A₁.bundle 0) = I.bundleVal (A₁.bundle 1) ∧
        I.bundleSize (A₁.bundle 0) ≤ I.bundleSize (A₁.bundle 1)) then
      A₁.bundle 0
    else
      A₁.bundle 1
  have h1 := I.phase1Instance.uniformBudgetTimed_time_le (I.budget 0)
  have h2 := (I.phase2Instance X₁).uniformBudgetTimed_time_le (I.budget 1)
  omega

/-- **Theorem 5.2** of `arXiv:2106.14446` (for repaired Algorithm 4 with
`argmax`, matching the proof at Lines 756–807):
When `n = 2` and `B₁ ≤ B₂`, Algorithm 4 computes a budget-feasible exact EF1 allocation in
polynomial time. -/
theorem twoAgentsAlg_isEF1 (I : BudgetInstance 2 m R) (hB : I.budget 0 ≤ I.budget 1) :
    I.IsBudgetFeasible I.twoAgentsAlg ∧
    I.IsEF1 I.twoAgentsAlg ∧
    I.twoAgentsTimed.time ≤
      m * (2 * (m + 1) + m * (m + 1) + 1) + (2 * m + 2) +
        m * (1 * (m + 1) + m * (m + 1) + 1) := by
  have hB0pos : 0 ≤ I.budget 0 := (I.budget_pos 0).le
  have hB1pos : 0 ≤ I.budget 1 := (I.budget_pos 1).le
  -- Phase 1 specification
  have hInv1_0 : I.phase1Instance.UniformInv (I.budget 0) BundleAllocation.empty :=
    ⟨fun _ => by simp [hB0pos], fun _ hne => by simp at hne, fun _ _ _ ⟨_, hc, _⟩ => by simp at hc⟩
  have hcard1 : (charity (BundleAllocation.empty : BundleAllocation 2 m)).card ≤ m :=
    (Finset.card_le_univ _).trans_eq (Fintype.card_fin m)
  obtain ⟨hInv1, iStar1, hmin1, htight1⟩ :=
    I.phase1Instance.uniformBudgetLoop_spec (C := I.budget 0) (by omega) m
      BundleAllocation.empty hInv1_0 hcard1
  set A₁ := (I.phase1Instance.uniformBudgetLoop (I.budget 0) (by omega) m
    BundleAllocation.empty).ret
  have hA1_eq : (I.phase1Instance.uniformBudgetTimed (I.budget 0)).ret = A₁ := by
    simp only [uniformBudgetTimed, dite_eq_left (show 0 < 2 by omega), A₁]
  -- Pick `idx₁` (agent giving `X₁`) and `idx₂` (the other agent in Phase 1)
  set cond : Prop :=
    I.bundleVal (A₁.bundle 1) < I.bundleVal (A₁.bundle 0) ∨
      (I.bundleVal (A₁.bundle 0) = I.bundleVal (A₁.bundle 1) ∧
        I.bundleSize (A₁.bundle 0) ≤ I.bundleSize (A₁.bundle 1))
  let idx₁ : Fin 2 := if cond then 0 else 1
  let idx₂ : Fin 2 := if cond then 1 else 0
  have hidx_ne : idx₁ ≠ idx₂ := by
    dsimp only [idx₁, idx₂]; split_ifs <;> decide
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
      dsimp only [cond] at hc
      push Not at hc
      exact hc.1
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
        have hveq : I.bundleVal X₁ = I.bundleVal X'₂ :=
          le_antisymm (by
            have hm := hmin1 idx₂
            rw [hi1, I.phase1_bundleVal, I.phase1_bundleVal] at hm
            exact hm) hval_ge
        rw [hi1]
        dsimp only [X₁, X'₂, idx₁, idx₂] at hveq ⊢
        by_cases hc : cond
        · rw [ite_eq_left hc, ite_eq_left hc] at hveq ⊢
          rcases hc with hlt | ⟨_, hsle⟩
          · linarith
          · exact hsle
        · rw [ite_eq_right hc, ite_eq_right hc] at hveq ⊢
          dsimp only [cond] at hc
          push Not at hc
          exact (hc.2 hveq.symm).le
    have he_not1 : e ∉ A₁.bundle iStar1 := fun hmem =>
      (mem_charity_iff.1 heC) (BundleAllocation.mem_allocatedGoods.2 ⟨iStar1, hmem⟩)
    have he_not2 : e ∉ X'₂ := fun hmem =>
      (mem_charity_iff.1 heC) (BundleAllocation.mem_allocatedGoods.2 ⟨idx₂, hmem⟩)
    rw [I.bundleSize_insert he_not2]
    rw [I.bundleSize_insert he_not1] at hti
    linarith
  have hX'2_block : ∀ e ∈ charity A₁,
      I.budget 0 < I.bundleSize (X'₂.filter fun x => I.itemPrefers x e) + I.size e := by
    intro e heC
    have hblk := I.phase1Instance.uniformBudget_tight_blocks_prefix hInv1
      (fun g hg => by rw [I.phase1_bundleSize]; exact hX'2_tight g hg) heC
    have hfilt : (X'₂.filter fun x => I.phase1Instance.itemPrefers x e) =
        (X'₂.filter fun x => I.itemPrefers x e) :=
      Finset.filter_congr fun x _ => by simp only [itemPrefers, I.phase1_density]
    rw [I.phase1_bundleSize] at hblk
    change I.budget 0 < I.bundleSize (X'₂.filter fun x => I.phase1Instance.itemPrefers x e) +
      I.size e at hblk
    rwa [hfilt] at hblk
  -- Phase 2 specification
  have hInv2_0 : (I.phase2Instance X₁).UniformInv (I.budget 1) BundleAllocation.empty :=
    ⟨fun _ => by simp [hB1pos], fun _ hne => by simp at hne, fun _ _ _ ⟨_, hc, _⟩ => by simp at hc⟩
  have hcard2 : (charity (BundleAllocation.empty : BundleAllocation 1 m)).card ≤ m :=
    (Finset.card_le_univ _).trans_eq (Fintype.card_fin m)
  obtain ⟨hInv2, iStar2, _, htight2⟩ :=
    (I.phase2Instance X₁).uniformBudgetLoop_spec (C := I.budget 1) (by omega) m
      BundleAllocation.empty hInv2_0 hcard2
  set A₂ := ((I.phase2Instance X₁).uniformBudgetLoop (I.budget 1) (by omega) m
    BundleAllocation.empty).ret
  have hA2_eq : ((I.phase2Instance X₁).uniformBudgetTimed (I.budget 1)).ret = A₂ := by
    simp only [uniformBudgetTimed, dite_eq_left (show 0 < 1 by omega), A₂]
  set X₂ := A₂.bundle 0
  have hdisj12 : Disjoint X₁ X₂ := by
    simpa only [X₂, ← hA2_eq, uniformBudgetAlg] using I.phase2_disjoint X₁
  have hout_eq : I.twoAgentsAlg = mkTwoAgentAlloc X₁ X₂ hdisj12 := by
    have hX₁_raw :
        (if I.bundleVal (A₁.bundle 1) < I.bundleVal (A₁.bundle 0) ∨
            (I.bundleVal (A₁.bundle 0) = I.bundleVal (A₁.bundle 1) ∧
              I.bundleSize (A₁.bundle 0) ≤ I.bundleSize (A₁.bundle 1))
          then A₁.bundle 0 else A₁.bundle 1) = X₁ := hX₁_eq
    apply BundleAllocation.ext
    funext k
    simp only [twoAgentsAlg, twoAgentsTimed, TimeM.ret_bind, hA1_eq]
    simp_rw [hX₁_raw, hA2_eq]
    rfl
  have hbundle0 : I.twoAgentsAlg.bundle 0 = X₁ := by rw [hout_eq]; rfl
  have hbundle1 : I.twoAgentsAlg.bundle 1 = X₂ := by rw [hout_eq]; rfl
  have hsX1 : I.bundleSize X₁ ≤ I.budget 0 := by
    simpa only [I.phase1_bundleSize] using hInv1.feas idx₁
  have hsX'2 : I.bundleSize X'₂ ≤ I.budget 0 := by
    simpa only [I.phase1_bundleSize] using hInv1.feas idx₂
  have hsX2 : I.bundleSize X₂ ≤ I.budget 1 := by
    rw [← I.phase2_bundleSize_of_disjoint hdisj12]
    exact hInv2.feas 0
  have hdisj_X1_X'2 : Disjoint X₁ X'₂ := A₁.pairwiseDisjoint hidx_ne
  -- Key Phase-2 inequality (Lines 789-806): `v(X'_2) ≤ v(X_2)`
  have hvX'2_le_X2 : I.bundleVal X'₂ ≤ I.bundleVal X₂ := by
    have htight2_0 : ∀ e ∈ charity A₂, I.budget 1 <
        (I.phase2Instance X₁).bundleSize (insert e X₂) := by
      have hi0 : iStar2 = 0 := Subsingleton.elim iStar2 0
      simpa only [hi0, X₂] using htight2
    rcases (X₂ \ X'₂).eq_empty_or_nonempty with hemp | hne_diff
    · -- `X₂ ⊆ X'₂`; show `X'₂ ⊆ X₂` as well
      have hsub21 : X₂ ⊆ X'₂ := Finset.sdiff_eq_empty_iff_subset.1 hemp
      have hsub12 : X'₂ ⊆ X₂ := by
        intro y hy
        by_contra hy2
        have hyC2 : y ∈ charity A₂ := mem_charity_iff.2 fun hmem => by
          obtain ⟨k, hk⟩ := BundleAllocation.mem_allocatedGoods.1 hmem
          have hk0 : k = 0 := Subsingleton.elim k 0
          exact hy2 (by simpa only [X₂, hk0] using hk)
        have hgt := htight2_0 y hyC2
        have hdisj_ins : Disjoint X₁ (insert y X₂) :=
          Finset.disjoint_insert_right.2 ⟨Finset.disjoint_right.1 hdisj_X1_X'2 hy, hdisj12⟩
        rw [I.phase2_bundleSize_of_disjoint hdisj_ins] at hgt
        have hins_sub : insert y X₂ ⊆ X'₂ := Finset.insert_subset_iff.2 ⟨hy, hsub21⟩
        have hle := (I.bundleSize_mono hins_sub).trans (hsX'2.trans hB)
        linarith
      exact I.bundleVal_mono hsub12
    · -- Let `jStar` be the most preferred item in `X₂ \ X'₂`
      set jStar := I.densestItem (X₂ \ X'₂) hne_diff
      have hjStar_mem : jStar ∈ X₂ \ X'₂ := I.densestItem_mem _ hne_diff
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
      let Y := X₂.filter fun x => I.itemPrefers x jStar
      have hY_eq : Y = X'₂.filter fun x => I.itemPrefers x jStar := by
        ext z
        simp only [Y, Finset.mem_filter]
        constructor
        · rintro ⟨hz2, hpref⟩
          refine ⟨?_, hpref⟩
          by_contra hz_not
          have hz_diff : z ∈ X₂ \ X'₂ := Finset.mem_sdiff.2 ⟨hz2, hz_not⟩
          have hne_z : z ≠ jStar := fun hEq => I.itemPrefers_irrefl z (hEq ▸ hpref)
          have hpref2 := I.itemPrefers_densestItem hne_diff hz_diff hne_z
          exact I.itemPrefers_irrefl z (I.itemPrefers_trans hpref hpref2)
        · rintro ⟨hz', hpref⟩
          refine ⟨?_, hpref⟩
          by_contra hz2
          have hzC2 : z ∈ charity A₂ := mem_charity_iff.2 fun hmem => by
            obtain ⟨k, hk⟩ := BundleAllocation.mem_allocatedGoods.1 hmem
            have hk0 : k = 0 := Subsingleton.elim k 0
            exact hz2 (by simpa only [X₂, hk0] using hk)
          have hz_not_X1 : z ∉ X₁ := Finset.disjoint_right.1 hdisj_X1_X'2 hz'
          have hpref_p2 : (I.phase2Instance X₁).itemPrefers z jStar := by
            simpa only [itemPrefers, I.phase2_density_of_notMem hz_not_X1,
              I.phase2_density_of_notMem hjStar_not_X1] using hpref
          have hblk := hInv2.denseStrict 0 z hzC2 ⟨jStar, hjStar_X2, hpref_p2⟩
          have hsub_p2 : (X₂.filter fun x => (I.phase2Instance X₁).itemPrefers x z) ⊆ X'₂ := by
            intro x hx
            have hx2 : x ∈ X₂ := (Finset.mem_filter.1 hx).1
            have hx_not1 : x ∉ X₁ := Finset.disjoint_right.1 hdisj12 hx2
            have hpxz : I.itemPrefers x z := by
              simpa only [itemPrefers, I.phase2_density_of_notMem hx_not1,
                I.phase2_density_of_notMem hz_not_X1] using (Finset.mem_filter.1 hx).2
            have hpxj : I.itemPrefers x jStar := I.itemPrefers_trans hpxz hpref
            by_contra hx_not'
            have hne_x : x ≠ jStar := fun hEq => I.itemPrefers_irrefl x (hEq ▸ hpxj)
            have hpref_j := I.itemPrefers_densestItem hne_diff
              (Finset.mem_sdiff.2 ⟨hx2, hx_not'⟩) hne_x
            exact I.itemPrefers_irrefl x (I.itemPrefers_trans hpxj hpref_j)
          have hdisj_f : Disjoint X₁ (X₂.filter fun x =>
              (I.phase2Instance X₁).itemPrefers x z) :=
            hdisj12.mono_right (Finset.filter_subset _ _)
          have hsz_z : (I.phase2Instance X₁).size z = I.size z := by
            simp only [phase2Instance, ite_eq_right hz_not_X1]
          rw [I.phase2_bundleSize_of_disjoint hdisj_f, hsz_z] at hblk
          have hz_not_f : z ∉ X₂.filter fun x => (I.phase2Instance X₁).itemPrefers x z :=
            fun hm => hz2 (Finset.mem_filter.1 hm).1
          rw [← I.bundleSize_insert hz_not_f] at hblk
          have hins_sub : insert z (X₂.filter fun x =>
              (I.phase2Instance X₁).itemPrefers x z) ⊆ X'₂ :=
            Finset.insert_subset_iff.2 ⟨hz', hsub_p2⟩
          have hle := (I.bundleSize_mono hins_sub).trans (hsX'2.trans hB)
          linarith
      have hblk_j : I.budget 0 < I.bundleSize Y + I.size jStar := by
        rw [hY_eq]
        exact hX'2_block jStar hjStar_char1
      have hYsub' : Y ⊆ X'₂ := hY_eq ▸ Finset.filter_subset _ _
      have hsdiff_lt : I.bundleSize (X'₂ \ Y) < I.size jStar := by
        have hsum := I.bundleSize_sdiff_add hYsub'
        linarith
      have hvdiff_le : I.bundleVal (X'₂ \ Y) ≤ I.value jStar := by
        calc
          I.bundleVal (X'₂ \ Y) ≤ I.density jStar * I.bundleSize (X'₂ \ Y) := by
            refine I.bundleVal_le_mul_bundleSize fun x hx => ?_
            have hxnotY : x ∉ Y := (Finset.mem_sdiff.1 hx).2
            rw [hY_eq, Finset.mem_filter] at hxnotY
            have hnotp : ¬ I.itemPrefers x jStar := fun hp =>
              hxnotY ⟨(Finset.mem_sdiff.1 hx).1, hp⟩
            exact I.density_le_of_not_itemPrefers hnotp
          _ ≤ I.density jStar * I.size jStar :=
            mul_le_mul_of_nonneg_left hsdiff_lt.le (I.density_nonneg jStar)
          _ = I.value jStar := I.density_mul_size jStar
      have hj_not_Y : jStar ∉ Y := fun hm =>
        I.itemPrefers_irrefl jStar (Finset.mem_filter.1 hm).2
      have hins_sub2 : insert jStar Y ⊆ X₂ :=
        Finset.insert_subset_iff.2 ⟨hjStar_X2, Finset.filter_subset _ _⟩
      have hsum_v := I.bundleVal_sdiff_add hYsub'
      have hval_ins : I.bundleVal (insert jStar Y) ≤ I.bundleVal X₂ := I.bundleVal_mono hins_sub2
      rw [I.bundleVal_insert hj_not_Y] at hval_ins
      linarith
  refine ⟨?_, ?_, I.twoAgentsTimed_time_le⟩
  · intro k
    have hk : k = 0 ∨ k = 1 := by fin_cases k <;> simp
    rcases hk with rfl | rfl
    · simpa only [hbundle0] using hsX1
    · simpa only [hbundle1] using hsX2
  · intro i j hij T hT hsT hTne
    have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    rcases hi with rfl | rfl
    · -- Agent 0 (budget `B₁`, bundle `X₁`): stronger statement for any `T ⊆ M \ X₁` (Lines 761-784)
      have hT_disj : Disjoint X₁ T := by
        cases j with
        | none =>
          have hdisj0 : Disjoint X₁ (charity I.twoAgentsAlg) := by
            rw [← hbundle0]; exact (charity_disjoint_bundle I.twoAgentsAlg 0).symm
          exact hdisj0.mono_right (by simpa only [bundlePlus_none] using hT)
        | some k =>
          have hk : k = 0 ∨ k = 1 := by fin_cases k <;> simp
          rcases hk with rfl | rfl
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
      · -- `T ⊆ X'₂` (Line 766-769)
        obtain ⟨e, heT⟩ := hTne
        have hTX'2 : T ⊆ X'₂ := fun x hx =>
          (Finset.mem_union.1 (hT_sub hx)).resolve_right fun hxc =>
            absurd (hemp ▸ Finset.mem_inter.2 ⟨hx, hxc⟩) (Finset.notMem_empty x)
        exact ⟨e, heT, by rw [one_mul]; exact ((I.bundleVal_erase_le e T).trans
          (I.bundleVal_mono hTX'2)).trans hval_ge⟩
      · -- `T ∩ charity A₁ ≠ ∅`: pick densest `jStar ∈ T ∩ charity A₁` (Lines 771-784)
        set jStar := I.densestItem (T ∩ charity A₁) hne_c
        have hjStar_mem : jStar ∈ T ∩ charity A₁ := I.densestItem_mem _ hne_c
        have hjStar_T : jStar ∈ T := (Finset.mem_inter.1 hjStar_mem).1
        have hjStar_C : jStar ∈ charity A₁ := (Finset.mem_inter.1 hjStar_mem).2
        refine ⟨jStar, hjStar_T, ?_⟩
        rw [one_mul]
        let X''₂ := X'₂.filter fun x => I.itemPrefers x jStar
        have hblk := hX'2_block jStar hjStar_C
        have hs_le : I.bundleSize (T.erase jStar) ≤ I.bundleSize X''₂ := by
          have hse := I.bundleSize_erase_add hjStar_T
          linarith
        have hv_le : I.bundleVal (T.erase jStar) ≤ I.bundleVal X''₂ := by
          refine I.bundleVal_le_of_threshold_of_size_le (I.density_nonneg jStar) hs_le ?_ ?_
          · intro x hx
            exact I.density_le_of_itemPrefers (Finset.mem_filter.1 (Finset.mem_sdiff.1 hx).1).2
          · intro y hy
            have hyT : y ∈ T := Finset.mem_of_mem_erase (Finset.mem_sdiff.1 hy).1
            have hynot : y ∉ X''₂ := (Finset.mem_sdiff.1 hy).2
            rcases Finset.mem_union.1 (hT_sub hyT) with hy2 | hyC
            · have hnotp : ¬ I.itemPrefers y jStar := fun hp =>
                hynot (Finset.mem_filter.2 ⟨hy2, hp⟩)
              exact I.density_le_of_not_itemPrefers hnotp
            · exact I.density_le_densestItem hne_c (Finset.mem_inter.2 ⟨hyT, hyC⟩)
        exact hv_le.trans ((I.bundleVal_mono (Finset.filter_subset _ _)).trans hval_ge)
    · -- Agent 1 (budget `B₂`, bundle `X₂`)
      rw [hbundle1]
      cases j with
      | none =>
        -- Agent 1 vs charity: `X₂` is output of Algorithm 3 on `phase2Instance X₁` (Line 787)
        have hEF1_2 := ((I.phase2Instance X₁).uniformBudgetAlg_isEF1 (C := I.budget 1)
          fun _ => rfl).2.1
        have hT_char2 : T ⊆ charity A₂ := by
          intro x hx
          have hxC : x ∈ charity I.twoAgentsAlg := hT hx
          exact mem_charity_iff.2 fun hmem => by
            obtain ⟨k, hk⟩ := BundleAllocation.mem_allocatedGoods.1 hmem
            have hk0 : k = 0 := Subsingleton.elim k 0
            exact (mem_charity_iff.1 hxC) (BundleAllocation.mem_allocatedGoods.2
              ⟨1, by rw [hbundle1]; simpa only [X₂, hk0] using hk⟩)
        have hT_disj1 : Disjoint X₁ T := by
          have hdisj0 : Disjoint X₁ (charity I.twoAgentsAlg) := by
            rw [← hbundle0]; exact (charity_disjoint_bundle I.twoAgentsAlg 0).symm
          exact hdisj0.mono_right (by simpa only [bundlePlus_none] using hT)
        have hsT2 : (I.phase2Instance X₁).bundleSize T ≤ (I.phase2Instance X₁).budget 0 := by
          rw [I.phase2_bundleSize_of_disjoint hT_disj1]
          exact hsT
        have hT2 : T ⊆ bundlePlus ((I.phase2Instance X₁).uniformBudgetAlg (I.budget 1)) none := by
          simpa only [bundlePlus_none, uniformBudgetAlg, hA2_eq] using hT_char2
        obtain ⟨e, heT, hle⟩ := hEF1_2 0 none (by simp) T hT2 hsT2 hTne
        refine ⟨e, heT, ?_⟩
        simpa only [uniformBudgetAlg, hA2_eq, X₂, I.phase2_bundleVal] using hle
      | some k =>
        have hk : k = 0 ∨ k = 1 := by fin_cases k <;> simp
        rcases hk with rfl | rfl
        · -- Agent 1 vs Agent 0: `v(X₂) ≥ v(X'₂) ≥ v(X₁ - j_last)` (Lines 789-793)
          rw [bundlePlus_some, hbundle0] at hT
          have hX1ne : X₁.Nonempty := hTne.mono hT
          obtain ⟨g, _, hgle⟩ := hInv1.ef1 idx₁ hX1ne
          have hgle' : I.bundleVal (X₁.erase g) ≤ I.bundleVal X'₂ := by
            simpa only [I.phase1_bundleVal] using hgle idx₂
          by_cases hgT : g ∈ T
          · exact ⟨g, hgT, by rw [one_mul]; exact ((I.bundleVal_mono
              (Finset.erase_subset_erase g hT)).trans hgle').trans hvX'2_le_X2⟩
          · obtain ⟨e, heT⟩ := hTne
            have hsub : T.erase e ⊆ X₁.erase g := fun x hx =>
              Finset.mem_erase.2 ⟨fun hEq => hgT (hEq ▸ Finset.mem_of_mem_erase hx),
                hT (Finset.mem_of_mem_erase hx)⟩
            refine ⟨e, heT, ?_⟩
            rw [one_mul]
            exact ((I.bundleVal_mono hsub).trans hgle').trans hvX'2_le_X2
        · exact absurd rfl hij

end BudgetInstance

/-! ### Case-1 Counterexample to Literal Algorithm 4 (Line 741 `argmin`) -/

/-- Explicit 2-agent, 4-item counterexample (`B = (9, 12)`, `s = (1, 3, 1, 7)`,
`v = (26, 30, 9, 26)`) with strictly distinct item densities (`26 > 10 > 9 > 26/7`) and strictly
distinct Phase-1 bundle values (`35 > 30`), showing that literal Algorithm 4 (Line 741 `argmin`)
does not produce an EF1 allocation. -/
def twoAgentsCounterexample : BudgetInstance 2 4 ℚ where
  size := ![1, 3, 1, 7]
  value := ![26, 30, 9, 26]
  budget := ![9, 12]
  size_pos g := by fin_cases g <;> norm_num
  value_nonneg g := by fin_cases g <;> norm_num
  budget_pos i := by fin_cases i <;> norm_num

/-- **Formalization Note Disproof (Algorithm 4, Line 741)**:
`twoAgentsCounterexample` satisfies `B₁ ≤ B₂` (`9 ≤ 12`), yet literal Algorithm 4 (`argmin`)
outputs `X₁ = {1}` (`v = 30`) and `X₂ = {0, 2, 3}` (`s = 9 ≤ B₁`), violating EF1 since removing
any item from `X₂` leaves value at least `35 > 30`. -/
theorem twoAgentsLiteralAlg_not_ef1 :
    twoAgentsCounterexample.budget 0 ≤ twoAgentsCounterexample.budget 1 ∧
      ¬ twoAgentsCounterexample.IsEF1 twoAgentsCounterexample.twoAgentsLiteralAlg := by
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
  -- Helper: evaluate `minValAgent` and `densestItem` by uniqueness of strict optima
  have hminAgent : ∀ (A : BundleAllocation 2 4) (i₀ : Fin 2),
      (∀ k : Fin 2, k ≠ i₀ →
        I.phase1Instance.bundleVal (A.bundle i₀) < I.phase1Instance.bundleVal (A.bundle k) ∨
        (I.phase1Instance.bundleVal (A.bundle i₀) = I.phase1Instance.bundleVal (A.bundle k) ∧
          i₀ ≤ k)) →
      I.phase1Instance.minValAgent A Finset.univ ⟨0, Finset.mem_univ 0⟩ = i₀ := by
    intro A i₀ hopt
    set j := I.phase1Instance.minValAgent A Finset.univ ⟨0, Finset.mem_univ 0⟩
    by_contra hne
    have hle := I.phase1Instance.minValAgent_le_bundleVal A ⟨0, Finset.mem_univ 0⟩
      (Finset.mem_univ i₀)
    rcases hopt j hne with hlt | ⟨hEq, hidx⟩
    · exact not_lt_of_ge hle hlt
    · have hle_idx := I.phase1Instance.minValAgent_le_of_eq A ⟨0, Finset.mem_univ 0⟩
        (Finset.mem_univ i₀) hEq
      exact hne (le_antisymm hle_idx hidx)
  have hdensest : ∀ (J : BudgetInstance 2 4 ℚ) (U : Finset (Fin 4)) (hU : U.Nonempty)
      (g₀ : Fin 4), g₀ ∈ U → (∀ g ∈ U, g ≠ g₀ → J.density g < J.density g₀) →
      J.densestItem U hU = g₀ := by
    intro J U hU g₀ hg₀ hopt
    set g := J.densestItem U hU
    by_contra hne
    have hmem : g ∈ U := J.densestItem_mem U hU
    have hle := J.density_le_densestItem hU hg₀
    exact not_lt_of_ge hle (hopt g hmem hne)
  -- Phase 1 trace: `A₁.bundle 0 = {0, 2}`, `A₁.bundle 1 = {1}`
  let P1 := I.phase1Instance
  have hP1_d : ∀ g, P1.density g = I.density g := fun g => I.phase1_density g
  have hP1_s : ∀ S, P1.bundleSize S = I.bundleSize S := fun S => I.phase1_bundleSize S
  have hP1_v : ∀ S, P1.bundleVal S = I.bundleVal S := fun S => I.phase1_bundleVal S
  let A_0 : BundleAllocation 2 4 := BundleAllocation.empty
  have h0_mem : (0 : Fin 4) ∉ A_0.allocatedGoods := by simp [A_0]
  let A_1 : BundleAllocation 2 4 := A_0.giveGood 0 0 h0_mem
  have h1_mem : (1 : Fin 4) ∉ A_1.allocatedGoods := by simp [A_1, A_0]
  let A_2 : BundleAllocation 2 4 := A_1.giveGood 1 1 h1_mem
  have h2_mem : (2 : Fin 4) ∉ A_2.allocatedGoods := by simp [A_2, A_1, A_0]
  let A_3 : BundleAllocation 2 4 := A_2.giveGood 0 2 h2_mem
  have hA3_0 : A_3.bundle 0 = {0, 2} := by
    ext x; simp [A_3, A_2, A_1, A_0, BundleAllocation.giveGood]; tauto
  have hA3_1 : A_3.bundle 1 = {1} := by
    ext x; simp [A_3, A_2, A_1, A_0, BundleAllocation.giveGood]
  have hA3_char : charity A_3 = {3} := by
    ext x
    simp only [mem_charity_iff, BundleAllocation.mem_allocatedGoods, Finset.mem_singleton]
    fin_cases x <;> simp [hA3_0, hA3_1, Fin.exists_fin_two]
  have hstep3 : (P1.uniformBudgetLoop 9 (by omega) 1 A_3).ret = A_3 := by
    refine P1.uniformBudgetLoop_step_none 9 (by omega) 0 A_3 1 ?_ ?_
    · refine hminAgent A_3 1 fun k hk => ?_
      have hk2 : k = 0 ∨ k = 1 := by fin_cases k <;> simp
      rcases hk2 with rfl | rfl
      · left; rw [hP1_v, hP1_v, hA3_0, hA3_1]
        simp [BudgetInstance.bundleVal_eq_sum, hv0, hv1, hv2]; norm_num
      · exact absurd rfl hk
    · rw [hA3_char, Finset.filter_eq_empty_iff]
      intro g hg
      rw [Finset.mem_singleton.1 hg, hP1_s, hA3_1]
      simp [BudgetInstance.bundleSize_eq_sum, hs1, hs3]; norm_num
  have hstep2 : (P1.uniformBudgetLoop 9 (by omega) 2 A_2).ret = A_3 := by
    have h20 : A_2.bundle 0 = {0} := by
      ext x; simp [A_2, A_1, A_0, BundleAllocation.giveGood]
    have h21 : A_2.bundle 1 = {1} := by
      ext x; simp [A_2, A_1, A_0, BundleAllocation.giveGood]
    rw [P1.uniformBudgetLoop_step_some 9 (by omega) 1 A_2 0 {2, 3} 2
      (hminAgent A_2 0 fun k hk => by
        have hk2 : k = 0 ∨ k = 1 := by fin_cases k <;> simp
        rcases hk2 with rfl | rfl
        · exact absurd rfl hk
        · left; rw [hP1_v, hP1_v, h20, h21]
          simp [BudgetInstance.bundleVal_eq_sum, hv0, hv1]; norm_num)
      (by
        ext g
        simp only [Finset.mem_filter, mem_charity_iff, BundleAllocation.mem_allocatedGoods,
          Fin.exists_fin_two, h20, h21, hP1_s, Finset.mem_insert, Finset.mem_singleton]
        fin_cases g <;> simp [BudgetInstance.bundleSize_eq_sum, hs0, hs2, hs3] <;> norm_num)
      ⟨2, by simp⟩
      (hdensest P1 {2, 3} ⟨2, by simp⟩ 2 (by simp) fun g hg hne => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hg
        rcases hg with rfl | rfl
        · exact absurd rfl hne
        · rw [hP1_d, hP1_d, hd2, hd3]; norm_num)
      h2_mem]
    exact hstep3
  have hstep1 : (P1.uniformBudgetLoop 9 (by omega) 3 A_1).ret = A_3 := by
    have h10 : A_1.bundle 0 = {0} := by
      ext x; simp [A_1, A_0, BundleAllocation.giveGood]
    have h11 : A_1.bundle 1 = ∅ := by
      ext x; simp [A_1, A_0, BundleAllocation.giveGood]
    rw [P1.uniformBudgetLoop_step_some 9 (by omega) 2 A_1 1 {1, 2, 3} 1
      (hminAgent A_1 1 fun k hk => by
        have hk2 : k = 0 ∨ k = 1 := by fin_cases k <;> simp
        rcases hk2 with rfl | rfl
        · left; rw [hP1_v, hP1_v, h10, h11]; simp [BudgetInstance.bundleVal_eq_sum, hv0]
        · exact absurd rfl hk)
      (by
        ext g
        simp only [Finset.mem_filter, mem_charity_iff, BundleAllocation.mem_allocatedGoods,
          Fin.exists_fin_two, h10, h11, hP1_s, Finset.mem_insert, Finset.mem_singleton]
        fin_cases g <;> simp [BudgetInstance.bundleSize_eq_sum, hs1, hs2, hs3] <;> norm_num)
      ⟨1, by simp⟩
      (hdensest P1 {1, 2, 3} ⟨1, by simp⟩ 1 (by simp) fun g hg hne => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hg
        rcases hg with rfl | rfl | rfl
        · exact absurd rfl hne
        · rw [hP1_d, hP1_d, hd1, hd2]; norm_num
        · rw [hP1_d, hP1_d, hd1, hd3]; norm_num)
      h1_mem]
    exact hstep2
  have hPhase1 : P1.uniformBudgetAlg 9 = A_3 := by
    simp only [BudgetInstance.uniformBudgetAlg, BudgetInstance.uniformBudgetTimed,
      dite_eq_left (show 0 < 2 by omega)]
    rw [P1.uniformBudgetLoop_step_some 9 (by omega) 3 A_0 0 Finset.univ 0
      (hminAgent A_0 0 fun k hk => by
        have hk2 : k = 0 ∨ k = 1 := by fin_cases k <;> simp
        rcases hk2 with rfl | rfl
        · exact absurd rfl hk
        · right; exact ⟨rfl, Fin.zero_le 1⟩)
      (by
        ext g
        simp only [Finset.mem_filter, charity_empty, Finset.mem_univ, true_and,
          BundleAllocation.empty_bundle, hP1_s, A_0]
        fin_cases g <;> simp [BudgetInstance.bundleSize_eq_sum, hs0, hs1, hs2, hs3] <;> norm_num)
      ⟨0, Finset.mem_univ 0⟩
      (hdensest P1 Finset.univ ⟨0, Finset.mem_univ 0⟩ 0 (Finset.mem_univ 0) fun g _ hne => by
        have hg4 : g = 0 ∨ g = 1 ∨ g = 2 ∨ g = 3 := by fin_cases g <;> simp
        rcases hg4 with rfl | rfl | rfl | rfl
        · exact absurd rfl hne
        · rw [hP1_d, hP1_d, hd0, hd1]; norm_num
        · rw [hP1_d, hP1_d, hd0, hd2]; norm_num
        · rw [hP1_d, hP1_d, hd0, hd3]; norm_num)
      h0_mem]
    exact hstep1
  -- Literal Algorithm 4 picks `X₁ = argmin({0,2}, {1}) = {1}` (value 30 < 35)
  have hX1 : I.twoAgentsLiteralAlg.bundle 0 = {1} := by
    simp only [BudgetInstance.twoAgentsLiteralAlg, BudgetInstance.mkTwoAgentAlloc, ↓reduceIte,
      hB0]
    have hP1' : I.phase1Instance.uniformBudgetAlg 9 = A_3 := hPhase1
    rw [hP1', hA3_0, hA3_1]
    have hvA : I.bundleVal ({0, 2} : Finset (Fin 4)) = 35 := by
      simp [BudgetInstance.bundleVal_eq_sum, hv0, hv2]; norm_num
    have hvB : I.bundleVal ({1} : Finset (Fin 4)) = 30 := by
      simp [BudgetInstance.bundleVal_eq_sum, hv1]
    rw [hvA, hvB]
    norm_num
  -- Phase 2 gives all remaining items `{0, 2, 3}` (total size 9 ≤ 12) to agent 1
  have hX2_sup : ({0, 2, 3} : Finset (Fin 4)) ⊆ I.twoAgentsLiteralAlg.bundle 1 := by
    have hP2_eq : I.twoAgentsLiteralAlg.bundle 1 =
        ((I.phase2Instance {1}).uniformBudgetAlg 12).bundle 0 := by
      simp only [BudgetInstance.twoAgentsLiteralAlg, BudgetInstance.mkTwoAgentAlloc,
        show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, hB0, hB1]
      have hP1' : I.phase1Instance.uniformBudgetAlg 9 = A_3 := hPhase1
      rw [hP1', hA3_0, hA3_1]
      have hvA : I.bundleVal ({0, 2} : Finset (Fin 4)) = 35 := by
        simp [BudgetInstance.bundleVal_eq_sum, hv0, hv2]; norm_num
      have hvB : I.bundleVal ({1} : Finset (Fin 4)) = 30 := by
        simp [BudgetInstance.bundleVal_eq_sum, hv1]
      rw [hvA, hvB]
      have hneg : ¬ ((35 : ℚ) < 30 ∨ (35 : ℚ) = 30 ∧
          I.bundleSize {0, 2} ≤ I.bundleSize {1}) := by norm_num
      rw [ite_eq_right hneg]
    rw [hP2_eq]
    have hspec2 := (I.phase2Instance {1}).uniformBudgetLoop_spec (C := 12) (by omega) 4
      BundleAllocation.empty
      ⟨fun _ => by simp, fun _ hne => by simp at hne, fun _ _ _ ⟨_, hc, _⟩ => by simp at hc⟩
      (by simp)
    obtain ⟨hInv2, iStar2, _, htight2⟩ := hspec2
    have hi0 : iStar2 = 0 := Subsingleton.elim iStar2 0
    rw [hi0] at htight2
    set B2 := ((I.phase2Instance {1}).uniformBudgetAlg 12).bundle 0
    have hB2_eq : B2 = ((I.phase2Instance {1}).uniformBudgetLoop 12 (by omega) 4
        BundleAllocation.empty).ret.bundle 0 := by
      simp only [B2, BudgetInstance.uniformBudgetAlg, BudgetInstance.uniformBudgetTimed,
        dite_eq_left (show 0 < 1 by omega)]
    have hdisj2 : Disjoint ({1} : Finset (Fin 4)) B2 := by
      simpa only [hB1] using I.phase2_disjoint {1}
    intro g hg
    by_contra hgB2
    have hgC2 : g ∈ charity ((I.phase2Instance {1}).uniformBudgetLoop 12 (by omega) 4
        BundleAllocation.empty).ret := mem_charity_iff.2 fun hmem => by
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
    have hle : I.bundleSize (insert g B2) ≤ 9 := by
      calc
        I.bundleSize (insert g B2) ≤ I.bundleSize ({0, 2, 3} : Finset (Fin 4)) :=
          I.bundleSize_mono hsub_u
        _ = 9 := by simp [BudgetInstance.bundleSize_eq_sum, hs0, hs2, hs3]; norm_num
    linarith
  refine ⟨by rw [hB0, hB1]; norm_num, fun hEF1 => ?_⟩
  let T : Finset (Fin 4) := {0, 2, 3}
  have hsT : I.bundleSize T ≤ I.budget 0 := by
    rw [hB0]; simp [T, BudgetInstance.bundleSize_eq_sum, hs0, hs2, hs3]; norm_num
  obtain ⟨e, heT, hle⟩ := hEF1 0 (some 1) (by decide) T hX2_sup hsT ⟨0, by simp [T]⟩
  rw [hX1, one_mul] at hle
  have hv1' : I.bundleVal ({1} : Finset (Fin 4)) = 30 := by
    simp [BudgetInstance.bundleVal_eq_sum, hv1]
  rw [hv1'] at hle
  simp only [T, Finset.mem_insert, Finset.mem_singleton] at heT
  rcases heT with rfl | rfl | rfl
  · have : I.bundleVal (({0, 2, 3} : Finset (Fin 4)).erase 0) = 35 := by
      have heq : ({0, 2, 3} : Finset (Fin 4)).erase 0 = {2, 3} := by decide
      rw [heq]; simp [BudgetInstance.bundleVal_eq_sum, hv2, hv3]; norm_num
    linarith
  · have : I.bundleVal (({0, 2, 3} : Finset (Fin 4)).erase 2) = 52 := by
      have heq : ({0, 2, 3} : Finset (Fin 4)).erase 2 = {0, 3} := by decide
      rw [heq]; simp [BudgetInstance.bundleVal_eq_sum, hv0, hv3]; norm_num
    linarith
  · have : I.bundleVal (({0, 2, 3} : Finset (Fin 4)).erase 3) = 35 := by
      have heq : ({0, 2, 3} : Finset (Fin 4)).erase 3 = {0, 2} := by decide
      rw [heq]; simp [BudgetInstance.bundleVal_eq_sum, hv0, hv2]; norm_num
    linarith

end Papers.arxiv_2106_14446
