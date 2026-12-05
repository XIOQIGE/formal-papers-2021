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
public import Papers.arxiv_2106_14446.HalfEF1
public import Papers.arxiv_2106_14446.NashWelfare
public import Papers.arxiv_2106_14446.SpecialSettings
public import Papers.arxiv_2106_14446.TryFit
public import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Warm-Up Hard Instances, Analysis Tightness, and Non-Vacuity Witnesses

This module formalizes:
* **Section 3 (Warm Up)**: Table 1, the density-greedy algorithm
  (Lines 272–280), and Table 2, proving that naive round-robin and
  density-greedy allocations fail to achieve `α`-EF1 for any `α > 0`.
* **Section 4.3 (Tightness of the Analysis)**: Table 3, proving that
  Algorithm 1 (`BudgetInstance.computeHalfEF1`) cannot achieve better than `1/2`-EF1 in general.
* **Non-degenerate joint-hypothesis witnesses**: explicit multi-agent, multi-item instances
  verifying joint satisfiability of the hypotheses of Theorems 4.4, 5.1, 5.2, 6.1, and 6.2.

## Main definitions

* `Papers.arxiv_2106_14446.warmUpInstance1`: Table 1.
* `Papers.arxiv_2106_14446.BudgetInstance.densityGreedyAlg`: Section 3 density-greedy algorithm.
* `Papers.arxiv_2106_14446.warmUpInstance2`: Table 2.
* `Papers.arxiv_2106_14446.tightApproxInstance`: Table 3.

## Main results

* `Papers.arxiv_2106_14446.warmUpInstance1_stop_not_ef1`,
  `Papers.arxiv_2106_14446.warmUpInstance1_continue_not_ef1`: failure of round-robin on Table 1.
* `Papers.arxiv_2106_14446.densityGreedyAlg_not_alphaEF1`: failure of Section 3 density-greedy on
  Table 2 for every `α > 0`.
* `Papers.arxiv_2106_14446.computeHalfEF1_approx_tight`: `1/2`-EF1 tightness of Algorithm 1 on
  Table 3 for every `α > 1/2`.
* `Papers.arxiv_2106_14446.witness_thm44_thm61`, `witness_thm51`, `witness_thm52`,
  `witness_thm62`: non-degenerate joint-hypothesis non-vacuity witnesses.
-/

public section

namespace Papers.arxiv_2106_14446

open Cslib.GameTheory.FairDivision.Indivisible

/-! ### Section 3: Table 1 -/

/-- **Table 1** of `arXiv:2106.14446`:
2 agents with `B₁ = B₂ = 1`, 100 items where item 0 has `(v, s) = (1, 1)` and items `1..99` have
`(v, s) = (1/2, 1/10)`. -/
def warmUpInstance1 : BudgetInstance 2 100 ℚ where
  size g := if g.val = 0 then 1 else (1 / 10 : ℚ)
  value g := if g.val = 0 then 1 else (1 / 2 : ℚ)
  budget := ![1, 1]
  size_pos g := by split_ifs <;> norm_num
  value_nonneg g := by split_ifs <;> norm_num
  budget_pos i := by fin_cases i <;> norm_num

/-- Early-stop round-robin output on Table 1 (`X₁ = {0}`, `X₂ = {1}`) is not EF1: agent 0 envies
the charity (which holds 10 small items of total size `1` and value `5`) by more than one item. -/
theorem warmUpInstance1_stop_not_ef1 :
    ∃ A : BundleAllocation 2 100,
      A.bundle 0 = {0} ∧ A.bundle 1 = {1} ∧
      warmUpInstance1.IsBudgetFeasible A ∧ ¬ warmUpInstance1.IsEF1 A := by
  let A : BundleAllocation 2 100 :=
    { bundle := fun i => if i = 0 then {0} else {1}
      pairwiseDisjoint := fun x y hxy => by
        have hx : x = 0 ∨ x = 1 := by fin_cases x <;> simp
        have hy : y = 0 ∨ y = 1 := by fin_cases y <;> simp
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · exact absurd rfl hxy
        · decide
        · decide
        · exact absurd rfl hxy }
  refine ⟨A, rfl, rfl, ?_, fun hEF1 => ?_⟩
  · intro i
    have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    rcases hi with rfl | rfl
    · simp [A, warmUpInstance1, BudgetInstance.bundleSize_eq_sum]
    · simp [A, warmUpInstance1, BudgetInstance.bundleSize_eq_sum]; norm_num
  · let T : Finset (Fin 100) := Finset.univ.filter fun g : Fin 100 => 2 ≤ g.val ∧ g.val < 12
    have hTcard : T.card = 10 := by decide
    have hTsub : T ⊆ bundlePlus A none := by
      intro g hg
      rw [bundlePlus_none, mem_charity_iff, BundleAllocation.mem_allocatedGoods]
      rintro ⟨k, hk⟩
      have hbounds := (Finset.mem_filter.1 hg).2
      have hk2 : k = 0 ∨ k = 1 := by fin_cases k <;> simp
      rcases hk2 with rfl | rfl
      · simp only [A, ↓reduceIte, Finset.mem_singleton] at hk
        omega
      · simp only [A, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, Finset.mem_singleton] at hk
        omega
    have hsT : warmUpInstance1.bundleSize T ≤ warmUpInstance1.budget 0 := by
      have hsum : warmUpInstance1.bundleSize T = ∑ _g ∈ T, (1 / 10 : ℚ) :=
        Finset.sum_congr rfl fun g hg => by
          have h2 : g ≠ 0 := by
            intro h; subst h; have := (Finset.mem_filter.1 hg).2; omega
          simp [warmUpInstance1, h2]
      rw [hsum, Finset.sum_const, hTcard, nsmul_eq_mul]
      norm_num [warmUpInstance1]
    have hTne : T.Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨e, heT, hle⟩ := hEF1 0 none (by simp) T hTsub hsT hTne
    have hv0 : warmUpInstance1.bundleVal (A.bundle 0) = 1 := by
      simp [A, warmUpInstance1, BudgetInstance.bundleVal_eq_sum]
    have hve : warmUpInstance1.bundleVal (T.erase e) = 9 / 2 := by
      have hsum : warmUpInstance1.bundleVal (T.erase e) = ∑ _g ∈ T.erase e, (1 / 2 : ℚ) :=
        Finset.sum_congr rfl fun g hg => by
          have h2 : g ≠ 0 := by
            intro h; subst h
            have := (Finset.mem_filter.1 (Finset.mem_of_mem_erase hg)).2; omega
          simp [warmUpInstance1, h2]
      rw [hsum, Finset.sum_const, Finset.card_erase_of_mem heT, hTcard, nsmul_eq_mul]
      norm_num
    rw [hv0, hve] at hle
    norm_num at hle

/-- Continuing round-robin for agent 1 on Table 1 (`X₁ = {0}`, `X₂ = {1..10}`) is also not EF1:
agent 0 (`v = 1`) envies agent 1 (`s = 1`, `v = 5`) by more than one item. -/
theorem warmUpInstance1_continue_not_ef1 :
    ∃ A : BundleAllocation 2 100,
      A.bundle 0 = {0} ∧
      A.bundle 1 = (Finset.univ.filter fun g : Fin 100 => 1 ≤ g.val ∧ g.val < 11) ∧
      warmUpInstance1.IsBudgetFeasible A ∧ ¬ warmUpInstance1.IsEF1 A := by
  let S2 : Finset (Fin 100) := Finset.univ.filter fun g : Fin 100 => 1 ≤ g.val ∧ g.val < 11
  have hS2card : S2.card = 10 := by decide
  let A : BundleAllocation 2 100 :=
    { bundle := fun i => if i = 0 then {0} else S2
      pairwiseDisjoint := fun x y hxy => by
        have hx : x = 0 ∨ x = 1 := by fin_cases x <;> simp
        have hy : y = 0 ∨ y = 1 := by fin_cases y <;> simp
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · exact absurd rfl hxy
        · exact Finset.disjoint_singleton_left.2 (by decide)
        · exact Finset.disjoint_singleton_right.2 (by decide)
        · exact absurd rfl hxy }
  have hsS2 : warmUpInstance1.bundleSize S2 = 1 := by
    have hsum : warmUpInstance1.bundleSize S2 = ∑ _g ∈ S2, (1 / 10 : ℚ) :=
      Finset.sum_congr rfl fun g hg => by
        have h1 : g ≠ 0 := by
          intro h; subst h; have := (Finset.mem_filter.1 hg).2; omega
        simp [warmUpInstance1, h1]
    rw [hsum, Finset.sum_const, hS2card, nsmul_eq_mul]
    norm_num
  refine ⟨A, rfl, rfl, ?_, fun hEF1 => ?_⟩
  · intro i
    have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    rcases hi with rfl | rfl
    · simp [A, warmUpInstance1, BudgetInstance.bundleSize_eq_sum]
    · simp only [A, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, hsS2]
      norm_num [warmUpInstance1]
  · have hTne : S2.Nonempty := Finset.card_pos.1 (by omega)
    have hsT : warmUpInstance1.bundleSize S2 ≤ warmUpInstance1.budget 0 := by
      rw [hsS2]; norm_num [warmUpInstance1]
    obtain ⟨e, heS2, hle⟩ := hEF1 0 (some 1) (by decide) S2 (by simp [A]) hsT hTne
    have hv0 : warmUpInstance1.bundleVal (A.bundle 0) = 1 := by
      simp [A, warmUpInstance1, BudgetInstance.bundleVal_eq_sum]
    have hve : warmUpInstance1.bundleVal (S2.erase e) = 9 / 2 := by
      have hsum : warmUpInstance1.bundleVal (S2.erase e) = ∑ _g ∈ S2.erase e, (1 / 2 : ℚ) :=
        Finset.sum_congr rfl fun g hg => by
          have h1 : g ≠ 0 := by
            intro h; subst h
            have := (Finset.mem_filter.1 (Finset.mem_of_mem_erase hg)).2; omega
          simp [warmUpInstance1, h1]
      rw [hsum, Finset.sum_const, Finset.card_erase_of_mem heS2, hS2card, nsmul_eq_mul]
      norm_num
    rw [hv0, hve] at hle
    norm_num at hle

/-! ### Section 3: Density-Greedy Algorithm and Table 2 -/

namespace BudgetInstance

variable {n m : ℕ} {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Loop of the Section 3 density-greedy algorithm (`main.tex`, Lines 272–280):
repeatedly pick a minimum-value active agent `i ∈ active`, allocate the densest fitting unallocated
item to `i`, or finalize `i` (remove from `active`) when no unallocated item fits `B_i`. -/
def densityGreedyLoop (I : BudgetInstance n m R) :
    ℕ → BundleAllocation n m → Finset (Fin n) → BundleAllocation n m
  | 0, alloc, _ => alloc
  | fuel + 1, alloc, active =>
    if hact : active.Nonempty then
      let i := I.minValAgent alloc active hact
      let U := (charity alloc).filter fun g => I.bundleSize (insert g (alloc.bundle i)) ≤ I.budget i
      if hne : U.Nonempty then
        let g := I.densestItem U hne
        have hg : g ∉ alloc.allocatedGoods :=
          mem_charity_iff.1 (Finset.mem_filter.1 (I.densestItem_mem U hne)).1
        I.densityGreedyLoop fuel (alloc.giveGood i g hg) active
      else
        I.densityGreedyLoop fuel alloc (active.erase i)
    else
      alloc

/-- Output of the Section 3 density-greedy algorithm (`main.tex`, Lines 272–280). -/
def densityGreedyAlg (I : BudgetInstance n m R) : BundleAllocation n m :=
  I.densityGreedyLoop (m + n) BundleAllocation.empty Finset.univ

private theorem densityGreedyLoop_step_some (I : BudgetInstance n m R) (fuel : ℕ)
    (alloc : BundleAllocation n m) (active : Finset (Fin n)) (hact : active.Nonempty)
    (i : Fin n) (U₀ : Finset (Fin m)) (g : Fin m)
    (hi : I.minValAgent alloc active hact = i)
    (hU : ((charity alloc).filter fun x =>
      I.bundleSize (insert x (alloc.bundle i)) ≤ I.budget i) = U₀)
    (hUne : U₀.Nonempty) (hg : I.densestItem U₀ hUne = g)
    (hgAlloc : g ∉ alloc.allocatedGoods) :
    I.densityGreedyLoop (fuel + 1) alloc active =
      I.densityGreedyLoop fuel (alloc.giveGood i g hgAlloc) active := by
  subst hi
  subst hU
  simp only [densityGreedyLoop, dite_eq_left hact, dite_eq_left hUne]
  subst hg
  rfl

private theorem densityGreedyLoop_step_none (I : BudgetInstance n m R) (fuel : ℕ)
    (alloc : BundleAllocation n m) (active : Finset (Fin n)) (hact : active.Nonempty)
    (i : Fin n) (hi : I.minValAgent alloc active hact = i)
    (hU : ((charity alloc).filter fun x =>
      I.bundleSize (insert x (alloc.bundle i)) ≤ I.budget i) = ∅) :
    I.densityGreedyLoop (fuel + 1) alloc active =
      I.densityGreedyLoop fuel alloc (active.erase i) := by
  subst hi
  simp only [densityGreedyLoop, dite_eq_left hact]
  have hne : ¬ ((charity alloc).filter fun x =>
      I.bundleSize (insert x (alloc.bundle (I.minValAgent alloc active hact))) ≤
        I.budget (I.minValAgent alloc active hact)).Nonempty := by
    rw [hU]; exact Finset.not_nonempty_empty
  rw [dite_eq_right hne]

private theorem densityGreedyLoop_done (I : BudgetInstance n m R) (fuel : ℕ)
    (alloc : BundleAllocation n m) :
    I.densityGreedyLoop (fuel + 1) alloc ∅ = alloc := by
  simp [densityGreedyLoop]

end BudgetInstance

/-- **Table 2** of `arXiv:2106.14446`:
2 agents with `B₁ = B₂ = 1`, 3 items with values `(1, 2ε, 1 - ε)` and sizes `(ε, 2ε, 1 - ε)`. -/
def warmUpInstance2 {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (ε : R) (hε0 : 0 < ε) (hε1 : ε < 1) : BudgetInstance 2 3 R where
  size := ![ε, 2 * ε, 1 - ε]
  value := ![1, 2 * ε, 1 - ε]
  budget := ![1, 1]
  size_pos g := by
    have hg : g = 0 ∨ g = 1 ∨ g = 2 := by fin_cases g <;> simp
    rcases hg with rfl | rfl | rfl <;> dsimp <;> linarith
  value_nonneg g := by
    have hg : g = 0 ∨ g = 1 ∨ g = 2 := by fin_cases g <;> simp
    rcases hg with rfl | rfl | rfl <;> dsimp <;> linarith
  budget_pos i := by
    have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    rcases hi with rfl | rfl <;> dsimp <;> norm_num

/-- On Table 2 with `0 < ε < 1 / 2`, the Section 3 density-greedy algorithm outputs
`X₁ = {0, 2}` and `X₂ = {1}` (`main.tex`, Line 286). -/
theorem densityGreedyAlg_warmUpInstance2 {R : Type*} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] {ε : R} (hε0 : 0 < ε) (hε_half : ε < 1 / 2) :
    let I := warmUpInstance2 ε hε0 (by linarith)
    I.densityGreedyAlg.bundle 0 = {0, 2} ∧ I.densityGreedyAlg.bundle 1 = {1} := by
  intro I
  have hB0 : I.budget 0 = 1 := rfl
  have hB1 : I.budget 1 = 1 := rfl
  have hs0 : I.size 0 = ε := rfl
  have hs1 : I.size 1 = 2 * ε := rfl
  have hs2 : I.size 2 = 1 - ε := rfl
  have hv0 : I.value 0 = 1 := rfl
  have hv1 : I.value 1 = 2 * ε := rfl
  have hv2 : I.value 2 = 1 - ε := rfl
  have hd0 : I.density 0 = 1 / ε := rfl
  have hd1 : I.density 1 = 1 := by
    simp only [BudgetInstance.density_eq_div, hv1, hs1]
    exact div_self (by linarith)
  have hd2 : I.density 2 = 1 := by
    simp only [BudgetInstance.density_eq_div, hv2, hs2]
    exact div_self (by linarith)
  have hd0_gt : (1 : R) < I.density 0 := by
    rw [hd0, one_lt_div hε0]; linarith
  -- Construct intermediate allocations
  let A₀ : BundleAllocation 2 3 := BundleAllocation.empty
  have h0_mem : (0 : Fin 3) ∉ A₀.allocatedGoods := by simp [A₀]
  let A₁ : BundleAllocation 2 3 := A₀.giveGood 0 0 h0_mem
  have h1_mem : (1 : Fin 3) ∉ A₁.allocatedGoods := by simp [A₁, A₀]
  let A₂ : BundleAllocation 2 3 := A₁.giveGood 1 1 h1_mem
  have h2_mem : (2 : Fin 3) ∉ A₂.allocatedGoods := by simp [A₂, A₁, A₀]
  let A₃ : BundleAllocation 2 3 := A₂.giveGood 0 2 h2_mem
  have hA1_0 : A₁.bundle 0 = {0} := by ext x; simp [A₁, A₀, BundleAllocation.giveGood]
  have hA1_1 : A₁.bundle 1 = ∅ := by ext x; simp [A₁, A₀, BundleAllocation.giveGood]
  have hA2_0 : A₂.bundle 0 = {0} := by ext x; simp [A₂, A₁, A₀, BundleAllocation.giveGood]
  have hA2_1 : A₂.bundle 1 = {1} := by ext x; simp [A₂, A₁, A₀, BundleAllocation.giveGood]
  have hA3_0 : A₃.bundle 0 = {0, 2} := by
    ext x; simp [A₃, A₂, A₁, A₀, BundleAllocation.giveGood]; tauto
  have hA3_1 : A₃.bundle 1 = {1} := by ext x; simp [A₃, A₂, A₁, A₀, BundleAllocation.giveGood]
  -- Helpers for unique minValAgent and densestItem
  have hmin : ∀ (A : BundleAllocation 2 3) (S : Finset (Fin 2)) (hS : S.Nonempty) (i₀ : Fin 2),
      i₀ ∈ S → (∀ k ∈ S, k ≠ i₀ →
        I.bundleVal (A.bundle i₀) < I.bundleVal (A.bundle k) ∨
        (I.bundleVal (A.bundle i₀) = I.bundleVal (A.bundle k) ∧ i₀ ≤ k)) →
      I.minValAgent A S hS = i₀ := by
    intro A S hS i₀ hi₀ hopt
    set j := I.minValAgent A S hS
    by_contra hne
    have hmem : j ∈ S := I.minValAgent_mem A S hS
    have hle := I.minValAgent_le_bundleVal A hS hi₀
    rcases hopt j hmem hne with hlt | ⟨hEq, hidx⟩
    · exact not_lt_of_ge hle hlt
    · exact hne (le_antisymm (I.minValAgent_le_of_eq A hS hi₀ hEq) hidx)
  have hdens : ∀ (U : Finset (Fin 3)) (hU : U.Nonempty) (g₀ : Fin 3), g₀ ∈ U →
      (∀ g ∈ U, g ≠ g₀ → I.density g < I.density g₀ ∨ (I.density g = I.density g₀ ∧ g₀ ≤ g)) →
      I.densestItem U hU = g₀ := by
    intro U hU g₀ hg₀ hopt
    set g := I.densestItem U hU
    by_contra hne
    have hmem : g ∈ U := I.densestItem_mem U hU
    have hle := I.density_le_densestItem hU hg₀
    rcases hopt g hmem hne with hlt | ⟨hEq, hidx⟩
    · exact not_lt_of_ge hle hlt
    · exact hne (le_antisymm (I.densestItem_le_of_density_eq hU hg₀ hEq.symm) hidx)
  have hrun : I.densityGreedyAlg = A₃ := by
    change I.densityGreedyLoop 5 A₀ Finset.univ = A₃
    -- Step 1: agent 0 gets item 0
    rw [I.densityGreedyLoop_step_some 4 A₀ Finset.univ ⟨0, Finset.mem_univ 0⟩ 0 Finset.univ 0
      (hmin A₀ Finset.univ _ 0 (Finset.mem_univ 0) fun k _ hk => by
        have hk2 : k = 0 ∨ k = 1 := by fin_cases k <;> simp
        rcases hk2 with rfl | rfl
        · exact absurd rfl hk
        · right; exact ⟨rfl, Fin.zero_le 1⟩)
      (by
        ext g
        simp only [Finset.mem_filter, charity_empty, Finset.mem_univ, true_and, A₀,
          BundleAllocation.empty_bundle, hB0]
        have hg3 : g = 0 ∨ g = 1 ∨ g = 2 := by fin_cases g <;> simp
        rcases hg3 with rfl | rfl | rfl
        · simp [BudgetInstance.bundleSize_eq_sum, hs0]; linarith
        · simp [BudgetInstance.bundleSize_eq_sum, hs1]; linarith
        · simp [BudgetInstance.bundleSize_eq_sum, hs2]; linarith)
      ⟨0, Finset.mem_univ 0⟩
      (hdens Finset.univ _ 0 (Finset.mem_univ 0) fun g _ hne => by
        have hg3 : g = 0 ∨ g = 1 ∨ g = 2 := by fin_cases g <;> simp
        rcases hg3 with rfl | rfl | rfl
        · exact absurd rfl hne
        · left; rw [hd1]; exact hd0_gt
        · left; rw [hd2]; exact hd0_gt)
      h0_mem]
    -- Step 2: agent 1 gets item 1 (densities of {1, 2} are both 1, tie broken by 1 < 2)
    rw [I.densityGreedyLoop_step_some 3 A₁ Finset.univ ⟨0, Finset.mem_univ 0⟩ 1 {1, 2} 1
      (hmin A₁ Finset.univ _ 1 (Finset.mem_univ 1) fun k _ hk => by
        have hk2 : k = 0 ∨ k = 1 := by fin_cases k <;> simp
        rcases hk2 with rfl | rfl
        · left; rw [hA1_0, hA1_1]; simp [BudgetInstance.bundleVal_eq_sum, hv0]
        · exact absurd rfl hk)
      (by
        ext g
        simp only [Finset.mem_filter, mem_charity_iff, BundleAllocation.mem_allocatedGoods,
          Fin.exists_fin_two, hA1_0, hA1_1, hB1, Finset.mem_insert, Finset.mem_singleton]
        have hg3 : g = 0 ∨ g = 1 ∨ g = 2 := by fin_cases g <;> simp
        rcases hg3 with rfl | rfl | rfl
        · simp
        · simp [BudgetInstance.bundleSize_eq_sum, hs1]; linarith
        · simp [BudgetInstance.bundleSize_eq_sum, hs2]; linarith)
      ⟨1, by simp⟩
      (hdens {1, 2} _ 1 (by simp) fun g hg hne => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hg
        rcases hg with rfl | rfl
        · exact absurd rfl hne
        · right; exact ⟨by rw [hd1, hd2], by decide⟩)
      h1_mem]
    -- Step 3: agent 1 (`v = 2ε < 1`) cannot fit item 2 (`s = 2ε + (1 - ε) = 1 + ε > 1`), finalized
    rw [I.densityGreedyLoop_step_none 2 A₂ Finset.univ ⟨0, Finset.mem_univ 0⟩ 1
      (hmin A₂ Finset.univ _ 1 (Finset.mem_univ 1) fun k _ hk => by
        have hk2 : k = 0 ∨ k = 1 := by fin_cases k <;> simp
        rcases hk2 with rfl | rfl
        · left; rw [hA2_0, hA2_1]; simp [BudgetInstance.bundleVal_eq_sum, hv0, hv1]; linarith
        · exact absurd rfl hk)
      (by
        rw [Finset.filter_eq_empty_iff]
        intro g hg
        rw [mem_charity_iff, BundleAllocation.mem_allocatedGoods] at hg
        have hg2 : g = 2 := by
          have hg3 : g = 0 ∨ g = 1 ∨ g = 2 := by fin_cases g <;> simp
          rcases hg3 with rfl | rfl | rfl
          · exact absurd ⟨0, by rw [hA2_0]; simp⟩ hg
          · exact absurd ⟨1, by rw [hA2_1]; simp⟩ hg
          · rfl
        subst hg2
        rw [hA2_1, hB1]
        have hsz : I.bundleSize ({2, 1} : Finset (Fin 3)) = 1 + ε := by
          simp [BudgetInstance.bundleSize_eq_sum, hs1, hs2]; ring
        rw [hsz]
        linarith)]
    have her1 : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
    rw [her1]
    -- Step 4: active `{0}` gets item 2 (`s = ε + (1 - ε) = 1 ≤ 1`)
    rw [I.densityGreedyLoop_step_some 1 A₂ {0} ⟨0, by simp⟩ 0 {2} 2
      (hmin A₂ {0} _ 0 (by simp) fun k hk hne => absurd (Finset.mem_singleton.1 hk) hne)
      (by
        ext g
        simp only [Finset.mem_filter, mem_charity_iff, BundleAllocation.mem_allocatedGoods,
          Fin.exists_fin_two, hA2_0, hA2_1, hB0, Finset.mem_singleton]
        have hg3 : g = 0 ∨ g = 1 ∨ g = 2 := by fin_cases g <;> simp
        rcases hg3 with rfl | rfl | rfl
        · simp
        · simp
        · simp [BudgetInstance.bundleSize_eq_sum, hs0, hs2])
      ⟨2, by simp⟩
      (hdens {2} _ 2 (by simp) fun g hg hne => absurd (Finset.mem_singleton.1 hg) hne)
      h2_mem]
    -- Step 5: charity empty, active `{0}` finalized
    rw [I.densityGreedyLoop_step_none 0 A₃ {0} ⟨0, by simp⟩ 0
      (hmin A₃ {0} _ 0 (by simp) fun k hk hne => absurd (Finset.mem_singleton.1 hk) hne)
      (by
        rw [Finset.filter_eq_empty_iff]
        intro g hg
        rw [mem_charity_iff, BundleAllocation.mem_allocatedGoods] at hg
        have hg3 : g = 0 ∨ g = 1 ∨ g = 2 := by fin_cases g <;> simp
        rcases hg3 with rfl | rfl | rfl
        · exact absurd ⟨0, by rw [hA3_0]; simp⟩ hg
        · exact absurd ⟨1, by rw [hA3_1]; simp⟩ hg
        · exact absurd ⟨0, by rw [hA3_0]; simp⟩ hg)]
    rfl
  rw [hrun]
  exact ⟨hA3_0, hA3_1⟩

/-- **Section 3 failure of density-greedy**:
For every `α > 0`, there is a 2-agent, 3-item identical-budget instance on which the Section 3
density-greedy algorithm fails to produce an `α`-EF1 allocation. -/
theorem densityGreedyAlg_not_alphaEF1 {R : Type*} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] {α : R} (hα : 0 < α) :
    ∃ I : BudgetInstance 2 3 R,
      (∀ i : Fin 2, I.budget i = 1) ∧ ¬ I.IsAlphaEF1 α I.densityGreedyAlg := by
  let ε : R := min (1 / 4) (α / (2 * (2 + α)))
  have hε0 : 0 < ε := lt_min (by norm_num) (div_pos hα (by linarith))
  have hε_quarter : ε ≤ 1 / 4 := min_le_left _ _
  have hε_half : ε < 1 / 2 := by linarith
  have hε_α : ε ≤ α / (2 * (2 + α)) := min_le_right _ _
  let I := warmUpInstance2 ε hε0 (by linarith)
  refine ⟨I, fun i => by have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
                         rcases hi with rfl | rfl <;> rfl, fun hEF1 => ?_⟩
  obtain ⟨hX0, hX1⟩ := densityGreedyAlg_warmUpInstance2 hε0 hε_half
  have hTsub : ({0, 2} : Finset (Fin 3)) ⊆ bundlePlus I.densityGreedyAlg (some 0) := by
    rw [bundlePlus_some, hX0]
  have hsT : I.bundleSize ({0, 2} : Finset (Fin 3)) ≤ I.budget 1 := by
    simp [I, warmUpInstance2, BudgetInstance.bundleSize_eq_sum]
  obtain ⟨e, heT, hle⟩ := hEF1 1 (some 0) (by decide) {0, 2} hTsub hsT ⟨0, by simp⟩
  rw [hX1] at hle
  have hv1 : I.bundleVal ({1} : Finset (Fin 3)) = 2 * ε := by
    simp [I, warmUpInstance2, BudgetInstance.bundleVal_eq_sum]
  rw [hv1] at hle
  have hkey : 2 * ε < α * (1 - ε) := by
    have hmul : (2 + α) * ε ≤ α / 2 := by
      have h1 : (2 + α) * ε ≤ (2 + α) * (α / (2 * (2 + α))) :=
        mul_le_mul_of_nonneg_left hε_α (by linarith)
      have h2 : (2 + α) * (α / (2 * (2 + α))) = α / 2 := by
        field_simp [(show (2 + α : R) ≠ 0 by linarith)]
      linarith
    linarith
  simp only [Finset.mem_insert, Finset.mem_singleton] at heT
  rcases heT with rfl | rfl
  · have her : ({0, 2} : Finset (Fin 3)).erase 0 = {2} := by decide
    rw [her] at hle
    have hv2 : I.bundleVal ({2} : Finset (Fin 3)) = 1 - ε := by
      simp [I, warmUpInstance2, BudgetInstance.bundleVal_eq_sum]
    rw [hv2] at hle
    linarith
  · have her : ({0, 2} : Finset (Fin 3)).erase 2 = {0} := by decide
    rw [her] at hle
    have hv0 : I.bundleVal ({0} : Finset (Fin 3)) = 1 := by
      simp [I, warmUpInstance2, BudgetInstance.bundleVal_eq_sum]
    rw [hv0] at hle
    nlinarith

/-! ### Section 4.3: Tightness of Analysis -/

/-- **Table 3** of `arXiv:2106.14446`:
2 agents with `B₁ = 2 - ε` and `B₂ = 100`, 6 items with values
`(ε, 1, 1, 2 - ε, 1 - 3ε, 1 - 3ε)` and sizes `(ε³, ε, 1, 2, 1 - ε, 1 - ε)`. -/
def tightApproxInstance {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (ε : R) (hε0 : 0 < ε) (hε3 : 3 * ε < 1) : BudgetInstance 2 6 R where
  size := ![ε ^ 3, ε, 1, 2, 1 - ε, 1 - ε]
  value := ![ε, 1, 1, 2 - ε, 1 - 3 * ε, 1 - 3 * ε]
  budget := ![2 - ε, 100]
  size_pos g := by
    have hg : g = 0 ∨ g = 1 ∨ g = 2 ∨ g = 3 ∨ g = 4 ∨ g = 5 := by fin_cases g <;> simp
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp
    · exact pow_pos hε0 3
    · exact hε0
    · norm_num
    · norm_num
    · linarith
    · linarith
  value_nonneg g := by
    have hg : g = 0 ∨ g = 1 ∨ g = 2 ∨ g = 3 ∨ g = 4 ∨ g = 5 := by fin_cases g <;> simp
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp <;> linarith
  budget_pos i := by
    have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    rcases hi with rfl | rfl <;> dsimp <;> linarith

/-- Exact execution trace of Algorithm 1 on Table 3 for
`0 < ε < 1 / 10`: outputs `X₁ = {0, 2}` and `X₂ = {1, 3, 4, 5}` (`main.tex`, Line 633). -/
theorem computeHalfEF1_tightApprox {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {ε : R} (hε0 : 0 < ε) (hε_sm : ε < 1 / 10) :
    let I := tightApproxInstance ε hε0 (by linarith)
    I.computeHalfEF1.bundle 0 = {0, 2} ∧ I.computeHalfEF1.bundle 1 = {1, 3, 4, 5} := by
  intro I
  have hB0 : I.budget 0 = 2 - ε := rfl
  have hB1 : I.budget 1 = 100 := rfl
  have hs0 : I.size 0 = ε ^ 3 := rfl
  have hs1 : I.size 1 = ε := rfl
  have hs2 : I.size 2 = 1 := rfl
  have hs3 : I.size 3 = 2 := rfl
  have hs4 : I.size 4 = 1 - ε := rfl
  have hs5 : I.size 5 = 1 - ε := rfl
  have hv0 : I.value 0 = ε := rfl
  have hv1 : I.value 1 = 1 := rfl
  have hv2 : I.value 2 = 1 := rfl
  have hv3 : I.value 3 = 2 - ε := rfl
  have hv4 : I.value 4 = 1 - 3 * ε := rfl
  have hv5 : I.value 5 = 1 - 3 * ε := rfl
  have hε3_pos : (0 : R) < ε ^ 3 := pow_pos hε0 3
  have hε2_pos : (0 : R) < ε ^ 2 := pow_pos hε0 2
  have hε3_lt : ε ^ 3 < ε := by nlinarith
  -- Strict density chain: d0 > d1 > d2 > d3 > d4 = d5
  have hd_01 : I.density 1 < I.density 0 := by
    simp only [BudgetInstance.density_eq_div, hv0, hv1, hs0, hs1]
    rw [div_lt_div_iff₀ hε0 hε3_pos]
    nlinarith
  have hd_12 : I.density 2 < I.density 1 := by
    simp only [BudgetInstance.density_eq_div, hv1, hv2, hs1, hs2]
    rw [div_lt_div_iff₀ zero_lt_one hε0]
    linarith
  have hd_23 : I.density 3 < I.density 2 := by
    simp only [BudgetInstance.density_eq_div, hv2, hv3, hs2, hs3]
    rw [div_lt_div_iff₀ (by norm_num) zero_lt_one]
    linarith
  have hd_34 : I.density 4 < I.density 3 := by
    simp only [BudgetInstance.density_eq_div, hv3, hv4, hs3, hs4]
    rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
    nlinarith
  have hd_45 : I.density 4 = I.density 5 := rfl
  -- Helper lemmas for unique `minValAgent` and `densestItem`
  have hmin : ∀ (A : BundleAllocation 2 6) (S : Finset (Fin 2)) (hS : S.Nonempty) (i₀ : Fin 2),
      i₀ ∈ S → (∀ k ∈ S, k ≠ i₀ →
        I.bundleVal (A.bundle i₀) < I.bundleVal (A.bundle k) ∨
        (I.bundleVal (A.bundle i₀) = I.bundleVal (A.bundle k) ∧ i₀ ≤ k)) →
      I.minValAgent A S hS = i₀ := by
    intro A S hS i₀ hi₀ hopt
    set j := I.minValAgent A S hS
    by_contra hne
    have hmem : j ∈ S := I.minValAgent_mem A S hS
    have hle := I.minValAgent_le_bundleVal A hS hi₀
    rcases hopt j hmem hne with hlt | ⟨hEq, hidx⟩
    · exact not_lt_of_ge hle hlt
    · exact hne (le_antisymm (I.minValAgent_le_of_eq A hS hi₀ hEq) hidx)
  have hdens : ∀ (U : Finset (Fin 6)) (hU : U.Nonempty) (g₀ : Fin 6), g₀ ∈ U →
      (∀ g ∈ U, g ≠ g₀ → I.density g < I.density g₀ ∨ (I.density g = I.density g₀ ∧ g₀ ≤ g)) →
      I.densestItem U hU = g₀ := by
    intro U hU g₀ hg₀ hopt
    set g := I.densestItem U hU
    by_contra hne
    have hmem : g ∈ U := I.densestItem_mem U hU
    have hle := I.density_le_densestItem hU hg₀
    rcases hopt g hmem hne with hlt | ⟨hEq, hidx⟩
    · exact not_lt_of_ge hle hlt
    · exact hne (le_antisymm (I.densestItem_le_of_density_eq hU hg₀ hEq.symm) hidx)
  -- Sequence of allocations along the 6 item insertions (stepwise to avoid nested unfolding)
  let A₀ : BundleAllocation 2 6 := BundleAllocation.empty
  have h0_mem : (0 : Fin 6) ∉ A₀.allocatedGoods := by simp [A₀]
  let A₁ : BundleAllocation 2 6 := A₀.giveGood 0 0 h0_mem
  have hA1_0 : A₁.bundle 0 = {0} := by
    rw [BundleAllocation.giveGood_bundle_self]; simp [A₀]
  have hA1_1 : A₁.bundle 1 = ∅ := by simp [A₁, A₀, BundleAllocation.giveGood]
  have h1_mem : (1 : Fin 6) ∉ A₁.allocatedGoods := by
    simp only [BundleAllocation.mem_allocatedGoods, Fin.exists_fin_two, hA1_0, hA1_1]; decide
  let A₂ : BundleAllocation 2 6 := A₁.giveGood 1 1 h1_mem
  have hA2_0 : A₂.bundle 0 = {0} := by simp [A₂, BundleAllocation.giveGood, hA1_0]
  have hA2_1 : A₂.bundle 1 = {1} := by
    rw [BundleAllocation.giveGood_bundle_self, hA1_1]; rfl
  have h2_mem : (2 : Fin 6) ∉ A₂.allocatedGoods := by
    simp only [BundleAllocation.mem_allocatedGoods, Fin.exists_fin_two, hA2_0, hA2_1]; decide
  let A₃ : BundleAllocation 2 6 := A₂.giveGood 0 2 h2_mem
  have hA3_0 : A₃.bundle 0 = {0, 2} := by
    rw [BundleAllocation.giveGood_bundle_self, hA2_0]; decide
  have hA3_1 : A₃.bundle 1 = {1} := by simp [A₃, BundleAllocation.giveGood, hA2_1]
  have h3_mem : (3 : Fin 6) ∉ A₃.allocatedGoods := by
    simp only [BundleAllocation.mem_allocatedGoods, Fin.exists_fin_two, hA3_0, hA3_1]; decide
  let A₄ : BundleAllocation 2 6 := A₃.giveGood 1 3 h3_mem
  have hA4_0 : A₄.bundle 0 = {0, 2} := by simp [A₄, BundleAllocation.giveGood, hA3_0]
  have hA4_1 : A₄.bundle 1 = {1, 3} := by
    rw [BundleAllocation.giveGood_bundle_self, hA3_1]; decide
  have h4_mem : (4 : Fin 6) ∉ A₄.allocatedGoods := by
    simp only [BundleAllocation.mem_allocatedGoods, Fin.exists_fin_two, hA4_0, hA4_1]; decide
  have h5_mem4 : (5 : Fin 6) ∉ A₄.allocatedGoods := by
    simp only [BundleAllocation.mem_allocatedGoods, Fin.exists_fin_two, hA4_0, hA4_1]; decide
  let A₅ : BundleAllocation 2 6 := A₄.giveGood 1 4 h4_mem
  have hA5_0 : A₅.bundle 0 = {0, 2} := by simp [A₅, BundleAllocation.giveGood, hA4_0]
  have hA5_1 : A₅.bundle 1 = {1, 3, 4} := by
    rw [BundleAllocation.giveGood_bundle_self, hA4_1]; decide
  have h5_mem : (5 : Fin 6) ∉ A₅.allocatedGoods := by
    simp only [BundleAllocation.mem_allocatedGoods, Fin.exists_fin_two, hA5_0, hA5_1]; decide
  let A₆ : BundleAllocation 2 6 := A₅.giveGood 1 5 h5_mem
  have hA6_0 : A₆.bundle 0 = {0, 2} := by simp [A₆, BundleAllocation.giveGood, hA5_0]
  have hA6_1 : A₆.bundle 1 = {1, 3, 4, 5} := by
    rw [BundleAllocation.giveGood_bundle_self, hA5_1]; decide
  have hC0 : charity A₀ = {0, 1, 2, 3, 4, 5} := by
    ext x; simp only [A₀, charity_empty, Finset.mem_univ, Finset.mem_insert,
      Finset.mem_singleton, true_iff]; fin_cases x <;> simp
  have hC1 : charity A₁ = {1, 2, 3, 4, 5} := by
    ext x; simp only [mem_charity_iff, BundleAllocation.mem_allocatedGoods, Fin.exists_fin_two,
      hA1_0, hA1_1]; fin_cases x <;> simp
  have hC2 : charity A₂ = {2, 3, 4, 5} := by
    ext x; simp only [mem_charity_iff, BundleAllocation.mem_allocatedGoods, Fin.exists_fin_two,
      hA2_0, hA2_1]; fin_cases x <;> simp
  have hC3 : charity A₃ = {3, 4, 5} := by
    ext x; simp only [mem_charity_iff, BundleAllocation.mem_allocatedGoods, Fin.exists_fin_two,
      hA3_0, hA3_1]; fin_cases x <;> simp
  have hC4 : charity A₄ = {4, 5} := by
    ext x; simp only [mem_charity_iff, BundleAllocation.mem_allocatedGoods, Fin.exists_fin_two,
      hA4_0, hA4_1]; fin_cases x <;> simp
  have hC5 : charity A₅ = {5} := by
    ext x; simp only [mem_charity_iff, BundleAllocation.mem_allocatedGoods, Fin.exists_fin_two,
      hA5_0, hA5_1]; fin_cases x <;> simp
  have hC6 : charity A₆ = ∅ := by
    ext x; simp only [mem_charity_iff, BundleAllocation.mem_allocatedGoods, Fin.exists_fin_two,
      hA6_0, hA6_1]; fin_cases x <;> simp
  -- Level functions `l0 = (0, 0)` and `l1 = (0, 1)`
  let l0 : Fin 2 → Fin 2 := fun _ => 0
  let l1 : Fin 2 → Fin 2 := Function.update l0 1 1
  have hl1_0 : l1 0 = 0 := by simp [l1, l0]
  have hl1_1 : l1 1 = 1 := by simp [l1]
  have hlar_l0_1 : largestAtLevel l0 1 = 1 :=
    le_antisymm (Fin.le_last _) (le_largestAtLevel l0 1)
  have hlar_l1_0 : largestAtLevel l1 0 = 0 := by
    apply le_antisymm _ (le_largestAtLevel l1 0)
    have hmem := level_largestAtLevel l1 0
    have h2 : largestAtLevel l1 0 = 0 ∨ largestAtLevel l1 0 = 1 := by
      rcases hkv : largestAtLevel l1 0 with ⟨v, hv⟩
      have : v = 0 ∨ v = 1 := by omega
      rcases this with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    rcases h2 with h | h
    · exact h.le
    · rw [h, hl1_1, hl1_0] at hmem; exact absurd hmem (by decide)
  have hlar_l1_1 : largestAtLevel l1 1 = 1 :=
    le_antisymm (Fin.le_last _) (le_largestAtLevel l1 1)
  -- Active filter sets
  have hact0 : (Finset.univ.filter fun k : Fin 2 => (0 : ℕ) ≤ k.val) = Finset.univ := by decide
  have hact1 : (Finset.univ.filter fun k : Fin 2 => (1 : ℕ) ≤ k.val) = {1} := by decide
  -- Helper: evaluate `alg1Loop` directly from `m + n = 8` steps
  have hrun : (I.alg1Loop 8 ⟨A₀, l0, 0⟩).ret.alloc = A₆ := by
    -- Step 1 (fuel 7): agent 0 receives item 0 at level `l0`
    rw [I.alg1Loop_step_some 7 ⟨A₀, l0, 0⟩ (by dsimp; omega) 0 0 A₁ l0
      (by
        refine hmin A₀ _ _ 0 (by rw [hact0]; exact Finset.mem_univ 0) fun k _ hk => ?_
        have hk2 : k = 0 ∨ k = 1 := by fin_cases k <;> simp
        rcases hk2 with rfl | rfl
        · exact absurd rfl hk
        · right; exact ⟨rfl, Fin.zero_le 1⟩)
      (by
        have hc : (charity A₀).card = 6 := by rw [hC0]; decide
        rw [hc]
        refine I.tryBestItemLoop_step_some 5 A₀ A₁ l0 l0 0 (charity A₀) Finset.Subset.rfl
          ⟨0, by rw [hC0]; simp⟩ 0 ?_ h0_mem ?_
        · refine hdens (charity A₀) _ 0 (by rw [hC0]; simp) fun g _ hne => ?_
          have hg6 : g = 0 ∨ g = 1 ∨ g = 2 ∨ g = 3 ∨ g = 4 ∨ g = 5 := by fin_cases g <;> simp
          rcases hg6 with rfl | rfl | rfl | rfl | rfl | rfl
          · exact absurd rfl hne
          · exact Or.inl hd_01
          · exact Or.inl (hd_12.trans hd_01)
          · exact Or.inl (hd_23.trans (hd_12.trans hd_01))
          · exact Or.inl (hd_34.trans (hd_23.trans (hd_12.trans hd_01)))
          · exact Or.inl (hd_45 ▸ hd_34.trans (hd_23.trans (hd_12.trans hd_01)))
        · rw [I.tryFit_eq_loop]
          exact I.tryFitLoop_of_le 4 A₀ l0 0 0 h0_mem (by
            simp [A₀, l0, BudgetInstance.bundleSize_eq_sum, hs0, hB0]; linarith))]
    -- Step 2 (fuel 6): agent 1 receives item 1 at level `l0`
    rw [I.alg1Loop_step_some 6 ⟨A₁, l0, 0⟩ (by dsimp; omega) 1 1 A₂ l0
      (by
        refine hmin A₁ _ _ 1 (by rw [hact0]; exact Finset.mem_univ 1) fun k _ hk => ?_
        have hk2 : k = 0 ∨ k = 1 := by fin_cases k <;> simp
        rcases hk2 with rfl | rfl
        · left; rw [hA1_0, hA1_1]; simp only [BudgetInstance.bundleVal_empty,
            BudgetInstance.bundleVal_singleton, hv0]; exact hε0
        · exact absurd rfl hk)
      (by
        have hc : (charity A₁).card = 5 := by rw [hC1]; decide
        rw [hc]
        refine I.tryBestItemLoop_step_some 4 A₁ A₂ l0 l0 1 (charity A₁) Finset.Subset.rfl
          ⟨1, by rw [hC1]; simp⟩ 1 ?_ h1_mem ?_
        · refine hdens (charity A₁) _ 1 (by rw [hC1]; simp) fun g hg hne => ?_
          rw [hC1] at hg
          simp only [Finset.mem_insert, Finset.mem_singleton] at hg
          rcases hg with rfl | rfl | rfl | rfl | rfl
          · exact absurd rfl hne
          · exact Or.inl hd_12
          · exact Or.inl (hd_23.trans hd_12)
          · exact Or.inl (hd_34.trans (hd_23.trans hd_12))
          · exact Or.inl (hd_45 ▸ hd_34.trans (hd_23.trans hd_12))
        · rw [I.tryFit_eq_loop]
          exact I.tryFitLoop_of_le 4 A₁ l0 1 1 h1_mem (by
            rw [hA1_1]; simp [l0, BudgetInstance.bundleSize_eq_sum, hs1, hB0]; linarith))]
    -- Step 3 (fuel 5): agent 0 (`v = ε < 1`) receives item 2 at level `l0`
    rw [I.alg1Loop_step_some 5 ⟨A₂, l0, 0⟩ (by dsimp; omega) 0 2 A₃ l0
      (by
        refine hmin A₂ _ _ 0 (by rw [hact0]; exact Finset.mem_univ 0) fun k _ hk => ?_
        have hk2 : k = 0 ∨ k = 1 := by fin_cases k <;> simp
        rcases hk2 with rfl | rfl
        · exact absurd rfl hk
        · left; rw [hA2_0, hA2_1]; simp [BudgetInstance.bundleVal_eq_sum, hv0, hv1]; linarith)
      (by
        have hc : (charity A₂).card = 4 := by rw [hC2]; decide
        rw [hc]
        refine I.tryBestItemLoop_step_some 3 A₂ A₃ l0 l0 0 (charity A₂) Finset.Subset.rfl
          ⟨2, by rw [hC2]; simp⟩ 2 ?_ h2_mem ?_
        · refine hdens (charity A₂) _ 2 (by rw [hC2]; simp) fun g hg hne => ?_
          rw [hC2] at hg
          simp only [Finset.mem_insert, Finset.mem_singleton] at hg
          rcases hg with rfl | rfl | rfl | rfl
          · exact absurd rfl hne
          · exact Or.inl hd_23
          · exact Or.inl (hd_34.trans hd_23)
          · exact Or.inl (hd_45 ▸ hd_34.trans hd_23)
        · rw [I.tryFit_eq_loop]
          exact I.tryFitLoop_of_le 4 A₂ l0 0 2 h2_mem (by
            rw [hA2_0]; simp [l0, BudgetInstance.bundleSize_eq_sum, hs0, hs2, hB0]; linarith))]
    -- Step 4 (fuel 4): agent 1 (`v = 1 < 1 + ε`) takes item 3 via level-up `l0 ↦ l1`
    rw [I.alg1Loop_step_some 4 ⟨A₃, l0, 0⟩ (by dsimp; omega) 1 3 A₄ l1
      (by
        refine hmin A₃ _ _ 1 (by rw [hact0]; exact Finset.mem_univ 1) fun k _ hk => ?_
        have hk2 : k = 0 ∨ k = 1 := by fin_cases k <;> simp
        rcases hk2 with rfl | rfl
        · left; rw [hA3_0, hA3_1]; simp [BudgetInstance.bundleVal_eq_sum, hv0, hv1, hv2]; linarith
        · exact absurd rfl hk)
      (by
        have hc : (charity A₃).card = 3 := by rw [hC3]; decide
        rw [hc]
        refine I.tryBestItemLoop_step_some 2 A₃ A₄ l0 l1 1 (charity A₃) Finset.Subset.rfl
          ⟨3, by rw [hC3]; simp⟩ 3 ?_ h3_mem ?_
        · refine hdens (charity A₃) _ 3 (by rw [hC3]; simp) fun g hg hne => ?_
          rw [hC3] at hg
          simp only [Finset.mem_insert, Finset.mem_singleton] at hg
          rcases hg with rfl | rfl | rfl
          · exact absurd rfl hne
          · exact Or.inl hd_34
          · exact Or.inl (hd_45 ▸ hd_34)
        · rw [I.tryFit_eq_loop]
          rw [I.tryFitLoop_levelUp 3 A₃ l0 1 3 h3_mem
            (by rw [hA3_1]; simp [l0, BudgetInstance.bundleSize_eq_sum, hs1, hs3, hB0]; linarith)
            hlar_l0_1 (by simp [l0])]
          exact I.tryFitLoop_of_le 3 A₃ l1 1 3 h3_mem (by
            rw [hA3_1]; simp [l1, BudgetInstance.bundleSize_eq_sum, hs1, hs3, hB1]; linarith))]
    -- Step 5 (fuel 3): agent 0 (`v = 1 + ε < 3 - ε`) fails on both items 4 & 5, finalized
    rw [I.alg1Loop_step_none 3 ⟨A₄, l1, 0⟩ (by dsimp; omega) 0
      (by
        refine hmin A₄ _ _ 0 (by rw [hact0]; exact Finset.mem_univ 0) fun k _ hk => ?_
        have hk2 : k = 0 ∨ k = 1 := by fin_cases k <;> simp
        rcases hk2 with rfl | rfl
        · exact absurd rfl hk
        · left; rw [hA4_0, hA4_1]
          simp [BudgetInstance.bundleVal_eq_sum, hv0, hv1, hv2, hv3]; linarith)
      (by
        have hc : (charity A₄).card = 2 := by rw [hC4]; decide
        rw [hc]
        rw [I.tryBestItemLoop_step_none 1 A₄ l1 0 (charity A₄) Finset.Subset.rfl
          ⟨4, by rw [hC4]; simp⟩ 4
          (hdens (charity A₄) _ 4 (by rw [hC4]; simp) fun g hg hne => by
            rw [hC4] at hg
            simp only [Finset.mem_insert, Finset.mem_singleton] at hg
            rcases hg with rfl | rfl
            · exact absurd rfl hne
            · exact Or.inr ⟨hd_45.symm, by decide⟩)
          h4_mem
          (by
            rw [I.tryFit_eq_loop]
            refine I.tryFitLoop_none 3 A₄ l1 0 4 h4_mem ?_ hlar_l1_0 (by simp [hl1_0])
            rw [hA4_0, hl1_0, hB0]
            have hsz : I.bundleSize ({4, 0, 2} : Finset (Fin 6)) = (1 - ε) + ε ^ 3 + 1 := by
              simp [BudgetInstance.bundleSize_eq_sum, hs0, hs2, hs4]; ring
            rw [show insert (4 : Fin 6) ({0, 2} : Finset (Fin 6)) = {4, 0, 2} from rfl, hsz]
            linarith)]
        have her4 : (charity A₄).erase 4 = {5} := by rw [hC4]; decide
        rw [I.tryBestItemLoop_step_none 0 A₄ l1 0 ((charity A₄).erase 4)
          ((Finset.erase_subset 4 _).trans Finset.Subset.rfl)
          ⟨5, by rw [her4]; simp⟩ 5
          (hdens ((charity A₄).erase 4) _ 5 (by rw [her4]; simp) fun g hg hne => by
            rw [her4, Finset.mem_singleton] at hg; exact absurd hg hne)
          h5_mem4
          (by
            rw [I.tryFit_eq_loop]
            refine I.tryFitLoop_none 3 A₄ l1 0 5 h5_mem4 ?_ hlar_l1_0 (by simp [hl1_0])
            rw [hA4_0, hl1_0, hB0]
            have hsz : I.bundleSize ({5, 0, 2} : Finset (Fin 6)) = (1 - ε) + ε ^ 3 + 1 := by
              simp [BudgetInstance.bundleSize_eq_sum, hs0, hs2, hs5]; ring
            rw [show insert (5 : Fin 6) ({0, 2} : Finset (Fin 6)) = {5, 0, 2} from rfl, hsz]
            linarith)]
        exact I.tryBestItemLoop_zero A₄ l1 0 _ _)]
    have hrel0 : A₄.relabel (Equiv.swap (0 : Fin 2) (largestAtLevel l1 0)) = A₄ := by
      rw [hlar_l1_0, Equiv.swap_self]
      ext k g; simp [BundleAllocation.relabel]
    rw [hrel0, hlar_l1_0]
    dsimp only
    rw [show ((0 : Fin 2).val + 1 : ℕ) = 1 from rfl]
    -- Step 6 (fuel 2): active `{1}` receives item 4 at level `l1`
    rw [I.alg1Loop_step_some 2 ⟨A₄, l1, 1⟩ (by dsimp; omega) 1 4 A₅ l1
      (by
        refine hmin A₄ _ _ 1 (by rw [hact1]; simp) fun k hk hne => ?_
        rw [hact1, Finset.mem_singleton] at hk; exact absurd hk hne)
      (by
        have hc : (charity A₄).card = 2 := by rw [hC4]; decide
        rw [hc]
        refine I.tryBestItemLoop_step_some 1 A₄ A₅ l1 l1 1 (charity A₄) Finset.Subset.rfl
          ⟨4, by rw [hC4]; simp⟩ 4
          (hdens (charity A₄) _ 4 (by rw [hC4]; simp) fun g hg hne => by
            rw [hC4] at hg
            simp only [Finset.mem_insert, Finset.mem_singleton] at hg
            rcases hg with rfl | rfl
            · exact absurd rfl hne
            · exact Or.inr ⟨hd_45.symm, by decide⟩)
          h4_mem
          (by
            rw [I.tryFit_eq_loop]
            refine I.tryFitLoop_of_le 4 A₄ l1 1 4 h4_mem ?_
            rw [hA4_1, hl1_1, hB1]
            have hsz : I.bundleSize ({4, 1, 3} : Finset (Fin 6)) = (1 - ε) + ε + 2 := by
              simp [BudgetInstance.bundleSize_eq_sum, hs1, hs3, hs4]; ring
            rw [show insert (4 : Fin 6) ({1, 3} : Finset (Fin 6)) = {4, 1, 3} from rfl, hsz]
            linarith))]
    -- Step 7 (fuel 1): active `{1}` receives item 5 at level `l1`
    rw [I.alg1Loop_step_some 1 ⟨A₅, l1, 1⟩ (by dsimp; omega) 1 5 A₆ l1
      (by
        refine hmin A₅ _ _ 1 (by rw [hact1]; simp) fun k hk hne => ?_
        rw [hact1, Finset.mem_singleton] at hk; exact absurd hk hne)
      (by
        have hc : (charity A₅).card = 1 := by rw [hC5]; decide
        rw [hc]
        refine I.tryBestItemLoop_step_some 0 A₅ A₆ l1 l1 1 (charity A₅) Finset.Subset.rfl
          ⟨5, by rw [hC5]; simp⟩ 5
          (hdens (charity A₅) _ 5 (by rw [hC5]; simp) fun g hg hne => by
            rw [hC5, Finset.mem_singleton] at hg; exact absurd hg hne)
          h5_mem
          (by
            rw [I.tryFit_eq_loop]
            refine I.tryFitLoop_of_le 4 A₅ l1 1 5 h5_mem ?_
            rw [hA5_1, hl1_1, hB1]
            have hsz : I.bundleSize ({5, 1, 3, 4} : Finset (Fin 6)) =
                (1 - ε) + ε + 2 + (1 - ε) := by
              simp [BudgetInstance.bundleSize_eq_sum, hs1, hs3, hs4, hs5]; ring
            rw [show insert (5 : Fin 6) ({1, 3, 4} : Finset (Fin 6)) = {5, 1, 3, 4} from rfl, hsz]
            linarith))]
    -- Step 8 (fuel 0): charity empty, active `{1}` finalized, then fuel 0 returns `A₆`
    dsimp only
    rw [I.alg1Loop_step_none 0 ⟨A₆, l1, 1⟩ (by dsimp; omega) 1
      (by
        refine hmin A₆ _ _ 1 (by rw [hact1]; simp) fun k hk hne => ?_
        rw [hact1, Finset.mem_singleton] at hk; exact absurd hk hne)
      (by
        have hc : (charity A₆).card = 0 := by rw [hC6]; decide
        rw [hc]
        exact I.tryBestItemLoop_zero A₆ l1 1 _ _)]
    rw [I.alg1Loop_zero]
    rw [hlar_l1_1, Equiv.swap_self]
    ext k g; simp [BundleAllocation.relabel]
  rw [I.computeHalfEF1_eq_of_pos (by omega)]
  change (I.alg1Loop 8 ⟨A₀, l0, 0⟩).ret.alloc.bundle 0 = {0, 2} ∧
    (I.alg1Loop 8 ⟨A₀, l0, 0⟩).ret.alloc.bundle 1 = {1, 3, 4, 5}
  rw [hrun]
  exact ⟨hA6_0, hA6_1⟩

/-- **Section 4.3 Tightness of Analysis**:
For every `α > 1 / 2`, there exists a monotone-budget 2-agent, 6-item instance on which
Algorithm 1 (`BudgetInstance.computeHalfEF1`) fails to produce an `α`-EF1 allocation. -/
theorem computeHalfEF1_approx_tight {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {α : R} (hα : (1 / 2 : R) < α) :
    ∃ I : BudgetInstance 2 6 R,
      Monotone I.budget ∧ ¬ I.IsAlphaEF1 α I.computeHalfEF1 := by
  let ε : R := min (1 / 20) ((2 * α - 1) / (2 * (1 + 6 * α)))
  have hε0 : 0 < ε := lt_min (by norm_num) (div_pos (by linarith) (by linarith))
  have hε_sm : ε < 1 / 10 := (min_le_left _ _).trans_lt (by norm_num)
  have hε_α : ε ≤ (2 * α - 1) / (2 * (1 + 6 * α)) := min_le_right _ _
  let I := tightApproxInstance ε hε0 (by linarith)
  have hmono : Monotone I.budget := by
    intro a b hab
    have ha : a = 0 ∨ a = 1 := by fin_cases a <;> simp
    have hb : b = 0 ∨ b = 1 := by fin_cases b <;> simp
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact le_rfl
    · dsimp [I, tightApproxInstance]; linarith
    · exact absurd hab (by decide)
    · exact le_rfl
  refine ⟨I, hmono, fun hEF1 => ?_⟩
  obtain ⟨hX0, hX1⟩ := computeHalfEF1_tightApprox hε0 hε_sm
  let T : Finset (Fin 6) := {1, 4, 5}
  have hTsub : T ⊆ bundlePlus I.computeHalfEF1 (some 1) := by
    rw [bundlePlus_some, hX1]
    intro x hx
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    rcases hx with rfl | rfl | rfl <;> simp
  have hsT : I.bundleSize T ≤ I.budget 0 := by
    have hsum : I.bundleSize T = ε + (1 - ε) + (1 - ε) := by
      simp [T, I, tightApproxInstance, BudgetInstance.bundleSize_eq_sum]; ring
    rw [hsum]
    dsimp [I, tightApproxInstance]
    linarith
  obtain ⟨e, heT, hle⟩ := hEF1 0 (some 1) (by decide) T hTsub hsT ⟨1, by simp [T]⟩
  rw [hX0] at hle
  have hvX0 : I.bundleVal ({0, 2} : Finset (Fin 6)) = 1 + ε := by
    simp [I, tightApproxInstance, BudgetInstance.bundleVal_eq_sum]; ring
  rw [hvX0] at hle
  have hkey : 1 + ε < α * (2 - 6 * ε) := by
    have hmul : (1 + 6 * α) * ε ≤ (2 * α - 1) / 2 := by
      have h1 : (1 + 6 * α) * ε ≤ (1 + 6 * α) * ((2 * α - 1) / (2 * (1 + 6 * α))) :=
        mul_le_mul_of_nonneg_left hε_α (by linarith)
      have h2 : (1 + 6 * α) * ((2 * α - 1) / (2 * (1 + 6 * α))) = (2 * α - 1) / 2 := by
        field_simp [(show (1 + 6 * α : R) ≠ 0 by linarith)]
      linarith
    linarith
  simp only [T, Finset.mem_insert, Finset.mem_singleton] at heT
  rcases heT with rfl | rfl | rfl
  · have her : T.erase 1 = {4, 5} := by decide
    rw [her] at hle
    have hv : I.bundleVal ({4, 5} : Finset (Fin 6)) = 2 - 6 * ε := by
      simp [I, tightApproxInstance, BudgetInstance.bundleVal_eq_sum]; ring
    rw [hv] at hle
    linarith
  · have her : T.erase 4 = {1, 5} := by decide
    rw [her] at hle
    have hv : I.bundleVal ({1, 5} : Finset (Fin 6)) = 2 - 3 * ε := by
      simp [I, tightApproxInstance, BudgetInstance.bundleVal_eq_sum]; ring
    rw [hv] at hle
    nlinarith
  · have her : T.erase 5 = {1, 4} := by decide
    rw [her] at hle
    have hv : I.bundleVal ({1, 4} : Finset (Fin 6)) = 2 - 3 * ε := by
      simp [I, tightApproxInstance, BudgetInstance.bundleVal_eq_sum]; ring
    rw [hv] at hle
    nlinarith

/-! ### Non-Degenerate Joint-Hypothesis Non-Vacuity Witnesses -/

/-- Non-degenerate 3-agent, 5-item witness with distinct unsorted budgets `B = (12, 6, 9)` and
large-budget ratio `κ = 3`, jointly instantiating Theorems 4.4 and 6.1. -/
theorem witness_thm44_thm61 :
    ∃ (I : BudgetInstance 3 5 ℚ),
      I.IsBudgetFeasible I.computeHalfEF1General ∧
      I.IsAlphaEF1 (1 / 2) I.computeHalfEF1General ∧
      I.IsAlphaEF1 (1 - 1 / 3) I.computeHalfEF1General := by
  let I : BudgetInstance 3 5 ℚ :=
    { size := ![1, 2, 1, 2, 1]
      value := ![5, 8, 3, 7, 4]
      budget := ![12, 6, 9]
      size_pos g := by fin_cases g <;> norm_num
      value_nonneg g := by fin_cases g <;> norm_num
      budget_pos i := by fin_cases i <;> norm_num }
  have h44 := I.computeHalfEF1General_isHalfEF1
  have h61 := I.computeHalfEF1General_isAlmostEF1 (κ := 3) (by norm_num) (fun i g => by
    fin_cases i <;> fin_cases g <;> norm_num [I])
  exact ⟨I, h44.1, h44.2.1, h61.2.1⟩

/-- Non-degenerate 3-agent, 5-item identical-budget witness (`B = (5, 5, 5)`), jointly
instantiating Theorem 5.1 (`BudgetInstance.uniformBudgetAlg_isEF1`). -/
theorem witness_thm51 :
    ∃ (I : BudgetInstance 3 5 ℚ),
      I.IsBudgetFeasible (I.uniformBudgetAlg 5) ∧ I.IsEF1 (I.uniformBudgetAlg 5) := by
  let I : BudgetInstance 3 5 ℚ :=
    { size := ![1, 2, 3, 2, 1]
      value := ![4, 7, 9, 5, 2]
      budget := ![5, 5, 5]
      size_pos g := by fin_cases g <;> norm_num
      value_nonneg g := by fin_cases g <;> norm_num
      budget_pos i := by fin_cases i <;> norm_num }
  have h51 := I.uniformBudgetAlg_isEF1 (C := 5) (fun i => by fin_cases i <;> rfl)
  exact ⟨I, h51.1, h51.2.1⟩

/-- Non-degenerate 2-agent, 4-item witness (`twoAgentsCounterexample`, `B = (9, 12)`), jointly
instantiating Theorem 5.2 (`BudgetInstance.twoAgentsAlg_isEF1`) on the exact instance where
literal Algorithm 4 fails. -/
theorem witness_thm52 :
    twoAgentsCounterexample.IsBudgetFeasible twoAgentsCounterexample.twoAgentsAlg ∧
      twoAgentsCounterexample.IsEF1 twoAgentsCounterexample.twoAgentsAlg := by
  have h52 := twoAgentsCounterexample.twoAgentsAlg_isEF1 twoAgentsLiteralAlg_not_ef1.1
  exact ⟨h52.1, h52.2.1⟩

/-- Non-degenerate 2-agent, 4-item large-budget `ℝ` witness (`B = (625, 625)`, `κ = 625`,
`1 - 4 · κ^(-1/4) = 1/5 > 0`) with an explicit positive full-product NSW maximizer `A`
(`X₁ = {0, 1}`, `X₂ = {2, 3}`, `fullNashProduct A = 4`), jointly instantiating Theorem 6.2
(`isBudgetMaxNashWelfare_isAlmostEF1` and `fullNashProduct_max_isAlmostEF1`). -/
theorem witness_thm62 :
    ∃ (I : BudgetInstance 2 4 ℝ) (A : BundleAllocation 2 4),
      I.IsBudgetMaxNashWelfare A ∧
      0 < I.fullNashProduct A ∧
      (1 / 5 : ℝ) = 1 - 4 * (625 : ℝ) ^ (-(1 / 4 : ℝ)) ∧
      I.IsAlphaEF1 (1 - 4 * (625 : ℝ) ^ (-(1 / 4 : ℝ))) A := by
  let I : BudgetInstance 2 4 ℝ :=
    { size := fun _ => 1
      value := fun _ => 1
      budget := fun _ => 625
      size_pos _ := by norm_num
      value_nonneg _ := by norm_num
      budget_pos _ := by norm_num }
  let A : BundleAllocation 2 4 :=
    { bundle := fun i => if i = 0 then {0, 1} else {2, 3}
      pairwiseDisjoint := fun x y hxy => by
        have hx : x = 0 ∨ x = 1 := by fin_cases x <;> simp
        have hy : y = 0 ∨ y = 1 := by fin_cases y <;> simp
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · exact absurd rfl hxy
        · decide
        · decide
        · exact absurd rfl hxy }
  have hfeasA : I.IsBudgetFeasible A := fun i => by
    have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    rcases hi with rfl | rfl <;> simp [A, I, BudgetInstance.bundleSize_eq_sum] <;> norm_num
  have hnpA : I.fullNashProduct A = 4 := by
    simp [BudgetInstance.fullNashProduct_eq_prod, Fin.prod_univ_two, A, I,
      BudgetInstance.bundleVal_eq_sum]
    norm_num
  have hmax : ∀ B : BundleAllocation 2 4, I.IsBudgetFeasible B →
      I.fullNashProduct B ≤ I.fullNashProduct A := fun B _ => by
    rw [hnpA]
    simp only [BudgetInstance.fullNashProduct_eq_prod, Fin.prod_univ_two]
    have hdisj : Disjoint (B.bundle 0) (B.bundle 1) := B.pairwiseDisjoint (by decide)
    have hsum_card : (B.bundle 0).card + (B.bundle 1).card ≤ 4 := by
      rw [← Finset.card_union_of_disjoint hdisj]
      exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin 4)
    have hv : ∀ S : Finset (Fin 4), I.bundleVal S = (S.card : ℝ) := fun S => by
      simp [I, BudgetInstance.bundleVal_eq_sum]
    rw [hv, hv]
    have hsum_r : ((B.bundle 0).card : ℝ) + ((B.bundle 1).card : ℝ) ≤ 4 := by
      exact_mod_cast hsum_card
    nlinarith [sq_nonneg (((B.bundle 0).card : ℝ) - ((B.bundle 1).card : ℝ))]
  have hMNW : I.IsBudgetMaxNashWelfare A :=
    I.isBudgetMaxNashWelfare_of_pos_fullNashProduct hfeasA (by rw [hnpA]; norm_num) hmax
  have hbound : ∀ (i : Fin 2) (g : Fin 4), I.size g ≤ I.budget i / (625 : ℝ) := fun _ _ => by
    simp [I]
  have h625 : (625 : ℝ) ^ (-(1 / 4 : ℝ)) = 1 / 5 := by
    have h54 : (625 : ℝ) = (5 : ℝ) ^ (4 : ℝ) := by norm_num
    rw [h54, ← Real.rpow_mul (by norm_num)]
    norm_num
  refine ⟨I, A, hMNW, by rw [hnpA]; norm_num, by rw [h625]; norm_num,
    I.fullNashProduct_max_isAlmostEF1 (κ := 625) (by norm_num) hbound hfeasA
      (by rw [hnpA]; norm_num) hmax⟩

end Papers.arxiv_2106_14446
