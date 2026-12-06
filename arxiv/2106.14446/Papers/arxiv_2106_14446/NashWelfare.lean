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

public import CslibFrontier.GameTheory.FairDivision.Indivisible.NashWelfare
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2106_14446.Defs
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Maximum Nash Social Welfare in the Large Budget Setting

This module formalizes Section 6.2 (`Nash Social Welfare`) of Jiarui Gan, Bo Li, and Xiaowei Wu,
*"Approximately Envy-Free Budget-Feasible Allocation"* (`arXiv:2106.14446`).

Building directly on `Cslib.GameTheory.FairDivision.Indivisible.AdditiveValuation.posAgents` and
`nashProduct` from `CslibFrontier`, we define budget-feasible Maximum Nash Social Welfare
(`BudgetInstance.IsBudgetMaxNashWelfare`), prove its unconditional existence
(`BudgetInstance.exists_isBudgetMaxNashWelfare`), formalize Claims 6.1
and 6.2, and prove Theorem 6.2
unconditionally under standard Lean axioms for all `κ > 0`:
every budget-feasible NSW-maximizing allocation is `(1 - 4 · κ ^ (-1/4))`-EF1.

## Main definitions

* `Papers.arxiv_2106_14446.BudgetInstance.posAgents`, `.nashProduct`, `.fullNashProduct`:
  positive-utility agent set, Nash product over positive agents (via `CslibFrontier`), and full
  Nash product `∏_{i ∈ N} v(X_i)`.
* `Papers.arxiv_2106_14446.BudgetInstance.IsBudgetMaxNashWelfare`: two-stage lexicographic
  budget-feasible Maximum Nash Social Welfare optimality.
* `Papers.arxiv_2106_14446.BudgetInstance.minValRemoval`: inclusion-minimal minimum-value
  removal subset `Δ(Y) ⊆ X₁` freeing budget for `Y`.

## Main results

* `Papers.arxiv_2106_14446.BudgetInstance.exists_isBudgetMaxNashWelfare`: every budget-feasible
  instance admits an NSW-maximizing allocation.
* `Papers.arxiv_2106_14446.BudgetInstance.minValRemoval_single_val_ge`:
  Claim 6.1.
* `Papers.arxiv_2106_14446.BudgetInstance.exists_minimal_subset_threshold`:
  Claim 6.2.
* `Papers.arxiv_2106_14446.BudgetInstance.isBudgetMaxNashWelfare_isAlmostEF1`,
  `.fullNashProduct_max_isAlmostEF1`:
  Theorem 6.2: every NSW-maximizing allocation is
  `(1 - 4 · κ ^ (-1/4))`-EF1.
-/

public section

namespace Papers.arxiv_2106_14446

open Cslib.GameTheory.FairDivision.Indivisible

namespace BudgetInstance

section BudgetMNW

variable {n m : ℕ} {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Set of agents receiving strictly positive value under `A` (reusing `CslibFrontier`). -/
@[expose] def posAgents (I : BudgetInstance n m R) (A : BundleAllocation n m) : Finset (Fin n) :=
  I.toAdditiveValuation.posAgents A

/-- Nash product over all agents receiving strictly positive value under `A` (reusing
`CslibFrontier`). -/
@[expose] def nashProduct (I : BudgetInstance n m R) (A : BundleAllocation n m) : R :=
  I.toAdditiveValuation.nashProduct A

/-- Literal full Nash product `∏_{i ∈ N} v(X_i)` (`arXiv:2106.14446`, Section 6.2). -/
@[expose] def fullNashProduct (I : BudgetInstance n m R) (A : BundleAllocation n m) : R :=
  ∏ i : Fin n, I.bundleVal (A.bundle i)

theorem fullNashProduct_eq_prod (I : BudgetInstance n m R) (A : BundleAllocation n m) :
    I.fullNashProduct A = ∏ i : Fin n, I.bundleVal (A.bundle i) := rfl

theorem mem_posAgents_iff (I : BudgetInstance n m R) {A : BundleAllocation n m} {i : Fin n} :
    i ∈ I.posAgents A ↔ 0 < I.bundleVal (A.bundle i) := by
  rw [posAgents, I.toAdditiveValuation.mem_posAgents, I.toAdditiveValuation_bundleVal]

theorem nashProduct_eq_fullNashProduct (I : BudgetInstance n m R) {A : BundleAllocation n m}
    (hpos : ∀ i : Fin n, 0 < I.bundleVal (A.bundle i)) :
    I.nashProduct A = I.fullNashProduct A := by
  simp only [nashProduct, fullNashProduct]
  simpa only [toAdditiveValuation_bundleVal] using
    I.toAdditiveValuation.nashProduct_eq_prod_univ (A := A) fun i => by
      simpa only [toAdditiveValuation_bundleVal] using hpos i

/-- Two-stage lexicographic budget-feasible Maximum Nash Social Welfare optimality (extending
`CslibFrontier`'s `AdditiveValuation.IsMaxNashWelfare` to budget-feasible partial allocations):
`A` is budget-feasible, maximizes `(I.posAgents A).card` among budget-feasible allocations, and
subject to maximum positive-agent count maximizes `I.nashProduct A`. -/
@[expose] def IsBudgetMaxNashWelfare (I : BudgetInstance n m R) (A : BundleAllocation n m) : Prop :=
  I.IsBudgetFeasible A ∧
    (∀ B : BundleAllocation n m, I.IsBudgetFeasible B →
      (I.posAgents B).card ≤ (I.posAgents A).card) ∧
    (∀ B : BundleAllocation n m, I.IsBudgetFeasible B →
      (I.posAgents B).card = (I.posAgents A).card → I.nashProduct B ≤ I.nashProduct A)

/-- Any budget-feasible allocation with strictly positive full Nash product `∏_i v(X_i) > 0` that
maximizes `fullNashProduct` among all budget-feasible allocations is `IsBudgetMaxNashWelfare`. -/
theorem isBudgetMaxNashWelfare_of_pos_fullNashProduct (I : BudgetInstance n m R)
    {A : BundleAllocation n m} (hfeas : I.IsBudgetFeasible A)
    (hpos : 0 < I.fullNashProduct A)
    (hmax : ∀ B : BundleAllocation n m, I.IsBudgetFeasible B →
      I.fullNashProduct B ≤ I.fullNashProduct A) :
    I.IsBudgetMaxNashWelfare A := by
  have hall_pos : ∀ i : Fin n, 0 < I.bundleVal (A.bundle i) := by
    intro i
    by_contra hle
    push Not at hle
    have hzero : I.bundleVal (A.bundle i) = 0 := le_antisymm hle (I.bundleVal_nonneg _)
    have hprod0 : I.fullNashProduct A = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) hzero
    linarith
  have hposA : I.posAgents A = Finset.univ := Finset.ext fun i => by
    simp [I.mem_posAgents_iff, hall_pos i]
  refine ⟨hfeas, fun B _ => ?_, fun B hB hcard => ?_⟩
  · rw [hposA]
    exact Finset.card_le_univ _
  · have hposB : I.posAgents B = Finset.univ := Finset.eq_univ_of_card _ (by
      rw [hcard, hposA, Finset.card_univ])
    have hallB : ∀ i : Fin n, 0 < I.bundleVal (B.bundle i) := fun i =>
      (I.mem_posAgents_iff).1 (hposB ▸ Finset.mem_univ i)
    rw [I.nashProduct_eq_fullNashProduct hallB, I.nashProduct_eq_fullNashProduct hall_pos]
    exact hmax B hB

/-- Whenever an instance admits a budget-feasible allocation with strictly positive full Nash
product, `IsBudgetMaxNashWelfare` coincides exactly with maximizing `fullNashProduct`. -/
theorem isBudgetMaxNashWelfare_iff_fullNashProduct_of_exists_pos (I : BudgetInstance n m R)
    (hexpos : ∃ B : BundleAllocation n m, I.IsBudgetFeasible B ∧ 0 < I.fullNashProduct B)
    (A : BundleAllocation n m) :
    I.IsBudgetMaxNashWelfare A ↔
      I.IsBudgetFeasible A ∧
        ∀ B : BundleAllocation n m, I.IsBudgetFeasible B →
          I.fullNashProduct B ≤ I.fullNashProduct A := by
  obtain ⟨B₀, hB₀feas, hB₀pos⟩ := hexpos
  have hallB₀ : ∀ i : Fin n, 0 < I.bundleVal (B₀.bundle i) := fun i => by
    by_contra hle; push Not at hle
    have h0 : I.fullNashProduct B₀ = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (le_antisymm hle (I.bundleVal_nonneg _))
    linarith
  have hposB₀ : I.posAgents B₀ = Finset.univ :=
    Finset.ext fun i => by simp [I.mem_posAgents_iff, hallB₀ i]
  constructor
  · rintro ⟨hfeasA, hmaxCard, hmaxProd⟩
    have hcard_ge : n ≤ (I.posAgents A).card := by
      have h := hmaxCard B₀ hB₀feas
      simpa only [hposB₀, Finset.card_univ, Fintype.card_fin] using h
    have hposA : I.posAgents A = Finset.univ :=
      Finset.eq_univ_of_card _
        (le_antisymm (Finset.card_le_univ _) (by simpa only [Fintype.card_fin] using hcard_ge))
    have hallA : ∀ i : Fin n, 0 < I.bundleVal (A.bundle i) :=
      fun i => (I.mem_posAgents_iff).1 (hposA ▸ Finset.mem_univ i)
    refine ⟨hfeasA, fun B hB => ?_⟩
    by_cases hallB : ∀ i : Fin n, 0 < I.bundleVal (B.bundle i)
    · have hposB : I.posAgents B = Finset.univ :=
        Finset.ext fun i => by simp [I.mem_posAgents_iff, hallB i]
      rw [← I.nashProduct_eq_fullNashProduct hallB, ← I.nashProduct_eq_fullNashProduct hallA]
      exact hmaxProd B hB (by rw [hposB, hposA])
    · push Not at hallB
      obtain ⟨i, hi⟩ := hallB
      have hB0 : I.fullNashProduct B = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (le_antisymm hi (I.bundleVal_nonneg _))
      rw [hB0, fullNashProduct]
      exact Finset.prod_nonneg fun k _ => I.bundleVal_nonneg _
  · rintro ⟨hfeasA, hmax⟩
    exact I.isBudgetMaxNashWelfare_of_pos_fullNashProduct hfeasA
      (hB₀pos.trans_le (hmax B₀ hB₀feas)) hmax

/-- Helper constructing a `BundleAllocation n m` from a function `f : Fin m → Fin (n + 1)` where
value `n` denotes the charity. -/
private def ofExtendedAssignment (f : Fin m → Fin (n + 1)) : BundleAllocation n m where
  bundle i := Finset.univ.filter fun g => f g = Fin.castSucc i
  pairwiseDisjoint _ _ hxy := Finset.disjoint_left.2 fun _ hgx hgy =>
    hxy (Fin.castSucc_injective n
      ((Finset.mem_filter.1 hgx).2.symm.trans (Finset.mem_filter.1 hgy).2))

/-- Finite enumeration of all (possibly partial) `BundleAllocation n m` values. -/
private def allPartialAllocations (n m : ℕ) : Finset (BundleAllocation n m) :=
  ((BundleAllocation.allAssignments (n + 1) m).map ofExtendedAssignment).toFinset

private theorem mem_allPartialAllocations (A : BundleAllocation n m) :
    A ∈ allPartialAllocations n m := by
  rw [allPartialAllocations, List.mem_toFinset, List.mem_map]
  let f : Fin m → Fin (n + 1) := fun g =>
    if h : (Finset.univ.filter fun i : Fin n => g ∈ A.bundle i).Nonempty then
      Fin.castSucc ((Finset.univ.filter fun i : Fin n => g ∈ A.bundle i).min' h)
    else
      Fin.last n
  refine ⟨f, BundleAllocation.mem_allAssignments f, BundleAllocation.ext (funext fun i => ?_)⟩
  ext g
  simp only [ofExtendedAssignment, Finset.mem_filter, Finset.mem_univ, true_and, f]
  split_ifs with hne
  · have hmem := (Finset.mem_filter.1
      ((Finset.univ.filter fun j : Fin n => g ∈ A.bundle j).min'_mem hne)).2
    constructor
    · intro hEq
      have hi := Fin.castSucc_injective n hEq
      exact hi ▸ hmem
    · intro hgi
      exact congrArg Fin.castSucc (A.eq_of_mem_bundle hmem hgi)
  · constructor
    · intro hEq
      exact absurd hEq (Fin.castSucc_ne_last i).symm
    · intro hgi
      exact absurd ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, hgi⟩⟩ hne

/-- **Existence of budget-feasible Maximum Nash Social Welfare allocations**: every instance
admits a budget-feasible allocation maximizing `(posAgents.card, nashProduct)` lexicographically. -/
theorem exists_isBudgetMaxNashWelfare (I : BudgetInstance n m R) :
    ∃ A : BundleAllocation n m, I.IsBudgetMaxNashWelfare A := by
  classical
  let feas := (allPartialAllocations n m).filter fun B => I.IsBudgetFeasible B
  have hfeas_ne : feas.Nonempty :=
    ⟨BundleAllocation.empty, Finset.mem_filter.2
      ⟨mem_allPartialAllocations _, I.isBudgetFeasible_empty⟩⟩
  let maxCard := (feas.image fun B => (I.posAgents B).card).max' (hfeas_ne.image _)
  let topCard := feas.filter fun B => (I.posAgents B).card = maxCard
  have htop_ne : topCard.Nonempty := by
    obtain ⟨B, hB, hBc⟩ := Finset.mem_image.1
      ((feas.image fun B => (I.posAgents B).card).max'_mem (hfeas_ne.image _))
    exact ⟨B, Finset.mem_filter.2 ⟨hB, hBc⟩⟩
  let maxProd := (topCard.image I.nashProduct).max' (htop_ne.image _)
  obtain ⟨A, hAtop, hAprod⟩ := Finset.mem_image.1
    ((topCard.image I.nashProduct).max'_mem (htop_ne.image _))
  have hAfeas : I.IsBudgetFeasible A := (Finset.mem_filter.1 (Finset.mem_filter.1 hAtop).1).2
  have hAcard : (I.posAgents A).card = maxCard := (Finset.mem_filter.1 hAtop).2
  refine ⟨A, hAfeas, fun B hB => ?_, fun B hB hBcard => ?_⟩
  · rw [hAcard]
    exact Finset.le_max' _ _ (Finset.mem_image_of_mem (fun B => (I.posAgents B).card)
      (Finset.mem_filter.2 ⟨mem_allPartialAllocations B, hB⟩))
  · rw [hAprod]
    exact Finset.le_max' _ _ (Finset.mem_image_of_mem I.nashProduct
      (Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨mem_allPartialAllocations B, hB⟩,
        hBcard.trans hAcard⟩))

/-! ### Allocation Modification Helpers -/

/-- Replace agent `i`'s bundle in `A` with `S`, given disjointness from all other agents. -/
private def replaceOne (A : BundleAllocation n m) (i : Fin n) (S : Finset (Fin m))
    (hdisj : ∀ k : Fin n, k ≠ i → Disjoint S (A.bundle k)) : BundleAllocation n m where
  bundle k := if k = i then S else A.bundle k
  pairwiseDisjoint x y hxy := by
    dsimp only
    by_cases hxi : x = i <;> by_cases hyi : y = i
    · exact absurd (hxi.trans hyi.symm) hxy
    · rw [ite_eq_left hxi, ite_eq_right hyi]; exact hdisj y hyi
    · rw [ite_eq_right hxi, ite_eq_left hyi]; exact (hdisj x hxi).symm
    · rw [ite_eq_right hxi, ite_eq_right hyi]; exact A.pairwiseDisjoint hxy

/-- Replace two distinct agents `i ≠ j`'s bundles in `A` with `Si, Sj`. -/
private def replaceTwo (A : BundleAllocation n m) {i j : Fin n} (_hij : i ≠ j)
    (Si Sj : Finset (Fin m)) (hdisj_ij : Disjoint Si Sj)
    (hdisj_i : ∀ k : Fin n, k ≠ i → k ≠ j → Disjoint Si (A.bundle k))
    (hdisj_j : ∀ k : Fin n, k ≠ i → k ≠ j → Disjoint Sj (A.bundle k)) :
    BundleAllocation n m where
  bundle k := if k = i then Si else if k = j then Sj else A.bundle k
  pairwiseDisjoint x y hxy := by
    dsimp only
    by_cases hxi : x = i
    · rw [ite_eq_left hxi, ite_eq_right (fun hyi => hxy (hxi.trans hyi.symm))]
      by_cases hyj : y = j
      · rw [ite_eq_left hyj]; exact hdisj_ij
      · rw [ite_eq_right hyj]; exact hdisj_i y (fun hyi => hxy (hxi.trans hyi.symm)) hyj
    · rw [ite_eq_right hxi]
      by_cases hyi : y = i
      · rw [ite_eq_left hyi]
        by_cases hxj : x = j
        · rw [ite_eq_left hxj]; exact hdisj_ij.symm
        · rw [ite_eq_right hxj]; exact (hdisj_i x hxi hxj).symm
      · rw [ite_eq_right hyi]
        by_cases hxj : x = j <;> by_cases hyj : y = j
        · exact absurd (hxj.trans hyj.symm) hxy
        · rw [ite_eq_left hxj, ite_eq_right hyj]; exact hdisj_j y hyi hyj
        · rw [ite_eq_right hxj, ite_eq_left hyj]; exact (hdisj_j x hxi hxj).symm
        · rw [ite_eq_right hxj, ite_eq_right hyj]; exact A.pairwiseDisjoint hxy

private theorem nashProduct_lt_of_pair_lt (I : BudgetInstance n m R)
    {A B : BundleAllocation n m} {i j : Fin n} (hij : i ≠ j)
    (hi : i ∈ I.posAgents A) (hj : j ∈ I.posAgents A)
    (hpos_eq : I.posAgents B = I.posAgents A)
    (hother : ∀ k : Fin n, k ≠ i → k ≠ j → B.bundle k = A.bundle k)
    (hpair : I.bundleVal (A.bundle i) * I.bundleVal (A.bundle j) <
      I.bundleVal (B.bundle i) * I.bundleVal (B.bundle j)) :
    I.nashProduct A < I.nashProduct B := by
  set S := I.posAgents A
  have hj_er : j ∈ S.erase i := Finset.mem_erase.2 ⟨hij.symm, hj⟩
  have hexp : ∀ (C : BundleAllocation n m), I.posAgents C = S →
      I.nashProduct C = (I.bundleVal (C.bundle i) * I.bundleVal (C.bundle j)) *
        ∏ k ∈ (S.erase i).erase j, I.bundleVal (C.bundle k) := fun C hC => by
    have hnp : I.nashProduct C = ∏ k ∈ I.posAgents C, I.bundleVal (C.bundle k) := by
      simp only [nashProduct, AdditiveValuation.nashProduct, posAgents,
        toAdditiveValuation_bundleVal]
    rw [hnp, hC, ← Finset.mul_prod_erase S _ hi, ← Finset.mul_prod_erase (S.erase i) _ hj_er,
      mul_assoc]
  have hrest : ∏ k ∈ (S.erase i).erase j, I.bundleVal (B.bundle k) =
      ∏ k ∈ (S.erase i).erase j, I.bundleVal (A.bundle k) :=
    Finset.prod_congr rfl fun k hk => by
      rw [hother k (Finset.mem_erase.1 (Finset.mem_erase.1 hk).2).1 (Finset.mem_erase.1 hk).1]
  rw [hexp A rfl, hexp B hpos_eq, hrest]
  exact mul_lt_mul_of_pos_right hpair
    (Finset.prod_pos fun k hk =>
      (I.mem_posAgents_iff).1 (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hk)))

/-! ### Minimum-Value Removal Subset `Δ(Y)` and Claims 6.1 & 6.2 -/

/-- Candidate subsets `Δ ⊆ X₁` freeing enough budget for size `sY` within budget `B₁`. -/
private def removalCands (I : BudgetInstance n m R) (X₁ : Finset (Fin m)) (B₁ sY : R) :
    Finset (Finset (Fin m)) :=
  X₁.powerset.filter fun Δ => I.bundleSize (X₁ \ Δ) ≤ B₁ - sY

private theorem removalCands_nonempty (I : BudgetInstance n m R) (X₁ : Finset (Fin m))
    {B₁ sY : R} (hfit : sY ≤ B₁) : (I.removalCands X₁ B₁ sY).Nonempty :=
  ⟨X₁, Finset.mem_filter.2 ⟨Finset.mem_powerset.2 Finset.Subset.rfl, by
    rw [Finset.sdiff_self, bundleSize_empty]; linarith⟩⟩

/-- Inclusion-minimal minimum-value removal subset `Δ(Y) ⊆ X₁` with `s(X₁ \ Δ) ≤ B₁ - sY`
(`arXiv:2106.14446`, Section 6.2, minimizing `(v(Δ), Δ.card)` lexicographically). -/
noncomputable def minValRemoval (I : BudgetInstance n m R) (X₁ : Finset (Fin m)) (B₁ sY : R)
    (hfit : sY ≤ B₁) : Finset (Fin m) := by
  let cands := I.removalCands X₁ B₁ sY
  have hcne : cands.Nonempty := I.removalCands_nonempty X₁ hfit
  let minV := (cands.image I.bundleVal).min' (hcne.image _)
  let minVCands := cands.filter fun Δ => I.bundleVal Δ = minV
  have hmv_ne : minVCands.Nonempty := by
    obtain ⟨Δ, hΔ, hΔv⟩ := Finset.mem_image.1 ((cands.image I.bundleVal).min'_mem (hcne.image _))
    exact ⟨Δ, Finset.mem_filter.2 ⟨hΔ, hΔv⟩⟩
  let minC := (minVCands.image Finset.card).min' (hmv_ne.image _)
  have hmc_ne : (minVCands.filter fun Δ => Δ.card = minC).Nonempty := by
    obtain ⟨Δ, hΔ, hΔc⟩ := Finset.mem_image.1
      ((minVCands.image Finset.card).min'_mem (hmv_ne.image _))
    exact ⟨Δ, Finset.mem_filter.2 ⟨hΔ, hΔc⟩⟩
  exact Classical.choose hmc_ne

private theorem minValRemoval_spec (I : BudgetInstance n m R) (X₁ : Finset (Fin m)) {B₁ sY : R}
    (hfit : sY ≤ B₁) :
    let Δ := I.minValRemoval X₁ B₁ sY hfit
    Δ ⊆ X₁ ∧
    I.bundleSize (X₁ \ Δ) ≤ B₁ - sY ∧
    (∀ Δ' : Finset (Fin m), Δ' ⊆ X₁ → I.bundleSize (X₁ \ Δ') ≤ B₁ - sY →
      I.bundleVal Δ ≤ I.bundleVal Δ') ∧
    (∀ Δ' : Finset (Fin m), Δ' ⊆ X₁ → I.bundleSize (X₁ \ Δ') ≤ B₁ - sY →
      I.bundleVal Δ' = I.bundleVal Δ → Δ.card ≤ Δ'.card) := by
  classical
  dsimp only [minValRemoval]
  set cands := I.removalCands X₁ B₁ sY
  have hcne : cands.Nonempty := I.removalCands_nonempty X₁ hfit
  set minV := (cands.image I.bundleVal).min' (hcne.image _)
  set minVCands := cands.filter fun Δ => I.bundleVal Δ = minV
  have hmv_ne : minVCands.Nonempty := by
    obtain ⟨Δ, hΔ, hΔv⟩ := Finset.mem_image.1 ((cands.image I.bundleVal).min'_mem (hcne.image _))
    exact ⟨Δ, Finset.mem_filter.2 ⟨hΔ, hΔv⟩⟩
  set minC := (minVCands.image Finset.card).min' (hmv_ne.image _)
  have hmc_ne : (minVCands.filter fun Δ => Δ.card = minC).Nonempty := by
    obtain ⟨Δ, hΔ, hΔc⟩ := Finset.mem_image.1
      ((minVCands.image Finset.card).min'_mem (hmv_ne.image _))
    exact ⟨Δ, Finset.mem_filter.2 ⟨hΔ, hΔc⟩⟩
  have hch := Classical.choose_spec hmc_ne
  set Δ := Classical.choose hmc_ne
  have hΔ_mv : Δ ∈ minVCands := (Finset.mem_filter.1 hch).1
  have hΔ_card : Δ.card = minC := (Finset.mem_filter.1 hch).2
  have hΔ_cand : Δ ∈ cands := (Finset.mem_filter.1 hΔ_mv).1
  have hΔ_val : I.bundleVal Δ = minV := (Finset.mem_filter.1 hΔ_mv).2
  have hΔ_sub : Δ ⊆ X₁ := Finset.mem_powerset.1 (Finset.mem_filter.1 hΔ_cand).1
  have hΔ_sz : I.bundleSize (X₁ \ Δ) ≤ B₁ - sY := (Finset.mem_filter.1 hΔ_cand).2
  refine ⟨hΔ_sub, hΔ_sz, fun Δ' hsub' hsz' => ?_, fun Δ' hsub' hsz' hveq => ?_⟩
  · rw [hΔ_val]
    exact Finset.min'_le _ _ (Finset.mem_image_of_mem _
      (Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hsub', hsz'⟩))
  · rw [hΔ_card]
    have hmem' : Δ' ∈ minVCands := Finset.mem_filter.2
      ⟨Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hsub', hsz'⟩, hveq.trans hΔ_val⟩
    exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hmem')

/-- Size upper bound on `Δ(Y)` (Line 983 of `main.tex`): `s(Δ(Y)) ≤ sY + ε` whenever
`s(X₁) ≤ B₁` and every item in `X₁` has size at most `ε`. -/
theorem minValRemoval_size_le (I : BudgetInstance n m R) {X₁ : Finset (Fin m)} {B₁ sY ε : R}
    (hfit : sY ≤ B₁) (hsX₁ : I.bundleSize X₁ ≤ B₁) (hsY : 0 ≤ sY) (hε0 : 0 ≤ ε)
    (hε : ∀ x ∈ X₁, I.size x ≤ ε) :
    I.bundleSize (I.minValRemoval X₁ B₁ sY hfit) ≤ sY + ε := by
  obtain ⟨hsub, _, hminV, hminC⟩ := I.minValRemoval_spec X₁ hfit
  set Δ := I.minValRemoval X₁ B₁ sY hfit
  by_contra hgt
  push Not at hgt
  rcases Δ.eq_empty_or_nonempty with hemp | ⟨x, hx⟩
  · rw [hemp, bundleSize_empty] at hgt; linarith
  · let Δ' := Δ.erase x
    have hsub' : Δ' ⊆ X₁ := (Finset.erase_subset x Δ).trans hsub
    have hsΔ' : I.bundleSize Δ' = I.bundleSize Δ - I.size x := I.bundleSize_erase hx
    have hsx : I.size x ≤ ε := hε x (hsub hx)
    have hs_sdiff : I.bundleSize (X₁ \ Δ') ≤ B₁ - sY := by
      have h1 := I.bundleSize_sdiff_add hsub'
      linarith
    have hv_le : I.bundleVal Δ' ≤ I.bundleVal Δ := I.bundleVal_erase_le x Δ
    have hv_ge : I.bundleVal Δ ≤ I.bundleVal Δ' := hminV Δ' hsub' hs_sdiff
    have hc_le : Δ.card ≤ Δ'.card := hminC Δ' hsub' hs_sdiff (le_antisymm hv_le hv_ge)
    have hc_lt : Δ'.card < Δ.card := Finset.card_erase_lt_of_mem hx
    omega

/-- **Claim 6.1** of `arXiv:2106.14446`:
Removing the minimum-value subset `Δ` from `X₁` to make room for a single item `j` of size
`≤ B₁ / k⁴` leaves value at least `(1 - 2 / k⁴) · v(X₁)`. -/
theorem minValRemoval_single_val_ge (I : BudgetInstance n m R) {X₁ : Finset (Fin m)} {B₁ k : R}
    {j : Fin m} (hB₁ : 0 < B₁) (hk : 1 ≤ k) (hsX₁ : I.bundleSize X₁ ≤ B₁)
    (hX₁_sm : ∀ x ∈ X₁, I.size x ≤ B₁ / k ^ 4) (hj_sm : I.size j ≤ B₁ / k ^ 4) :
    have hfit : I.size j ≤ B₁ := hj_sm.trans (div_le_self hB₁.le (one_le_pow₀ hk))
    (1 - 2 / k ^ 4) * I.bundleVal X₁ ≤
      I.bundleVal (X₁ \ I.minValRemoval X₁ B₁ (I.size j) hfit) := by
  intro hfit
  have hk4_pos : (0 : R) < k ^ 4 := by positivity
  obtain ⟨hsub, _, hminV, _⟩ := I.minValRemoval_spec X₁ hfit
  set Δ := I.minValRemoval X₁ B₁ (I.size j) hfit
  have hC0 : 0 ≤ B₁ - I.size j := by linarith
  obtain ⟨R_set, hRS, hsR_le, hRd, hRbig⟩ :=
    I.exists_trim_subset_size_gt (S := X₁) (C := B₁ - I.size j) (ε := B₁ / k ^ 4) hC0 hX₁_sm
  -- `Δ' = X₁ \ R_set` is a valid removal candidate
  let Δ' := X₁ \ R_set
  have hΔ'sub : Δ' ⊆ X₁ := Finset.sdiff_subset
  have hX1_sdiff_Δ' : X₁ \ Δ' = R_set := Finset.sdiff_sdiff_eq_self hRS
  have hval_Δ_le : I.bundleVal Δ ≤ I.bundleVal Δ' := hminV Δ' hΔ'sub (hX1_sdiff_Δ' ▸ hsR_le)
  have hval_R_le : I.bundleVal R_set ≤ I.bundleVal (X₁ \ Δ) := by
    have h1 := I.bundleVal_sdiff_add hsub
    have h2 := I.bundleVal_sdiff_add hΔ'sub
    rw [hX1_sdiff_Δ'] at h2
    linarith
  suffices hR : (1 - 2 / k ^ 4) * I.bundleVal X₁ ≤ I.bundleVal R_set from hR.trans hval_R_le
  rcases hRbig with rfl | hsR_gt
  · have hle1 : (1 - 2 / k ^ 4 : R) ≤ 1 := by
      have : (0 : R) ≤ 2 / k ^ 4 := by positivity
      linarith
    exact (mul_le_mul_of_nonneg_right hle1 (I.bundleVal_nonneg _)).trans (by simp)
  · rcases X₁.eq_empty_or_nonempty with rfl | hX₁_ne
    · simp only [bundleVal_empty, mul_zero]; exact I.bundleVal_nonneg _
    · have hX₁_pos : 0 < I.bundleSize X₁ := I.bundleSize_pos hX₁_ne
      have hcross := I.bundleSize_mul_bundleVal_le_of_dense_subset hRS hRd
      have hsR_ge : (1 - 2 / k ^ 4) * I.bundleSize X₁ ≤ I.bundleSize R_set := by
        have h1 : (1 - 2 / k ^ 4) * B₁ = B₁ - B₁ / k ^ 4 - B₁ / k ^ 4 := by ring
        have h2 : (1 - 2 / k ^ 4) * B₁ < I.bundleSize R_set := by linarith
        by_cases hc : 0 ≤ (1 - 2 / k ^ 4 : R)
        · exact (mul_le_mul_of_nonneg_left hsX₁ hc).trans h2.le
        · push Not at hc
          exact (mul_nonpos_of_nonpos_of_nonneg hc.le hX₁_pos.le).trans (I.bundleSize_nonneg _)
      have hmul : (1 - 2 / k ^ 4) * I.bundleVal X₁ * I.bundleSize X₁ ≤
          I.bundleVal R_set * I.bundleSize X₁ := by
        calc
          (1 - 2 / k ^ 4) * I.bundleVal X₁ * I.bundleSize X₁
              = ((1 - 2 / k ^ 4) * I.bundleSize X₁) * I.bundleVal X₁ := by ring
          _ ≤ I.bundleSize R_set * I.bundleVal X₁ :=
            mul_le_mul_of_nonneg_right hsR_ge (I.bundleVal_nonneg X₁)
          _ ≤ I.bundleSize X₁ * I.bundleVal R_set := hcross
          _ = I.bundleVal R_set * I.bundleSize X₁ := mul_comm _ _
      exact le_of_mul_le_mul_right hmul hX₁_pos

/-- **Claim 6.2** of `arXiv:2106.14446`:
Given `v(T') = (1 + ε) · v(X₁)` with `v(X₁) > 0`, `ε > 0`, `s(T') ≤ B₁`, and `Disjoint X₁ T'`,
there exists a nonempty subset `Y ⊆ T'` such that `v((X₁ \ Δ(Y)) ∪ Y) ≥ (1 + ε/2) · v(X₁)` while
removing any single item `j ∈ Y` drops `v((X₁ \ Δ(Y)) ∪ (Y \ {j}))` strictly below
`(1 + ε/2) · v(X₁)`. -/
theorem exists_minimal_subset_threshold (I : BudgetInstance n m R) {X₁ T' : Finset (Fin m)}
    {B₁ ε : R} (hdisj : Disjoint X₁ T') (hvX₁ : 0 < I.bundleVal X₁) (hε : 0 < ε)
    (hT'_val : I.bundleVal T' = (1 + ε) * I.bundleVal X₁) (hsT' : I.bundleSize T' ≤ B₁) :
    ∃ (Y : Finset (Fin m)) (hYsub : Y ⊆ T'),
      Y.Nonempty ∧
      let hfit : I.bundleSize Y ≤ B₁ := (I.bundleSize_mono hYsub).trans hsT'
      let Δ := I.minValRemoval X₁ B₁ (I.bundleSize Y) hfit
      (1 + ε / 2) * I.bundleVal X₁ ≤ I.bundleVal ((X₁ \ Δ) ∪ Y) ∧
      ∀ j ∈ Y, I.bundleVal ((X₁ \ Δ) ∪ Y.erase j) < (1 + ε / 2) * I.bundleVal X₁ := by
  classical
  let good : Finset (Fin m) → Prop := fun Y =>
    ∃ hYsub : Y ⊆ T',
      (1 + ε / 2) * I.bundleVal X₁ ≤
        I.bundleVal ((X₁ \ I.minValRemoval X₁ B₁ (I.bundleSize Y)
          ((I.bundleSize_mono hYsub).trans hsT')) ∪ Y)
  let S := T'.powerset.filter good
  have hT'_good : T' ∈ S := by
    refine Finset.mem_filter.2 ⟨Finset.mem_powerset.2 Finset.Subset.rfl, Finset.Subset.rfl, ?_⟩
    have hle : I.bundleVal T' ≤
        I.bundleVal ((X₁ \ I.minValRemoval X₁ B₁ (I.bundleSize T') hsT') ∪ T') :=
      I.bundleVal_mono Finset.subset_union_right
    nlinarith
  have hSne : S.Nonempty := ⟨T', hT'_good⟩
  let minC := (S.image Finset.card).min' (hSne.image _)
  obtain ⟨Y, hYS, hYcard⟩ := Finset.mem_image.1 ((S.image Finset.card).min'_mem (hSne.image _))
  obtain ⟨hYsub, hYge⟩ := (Finset.mem_filter.1 hYS).2
  have hfitY : I.bundleSize Y ≤ B₁ := (I.bundleSize_mono hYsub).trans hsT'
  set ΔY := I.minValRemoval X₁ B₁ (I.bundleSize Y) hfitY
  have hYne : Y.Nonempty := by
    rcases Y.eq_empty_or_nonempty with rfl | hne
    · have hle : I.bundleVal ((X₁ \ ΔY) ∪ ∅) ≤ I.bundleVal X₁ := by
        rw [Finset.union_empty]; exact I.bundleVal_mono Finset.sdiff_subset
      nlinarith
    · exact hne
  refine ⟨Y, hYsub, hYne, hYge, fun j hj => ?_⟩
  let Y' := Y.erase j
  have hY'sub : Y' ⊆ T' := (Finset.erase_subset j Y).trans hYsub
  have hfitY' : I.bundleSize Y' ≤ B₁ := (I.bundleSize_mono hY'sub).trans hsT'
  set ΔY' := I.minValRemoval X₁ B₁ (I.bundleSize Y') hfitY'
  have hY'notS : Y' ∉ S := fun hmem => by
    have hle : minC ≤ Y'.card := Finset.min'_le _ _ (Finset.mem_image_of_mem _ hmem)
    have hlt : Y'.card < Y.card := Finset.card_erase_lt_of_mem hj
    omega
  have hY'lt : I.bundleVal ((X₁ \ ΔY') ∪ Y') < (1 + ε / 2) * I.bundleVal X₁ := by
    by_contra hge
    push Not at hge
    exact hY'notS (Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hY'sub, hY'sub, hge⟩)
  -- Since `Y' ⊆ Y`, `ΔY` is a valid candidate for `Y'`, so `v(ΔY') ≤ v(ΔY)`,
  -- hence `v(X₁ \ ΔY) ≤ v(X₁ \ ΔY')`.
  obtain ⟨hΔY_sub, hΔY_sz, _, _⟩ := I.minValRemoval_spec X₁ hfitY
  obtain ⟨hΔY'_sub, _, hΔY'_minV, _⟩ := I.minValRemoval_spec X₁ hfitY'
  have hsY'_le : I.bundleSize Y' ≤ I.bundleSize Y := I.bundleSize_mono (Finset.erase_subset j Y)
  have hvΔ'_le : I.bundleVal ΔY' ≤ I.bundleVal ΔY :=
    hΔY'_minV ΔY hΔY_sub (by linarith)
  have hdisj1 : Disjoint (X₁ \ ΔY) Y' :=
    (hdisj.mono_left Finset.sdiff_subset).mono_right hY'sub
  have hdisj2 : Disjoint (X₁ \ ΔY') Y' :=
    (hdisj.mono_left Finset.sdiff_subset).mono_right hY'sub
  have hv_le : I.bundleVal ((X₁ \ ΔY) ∪ Y') ≤ I.bundleVal ((X₁ \ ΔY') ∪ Y') := by
    rw [I.bundleVal_union hdisj1, I.bundleVal_union hdisj2]
    have h1 := I.bundleVal_sdiff_add hΔY_sub
    have h2 := I.bundleVal_sdiff_add hΔY'_sub
    linarith
  exact hv_le.trans_lt hY'lt

end BudgetMNW

/-! ### Theorem 6.2 over `ℝ` -/

section LargeBudgetNSW

variable {n m : ℕ}

/-- Core algebraic inequality for Case 2 of Theorem 6.2: for all `k > 4` and `ε > 4 / (k - 4)`,
`(1 + ε / 2) * (1 - ε / (2 * (1 + ε)) - 1 / k ^ 3 - 2 / k ^ 4) > 1`. -/
private theorem case2_product_gt_one {k ε : ℝ} (hk : 4 < k) (hε : 4 / (k - 4) < ε) :
    1 < (1 + ε / 2) * (1 - ε / (2 * (1 + ε)) - 1 / k ^ 3 - 2 / k ^ 4) := by
  have hk0 : 0 < k := by linarith
  have hk4 : 0 < k - 4 := by linarith
  have hk2 : 0 < k - 2 := by linarith
  have hε0 : 0 < ε := lt_trans (div_pos (by norm_num) hk4) hε
  have h1ε : 0 < 1 + ε := by linarith
  have h1ε2 : 0 < 1 + ε / 2 := by linarith
  -- Exact identity: `(1 + ε/2) * (1 - ε/(2*(1+ε))) = 1 + ε² / (4*(1+ε))`
  have hid : (1 + ε / 2) * (1 - ε / (2 * (1 + ε))) = 1 + ε ^ 2 / (4 * (1 + ε)) := by
    field_simp [h1ε.ne']
    ring
  -- Show `(1 + ε/2) * (1/k^3 + 2/k^4) < ε^2 / (4*(1+ε))`
  have hstep1 : 4 / (k * (k - 2)) < ε ^ 2 / (4 * (1 + ε) * (1 + ε / 2)) := by
    have hcross : 4 * (4 * (1 + ε) * (1 + ε / 2)) < ε ^ 2 * (k * (k - 2)) := by
      have hε_mul : 4 < ε * (k - 4) := (div_lt_iff₀ hk4).1 hε
      have h1 : 4 * (4 * (1 + ε) * (1 + ε / 2)) = 16 + 24 * ε + 8 * ε ^ 2 := by ring
      have h2 : ε ^ 2 * (k * (k - 2)) - (16 + 24 * ε + 8 * ε ^ 2) =
          (ε * (k - 4) - 4) * (ε * (k + 2) + 4) := by ring
      have hpos1 : 0 < ε * (k - 4) - 4 := by linarith
      have hpos2 : 0 < ε * (k + 2) + 4 := by positivity
      linarith [mul_pos hpos1 hpos2]
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    exact hcross
  have hstep2 : 1 / k ^ 3 + 2 / k ^ 4 < 4 / (k * (k - 2)) := by
    have hnum : (k + 2) * (k * (k - 2)) < 4 * k ^ 4 := by
      have h3 : 4 * k ^ 4 - (k + 2) * (k * (k - 2)) = k * (4 * k ^ 3 - k ^ 2 + 4) := by ring
      have h4 : 0 < 4 * k ^ 3 - k ^ 2 + 4 := by nlinarith [sq_nonneg k]
      nlinarith
    have hlhs : 1 / k ^ 3 + 2 / k ^ 4 = (k + 2) / k ^ 4 := by
      field_simp [hk0.ne']
    rw [hlhs, div_lt_div_iff₀ (by positivity) (by positivity)]
    exact hnum
  have hstep3 : 1 / k ^ 3 + 2 / k ^ 4 < ε ^ 2 / (4 * (1 + ε) * (1 + ε / 2)) :=
    hstep2.trans hstep1
  have hstep4 : (1 + ε / 2) * (1 / k ^ 3 + 2 / k ^ 4) < ε ^ 2 / (4 * (1 + ε)) := by
    have hmul := mul_lt_mul_of_pos_left hstep3 h1ε2
    have hrhs : (1 + ε / 2) * (ε ^ 2 / (4 * (1 + ε) * (1 + ε / 2))) = ε ^ 2 / (4 * (1 + ε)) := by
      field_simp [h1ε.ne', h1ε2.ne']
    linarith
  have hexp : (1 + ε / 2) * (1 - ε / (2 * (1 + ε)) - 1 / k ^ 3 - 2 / k ^ 4) =
      (1 + ε / 2) * (1 - ε / (2 * (1 + ε))) - (1 + ε / 2) * (1 / k ^ 3 + 2 / k ^ 4) := by ring
  linarith

/-- **Theorem 6.2** of `arXiv:2106.14446`:
In the large-budget setting where every item satisfies `s_j ≤ B_i / κ` (`κ > 0`), any
budget-feasible Maximum Nash Social Welfare allocation `A` is `(1 - 4 · κ ^ (-1/4))`-EF1.
Proved unconditionally under standard Lean axioms for all `κ > 0`. -/
theorem isBudgetMaxNashWelfare_isAlmostEF1 (I : BudgetInstance n m ℝ) {A : BundleAllocation n m}
    {κ : ℝ} (hκ : 0 < κ) (hbound : ∀ (i : Fin n) (g : Fin m), I.size g ≤ I.budget i / κ)
    (hMNW : I.IsBudgetMaxNashWelfare A) :
    I.IsAlphaEF1 (1 - 4 * κ ^ (-(1 / 4 : ℝ))) A := by
  set k : ℝ := κ ^ (1 / 4 : ℝ)
  have hk_pos : 0 < k := Real.rpow_pos_of_pos hκ _
  have hk4 : k ^ 4 = κ := by
    rw [← Real.rpow_natCast k 4, ← Real.rpow_mul hκ.le]
    norm_num
  have hα_eq : 1 - 4 * κ ^ (-(1 / 4 : ℝ)) = 1 - 4 / k := by
    dsimp only [k]
    rw [Real.rpow_neg hκ.le, ← div_eq_mul_inv]
  rw [hα_eq]
  by_cases hk4_le : k ≤ 4
  · refine I.isAlphaEF1_of_nonpos ?_ A
    have : (1 : ℝ) ≤ 4 / k := (one_le_div hk_pos).2 hk4_le
    linarith
  · push Not at hk4_le
    have hcoeff_pos : 0 < 1 - 4 / k := by
      have : 4 / k < 1 := (div_lt_one hk_pos).2 hk4_le
      linarith
    obtain ⟨hfeasA, hmaxCard, hmaxProd⟩ := hMNW
    have hbound_k4 : ∀ (i : Fin n) (g : Fin m), I.size g ≤ I.budget i / k ^ 4 := by
      simpa only [hk4] using hbound
    intro i j hij T hT hsT hTne
    by_contra hnot
    push Not at hnot
    -- Every `e ∈ T` satisfies `v(X*_i) < (1 - 4 / k) * v(T \ {e})`
    cases j with
    | none =>
      -- Charity case: replace `A.bundle i` with `T ⊆ charity A`
      obtain ⟨e₀, he₀⟩ := hTne
      have hv_lt : I.bundleVal (A.bundle i) < I.bundleVal T := by
        have h1 := hnot e₀ he₀
        have h2 : (1 - 4 / k) * I.bundleVal (T.erase e₀) ≤ I.bundleVal T := by
          have hle1 : (1 - 4 / k : ℝ) ≤ 1 := by
            have : (0 : ℝ) ≤ 4 / k := by positivity
            linarith
          exact (mul_le_mul_of_nonneg_right hle1 (I.bundleVal_nonneg _)).trans
            (by simpa using I.bundleVal_erase_le e₀ T)
        linarith
      have hT_disj : ∀ r : Fin n, r ≠ i → Disjoint T (A.bundle r) := fun r _ =>
        (charity_disjoint_bundle A r).mono_left hT
      let B := replaceOne A i T hT_disj
      have hfeasB : I.IsBudgetFeasible B := fun r => by
        dsimp only [B, replaceOne]
        by_cases hri : r = i
        · rw [ite_eq_left hri, hri]; exact hsT
        · rw [ite_eq_right hri]; exact hfeasA r
      have hvT_pos : 0 < I.bundleVal T := (I.bundleVal_nonneg _).trans_lt hv_lt
      by_cases hi_pos : 0 < I.bundleVal (A.bundle i)
      · have hpos_eq : I.posAgents B = I.posAgents A := Finset.ext fun r => by
          simp only [I.mem_posAgents_iff, B, replaceOne]
          by_cases hri : r = i
          · rw [ite_eq_left hri, hri]; simp [hvT_pos, hi_pos]
          · rw [ite_eq_right hri]
        have hnp_lt : I.nashProduct A < I.nashProduct B := by
          have hiA : i ∈ I.posAgents A := I.mem_posAgents_iff.2 hi_pos
          have hnpA : I.nashProduct A = I.bundleVal (A.bundle i) *
              ∏ r ∈ (I.posAgents A).erase i, I.bundleVal (A.bundle r) := by
            simp only [nashProduct, AdditiveValuation.nashProduct, posAgents,
              toAdditiveValuation_bundleVal]
            exact (Finset.mul_prod_erase (I.posAgents A) _ hiA).symm
          have hnpB : I.nashProduct B = I.bundleVal T *
              ∏ r ∈ (I.posAgents A).erase i, I.bundleVal (A.bundle r) := by
            simp only [nashProduct, AdditiveValuation.nashProduct, posAgents,
              toAdditiveValuation_bundleVal]
            rw [show I.toAdditiveValuation.posAgents B = I.posAgents A from hpos_eq,
              ← Finset.mul_prod_erase (I.posAgents A) _ hiA]
            congr 1
            · simp [B, replaceOne]
            · refine Finset.prod_congr rfl fun r hr => ?_
              simp [B, replaceOne, (Finset.mem_erase.1 hr).1]
          rw [hnpA, hnpB]
          exact mul_lt_mul_of_pos_right hv_lt
            (Finset.prod_pos fun r hr =>
              I.mem_posAgents_iff.1 (Finset.mem_of_mem_erase hr))
        exact not_lt_of_ge (hmaxProd B hfeasB (congrArg Finset.card hpos_eq)) hnp_lt
      · push Not at hi_pos
        have hi_notA : i ∉ I.posAgents A := fun h => not_lt_of_ge hi_pos (I.mem_posAgents_iff.1 h)
        have hpos_eq : I.posAgents B = insert i (I.posAgents A) := Finset.ext fun r => by
          simp only [I.mem_posAgents_iff, Finset.mem_insert, B, replaceOne]
          by_cases hri : r = i
          · rw [ite_eq_left hri, hri]; simp [hvT_pos]
          · rw [ite_eq_right hri]; simp [hri]
        have hcard_gt : (I.posAgents A).card < (I.posAgents B).card := by
          rw [hpos_eq, Finset.card_insert_of_notMem hi_notA]; omega
        exact not_lt_of_ge (hmaxCard B hfeasB) hcard_gt
    | some j₀ =>
      have hij₀ : i ≠ j₀ := fun hEq => hij (congrArg some hEq.symm)
      rw [bundlePlus_some] at hT
      -- Pick `jStar ∈ T` maximizing item value
      let maxV := (T.image I.value).max' (hTne.image _)
      obtain ⟨jStar, hjStar_T, hjStar_val⟩ := Finset.mem_image.1
        ((T.image I.value).max'_mem (hTne.image _))
      have hjStar_max : ∀ g ∈ T, I.value g ≤ I.value jStar := fun g hg => by
        rw [hjStar_val]; exact Finset.le_max' _ _ (Finset.mem_image_of_mem _ hg)
      have hnot_jStar := hnot jStar hjStar_T
      -- Subcase: `v(A.bundle i) = 0`
      by_cases hi_zero : I.bundleVal (A.bundle i) ≤ 0
      · have hTe_pos : 0 < I.bundleVal (T.erase jStar) := by
          have : 0 < (1 - 4 / k) * I.bundleVal (T.erase jStar) :=
            lt_of_le_of_lt (I.bundleVal_nonneg _) hnot_jStar
          exact pos_of_mul_pos_right this hcoeff_pos.le
        have hex_pos : ∃ g ∈ T.erase jStar, 0 < I.value g := by
          by_contra hno
          push Not at hno
          have h0 : I.bundleVal (T.erase jStar) = 0 :=
            Finset.sum_eq_zero fun g hg => le_antisymm (hno g hg) (I.value_nonneg g)
          linarith
        obtain ⟨g, hg_er, hvg_pos⟩ := hex_pos
        have hg_T : g ∈ T := Finset.mem_of_mem_erase hg_er
        have hgjStar : g ≠ jStar := (Finset.mem_erase.1 hg_er).1
        have hvg_jStar : 0 < I.value jStar := hvg_pos.trans_le (hjStar_max g hg_T)
        let B := replaceTwo A hij₀ {g} ((A.bundle j₀).erase g)
          (Finset.disjoint_singleton_left.2 (Finset.notMem_erase g _))
          (fun r hri hrj => Finset.disjoint_singleton_left.2 fun hgr =>
            hrj (A.eq_of_mem_bundle hgr (hT hg_T)))
          (fun r hri hrj => (A.pairwiseDisjoint hrj.symm).mono_left (Finset.erase_subset g _))
        have hfeasB : I.IsBudgetFeasible B := fun r => by
          dsimp only [B, replaceTwo]
          by_cases hri : r = i
          · rw [ite_eq_left hri, hri, bundleSize_singleton]
            exact (I.bundleSize_singleton g ▸
              I.bundleSize_mono (Finset.singleton_subset_iff.2 hg_T)).trans hsT
          · rw [ite_eq_right hri]
            by_cases hrj : r = j₀
            · rw [ite_eq_left hrj, hrj]
              exact (I.bundleSize_mono (Finset.erase_subset g _)).trans (hfeasA j₀)
            · rw [ite_eq_right hrj]; exact hfeasA r
        have hposB_j₀ : 0 < I.bundleVal ((A.bundle j₀).erase g) := by
          have hjStar_in : jStar ∈ (A.bundle j₀).erase g :=
            Finset.mem_erase.2 ⟨hgjStar.symm, hT hjStar_T⟩
          exact hvg_jStar.trans_le ((I.bundleVal_singleton jStar).symm ▸
            I.bundleVal_mono (Finset.singleton_subset_iff.2 hjStar_in))
        have hi_notA : i ∉ I.posAgents A := fun h => not_lt_of_ge hi_zero (I.mem_posAgents_iff.1 h)
        have hj₀_A : j₀ ∈ I.posAgents A := I.mem_posAgents_iff.2
          (hposB_j₀.trans_le (I.bundleVal_erase_le g _))
        have hpos_eq : I.posAgents B = insert i (I.posAgents A) := Finset.ext fun r => by
          simp only [I.mem_posAgents_iff, Finset.mem_insert, B, replaceTwo]
          by_cases hri : r = i
          · rw [ite_eq_left hri, hri, bundleVal_singleton]; simp [hvg_pos]
          · rw [ite_eq_right hri]
            by_cases hrj : r = j₀
            · rw [ite_eq_left hrj, hrj]
              exact ⟨fun _ => Or.inr (I.mem_posAgents_iff.1 hj₀_A), fun _ => hposB_j₀⟩
            · rw [ite_eq_right hrj]; simp [hri]
        have hcard_gt : (I.posAgents A).card < (I.posAgents B).card := by
          rw [hpos_eq, Finset.card_insert_of_notMem hi_notA]; omega
        exact not_lt_of_ge (hmaxCard B hfeasB) hcard_gt
      · -- Main case: `0 < v(A.bundle i)`
        push Not at hi_zero
        have hi_A : i ∈ I.posAgents A := I.mem_posAgents_iff.2 hi_zero
        set ε : ℝ := I.bundleVal (T.erase jStar) / I.bundleVal (A.bundle i) - 1
        have hT_eq : I.bundleVal (T.erase jStar) = (1 + ε) * I.bundleVal (A.bundle i) := by
          dsimp only [ε]; field_simp [hi_zero.ne']; ring
        have hε_gt : 4 / (k - 4) < ε := by
          have hk4_pos : 0 < k - 4 := by linarith
          have h1 :
              I.bundleVal (A.bundle i) < (1 - 4 / k) * ((1 + ε) * I.bundleVal (A.bundle i)) := by
            rwa [← hT_eq]
          have h2 : 1 < (1 - 4 / k) * (1 + ε) := by
            have := lt_of_mul_lt_mul_right (by linarith : 1 * I.bundleVal (A.bundle i) <
              ((1 - 4 / k) * (1 + ε)) * I.bundleVal (A.bundle i)) hi_zero.le
            exact this
          have h3 : 1 - 4 / k = (k - 4) / k := by field_simp [hk_pos.ne']
          rw [h3] at h2
          have h4 : k < (k - 4) * (1 + ε) := by
            have := (lt_div_iff₀ hk_pos).1 (by simpa [div_mul_eq_mul_div] using h2)
            linarith
          rw [div_lt_iff₀ hk4_pos]
          linarith
        have hε_pos : 0 < ε := lt_trans (div_pos (by norm_num) (by linarith)) hε_gt
        have hTe_pos : 0 < I.bundleVal (T.erase jStar) := by
          rw [hT_eq]; positivity
        have hj₀_pos : 0 < I.bundleVal (A.bundle j₀) :=
          hTe_pos.trans_le ((I.bundleVal_erase_le jStar T).trans (I.bundleVal_mono hT))
        have hj₀_A : j₀ ∈ I.posAgents A := I.mem_posAgents_iff.2 hj₀_pos
        -- Case split on whether `T \ {jStar}` contains a heavy item `v_g ≥ v(T \ {jStar}) / k^3`
        by_cases hcase1 : ∃ g ∈ T.erase jStar,
            (1 / k ^ 3) * I.bundleVal (T.erase jStar) ≤ I.value g
        · -- Case 1 (Lines 882-935)
          obtain ⟨g, hg_er, hvg_ge⟩ := hcase1
          have hg_T : g ∈ T := Finset.mem_of_mem_erase hg_er
          have hg_j₀ : g ∈ A.bundle j₀ := hT hg_T
          have hg_not_i : g ∉ A.bundle i := fun hm =>
            hij₀ (A.eq_of_mem_bundle hm hg_j₀)
          have hfit_g : I.size g ≤ I.budget i :=
            (hbound_k4 i g).trans (div_le_self (I.budget_pos i).le (one_le_pow₀ (by linarith)))
          set Δ := I.minValRemoval (A.bundle i) (I.budget i) (I.size g) hfit_g
          obtain ⟨hΔ_sub, hΔ_sz, _, _⟩ := I.minValRemoval_spec (A.bundle i) hfit_g
          have hclaim1 : (1 - 2 / k ^ 4) * I.bundleVal (A.bundle i) ≤
              I.bundleVal (A.bundle i \ Δ) :=
            I.minValRemoval_single_val_ge (I.budget_pos i) (by linarith) (hfeasA i)
              (fun x _ => hbound_k4 i x) (hbound_k4 i g)
          let X₁ := insert g (A.bundle i \ Δ)
          let X₂ := (A.bundle j₀).erase g
          have hg_not_diff : g ∉ A.bundle i \ Δ := fun hm => hg_not_i (Finset.mem_sdiff.1 hm).1
          have hdisj12 : Disjoint X₁ X₂ := Finset.disjoint_insert_left.2
            ⟨Finset.notMem_erase g _,
              ((A.pairwiseDisjoint hij₀).mono_left Finset.sdiff_subset).mono_right
                (Finset.erase_subset g _)⟩
          let B := replaceTwo A hij₀ X₁ X₂ hdisj12
            (fun r hri hrj => Finset.disjoint_insert_left.2
              ⟨fun hgr => hrj (A.eq_of_mem_bundle hgr hg_j₀),
                (A.pairwiseDisjoint hri.symm).mono_left Finset.sdiff_subset⟩)
            (fun r _ hrj => (A.pairwiseDisjoint hrj.symm).mono_left (Finset.erase_subset g _))
          have hfeasB : I.IsBudgetFeasible B := fun r => by
            dsimp only [B, replaceTwo]
            by_cases hri : r = i
            · rw [ite_eq_left hri, hri, I.bundleSize_insert hg_not_diff]
              linarith
            · rw [ite_eq_right hri]
              by_cases hrj : r = j₀
              · rw [ite_eq_left hrj, hrj]
                exact (I.bundleSize_mono (Finset.erase_subset g _)).trans (hfeasA j₀)
              · rw [ite_eq_right hrj]; exact hfeasA r
          set δ : ℝ := I.value g / I.bundleVal (T.erase jStar)
          have hδ_ge : 1 / k ^ 3 ≤ δ := by
            rw [le_div_iff₀ hTe_pos]; exact hvg_ge
          have hδ_pos : 0 < δ := lt_of_lt_of_le (by positivity) hδ_ge
          have hvg_eq : I.value g = δ * ((1 + ε) * I.bundleVal (A.bundle i)) := by
            dsimp only [δ]; rw [← hT_eq, div_mul_cancel₀ _ hTe_pos.ne']
          have hδε_gt : 2 / k ^ 4 < δ * ε := by
            have h1 : (1 / k ^ 3) * (4 / (k - 4)) < δ * ε :=
              (mul_le_mul_of_nonneg_right hδ_ge (by positivity)).trans_lt
                (mul_lt_mul_of_pos_left hε_gt hδ_pos)
            have h2 : 2 / k ^ 4 < (1 / k ^ 3) * (4 / (k - 4)) := by
              have hnum : 2 * (k - 4) < 4 * k := by linarith
              have hrhs : (1 / k ^ 3) * (4 / (k - 4)) = 4 / (k ^ 3 * (k - 4)) := by
                rw [div_mul_div_comm, one_mul]
              rw [hrhs, div_lt_div_iff₀ (by positivity) (by positivity)]
              have hk4_pos : 0 < k - 4 := by linarith
              have : 4 * k ^ 4 - 2 * (k ^ 3 * (k - 4)) = 2 * k ^ 3 * (k + 4) := by ring
              nlinarith [pow_pos hk_pos 3]
            linarith
          have hvX₁_gt : (1 + δ) * I.bundleVal (A.bundle i) < I.bundleVal X₁ := by
            rw [I.bundleVal_insert hg_not_diff, hvg_eq]
            nlinarith
          have hvX₂_ge : (1 - δ / (δ + 1)) * I.bundleVal (A.bundle j₀) ≤ I.bundleVal X₂ := by
            have hT_le_j₀ :
                I.bundleVal (T.erase jStar) + I.value g ≤ I.bundleVal (A.bundle j₀) := by
              have h1 : I.bundleVal (T.erase jStar) + I.value jStar = I.bundleVal T :=
                I.bundleVal_erase_add hjStar_T
              have h2 : I.bundleVal T ≤ I.bundleVal (A.bundle j₀) := I.bundleVal_mono hT
              linarith [hjStar_max g hg_T]
            have hsub_eq : I.bundleVal X₂ = I.bundleVal (A.bundle j₀) - I.value g :=
              I.bundleVal_erase hg_j₀
            rw [hsub_eq]
            have hdenom : 0 < I.bundleVal (T.erase jStar) + I.value g :=
              add_pos_of_pos_of_nonneg hTe_pos (I.value_nonneg g)
            have hratio : I.value g / (I.bundleVal (T.erase jStar) + I.value g) =
                δ / (δ + 1) := by
              have hδ1_ne : δ + 1 ≠ 0 := by linarith
              rw [div_eq_div_iff hdenom.ne' hδ1_ne]
              dsimp only [δ]
              field_simp [hTe_pos.ne']
              ring
            have hstep : I.value g ≤ (δ / (δ + 1)) * I.bundleVal (A.bundle j₀) := by
              rw [← hratio, div_mul_eq_mul_div, le_div_iff₀ hdenom]
              exact mul_le_mul_of_nonneg_left hT_le_j₀ (I.value_nonneg g)
            linarith
          have hvX₁_pos : 0 < I.bundleVal X₁ :=
            (mul_pos (by linarith) hi_zero).trans hvX₁_gt
          have hvX₂_pos : 0 < I.bundleVal X₂ := by
            have h1 : 0 < 1 - δ / (δ + 1) := by
              have : δ / (δ + 1) < 1 := (div_lt_one (by linarith)).2 (by linarith)
              linarith
            exact (mul_pos h1 hj₀_pos).trans_le hvX₂_ge
          have hpos_eq : I.posAgents B = I.posAgents A := Finset.ext fun r => by
            simp only [I.mem_posAgents_iff, B, replaceTwo]
            by_cases hri : r = i
            · rw [ite_eq_left hri, hri]; simp [hvX₁_pos, hi_zero]
            · rw [ite_eq_right hri]
              by_cases hrj : r = j₀
              · rw [ite_eq_left hrj, hrj]; simp [hvX₂_pos, hj₀_pos]
              · rw [ite_eq_right hrj]
          have hpair_lt : I.bundleVal (A.bundle i) * I.bundleVal (A.bundle j₀) <
              I.bundleVal (B.bundle i) * I.bundleVal (B.bundle j₀) := by
            have hBi : B.bundle i = X₁ := by simp [B, replaceTwo]
            have hBj : B.bundle j₀ = X₂ := by simp [B, replaceTwo, hij₀.symm]
            rw [hBi, hBj]
            have hprod1 : (1 + δ) * (1 - δ / (δ + 1)) = 1 := by
              field_simp [(show 0 < δ + 1 by linarith).ne']
              ring
            calc
              I.bundleVal (A.bundle i) * I.bundleVal (A.bundle j₀)
                  = ((1 + δ) * I.bundleVal (A.bundle i)) *
                    ((1 - δ / (δ + 1)) * I.bundleVal (A.bundle j₀)) := by
                      have : ((1 + δ) * I.bundleVal (A.bundle i)) *
                          ((1 - δ / (δ + 1)) * I.bundleVal (A.bundle j₀)) =
                          ((1 + δ) * (1 - δ / (δ + 1))) *
                          (I.bundleVal (A.bundle i) * I.bundleVal (A.bundle j₀)) := by ring
                      rw [this, hprod1, one_mul]
              _ < I.bundleVal X₁ * I.bundleVal X₂ :=
                (mul_lt_mul_of_pos_right hvX₁_gt
                  (mul_pos (by
                    have : δ / (δ + 1) < 1 := (div_lt_one (by linarith)).2 (by linarith)
                    linarith) hj₀_pos)).trans_le
                  (mul_le_mul_of_nonneg_left hvX₂_ge hvX₁_pos.le)
          have hnp_lt := I.nashProduct_lt_of_pair_lt hij₀ hi_A hj₀_A hpos_eq
            (fun r hri hrj => by simp [B, replaceTwo, hri, hrj]) hpair_lt
          exact not_lt_of_ge (hmaxProd B hfeasB (congrArg Finset.card hpos_eq)) hnp_lt
        · -- Case 2 (Lines 937-1003): all items in `T \ {jStar}` have value `< v(T \ {jStar}) / k^3`
          push Not at hcase1
          have hdisj_iT : Disjoint (A.bundle i) (T.erase jStar) :=
            (A.pairwiseDisjoint hij₀).mono_right ((Finset.erase_subset jStar T).trans hT)
          have hsTe : I.bundleSize (T.erase jStar) ≤ I.budget i :=
            (I.bundleSize_mono (Finset.erase_subset jStar T)).trans hsT
          obtain ⟨Y, hYsub, hYne, hYge, hYlt⟩ :=
            I.exists_minimal_subset_threshold hdisj_iT hi_zero hε_pos hT_eq hsTe
          have hfitY : I.bundleSize Y ≤ I.budget i := (I.bundleSize_mono hYsub).trans hsTe
          set Δ := I.minValRemoval (A.bundle i) (I.budget i) (I.bundleSize Y) hfitY
          obtain ⟨hΔ_sub, hΔ_sz, _, _⟩ := I.minValRemoval_spec (A.bundle i) hfitY
          let X₁ := (A.bundle i \ Δ) ∪ Y
          let X' := (A.bundle j₀ \ Y) ∪ Δ
          have hY_sub_j₀ : Y ⊆ A.bundle j₀ := hYsub.trans ((Finset.erase_subset jStar T).trans hT)
          have hdisj_iY : Disjoint (A.bundle i) Y := hdisj_iT.mono_right hYsub
          have hdisj_j₀Δ : Disjoint (A.bundle j₀) Δ :=
            (A.pairwiseDisjoint hij₀.symm).mono_right hΔ_sub
          -- Bound `v(Y) - v(Δ)` using Claim 6.2 (Eq. 976-980)
          obtain ⟨g₀, hg₀Y⟩ := hYne
          have hvY_sub_Δ : I.bundleVal Y - I.bundleVal Δ <
              (ε / (2 * (1 + ε)) + 1 / k ^ 3) * I.bundleVal (T.erase jStar) := by
            have hlt_g₀ := hYlt g₀ hg₀Y
            have hdisj_er : Disjoint (A.bundle i \ Δ) (Y.erase g₀) :=
              (hdisj_iY.mono_left Finset.sdiff_subset).mono_right (Finset.erase_subset g₀ Y)
            rw [I.bundleVal_union hdisj_er] at hlt_g₀
            have h1 := I.bundleVal_sdiff_add hΔ_sub
            have h2 := I.bundleVal_erase_add hg₀Y
            have hvg₀ : I.value g₀ < (1 / k ^ 3) * I.bundleVal (T.erase jStar) :=
              hcase1 g₀ (hYsub hg₀Y)
            have hterm : (ε / 2) * I.bundleVal (A.bundle i) =
                (ε / (2 * (1 + ε))) * I.bundleVal (T.erase jStar) := by
              rw [hT_eq]; field_simp [(show 0 < 1 + ε by linarith).ne']
            linarith
          have hvY_gt_Δ : 0 < I.bundleVal Y - I.bundleVal Δ := by
            have hdisj_X1 : Disjoint (A.bundle i \ Δ) Y := hdisj_iY.mono_left Finset.sdiff_subset
            rw [I.bundleVal_union hdisj_X1] at hYge
            have h1 := I.bundleVal_sdiff_add hΔ_sub
            nlinarith
          -- Size bound `s(X') ≤ (1 + 1 / k^4) * B_{j₀}` (Lines 983-984)
          have hsΔ_le : I.bundleSize Δ ≤ I.bundleSize Y + I.budget j₀ / k ^ 4 :=
            I.minValRemoval_size_le hfitY (hfeasA i) (I.bundleSize_nonneg Y)
              (div_nonneg (I.budget_pos j₀).le (by positivity))
              (fun x _ => hbound_k4 j₀ x)
          have hsX'_le : I.bundleSize X' ≤ (1 + 1 / k ^ 4) * I.budget j₀ := by
            have hdisj_X' : Disjoint (A.bundle j₀ \ Y) Δ :=
              hdisj_j₀Δ.mono_left Finset.sdiff_subset
            rw [I.bundleSize_union hdisj_X']
            have h1 := I.bundleSize_sdiff_add hY_sub_j₀
            have h2 := hfeasA j₀
            have hring : (1 + 1 / k ^ 4) * I.budget j₀ = I.budget j₀ + I.budget j₀ / k ^ 4 := by
              ring
            linarith only [h1, h2, hsΔ_le, hring]
          -- Trim `X'` by minimum-density items to fit `B_{j₀}` (Lines 986-989)
          obtain ⟨X₂, hX₂_sub, hsX₂_le, hX₂_dense, hX₂_big⟩ :=
            I.exists_trim_subset_size_gt (S := X') (C := I.budget j₀) (ε := I.budget j₀ / k ^ 4)
              (I.budget_pos j₀).le (fun x _ => hbound_k4 j₀ x)
          have hvX₂_ge_X' : (1 - 2 / k ^ 4) * I.bundleVal X' ≤ I.bundleVal X₂ := by
            rcases hX₂_big with rfl | hsX₂_gt
            · have hle1 : (1 - 2 / k ^ 4 : ℝ) ≤ 1 := by
                have : (0 : ℝ) ≤ 2 / k ^ 4 := by positivity
                linarith only [this]
              exact (mul_le_mul_of_nonneg_right hle1 (I.bundleVal_nonneg _)).trans (by simp)
            · rcases X'.eq_empty_or_nonempty with hX'_emp | hX'_ne
              · rw [hX'_emp, bundleVal_empty, mul_zero]; exact I.bundleVal_nonneg _
              · have hX'_pos : 0 < I.bundleSize X' := I.bundleSize_pos hX'_ne
                have hcross := I.bundleSize_mul_bundleVal_le_of_dense_subset hX₂_sub hX₂_dense
                have hfrac : (1 - 2 / k ^ 4) * I.bundleSize X' ≤ I.bundleSize X₂ := by
                  have h1 : (1 - 2 / k ^ 4) * (1 + 1 / k ^ 4) ≤ 1 - 1 / k ^ 4 := by
                    have hdiff : (1 - 1 / k ^ 4) - (1 - 2 / k ^ 4) * (1 + 1 / k ^ 4) =
                        2 / k ^ 8 := by ring
                    have hpos : (0 : ℝ) ≤ 2 / k ^ 8 := by positivity
                    linarith only [hdiff, hpos]
                  have hc : (0 : ℝ) ≤ 1 - 2 / k ^ 4 := by
                    have h256 : (4 : ℝ) ^ 4 < k ^ 4 :=
                      pow_lt_pow_left₀ hk4_le (by norm_num) (by norm_num)
                    have h2le : (2 : ℝ) ≤ k ^ 4 := by linarith only [h256]
                    have hdiv : 2 / k ^ 4 ≤ 1 := (div_le_one (by positivity)).2 h2le
                    linarith only [hdiv]
                  calc
                    (1 - 2 / k ^ 4) * I.bundleSize X'
                        ≤ (1 - 2 / k ^ 4) * ((1 + 1 / k ^ 4) * I.budget j₀) :=
                      mul_le_mul_of_nonneg_left hsX'_le hc
                    _ = ((1 - 2 / k ^ 4) * (1 + 1 / k ^ 4)) * I.budget j₀ := by ring
                    _ ≤ (1 - 1 / k ^ 4) * I.budget j₀ :=
                      mul_le_mul_of_nonneg_right h1 (I.budget_pos j₀).le
                    _ = I.budget j₀ - I.budget j₀ / k ^ 4 := by ring
                    _ ≤ I.bundleSize X₂ := hsX₂_gt.le
                have hmul : (1 - 2 / k ^ 4) * I.bundleVal X' * I.bundleSize X' ≤
                    I.bundleVal X₂ * I.bundleSize X' := by
                  calc
                    (1 - 2 / k ^ 4) * I.bundleVal X' * I.bundleSize X'
                        = ((1 - 2 / k ^ 4) * I.bundleSize X') * I.bundleVal X' := by ring
                    _ ≤ I.bundleSize X₂ * I.bundleVal X' :=
                      mul_le_mul_of_nonneg_right hfrac (I.bundleVal_nonneg X')
                    _ ≤ I.bundleSize X' * I.bundleVal X₂ := hcross
                    _ = I.bundleVal X₂ * I.bundleSize X' := mul_comm _ _
                exact le_of_mul_le_mul_right hmul hX'_pos
          -- Lower bound `v(X₂)` in terms of `v(A.bundle j₀)` (Lines 989-994)
          have hvX'_eq :
              I.bundleVal X' = I.bundleVal (A.bundle j₀) - (I.bundleVal Y - I.bundleVal Δ) := by
            have hdisj_X' : Disjoint (A.bundle j₀ \ Y) Δ :=
              hdisj_j₀Δ.mono_left Finset.sdiff_subset
            rw [I.bundleVal_union hdisj_X']
            linarith only [I.bundleVal_sdiff_add hY_sub_j₀]
          have hvX₂_gt :
              (1 - ε / (2 * (1 + ε)) - 1 / k ^ 3 - 2 / k ^ 4) * I.bundleVal (A.bundle j₀) <
                I.bundleVal X₂ := by
            have hTe_le : I.bundleVal (T.erase jStar) ≤ I.bundleVal (A.bundle j₀) :=
              (I.bundleVal_erase_le jStar T).trans (I.bundleVal_mono hT)
            have hcoeff2 : (0 : ℝ) ≤ ε / (2 * (1 + ε)) + 1 / k ^ 3 := by positivity
            have hbound_diff : I.bundleVal Y - I.bundleVal Δ <
                (ε / (2 * (1 + ε)) + 1 / k ^ 3) * I.bundleVal (A.bundle j₀) :=
              hvY_sub_Δ.trans_le (mul_le_mul_of_nonneg_left hTe_le hcoeff2)
            have h2k4_pos : (0 : ℝ) < 2 / k ^ 4 := by positivity
            have hmul_drop : (1 - 2 / k ^ 4) * I.bundleVal (A.bundle j₀) -
                (I.bundleVal Y - I.bundleVal Δ) ≤ (1 - 2 / k ^ 4) * I.bundleVal X' := by
              rw [hvX'_eq]
              have hprod : 0 < (2 / k ^ 4) * (I.bundleVal Y - I.bundleVal Δ) :=
                mul_pos h2k4_pos hvY_gt_Δ
              linarith only [hprod]
            linarith only [hvX₂_ge_X', hmul_drop, hbound_diff]
          have hfac2_pos : 0 < 1 - ε / (2 * (1 + ε)) - 1 / k ^ 3 - 2 / k ^ 4 := by
            have h1 : ε / (2 * (1 + ε)) < 1 / 2 := by
              rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith only [hε_pos]
            have h2 : 1 / k ^ 3 < 1 / 64 := by
              rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
              have hk3 : (4 : ℝ) ^ 3 < k ^ 3 :=
                pow_lt_pow_left₀ hk4_le (by norm_num) (by norm_num)
              linarith only [hk3]
            have h3 : 2 / k ^ 4 < 2 / 256 := by
              rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
              have hk4' : (4 : ℝ) ^ 4 < k ^ 4 :=
                pow_lt_pow_left₀ hk4_le (by norm_num) (by norm_num)
              linarith only [hk4']
            linarith only [h1, h2, h3]
          have hvX₁_pos : 0 < I.bundleVal X₁ :=
            (mul_pos (by linarith only [hε_pos]) hi_zero).trans_le hYge
          have hvX₂_pos : 0 < I.bundleVal X₂ :=
            (mul_pos hfac2_pos hj₀_pos).trans hvX₂_gt
          -- Disjointness of `X₁` and `X₂`, and from all other agents `r ≠ i, j₀`
          have hdisj_X1_X' : Disjoint X₁ X' := by
            refine Finset.disjoint_left.2 fun x hx1 hx' => ?_
            rcases Finset.mem_union.1 hx1 with hxi | hxY <;>
              rcases Finset.mem_union.1 hx' with hxj | hxΔ
            · exact Finset.disjoint_left.1 (A.pairwiseDisjoint hij₀)
                (Finset.mem_sdiff.1 hxi).1 (Finset.mem_sdiff.1 hxj).1
            · exact (Finset.mem_sdiff.1 hxi).2 hxΔ
            · exact (Finset.mem_sdiff.1 hxj).2 hxY
            · exact Finset.disjoint_left.1 hdisj_iY (hΔ_sub hxΔ) hxY
          have hdisj12 : Disjoint X₁ X₂ := hdisj_X1_X'.mono_right hX₂_sub
          let B := replaceTwo A hij₀ X₁ X₂ hdisj12
            (fun r hri hrj => Finset.disjoint_union_left.2
              ⟨(A.pairwiseDisjoint hri.symm).mono_left Finset.sdiff_subset,
                (A.pairwiseDisjoint hrj.symm).mono_left hY_sub_j₀⟩)
            (fun r hri hrj => (Finset.disjoint_union_left.2
              ⟨(A.pairwiseDisjoint hrj.symm).mono_left Finset.sdiff_subset,
                (A.pairwiseDisjoint hri.symm).mono_left hΔ_sub⟩).mono_left hX₂_sub)
          have hfeasB : I.IsBudgetFeasible B := fun r => by
            dsimp only [B, replaceTwo]
            by_cases hri : r = i
            · rw [ite_eq_left hri, hri,
                I.bundleSize_union (hdisj_iY.mono_left Finset.sdiff_subset)]
              linarith only [hΔ_sz]
            · rw [ite_eq_right hri]
              by_cases hrj : r = j₀
              · rw [ite_eq_left hrj, hrj]; exact hsX₂_le
              · rw [ite_eq_right hrj]; exact hfeasA r
          have hpos_eq : I.posAgents B = I.posAgents A := Finset.ext fun r => by
            simp only [I.mem_posAgents_iff, B, replaceTwo]
            by_cases hri : r = i
            · rw [ite_eq_left hri, hri]; simp [hvX₁_pos, hi_zero]
            · rw [ite_eq_right hri]
              by_cases hrj : r = j₀
              · rw [ite_eq_left hrj, hrj]; simp [hvX₂_pos, hj₀_pos]
              · rw [ite_eq_right hrj]
          have hpair_lt : I.bundleVal (A.bundle i) * I.bundleVal (A.bundle j₀) <
              I.bundleVal (B.bundle i) * I.bundleVal (B.bundle j₀) := by
            have hBi : B.bundle i = X₁ := by simp [B, replaceTwo]
            have hBj : B.bundle j₀ = X₂ := by simp [B, replaceTwo, hij₀.symm]
            rw [hBi, hBj]
            have hprod_gt := case2_product_gt_one hk4_le hε_gt
            set c2 := 1 - ε / (2 * (1 + ε)) - 1 / k ^ 3 - 2 / k ^ 4
            have h1 : I.bundleVal (A.bundle i) * I.bundleVal (A.bundle j₀) <
                ((1 + ε / 2) * I.bundleVal (A.bundle i)) *
                (c2 * I.bundleVal (A.bundle j₀)) := by
              have hrearr : ((1 + ε / 2) * I.bundleVal (A.bundle i)) *
                  (c2 * I.bundleVal (A.bundle j₀)) =
                  ((1 + ε / 2) * c2) *
                  (I.bundleVal (A.bundle i) * I.bundleVal (A.bundle j₀)) := by ring
              rw [hrearr]
              exact lt_mul_of_one_lt_left (mul_pos hi_zero hj₀_pos) hprod_gt
            have h2 : ((1 + ε / 2) * I.bundleVal (A.bundle i)) *
                (c2 * I.bundleVal (A.bundle j₀)) <
                I.bundleVal X₁ * I.bundleVal X₂ :=
              (mul_le_mul_of_nonneg_right hYge (mul_pos hfac2_pos hj₀_pos).le).trans_lt
                (mul_lt_mul_of_pos_left hvX₂_gt hvX₁_pos)
            exact h1.trans h2
          have hnp_lt := I.nashProduct_lt_of_pair_lt hij₀ hi_A hj₀_A hpos_eq
            (fun r hri hrj => by simp [B, replaceTwo, hri, hrj]) hpair_lt
          exact not_lt_of_ge (hmaxProd B hfeasB (congrArg Finset.card hpos_eq)) hnp_lt

/-- Corollary of Theorem 6.2 instantiated directly at `κ = I.minBudgetRatio hn hm`. -/
theorem isBudgetMaxNashWelfare_isAlmostEF1_minBudgetRatio (I : BudgetInstance n m ℝ)
    {A : BundleAllocation n m} (hn : 0 < n) (hm : 0 < m) (hMNW : I.IsBudgetMaxNashWelfare A) :
    I.IsAlphaEF1 (1 - 4 * (I.minBudgetRatio hn hm) ^ (-(1 / 4 : ℝ))) A :=
  I.isBudgetMaxNashWelfare_isAlmostEF1 (I.minBudgetRatio_pos hn hm)
    (I.size_le_budget_div_minBudgetRatio hn hm) hMNW

/-- Corollary of Theorem 6.2 for the literal full Nash product `∏_{i ∈ N} v(X_i)` when strictly
positive (`arXiv:2106.14446`, Section 6.2). -/
theorem fullNashProduct_max_isAlmostEF1 (I : BudgetInstance n m ℝ) {A : BundleAllocation n m}
    {κ : ℝ} (hκ : 0 < κ) (hbound : ∀ (i : Fin n) (g : Fin m), I.size g ≤ I.budget i / κ)
    (hfeas : I.IsBudgetFeasible A) (hpos : 0 < I.fullNashProduct A)
    (hmax : ∀ B : BundleAllocation n m, I.IsBudgetFeasible B →
      I.fullNashProduct B ≤ I.fullNashProduct A) :
    I.IsAlphaEF1 (1 - 4 * κ ^ (-(1 / 4 : ℝ))) A :=
  I.isBudgetMaxNashWelfare_isAlmostEF1 hκ hbound
    (I.isBudgetMaxNashWelfare_of_pos_fullNashProduct hfeas hpos hmax)

/-- Whenever some budget-feasible allocation achieves strictly positive full Nash product, any
budget-feasible maximizer of `fullNashProduct` is `(1 - 4 · κ ^ (-1/4))`-EF1. -/
theorem fullNashProduct_max_of_exists_pos_isAlmostEF1 (I : BudgetInstance n m ℝ)
    {A : BundleAllocation n m} {κ : ℝ} (hκ : 0 < κ)
    (hbound : ∀ (i : Fin n) (g : Fin m), I.size g ≤ I.budget i / κ)
    (hfeas : I.IsBudgetFeasible A)
    (hexpos : ∃ B : BundleAllocation n m, I.IsBudgetFeasible B ∧ 0 < I.fullNashProduct B)
    (hmax : ∀ B : BundleAllocation n m, I.IsBudgetFeasible B →
      I.fullNashProduct B ≤ I.fullNashProduct A) :
    I.IsAlphaEF1 (1 - 4 * κ ^ (-(1 / 4 : ℝ))) A :=
  let ⟨B, hBfeas, hBpos⟩ := hexpos
  I.fullNashProduct_max_isAlmostEF1 hκ hbound hfeas (hBpos.trans_le (hmax B hBfeas)) hmax

end LargeBudgetNSW

end BudgetInstance

/-- When `m < n` (`arXiv:2106.14446`, lines 858–860), every budget-feasible allocation has
`fullNashProduct = 0`, so maximizing `fullNashProduct` alone admits `BundleAllocation.empty` and
fails `(1 - 4 · κ ^ (-1/4))`-EF1; this motivates standard two-stage lexicographic maximization
(`BudgetInstance.IsBudgetMaxNashWelfare`). -/
theorem empty_fullNashProduct_max_not_almostEF1 :
    let I : BudgetInstance 3 2 ℝ := {
      size := ![1, 1]
      value := ![1, 1]
      budget := ![1000, 1000, 1000]
      size_pos := fun g => by fin_cases g <;> norm_num
      value_nonneg := fun g => by fin_cases g <;> norm_num
      budget_pos := fun i => by fin_cases i <;> norm_num }
    (∀ (i : Fin 3) (g : Fin 2), I.size g ≤ I.budget i / 1000) ∧
      I.IsBudgetFeasible BundleAllocation.empty ∧
      (∀ B : BundleAllocation 3 2, I.IsBudgetFeasible B →
        I.fullNashProduct B ≤ I.fullNashProduct BundleAllocation.empty) ∧
      ¬ I.IsAlphaEF1 (1 - 4 * (1000 : ℝ) ^ (-(1 / 4 : ℝ))) BundleAllocation.empty := by
  let I : BudgetInstance 3 2 ℝ := {
    size := ![1, 1]
    value := ![1, 1]
    budget := ![1000, 1000, 1000]
    size_pos := fun g => by fin_cases g <;> norm_num
    value_nonneg := fun g => by fin_cases g <;> norm_num
    budget_pos := fun i => by fin_cases i <;> norm_num }
  refine ⟨fun i g => ?_, I.isBudgetFeasible_empty, fun B _ => ?_, fun hEF1 => ?_⟩
  · fin_cases i <;> fin_cases g <;> norm_num [I]
  · have hprod0 : I.fullNashProduct BundleAllocation.empty = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ (0 : Fin 3)) (by simp [BudgetInstance.bundleVal_empty])
    rw [hprod0]
    have hzero : ∃ k : Fin 3, B.bundle k = ∅ := by
      by_contra hall
      push Not at hall
      have hcard1 : ∀ k : Fin 3, 1 ≤ (B.bundle k).card := fun k => Finset.card_pos.2 (hall k)
      have hdisj : (Finset.univ.biUnion B.bundle).card = ∑ k : Fin 3, (B.bundle k).card :=
        Finset.card_biUnion fun x _ y _ hxy => B.pairwiseDisjoint hxy
      have hle2 : (Finset.univ.biUnion B.bundle).card ≤ 2 :=
        (Finset.card_le_univ _).trans_eq (Fintype.card_fin 2)
      have hge3 : 3 ≤ ∑ k : Fin 3, (B.bundle k).card := by
        simpa using Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 3))) fun k _ => hcard1 k
      omega
    obtain ⟨k, hk⟩ := hzero
    exact (Finset.prod_eq_zero (Finset.mem_univ k)
      (by rw [hk, BudgetInstance.bundleVal_empty])).le
  · have hsT : I.bundleSize Finset.univ ≤ I.budget 0 := by
      simp [BudgetInstance.bundleSize_eq_sum, I, Fin.sum_univ_two]; norm_num
    obtain ⟨e, _, hle⟩ := hEF1 0 none (by simp) Finset.univ
      (by simp [bundlePlus_none]) hsT ⟨(0 : Fin 2), Finset.mem_univ _⟩
    have hval0 : I.bundleVal ((BundleAllocation.empty : BundleAllocation 3 2).bundle 0) = 0 := by
      simp [BudgetInstance.bundleVal_empty]
    have hval_er : I.bundleVal ((Finset.univ : Finset (Fin 2)).erase e) = 1 := by
      fin_cases e <;> simp [BudgetInstance.bundleVal_eq_sum, I]
    have hk_gt : (4 : ℝ) < (1000 : ℝ) ^ (1 / 4 : ℝ) := by
      have hpos4 : (0 : ℝ) ≤ 4 := by norm_num
      have hlt : (4 : ℝ) ^ (4 : ℝ) < (1000 : ℝ) ^ (1 : ℝ) := by norm_num
      have hpow : ((4 : ℝ) ^ (4 : ℝ)) ^ (1 / 4 : ℝ) < ((1000 : ℝ) ^ (1 : ℝ)) ^ (1 / 4 : ℝ) :=
        Real.rpow_lt_rpow (by norm_num) hlt (by norm_num)
      rwa [← Real.rpow_mul hpos4, show (4 : ℝ) * (1 / 4 : ℝ) = 1 by norm_num, Real.rpow_one,
        Real.rpow_one] at hpow
    have hcoeff_pos : 0 < 1 - 4 * (1000 : ℝ) ^ (-(1 / 4 : ℝ)) := by
      rw [Real.rpow_neg (by norm_num), ← div_eq_mul_inv]
      have hdiv : 4 / (1000 : ℝ) ^ (1 / 4 : ℝ) < 1 :=
        (div_lt_one (Real.rpow_pos_of_pos (by norm_num) _)).2 hk_gt
      linarith
    have hle' : (1 - 4 * (1000 : ℝ) ^ (-(1 / 4 : ℝ))) *
        I.bundleVal ((Finset.univ : Finset (Fin 2)).erase e) ≤
        I.bundleVal ((BundleAllocation.empty : BundleAllocation 3 2).bundle 0) := hle
    rw [hval0, hval_er, mul_one] at hle'
    linarith

attribute [nolint defsWithUnderscore] BudgetInstance.posAgents BudgetInstance.nashProduct
  BudgetInstance.fullNashProduct BudgetInstance.IsBudgetMaxNashWelfare BudgetInstance.minValRemoval

end Papers.arxiv_2106_14446
